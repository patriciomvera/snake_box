import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s35765 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178833) (lf 8117450201319434911804) (lf 155653)) (node (lf 3825541159) (lf 1144009971319881774) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1022439171941974048) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 7231916392896497319958) (lf 614443) (lf 614443))) (node (node (lf 1187981) (lf 3359103) (lf 1187981) (lf 1187981)) (node (lf 91277957943850287122169870) (lf 1144039658134208564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948497) (lf 1044959920871243838) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347121) (lf 1153025968546758682) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10404368998033136959498) (lf 138546787041287) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178124558541550600218) (lf 9371972912422530613306) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350227) (lf 1153009474932572172) (lf 122610379350227) (lf 122610379350227)) (node (lf 1024123) (lf 8560172043696106668064) (lf 1024123) (lf 1024123))) (node (node (lf 122606352326807) (lf 837756396002246686) (lf 122606352326807) (lf 122606352326807)) (node (lf 1441185969646010400) (lf 1022420478901846028) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 843875) (lf 8560009904213916385294) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 8191183127821809025072) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106663500660870) (lf 3318163) (lf 1153043563014766652) (lf 106663500660870)) (node (lf 15637815465) (lf 8855401021365870575662) (lf 15637815465) (lf 15637815465)) (node (lf 51132458639373) (lf 1022420480646676518) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023323630321834) (lf 7674692293861860409366) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745353871) (lf 837756396002066439) (lf 11745353871) (lf 11745353871)) (node (lf 1450033) (lf 981896874993221686) (lf 1450033) (lf 1450033)) (node (lf 1777875) (lf 1022438075651555408) (lf 1777875) (lf 1777875)) (node (lf 974947) (lf 6789149504627947126816) (lf 974947) (lf 974947))) (node (node (lf 14832378011) (lf 1144016568994218042) (lf 14832378011) (lf 14832378011)) (node (lf 68723570860085) (lf 8855464088253328293964) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 8117396131735627300876) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 8560289137286418513952) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140627843104918) (lf 1134993975837900830) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940561512800755716) (lf 1022418280012775438) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1062975421309026468) (lf 8560117990604973473806) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178789) (lf 8560172052492199690288) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598033) (lf 3211625) (lf 1153042463637340222) (lf 598033)) (node (lf 12550758539) (lf 112155286749236) (lf 12550758539) (lf 12550758539)) (node (lf 14027415751) (lf 1022438073504071728) (lf 14027415751) (lf 14027415751)) (node (lf 1957999) (lf 1153035863883120662) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 963865986829303854) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 1144034160575987766) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215052822) (lf 140754334482524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1728691) (lf 8191147090228696973344) (lf 1728691) (lf 1728691))) (node (node (lf 14832607373) (lf 1135024762902249558) (lf 14832607373) (lf 14832607373)) (node (lf 8523341855) (lf 8855473100950141190230) (lf 8523341855) (lf 8523341855)) (node (lf 69825364451415) (lf 1153042460281896972) (lf 69825364451415) (lf 69825364451415)) (node (lf 140203773386943) (lf 7969930278730879074340) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11208532131) (lf 8855401012569777553438) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504451858438) (lf 1022420479572934678) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454243913) (lf 8191345238716696985614) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359031) (lf 7010609525898806263864) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10403029131) (lf 3391859) (lf 1153042464845299792) (lf 10403029131)) (node (lf 15906349197) (lf 1026932871938015284) (lf 15906349197) (lf 15906349197)) (node (lf 999913480043151502) (lf 1022424880169648188) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958063) (lf 8117288053041151606810) (lf 1958063) (lf 1958063))) (node (node (lf 84023517546404981246148614) (lf 131948911951877) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 9298077849736501100602) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 8117243009348296425484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 7969840204539308245024) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696870927) (lf 1135039056553410672) (lf 34636696870927) (lf 34636696870927)) (node (lf 139650796044462) (lf 9298194966416557129828) (lf 139650796044462) (lf 139650796044462)) (node (lf 6376104017) (lf 7010456380421731205134) (lf 6376104017) (lf 6376104017)) (node (lf 3547567) (lf 8117414160427787976742) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 95661135921198) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 140754333941786) (lf 5973286981) (lf 5973286981)) (node (lf 15638241481) (lf 6936696430122569564182) (lf 15638241481) (lf 15638241481)) (node (lf 3408193) (lf 8117504242315940200504) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 1153030368875036732) (lf 155659)) (node (lf 7046766629) (lf 8412553062806469427246) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1022408385884373028) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 8560081966206000955414) (lf 2056429) (lf 2056429))) (node (node (lf 25840603750411) (lf 3473791) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015240155279) (lf 1135039055815114804) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1022435875822960708) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 8191345245313766752282) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550660251) (lf 139647037456438) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559963) (lf 9298239979323086733370) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 7674593209172499939340) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072827) (lf 1153030366995988512) (lf 2072827) (lf 2072827))) (node (node (lf 87421577519247) (lf 1026907583170379806) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 1022431474018287628) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 6789194530728616263694) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 7231970450385677025328) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3473761) (lf 7674737351848366751806) (lf 1105927)) (node (lf 3959808043) (lf 8855419035764380090414) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 1022431475763118118) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 7674701301061115166742) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731791) (lf 981871589245796382) (lf 2214731791) (lf 2214731791)) (node (lf 7583703081) (lf 1135019264605519926) (lf 7583703081) (lf 7583703081)) (node (lf 1777861) (lf 1044959922079203408) (lf 1777861) (lf 1777861)) (node (lf 811059) (lf 8117315077937450762272) (lf 811059) (lf 811059))) (node (node (lf 12684845197) (lf 981896878013235276) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 9298194953222417596492) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 7674692288364302270476) (lf 16980353243) (lf 16980353243)) (node (lf 1139548160517701820) (lf 7969786163542802956324) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1318945) (lf 8043618172535514284062) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 1022431474152505358) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 8191201123528620867598) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 7969930285327948841008) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3391851) (lf 8560280149878373056580) (lf 1384583)) (node (lf 12684976293) (lf 138546787041332) (lf 12684976293) (lf 12684976293)) (node (lf 14027382927) (lf 140754334122032) (lf 14027382927) (lf 14027382927)) (node (lf 8523735143) (lf 8560289131788860375062) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 1080959577141149742) (lf 11879587985) (lf 11879587985)) (node (lf 31339638579237) (lf 1144039658134208566) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881943) (lf 5903597691702104670220) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 7010591498306157215776) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454287) (lf 1080983766396960858) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576082975) (lf 9372081014206750490710) (lf 34638576082975) (lf 34638576082975)) (node (lf 14967070935) (lf 6493929531958414721038) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099197104318) (lf 8560280132286187012132) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12013887651) (lf 8855419026968287068190) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 1130517865746268182) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 5903651740395191353366) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506487) (lf 8560136028093227171896) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11476787339) (lf 3539315) (lf 1153042465382170712) (lf 11476787339)) (node (lf 1062952877965000844) (lf 1144026463994478644) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1071978770662473870) (lf 1130522266342981692) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 7674593216869081333786) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117658348609670) (lf 139646432870405) (lf 117658348609670) (lf 117658348609670)) (node (lf 1515577) (lf 8486466146488078221370) (lf 1515577) (lf 1515577)) (node (lf 1549287205854838808) (lf 7674539165976971395084) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17249001657) (lf 1153024869437767712) (lf 17249001657) (lf 17249001657))) (node (node (lf 52228882882575) (lf 1144052852877934716) (lf 52228882882575) (lf 52228882882575)) (node (lf 1144019321196232862) (lf 9372081021903331885156) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6376005665) (lf 1153006176531857422) (lf 6376005665) (lf 6376005665)) (node (lf 3227913) (lf 8117504232420335550502) (lf 3227913) (lf 3227913))) (node (node (lf 96218610196643) (lf 1026916379263402030) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047159881) (lf 1022418281220735008) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 7674566193072293806102) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195205) (lf 8191327247407931654200) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 8560226102284798001212) (lf 548899)) (node (lf 11342766245) (lf 9371783754641110941742) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 1022424878559035428) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 7231952421693516349462) (lf 2056431) (lf 2056431))) (node (node (lf 9961448981879765196806) (lf 783713205641134110) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 105015105904783) (lf 963872580610506806) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761491) (lf 140752723673156) (lf 1761491) (lf 1761491)) (node (lf 8892402629997261095088) (lf 6125057710773940551712) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698373275) (lf 1026922978682372154) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 8412679180088710447180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 7231916387398939181068) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 8560226086891635212320) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 1144001175226843166) (lf 122606218076303) (lf 122606218076303)) (node (lf 13624713411) (lf 1044959917515800588) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 8117360104038119899150) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 1153024870511509552) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3391845) (lf 7969930293024530235454) (lf 581639)) (node (lf 1433771) (lf 8855464071760653877294) (lf 1433771) (lf 1433771)) (node (lf 121510062301325) (lf 1022418282294476848) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980517101) (lf 7674728322658879438870) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 1134993975837704197) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 1035945568885194806) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 1130525566756962392) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 6789194540624220913696) (lf 2023651) (lf 2023651))) (node (node (lf 1548449) (lf 1135019265344110668) (lf 1548449) (lf 1548449)) (node (lf 4228341807) (lf 9372081008709192351820) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 8117423153333391573004) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 8117396144929766834212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214846481) (lf 9297996769550045495326) (lf 2214846481) (lf 2214846481)) (node (lf 15369609413) (lf 1044959917650018318) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394310) (lf 8191210130727875624974) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 1153035865627951152) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646761) (lf 3375473) (lf 8191345269503022563398) (lf 1646761)) (node (lf 11879620749) (lf 981886979388424244) (lf 11879620749) (lf 11879620749)) (node (lf 14966939847) (lf 1022425979412856888) (lf 14966939847) (lf 14966939847)) (node (lf 17114734831) (lf 6125039693076896153626) (lf 17114734831) (lf 17114734831))) (node (node (lf 5570256915) (lf 9060139060) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 1135039055815114806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 7674485122781442850828) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 8117396142730743578656) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636831121431) (lf 1080989263955099748) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672815) (lf 9371972930014716657754) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967070879) (lf 7231799294908138962958) (lf 14967070879) (lf 14967070879)) (node (lf 17249050865) (lf 6936804525309719674918) (lf 17249050865) (lf 17249050865))) (node (node (lf 10773348921001831055364) (lf 8855464062964560855070) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503909063) (lf 140754333909014) (lf 15503909063) (lf 15503909063)) (node (lf 15638257893) (lf 7305604289999667413014) (lf 15638257893) (lf 15638257893)) (node (lf 3359035) (lf 8117423177522647384120) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7453250302387237781643) (lf 3219847) (lf 1153049062720471132) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 1144031961552699444) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448785) (lf 140752723607612) (lf 5436448785) (lf 5436448785)) (node (lf 141303419363561) (lf 1153018271965249562) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825475609) (lf 119852807667717) (lf 3825475609) (lf 3825475609)) (node (lf 3825639449) (lf 8412697184591615311930) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 6789122472035066576908) (lf 1794139) (lf 1794139)) (node (lf 17248886969) (lf 8117423164328507850784) (lf 17248886969) (lf 17248886969))) (node (node (lf 86441664369572614550798350) (lf 7527055295275178770462) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228325425) (lf 9372081028500401651824) (lf 4228325425) (lf 4228325425)) (node (lf 5973352481) (lf 6789122473134578204686) (lf 5973352481) (lf 5973352481)) (node (lf 3178765) (lf 8191345251910836518950) (lf 3178765) (lf 3178765))) (node (node (lf 783718705347707014) (lf 837765192095285294) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 1022424878290599968) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 1153009475603660822) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 1153043562746331192) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1153040264479834172) (lf 1597575)) (node (lf 11879653541) (lf 8855355985369596788782) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688581) (lf 1044959919126413348) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859755) (lf 8560117995003019984918) (lf 1859755) (lf 1859755))) (node (node (lf 11745239183) (lf 86865042718725) (lf 11745239183) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 1080966172666970166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1044959921408114758) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 7231862355198526914592) (lf 974965) (lf 974965))) (node (node (lf 981886983952621706) (lf 1080966172666970117) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227823600260169882) (lf 8412697194487219961932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 1153018271025725452) (lf 8389369947) (lf 8389369947)) (node (lf 14020088513050675347516) (lf 1153040262600785952) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122608365592727) (lf 981871586225602590) (lf 122608365592727) (lf 122608365592727)) (node (lf 1613893) (lf 1022405085873045518) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 7231952417295469838350) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359007) (lf 7305793455477668479024) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1630343) (lf 3424615) (lf 8117540274411494113342) (lf 1630343)) (node (lf 11745452195) (lf 9298194936729743179822) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 1022424879364341808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 1153030366324899862) (lf 1941733) (lf 1941733))) (node (node (lf 5436219409) (lf 95666571739182) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1026940568519524406) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1130525567025397852) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 7305703374689027883040) (lf 2056403) (lf 2056403))) (node (node (lf 14832607393) (lf 1026938371845161046) (lf 14832607393) (lf 14832607393)) (node (lf 4228309023) (lf 9371927891819419615318) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 1153029266142167052) (lf 6376087583) (lf 6376087583)) (node (lf 141304358887647) (lf 8117414159328276348964) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805829777) (lf 8855355976573503766558) (lf 10805829777) (lf 10805829777)) (node (lf 56630687883331) (lf 140754333843470) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 1153030365788028942) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 8560280138883256778800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 8117540284307098763344) (lf 1812045835)) (node (lf 15906250893) (lf 1135009369000722484) (lf 15906250893) (lf 15906250893)) (node (lf 14966907023) (lf 1022438074040942648) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 7010483408616565243930) (lf 1958119) (lf 1958119))) (node (node (lf 47830836371475) (lf 125351036878853) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638441930791) (lf 8043699252721969889338) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 6493929530858903093260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089207) (lf 7010609512704666730528) (lf 2089207) (lf 2089207))) (node (node (lf 52231030448159) (lf 1135033558995271782) (lf 52231030448159) (lf 52231030448159)) (node (lf 140200551866543) (lf 9298239996915272777818) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699579551) (lf 8191029986742780477454) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260675) (lf 1153022670817132582) (lf 3260675) (lf 3260675))) (node (node (lf 125355601207458) (lf 9298194927933650157598) (lf 125355601207458) (lf 125355601207458)) (node (lf 5436416071) (lf 1022431474957811738) (lf 5436416071) (lf 5436416071)) (node (lf 15638257833) (lf 6051252714582900473878) (lf 15638257833) (lf 15638257833)) (node (lf 3506491) (lf 8560172056890246201400) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1207006482650996740) (lf 3441021) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 25841409253391) (lf 1135026961187029044) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 1130517868430622782) (lf 14027432137) (lf 14027432137)) (node (lf 132507191877809) (lf 1153024869035114522) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738740763) (lf 131948911968261) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 9371927876426256826426) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357961242) (lf 7674566187574735667212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140753999036600) (lf 7305793446681575456800) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 105014166282395) (lf 8486285987109820284958) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094107681) (lf 1022405085738827788) (lf 4094107681) (lf 4094107681)) (node (lf 1585318752055590944) (lf 7305631307199385174030) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3326221) (lf 7231952435987167510576) (lf 3326221) (lf 3326221))) (node (node (lf 1035923583015338118) (lf 1026916379263418414) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335817) (lf 1022435873407041568) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 7674593214670058078230) (lf 909387) (lf 909387)) (node (lf 3375437) (lf 8117423179721670639676) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 8560172059089269456956) (lf 548869)) (node (lf 7046766631) (lf 7527109347266800336942) (lf 7046766631) (lf 7046766631)) (node (lf 1679563) (lf 1130525562998865952) (lf 1679563) (lf 1679563)) (node (lf 109412288176133264657432618) (lf 7674638250666331865110) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1679501) (lf 3383707) (lf 1679501) (lf 1679501)) (node (lf 97318524510351) (lf 1080990361923141684) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 140752723623998) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 8117450182627737239578) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404369013426501148690) (lf 138547525812278) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 94905178115550791936065562) (lf 8855473085556978401338) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350171) (lf 6789140486433576091660) (lf 122610379350171) (lf 122610379350171)) (node (lf 1040507) (lf 7674737335355692335136) (lf 1040507) (lf 1040507))) (node (node (lf 105014166282383) (lf 918821190502875166) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441185969645944864) (lf 1022421578413490188) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876195) (lf 1153009475066789902) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 8560118009296671146032) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106501) (lf 3375457) (lf 1153049060572987452) (lf 106501)) (node (lf 15637881001) (lf 9298122879135705120814) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 1022421580158320678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 8117414151631694954518) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 837756401169678366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719401) (lf 1026932871938015286) (lf 3288719401) (lf 3288719401)) (node (lf 1810643) (lf 1130524466708447312) (lf 1810643) (lf 1810643)) (node (lf 974931) (lf 6936723457217891975200) (lf 974931) (lf 974931))) (node (node (lf 1269901) (lf 963882476215304197) (lf 1269901) (lf 1269901)) (node (lf 8389107765) (lf 9298185946023162839116) (lf 8389107765) (lf 8389107765)) (node (lf 1810651) (lf 8560117989505461846028) (lf 1810651) (lf 1810651)) (node (lf 1153060609606910172) (lf 1153043561135718432) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8191210140627843104910) (lf 1144001175226859550) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490495683) (lf 1022420479036063758) (lf 13490495683) (lf 13490495683)) (node (lf 1892455) (lf 1153022669206519822) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1153029268558086192) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3228009) (lf 1153043563148984382) (lf 598041)) (node (lf 11879669925) (lf 119852807667764) (lf 11879669925) (lf 11879669925)) (node (lf 14966989003) (lf 1022439173015715888) (lf 14966989003) (lf 14966989003)) (node (lf 7584211047) (lf 1153040261929697302) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 981880385338818606) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1035953265466703926) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 140754334498910) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1126035161941164210) (lf 8560081971703559094304) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 990895282853200012) (lf 1144031962157006934) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 34638576148527) (lf 9298194958719975735382) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938719) (lf 1153043559793541132) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099734106334) (lf 8117504231320823922724) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013838499) (lf 9298122870339612098590) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1022424877619511318) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243881) (lf 1153042460416114702) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408183) (lf 7674692312553558081592) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11476770955) (lf 3424627) (lf 1153043564356943952) (lf 11476770955)) (node (lf 846773498378748044) (lf 1035940071326974004) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1071971074081079438) (lf 936852083230507068) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 8191075029336124031002) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279848181766) (lf 131948911951879) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 9371864826031473524794) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1153003977374351372) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 8117414157129253093408) (lf 16577781975) (lf 16577781975))) (node (node (lf 52228882915343) (lf 1144046255808168048) (lf 52228882915343) (lf 52228882915343)) (node (lf 139650796044446) (lf 9371981942711529554020) (lf 139650796044446) (lf 139650796044446)) (node (lf 6376103969) (lf 7305604285601620901902) (lf 6376103969) (lf 6376103969)) (node (lf 3383707) (lf 1153024869840420902) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 837765192095268910) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 1022407286104293408) (lf 7047028805) (lf 7047028805)) (node (lf 15638241449) (lf 7010483406417541988374) (lf 15638241449) (lf 15638241449)) (node (lf 3522881) (lf 8191291218610912624696) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3473751) (lf 7969930291925018607676) (lf 548875)) (node (lf 3825606697) (lf 8486340039101441851438) (lf 3825606697) (lf 3825606697)) (node (lf 1663171) (lf 1022413883442593828) (lf 1663171) (lf 1663171)) (node (lf 1941707) (lf 1153018271696814102) (lf 1941707) (lf 1941707))) (node (node (lf 81604190059559036492267526) (lf 3506559) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458762415) (lf 1144046255204073524) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839151171) (lf 1022438074846249028) (lf 5839151171) (lf 5839151171)) (node (lf 141303419117745) (lf 1153042461221421082) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14698143899) (lf 918836587625283642) (lf 14698143899) (lf 14698143899)) (node (lf 105015911276715) (lf 9372026955618059157562) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675210) (lf 6789194529629104635916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089211) (lf 7969930276531855818784) (lf 2089211) (lf 2089211))) (node (node (lf 105014032031895) (lf 1035914782559338526) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 1022435872064864268) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 6936768483318561112078) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 7674692308155511570480) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122887) (lf 3490145) (lf 8117459209618201296958) (lf 122887)) (node (lf 3154468875) (lf 9298140893534214635566) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323589) (lf 1130517866820010022) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 8117423158830949711894) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 1026907585519583262) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 1144026463994478646) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810629) (lf 140752723771472) (lf 1810629) (lf 1810629)) (node (lf 679987) (lf 8191102054232423186464) (lf 679987) (lf 679987))) (node (node (lf 14832328845) (lf 1026932874287022156) (lf 14832328845) (lf 14832328845)) (node (lf 2072765) (lf 9371981929517390020684) (lf 2072765) (lf 2072765)) (node (lf 16980353229) (lf 8117414146134136815628) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087))) (node (node (lf 2214846489) (lf 8412553054010376405022) (lf 2214846489) (lf 2214846489)) (node (lf 13758963909) (lf 1022435872199081998) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 1153024868229808142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 8117504237917893689392) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3457387) (lf 1153042464039993412) (lf 1646727)) (node (lf 11476967565) (lf 139646432886836) (lf 11476967565) (lf 11476967565)) (node (lf 16040845521) (lf 1022420481854636088) (lf 16040845521) (lf 16040845521)) (node (lf 7449927727) (lf 1153043560464629782) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 1135002771930857477) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286629) (lf 1080990361923141686) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 6493893502061884063756) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 7231952427191074488352) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121435) (lf 1135026961925505114) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705583) (lf 8486529214475047567450) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612375) (lf 6789077437138304417806) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 6789194543922755797030) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8338730055520019054755) (lf 9298140884738121613342) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430036163) (lf 1022435872735952918) (lf 14430036163) (lf 14430036163)) (node (lf 13282160193960348811304) (lf 6493947550754970746902) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522871) (lf 1153024871048380472) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624270987) (lf 3252619) (lf 1153043564893814872) (lf 13624270987)) (node (lf 1062952877562298508) (lf 981902372551442484) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1712209) (lf 1130524465366270012) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 7010555466210603302938) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 139647037456436) (lf 2214797335) (lf 2214797335)) (node (lf 3825655861) (lf 8855401027962940342330) (lf 3825655861) (lf 3825655861)) (node (lf 1777879) (lf 6051252709085342334988) (lf 1777879) (lf 1777879)) (node (lf 16577798361) (lf 7231979448788838760480) (lf 16577798361) (lf 16577798361))) (node (node (lf 52231030431767) (lf 783713200071098398) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228358201) (lf 9298240003512342544486) (lf 4228358201) (lf 4228358201)) (node (lf 6241853521) (lf 6051252710184853962766) (lf 6241853521) (lf 6241853521)) (node (lf 3260681) (lf 8191291208715307974694) (lf 3260681) (lf 3260681))) (node (node (lf 127004935774371) (lf 1080959575597154350) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490512069) (lf 1022420480244023328) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 8117288050842128351254) (lf 909421) (lf 909421)) (node (lf 3227973) (lf 8191345261806441168952) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 1153035866433257532) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 7896125293534955274286) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 1022425978070679588) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 7674674279463350894614) (lf 1958091) (lf 1958091))) (node (node (lf 9961448981879698046982) (lf 86864908500997) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015105872015) (lf 981886979388424246) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794259) (lf 1022431477910601798) (lf 1794259) (lf 1794259)) (node (lf 9445818464107209818288) (lf 6493992592248802672672) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102815008776331) (lf 1035930175722176517) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029082) (lf 8855401037858544992332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 7674638245168773726220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 1153035864554209312) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122608365592731) (lf 837756396002263070) (lf 122608365592731) (lf 122608365592731)) (node (lf 14161600707) (lf 140754333827084) (lf 14161600707) (lf 14161600707)) (node (lf 107598382910851810972958756) (lf 8191147080333092323342) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195163) (lf 7969849220534656024624) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1171591) (lf 3424613) (lf 8117504245614475083838) (lf 1171591)) (node (lf 1400995) (lf 9298185929530488422446) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 1022420481317765168) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 8117450180428713984022) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 1134993975837704199) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849705) (lf 1080981565829988406) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775720983) (lf 1044959922616074328) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 6936768493214165762080) (lf 2023635) (lf 2023635))) (node (node (lf 1810593) (lf 1144026464598868044) (lf 1810593) (lf 1810593)) (node (lf 4228341791) (lf 8412697199984778100822) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 1153025967607234572) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 8560118002699601379364) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 270367) (lf 9371783745845017919518) (lf 270367) (lf 270367)) (node (lf 1026932878649893058) (lf 140747018625038) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266394278) (lf 1153025967741452302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 8191327243009885143088) (lf 3457327) (lf 3457327)))) (node (node (node (lf 109962438246534) (lf 3408241) (lf 1153042464174211142) (lf 109962438246534)) (node (lf 15906250917) (lf 1026922976333217844) (lf 15906250917) (lf 15906250917)) (node (lf 13624729743) (lf 1022431476971077688) (lf 13624729743) (lf 13624729743)) (node (lf 1974511) (lf 6493974574551758274586) (lf 1974511) (lf 1974511))) (node (node (lf 1237015) (lf 102263641554996) (lf 1237015) (lf 1237015)) (node (lf 11363716799950966136882) (lf 1144046255204073526) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804653068439) (lf 8190993956846249820172) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 8191183119025716002848) (lf 7986798679) (lf 7986798679))) (node (node (lf 52229017165847) (lf 1135032459483644004) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823216672799) (lf 8855473103149164445786) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612319) (lf 7305586271203111387150) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304291885296) (lf 7674674288259443916838) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88255274414891845003001860) (lf 9298185920734395400222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 1022405086678351898) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 8117261029244364079126) (lf 16175145191) (lf 16175145191)) (node (lf 3391803) (lf 1153025970560024632) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 1026940568519524404) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583965257) (lf 140754334220348) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 7674674281662374150170) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972959257) (lf 119852807667719) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 8486484160886587736122) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52233044189211) (lf 6936696424625011425292) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248755897) (lf 8191210140623480274976) (lf 17248755897) (lf 17248755897))) (node (node (lf 86441664369572614550765582) (lf 7895990176750040891422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228325409) (lf 1022395190134030348) (lf 4228325409) (lf 4228325409)) (node (lf 1585318752055656528) (lf 6936696425724523053070) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3195149) (lf 1153042462026727462) (lf 3195149) (lf 3195149))) (node (node (lf 8486285992611741450374) (lf 918829986595913774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1022425977802244128) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 7674584207470803320854) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 7231979464182001549372) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 8191345264005464424508) (lf 1335435)) (node (lf 12416524453) (lf 9298077843139431333934) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 140752723410980) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056395) (lf 1153022669743390742) (lf 2056395) (lf 2056395))) (node (node (lf 96217938911371) (lf 86865042718727) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 1135009369000722486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 140752723689542) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 7674584212968361459744) (lf 958563) (lf 958563))) (node (node (lf 1319067) (lf 1080966172666970119) (lf 1319067) (lf 1319067)) (node (lf 1548349) (lf 8855419052257054507084) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 6936804511016068513804) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675216444) (lf 8191345248612301635616) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 122608365592719) (lf 1026907583170396190) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953832472922519257092) (lf 1022407284896333838) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062977070778040516) (lf 7674674275065304383502) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408159) (lf 7674728336952530599984) (lf 3408159) (lf 3408159)))) (node (node (node (lf 139271) (lf 3457383) (lf 8191327250706466537534) (lf 139271)) (node (lf 12550791339) (lf 9298239972726016966702) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132620) (lf 1022425978875985968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 8117504223624242528278) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956877) (lf 95666571755566) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026295952) (lf 1035947767908483126) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 65426780905495) (lf 1044959922884509788) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056371) (lf 7674638256163890004000) (lf 2056371) (lf 2056371))) (node (node (lf 1548429) (lf 1035945571099918422) (lf 1548429) (lf 1548429)) (node (lf 8523341879) (lf 8486529212276024311894) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 8560226075896518934540) (lf 8523604055) (lf 8523604055)) (node (lf 141304358887615) (lf 1153024869706203172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805821584) (lf 9298077834343338311710) (lf 10805821584) (lf 10805821584)) (node (lf 12027664485213765386246) (lf 1022405086409916438) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 8117504219226196017166) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 1153042462697816112) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1812062219) (lf 3506545) (lf 8191327260602071187536) (lf 1812062219)) (node (lf 12684927117) (lf 1144016568389681204) (lf 12684927117) (lf 12684927117)) (node (lf 16040648847) (lf 1044959920468590648) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 7231844337501482516506) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 125351036878855) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930775) (lf 8412634134196832010298) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 6789077436038792790028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023655) (lf 7231970441589584003104) (lf 2023655) (lf 2023655))) (node (node (lf 17044242358287) (lf 1144040758250029158) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866527) (lf 9372026973210245202010) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587295) (lf 1153003977508569102) (lf 17114587295) (lf 17114587295)) (node (lf 3293443) (lf 7010609516003201613862) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 9298239963929923944478) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1130517866014703642) (lf 5973286983) (lf 5973286983)) (node (lf 16175145189) (lf 6125039690877872898070) (lf 16175145189) (lf 16175145189)) (node (lf 3522875) (lf 7674737348549831868472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155211) (lf 3473789) (lf 1155211) (lf 1155211)) (node (lf 34637770711055) (lf 1144034160575987764) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948557) (lf 990896378270679102) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347177) (lf 7305766421785276301338) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 50031738707987) (lf 131948911968263) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064487979) (lf 8486529196882861523002) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 8117288045344570212364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140753998905528) (lf 7674728328156437577760) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 122606352326811) (lf 9297942726354516951070) (lf 122606352326811) (lf 122606352326811)) (node (lf 4094042145) (lf 1022407284762116108) (lf 4094042145) (lf 4094042145)) (node (lf 1585318751787155488) (lf 7674566188674247294990) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3162383) (lf 7674674293757002055728) (lf 3162383) (lf 3162383))) (node (node (lf 1384489) (lf 1035923578652377134) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1130522264463933472) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 1153012774138593302) (lf 909355) (lf 909355)) (node (lf 3391821) (lf 8191210156016643063868) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 1153029269363392572) (lf 90119)) (node (lf 3288670245) (lf 7896044228741662457902) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1044959918857977888) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 8117360108436166410262) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 1135033558256894004) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080978823225868432) (lf 1022425980218163268) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419314385) (lf 8560226083593100328986) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10404369013426501148682) (lf 139646432886789) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 94905178124557991190806554) (lf 9298194943326812946490) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733373595) (lf 7231862344203410636812) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007707) (lf 8191246169420499304480) (lf 1007707) (lf 1007707))) (node (node (lf 122606352326799) (lf 963857187447668766) (lf 122606352326799) (lf 122606352326799)) (node (lf 1441185969377509408) (lf 1022424876948422668) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892579) (lf 1153011674090078222) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 1153022671488221232) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3408225) (lf 8117450202418946539582) (lf 303109)) (node (lf 1400875) (lf 9371909855430677545006) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 1022424878693253158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 8191201127926667378710) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 918821194462494750) (lf 1187857) (lf 1187857)) (node (lf 3288719377) (lf 1035940071326974006) (lf 3288719377) (lf 3288719377)) (node (lf 14832836805) (lf 1022439175163199568) (lf 14832836805) (lf 14832836805)) (node (lf 974899) (lf 7231871362397781671968) (lf 974899) (lf 974899))) (node (node (lf 1548443) (lf 963882476215304199) (lf 1548443) (lf 1548443)) (node (lf 1548475) (lf 9371972922318135263308) (lf 1548475) (lf 1548475)) (node (lf 139103053766861) (lf 1153022669072302092) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606910140) (lf 1153049058693939232) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8191210140627843072142) (lf 7527109338470707314718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758931139) (lf 1022424877082640398) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 7674692289463813898254) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 8560181059691454447664) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869320014184452) (lf 3309929) (lf 1153049060707205182) (lf 79791760605869320014184452)) (node (lf 12685025451) (lf 125351036895284) (lf 12685025451) (lf 12685025451)) (node (lf 14027415695) (lf 1044959919931719728) (lf 14027415695) (lf 14027415695)) (node (lf 8523751535) (lf 8191345243114743496726) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 1026916381612605486) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1080989262411497526) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 140753059471464) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 1153018272367902752) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 1026940570868416602) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 9298239994716249522262) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451359) (lf 5682272792713718054926) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106302) (lf 8191291207615796346916) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11476983971) (lf 9371909846634584522782) (lf 11476983971) (lf 11476983971)) (node (lf 14430052551) (lf 1022425977131155478) (lf 14430052551) (lf 14430052551)) (node (lf 62129454227529) (lf 1153043559927758862) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424567) (lf 8117414170323392626744) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624254603) (lf 3473779) (lf 1153049061915164752) (lf 13624254603)) (node (lf 1062952877965000868) (lf 1080976068271767604) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1071978771065159822) (lf 1022431477239513148) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129454063665) (lf 8560009910810986151962) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10604437638) (lf 131950455947316) (lf 10604437638) (lf 10604437638)) (node (lf 93696104730989123407757334) (lf 8043744288718243676218) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 5903651734897633214476) (lf 5973401673) (lf 5973401673)) (node (lf 17249001705) (lf 8191201133424225517600) (lf 17249001705) (lf 17249001705))) (node (node (lf 52231030431771) (lf 1144052852273938437) (lf 52231030431771) (lf 52231030431771)) (node (lf 1144019321196232862) (lf 9298240002412830916708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6376071249) (lf 8117261024846317568014) (lf 6376071249) (lf 6376071249)) (node (lf 3178761) (lf 7674701309857208188966) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 918829986595897390) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 1022408385615937568) (lf 5973352521) (lf 5973352521)) (node (lf 16175145161) (lf 7231844335302459260950) (lf 16175145161) (lf 16175145161)) (node (lf 3547567) (lf 8560226100085774745656) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 8117504244514963456060) (lf 286739)) (node (lf 7046832169) (lf 8855274920576303972398) (lf 7046832169) (lf 7046832169)) (node (lf 1794251) (lf 1022418281489170468) (lf 1794251) (lf 1794251)) (node (lf 1941675) (lf 6936804516513626652694) (lf 1941675) (lf 1941675))) (node (node (lf 9961376916589078724614) (lf 3539327) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403519221903) (lf 1144052852273938484) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 1022439174357893188) (lf 6107586627) (lf 6107586627)) (node (lf 9445818464107210014928) (lf 1153043560733065242) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627467) (lf 963872583899070522) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 9372080998813587701818) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 6936768482219049484300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 8117504229121800667168) (lf 2056411) (lf 2056411))) (node (node (lf 122606218076311) (lf 1080950779504132126) (lf 122606218076311) (lf 122606218076311)) (node (lf 5570617411) (lf 1022438071088152588) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 7010555459613533536270) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 8117414165925346115632) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3514795) (lf 8191246185913173721150) (lf 188423)) (node (lf 3959775267) (lf 9371927869829187059758) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 1044959919260631078) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 8191210135125922136086) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957263) (lf 1035914784774340638) (lf 5435957263) (lf 5435957263)) (node (lf 11879702697) (lf 981902372551442486) (lf 11879702697) (lf 11879702697)) (node (lf 120960776290500) (lf 1022438076188426328) (lf 120960776290500) (lf 120960776290500)) (node (lf 111830139851395718072385586) (lf 8560036935707285307424) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832607387) (lf 1035940073541779532) (lf 14832607387) (lf 14832607387)) (node (lf 1564735) (lf 9298239989218691383372) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 1153024868095590412) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529118) (lf 1153018272636338212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214846489) (lf 8486340030305348829214) (lf 2214846489) (lf 2214846489)) (node (lf 125907840344261) (lf 1022438071222370318) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 7674701296663068655630) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227943) (lf 8191291214212866113584) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384593) (lf 3506539) (lf 8117504250012521594950) (lf 1384593)) (node (lf 12684976269) (lf 918836583665713204) (lf 12684976269) (lf 12684976269)) (node (lf 14966988943) (lf 1022421581366280248) (lf 14966988943) (lf 14966988943)) (node (lf 8523735087) (lf 1153049058022850582) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 1135002772669693998) (lf 14027202705) (lf 14027202705)) (node (lf 64325524332597) (lf 1135033558256894006) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415255) (lf 6789041407241773760524) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 7674674284960909033504) (lf 8523800679) (lf 8523800679))) (node (node (lf 52229017165851) (lf 1144034161180262490) (lf 52229017165851) (lf 52229017165851)) (node (lf 69823216705567) (lf 8855464095949909688410) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099679) (lf 6936651389728249266190) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249067261) (lf 8560081975002093977638) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351717) (lf 9371927861033094037534) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 1022439171270885398) (lf 15503777987) (lf 15503777987)) (node (lf 13282160193960214593576) (lf 7010456384819777716246) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277113) (lf 7674701319752812838968) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476885643) (lf 3449251) (lf 1153049062452035672) (lf 11476885643)) (node (lf 1062952877964951692) (lf 1080981565829988404) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5436448841) (lf 1130525564877914172) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488242360368) (lf 7231916395095520575514) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410071) (lf 102263641554998) (lf 3825410071) (lf 3825410071)) (node (lf 3825655849) (lf 9298122885732774887482) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 6125039685380314759180) (lf 14564384969) (lf 14564384969)) (node (lf 16577667257) (lf 7674701306558673305632) (lf 16577667257) (lf 16577667257))) (node (node (lf 52231030431759) (lf 783713200205316126) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228358193) (lf 9372026979807314968678) (lf 4228358193) (lf 4228358193)) (node (lf 6241853473) (lf 6125039686479826386958) (lf 6241853473) (lf 6241853473)) (node (lf 3293449) (lf 8560226090190170095654) (lf 3293449) (lf 3293449))) (node (node (lf 127005338443943) (lf 1135002771930906670) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399367) (lf 1022421579755667488) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 8191075027137100775446) (lf 893027) (lf 893027)) (node (lf 3293509) (lf 8560280143281303289912) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 8117540273311982485564) (lf 1138823)) (node (lf 12416524455) (lf 8043699246124900122670) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 1022431475628900388) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 8117396137233185439766) (lf 1958059) (lf 1958059))) (node (node (lf 96217938927759) (lf 86864908500999) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 1026922976333217846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 1022435875957178438) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 6789140497428692369440) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120407194820747) (lf 1035930175722176519) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150619963546) (lf 9298122895628379537484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 8117360102938608271372) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 8117540257918819696672) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014031999119) (lf 918821190502891550) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161633475) (lf 1022399588314824718) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 8560081961807954444302) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244315) (lf 8117423173124600873008) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3457381) (lf 8191291221909447508030) (lf 1237127)) (node (lf 1532075) (lf 9371972905825460846638) (lf 1532075) (lf 1532075)) (node (lf 8707854109071898132676) (lf 1022421580829409328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974509) (lf 8560172038198548529174) (lf 1974509) (lf 1974509))) (node (node (lf 3288604689) (lf 1134993976576671774) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849681) (lf 1135024762163740726) (lf 132503030849681) (lf 132503030849681)) (node (lf 48934106488855) (lf 140752723837016) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 7010555469509138186272) (lf 2023603) (lf 2023603))) (node (node (lf 12684894349) (lf 981902372551442437) (lf 12684894349) (lf 12684894349)) (node (lf 8523341883) (lf 8855419057754612645974) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 7674728317161321299980) (lf 6376087639) (lf 6376087639)) (node (lf 115457101795695841518534718) (lf 7231970443788607258660) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 270361) (lf 7896125284738862252062) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 140752723230734) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 8117450176030667472910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244337) (lf 1153040263674527792) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3441009) (lf 1153043563685855302) (lf 1138699)) (node (lf 12685025421) (lf 1035930175722176564) (lf 12685025421) (lf 12685025421)) (node (lf 14966939791) (lf 1130517868027969592) (lf 14966939791) (lf 14966939791)) (node (lf 16175194287) (lf 6789122479731647971354) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650343447) (lf 112159246352436) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363716799950764785700) (lf 1144052852273938486) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116066455) (lf 1152999579327774732) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 8560118000500578123808) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636831121423) (lf 1144039658738401380) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216607263) (lf 9298194960918998990938) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114587351) (lf 7674521152677973508110) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 8117396146029278461990) (lf 3162371) (lf 3162371))) (node (node (lf 15369281699) (lf 9371972897029367824414) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 1022420479841370138) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 8191048005539336503318) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 7674728341350577111096) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1206973497100812292) (lf 3391869) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941189316623) (lf 1035947767908483124) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965201) (lf 1022424880303865918) (lf 7583965201) (lf 7583965201)) (node (lf 141303419363537) (lf 1153022670011826202) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5973155865) (lf 119855827861558) (lf 5973155865) (lf 5973155865)) (node (lf 1515688) (lf 8855419042361449857082) (lf 1515688) (lf 1515688)) (node (lf 52232909905947) (lf 7231844329804901122060) (lf 52232909905947) (lf 52232909905947)) (node (lf 15638143161) (lf 8560145022098342395936) (lf 15638143161) (lf 15638143161))) (node (node (lf 88521357615255) (lf 8043564129339985739806) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228259873) (lf 1022399588180606988) (lf 4228259873) (lf 4228259873)) (node (lf 12986931216839938277408) (lf 7010483402019495477262) (lf 12986931216839938277408) (lf 12986931216839938277408)) (node (lf 3244301) (lf 6936804530807277813808) (lf 3244301) (lf 3244301))) (node (node (lf 1035920284480454790) (lf 963865983540707374) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1022431475360464928) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 6936723451720333836310) (lf 909411) (lf 909411)) (node (lf 3260743) (lf 7674701321951836094524) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 8560280145480326545468) (lf 1597579)) (node (lf 15637749925) (lf 9371864819434403758126) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 1022413883576811558) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 7010609507207108591638) (lf 2056363) (lf 2056363))) (node (node (lf 10671480971) (lf 86870478733342) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 1144016568389681206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836819) (lf 1022435876628267088) (lf 14832836819) (lf 14832836819)) (node (lf 958547) (lf 8117306070738196004896) (lf 958547) (lf 958547))) (node (node (lf 10805797005) (lf 1080966174210916410) (lf 10805797005) (lf 10805797005)) (node (lf 4094124085) (lf 9298140910026889052236) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 7231952416195958210572) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050138345532) (lf 8560280130087163756576) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7010483411371519295630) (lf 1035914782559354910) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926681079912863791333380) (lf 1022408384407977998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070778040484) (lf 8117396132835138928654) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490079) (lf 8117450194722365145136) (lf 3490079) (lf 3490079)))) (node (node (node (lf 204817) (lf 3539303) (lf 1153040264614051902) (lf 204817)) (node (lf 11745452171) (lf 9372080992216517935150) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 1022431476434206768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2072813) (lf 8191291199919214952470) (lf 2072813) (lf 2072813))) (node (node (lf 10805715087) (lf 837765197262700590) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 1080983764853276726) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 140752253116508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 7969786161343779700768) (lf 1859795) (lf 1859795))) (node (node (lf 1810573) (lf 1080981565829988357) (lf 1810573) (lf 1810573)) (node (lf 4228243487) (lf 8855464093750886432854) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1153035863212032012) (lf 6376054815) (lf 6376054815)) (node (lf 141304358756543) (lf 1153025969217847332) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1335331) (lf 9371864810638310735902) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 1022413882503069718) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243941) (lf 1153035863346249742) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 1153043562209460272) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2885902347) (lf 3539313) (lf 1153040265822011472) (lf 2885902347)) (node (lf 15906349221) (lf 963882476215304244) (lf 15906349221) (lf 15906349221)) (node (lf 16040845455) (lf 140752723574840) (lf 16040845455) (lf 16040845455)) (node (lf 2089199) (lf 7305631313796454940698) (lf 2089199) (lf 2089199))) (node (node (lf 84022336846697872777953286) (lf 125353386082356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 8486421110491804434490) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 7231799293808627335180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023639) (lf 7305757417884556427296) (lf 2023639) (lf 2023639))) (node (node (lf 34636696870935) (lf 1135039055815114757) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551768223) (lf 9372081016405773746266) (lf 140200551768223) (lf 140200551768223)) (node (lf 1144036915530088606) (lf 5903651735997144842254) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3416479) (lf 7231970444888118886438) (lf 3416479) (lf 3416479))) (node (node (lf 56628003282983) (lf 9372026940224896368670) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028807) (lf 1022438072027676698) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 6493974572352735019030) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 1153030368606601272) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13758472331) (lf 3506557) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 1080989262411497524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 1130524465500487742) (lf 14027432081) (lf 14027432081)) (node (lf 132507057856721) (lf 8117423161029972967450) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50031738707979) (lf 131950455947318) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665770) (lf 8855464078357723643962) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 8191075021639542636556) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 135255501242552) (lf 8117450185926272122912) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 88521357582479) (lf 9371729702649489375262) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825606689) (lf 1022408384273760268) (lf 3825606689) (lf 3825606689)) (node (lf 1585317652275527712) (lf 8117288046444081840142) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3211535) (lf 7969822198936891752496) (lf 3211535) (lf 3211535))) (node (node (lf 2751782949) (lf 1080959575597170734) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1022438072430329888) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 6789194535126662774806) (lf 811083) (lf 811083)) (node (lf 3457357) (lf 1153025970828460092) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548871) (lf 3342673) (lf 8117459208518689669180) (lf 548871)) (node (lf 3825541157) (lf 8043618181331607306286) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 140752723378208) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 8191147084731138834454) (lf 1941731) (lf 1941731))) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524477583) (lf 1144040757645852724) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1022431477776384068) (lf 1728595) (lf 1728595)) (node (lf 141303419314353) (lf 1153035864151556122) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671579275) (lf 139646432886791) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559987) (lf 9371981919621785370682) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 7674584201973245181964) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007675) (lf 8560181050895361425440) (lf 1007675) (lf 1007675))) (node (node (lf 122608365609119) (lf 981871586225586206) (lf 122608365609119) (lf 122608365609119)) (node (lf 1441184869865881632) (lf 1022425976460066828) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1859779) (lf 1153012773601722382) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 7010609521500759752752) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3440993) (lf 1153029269497610302) (lf 565253)) (node (lf 3154468899) (lf 8486484154289517969454) (lf 3154468899) (lf 3154468899)) (node (lf 100344827939107644646129676) (lf 1022425978204897318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389533805) (lf 1153024868766679062) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973581) (lf 963857190736281630) (lf 1140973581) (lf 1140973581)) (node (lf 7583703087) (lf 1080976068271767606) (lf 7583703087) (lf 7583703087)) (node (lf 1810649) (lf 1130525566220091472) (lf 1810649) (lf 1810649)) (node (lf 811091) (lf 7674593220167616217120) (lf 811091) (lf 811091))) (node (node (lf 1810587) (lf 963882479503720524) (lf 1810587) (lf 1810587)) (node (lf 16980091067) (lf 8855473095452583051340) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 7010609501709550452748) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606779068) (lf 6789194542823244169252) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140077751713934) (lf 7896044219945569435678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840311491) (lf 1022425976594284558) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 8117414147233648443406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 1153030368069730352) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3359083) (lf 1153035866970128452) (lf 1187975)) (node (lf 11879669901) (lf 131948911968308) (lf 11879669901) (lf 11879669901)) (node (lf 14966988999) (lf 140752723509296) (lf 14966988999) (lf 14966988999)) (node (lf 7584210991) (lf 1153042460952985622) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 1035923580867362862) (lf 14026940557) (lf 14026940557)) (node (lf 12483715234) (lf 1135032458745249846) (lf 12483715234) (lf 12483715234)) (node (lf 135804653084887) (lf 140754334580840) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 6936804522011184791584) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454295) (lf 1035947770123173978) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705591) (lf 9372026971011221946454) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418591) (lf 5903633721598635327502) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 8560226089090658467876) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013854883) (lf 8486484145493424947230) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 1022431474689376278) (lf 15503794375) (lf 15503794375)) (node (lf 62129454227497) (lf 1153049057485979662) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473719) (lf 8191201146618365050936) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10403045515) (lf 3506547) (lf 8191345279398627213400) (lf 10403045515)) (node (lf 1062946280492531852) (lf 1135019264605519924) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1071978771065127054) (lf 1130517868296405052) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577312605488510992464) (lf 1153009475872096282) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14362534022) (lf 138547525812276) (lf 14362534022) (lf 14362534022)) (node (lf 93696104730988573316399126) (lf 8412679170193105797178) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401625) (lf 6493947545257412608012) (lf 5973401625) (lf 5973401625)) (node (lf 17249001689) (lf 8560136014899087638560) (lf 17249001689) (lf 17249001689))) (node (node (lf 34636696838159) (lf 1144052852273938439) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650795946142) (lf 9372026978707803340900) (lf 139650795946142) (lf 139650795946142)) (node (lf 6376071201) (lf 8191048001141289992206) (lf 6376071201) (lf 6376071201)) (node (lf 3211529) (lf 1153025969352065062) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 981880382318608430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 1022413883174158368) (lf 7047094345) (lf 7047094345)) (node (lf 16175145129) (lf 7305631311597431685142) (lf 16175145129) (lf 16175145129)) (node (lf 3178821) (lf 1153035866164822072) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3211609) (lf 8191291220809935880252) (lf 548883)) (node (lf 7046897705) (lf 9297996778346138517550) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 1022420480512458788) (lf 1663115) (lf 1663115)) (node (lf 1958115) (lf 7010591492808599076886) (lf 1958115) (lf 1958115))) (node (node (lf 9961448974183116652550) (lf 139647037456389) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105904807) (lf 918836583665713206) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107586579) (lf 1044959921273897028) (lf 6107586579) (lf 6107586579)) (node (lf 9445818464107210014896) (lf 1153049058291286042) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698111115) (lf 981886982408585274) (lf 14698111115) (lf 14698111115)) (node (lf 105015911211163) (lf 8043744298613848326220) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 7010555458514021908492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056379) (lf 8191291205416773091360) (lf 2056379) (lf 2056379))) (node (node (lf 105014032031887) (lf 1134993975837884446) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 1022439170599796748) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 7231916388498450808846) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 8191201142220318539824) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3375461) (lf 1153030369009254462) (lf 319495)) (node (lf 3959775243) (lf 8486529190285791756334) (lf 3959775243) (lf 3959775243)) (node (lf 130306960662733) (lf 140752723427366) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177957) (lf 1153025968278323222) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 1080950781048127518) (lf 2214731789) (lf 2214731789)) (node (lf 11879702673) (lf 1026938369496236086) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1022439175700070488) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 1153012774809681952) (lf 2056439) (lf 2056439))) (node (node (lf 1319053) (lf 1080976069815566412) (lf 1319053) (lf 1319053)) (node (lf 4228341815) (lf 9372026965513663807564) (lf 4228341815) (lf 4228341815)) (node (lf 2072797) (lf 7674701295563557027852) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529086) (lf 7674674287159932289060) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214846481) (lf 8855274911780210950174) (lf 2214846481) (lf 2214846481)) (node (lf 15369576645) (lf 1022439170734014478) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 8117423154432903200782) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309863) (lf 8560226095687728234544) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3285391) (lf 1153040265150922822) (lf 1646737)) (node (lf 12685025445) (lf 963872580610506804) (lf 12685025445) (lf 12685025445)) (node (lf 16040730767) (lf 1022424879901212728) (lf 16040730767) (lf 16040730767)) (node (lf 16175194343) (lf 6051252716781923729434) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 1144009971924451374) (lf 1812127763) (lf 1812127763)) (node (lf 64325255864357) (lf 1144040757645852726) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 7010402336126691033100) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 7969822190140798730272) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022421519) (lf 1035953267681312868) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638307647519) (lf 9298185953719744233562) (lf 34638307647519) (lf 34638307647519)) (node (lf 17114587355) (lf 7010438366023221690382) (lf 17114587355) (lf 17114587355)) (node (lf 17249067249) (lf 1153018272770555942) (lf 17249067249) (lf 17249067249))) (node (node (lf 10773132748219717271556) (lf 8486529181489698734110) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023044291) (lf 140752723296278) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 7231817313704694988822) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309881) (lf 7969849224932702535736) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13624369291) (lf 3187075) (lf 1153043565162250332) (lf 13624369291)) (node (lf 1433647) (lf 1135024762163740724) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 1044959920737026108) (lf 7583965261) (lf 7583965261)) (node (lf 13577312604388730732592) (lf 8191147086930162090010) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893719) (lf 112159246352438) (lf 5972893719) (lf 5972893719)) (node (lf 3825655833) (lf 9371909862027747311674) (lf 3825655833) (lf 3825655833)) (node (lf 1777865) (lf 6493974566855176880140) (lf 1777865) (lf 1777865)) (node (lf 17248887001) (lf 7969849211738563002400) (lf 17248887001) (lf 17248887001))) (node (node (lf 86441664369572614550798358) (lf 6862972508620426952734) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228358177) (lf 9372081023002843512934) (lf 4228358177) (lf 4228358177)) (node (lf 6241787937) (lf 6493974567954688507918) (lf 6241787937) (lf 6241787937)) (node (lf 3326217) (lf 1153040263003439142) (lf 3326217) (lf 3326217))) (node (node (lf 127005338427555) (lf 1144009971319865390) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1130507970812559392) (lf 14564270279) (lf 14564270279)) (node (lf 1007725) (lf 8560009908611962896406) (lf 1007725) (lf 1007725)) (node (lf 3342661) (lf 1153042463234687032) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 8191327249606954909756) (lf 1335431)) (node (lf 15637749927) (lf 8412634127599762243630) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 1022438072698765348) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859787) (lf 8191183113528157863958) (lf 1859787) (lf 1859787))) (node (node (lf 10671497359) (lf 86870478716958) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715651750) (lf 1035930175722176566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1022438074980466758) (lf 14698602707) (lf 14698602707)) (node (lf 9445818463007429755056) (lf 7010501426313609642016) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120409073901723) (lf 1035930177937129530) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224218816401005428890) (lf 9371909871923351961676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 8560081960708442816524) (lf 6241869901) (lf 6241869901)) (node (lf 14020088513050675347548) (lf 8191327234213792120864) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122606218043535) (lf 963857187447685150) (lf 122606218043535) (lf 122606218043535)) (node (lf 8338874188302428700867) (lf 1022401787338113038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 1153018271159943182) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277083) (lf 1153025970023153712) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3408231) (lf 1153035866567475262) (lf 1368199)) (node (lf 1400971) (lf 8855473078959908634670) (lf 1400971) (lf 1400971)) (node (lf 8117504253868195217548) (lf 1130507971886301232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 1153029266813255702) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 1144001175831429150) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 1144031961552699446) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 140754334449752) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056419) (lf 7231916398394055458848) (lf 2056419) (lf 2056419))) (node (node (lf 14832377997) (lf 981902375571374166) (lf 14832377997) (lf 14832377997)) (node (lf 4228309039) (lf 9298140915524447191126) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 8117450174931155845132) (lf 8523604059) (lf 8523604059)) (node (lf 141304358953151) (lf 7674692301558441803812) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 270353) (lf 8043699237328807100446) (lf 270353) (lf 270353)) (node (lf 56630687899719) (lf 140747018821646) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 1153029266276384782) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260721) (lf 8191345257408394657840) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1153049061244076102) (lf 1006739467)) (node (lf 15906349233) (lf 1080966172666970164) (lf 15906349233) (lf 15906349233)) (node (lf 16040845511) (lf 1022435875017654328) (lf 16040845511) (lf 16040845511)) (node (lf 17114718439) (lf 6936696432321592819738) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836387863) (lf 119855827861556) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772796951) (lf 7896125300132025040954) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571270) (lf 5903633720499123699724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1153022670414479392) (lf 7986667575) (lf 7986667575))) (node (node (lf 52229017165839) (lf 1080990363466727526) (lf 52229017165839) (lf 52229017165839)) (node (lf 105015911243935) (lf 9371981937213971415130) (lf 105015911243935) (lf 105015911243935)) (node (lf 14967038111) (lf 8117243010447808053262) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 8560118003799113007142) (lf 3195139) (lf 3195139))) (node (node (lf 15369314469) (lf 8855473070163815612446) (lf 15369314469) (lf 15369314469)) (node (lf 4899528773) (lf 1022424877887946778) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 1153006177068728342) (lf 15638257865) (lf 15638257865)) (node (lf 3473723) (lf 8117450199120411656248) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9887797105876965343236) (lf 3416479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 1080983764853276724) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226405969936) (lf 1022431477373730878) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363505) (lf 8117414153830718210074) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 126452897726518) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9298140900131284402234) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 7305631306099873546252) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140753999036632) (lf 1153025968949411872) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 88521357615247) (lf 8412499010814847860766) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094107697) (lf 1022401787203895308) (lf 4094107697) (lf 4094107697)) (node (lf 1585318752055656480) (lf 7231844330904412749838) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3260685) (lf 7010591507102250238000) (lf 3260685) (lf 3260685))) (node (node (lf 1035923583082487942) (lf 981880382318624814) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 1130517866417356832) (lf 15638012101) (lf 15638012101)) (node (lf 1007727) (lf 7231871356900223533078) (lf 1007727) (lf 1007727)) (node (lf 3342663) (lf 7969849227131725791292) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597603) (lf 3539291) (lf 1153042463503122492) (lf 1597603)) (node (lf 12416589993) (lf 8043744282121173909550) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 1022418281623388198) (lf 51132727140365) (lf 51132727140365)) (node (lf 1663147) (lf 7231970436092025864214) (lf 1663147) (lf 1663147))) (node (node (lf 11745222795) (lf 837756396002066437) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 963882476215304246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 1130522267685158992) (lf 14564352197) (lf 14564352197)) (node (lf 958515) (lf 8560027928508030550048) (lf 958515) (lf 958515))) (node (node (lf 12684894363) (lf 1135009369739460666) (lf 12684894363) (lf 12684894363)) (node (lf 8389107771) (lf 9371927886321861476428) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 7674674273965792755724) (lf 14832853197) (lf 14832853197)) (node (lf 114852565098911132447113276) (lf 1153042461624074272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8191075032088930599054) (lf 1080950779504148510) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940559313576148996) (lf 1022413881966198798) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1044961022799544484) (lf 8191183109130111352846) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522847) (lf 8191237171017337569328) (lf 3522847) (lf 3522847)))) (node (node (node (lf 335889) (lf 3178857) (lf 8191345265104976052286) (lf 335889)) (node (lf 12550758563) (lf 102258474139700) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 1022435874480783408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941709) (lf 8560226081394077073430) (lf 1941709) (lf 1941709))) (node (node (lf 11879456911) (lf 918829990555516974) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 1135026961187029046) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 140752723869788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 8117360113933724549152) (lf 1859763) (lf 1859763))) (node (node (lf 1810621) (lf 1080981567373705302) (lf 1810621) (lf 1810621)) (node (lf 8523341871) (lf 9371972927815693402198) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 8191345237617185357836) (lf 8523603999) (lf 8523603999)) (node (lf 140204310257855) (lf 7674728330355460833316) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2617548835) (lf 8043744273325080887326) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1022418280549646358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1153040261392826382) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 1153049059767681072) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597722763) (lf 3359091) (lf 8191345275000580702288) (lf 9597722763)) (node (lf 15906152589) (lf 981896874993221684) (lf 15906152589) (lf 15906152589)) (node (lf 1071978771065159878) (lf 1022421581634715708) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 7674566195271317061658) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517438318590189256710) (lf 126452897726516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 8855355991966666555450) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 7674521151578461880332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7674692299359418548256) (lf 17114783975) (lf 17114783975))) (node (node (lf 52228882915351) (lf 1135039055815114759) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015844126878) (lf 8855473108646722584676) (lf 105015844126878) (lf 105015844126878)) (node (lf 6376104025) (lf 6493947546356924235790) (lf 6376104025) (lf 6376104025)) (node (lf 3514795) (lf 7674692302657953431590) (lf 3514795) (lf 3514795))) (node (node (lf 56628003266595) (lf 9372080983420424912926) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436416069) (lf 1022439171539320858) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388457) (lf 6789122477532624715798) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 7969930289725995352120) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 91277957880799342247591950) (lf 1135032458745249844) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16174948553) (lf 1130525565012131902) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347153) (lf 8191210137324945391642) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10404224882845061103626) (lf 138546787041285) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124558541550665754) (lf 9298185936127558189114) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 8560009903114404757516) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140753059381432) (lf 8191237162221244547104) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 105014166282391) (lf 86865042898974) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441185969646010416) (lf 1022413881831981068) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 827491) (lf 8191075022739054264334) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 8117396151526836600880) (lf 3244303) (lf 3244303))) (node (node (lf 3288670247) (lf 1135002771930923054) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1130524463487221792) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 7010555464011580047382) (lf 811051) (lf 811051)) (node (lf 3490125) (lf 7674728343549600366652) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p35765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6c3a5514d810a11928a5c8150ec6137e428866a83d307a414f44d989be1acc26c51498c9a1c0c36883510e5d451e3298620a28b21b44435143881e102c01051418e061c5c89fd0ff227b1c0c36686490e5d44ee2c085aaa273161432c83d10dc616e289bc403222544d61ac8744a267085c108859ca213185c10b8211221144c62c2858903e5211e3b188470c0520763af881ca25f21dc40b512d882644ae2088020880b1024202802096db2db440b439580de0e540104327864e18f413251299072221a893c6a30e5944962c385890041448e24b854d0a25448643d87fd90b21ff288fc46b08c944760898020a23719a488cc87510ee214a88bd08710a1445624884dca22718fc86d511188021c0c887c8850eba205c440876310e6146c38b869d09ed4436322910b8e061cba884c60b0b3943a638790e8a20f071c0fc510584760a6a881c5830c72436a880c08304cd43fe87288808f631ec441cc86d107143f6114827c90932124301480b9076216440550fb84d643e606282baa1ef020c13550f585860bf2879c22905860c12878c4970a151cb6381872ca1df13dc21290ed902a220c3fc483f8fe220fa875c229054e09f2874c1090631439e40a90e5910621ca3d9c8590f65438e0f8865b03e91dae427876aa1c308440e081d8820b00dc109828503e1040e24b850c801304140048102a1bf437c758820f1d85437e105820d1da9434e2d683f121a54376109821104c93c0e86e8f0107be3c4277ccef907b20f5c77d4ef99e060f7c77c4f07a1be3c1c1eb8f00a1bf0f741f18ef8a1bb0f9c1f18efaa1b71c3c11a8620a1a700dc86950d9806e085402950d78a12188286ac2310c7e101c31050d383ea007c1e950d180720fc40294f259e4a199478950cf8b0a1c2c36f86c28f4721c43d150cd842200dc0e081f4a19703140638ebaa193030c0648d0aa18f00dc10981f68fe321bc3f847d38fa621dc3cd50c58e021f443ec87630ebe21cc40e84f909f61a742f8871ea1871aac27e50c187f6014a85fc8730ec61f4442f82fd0bfe1ab22f6c5ed0be61ab417e90bd90c621b43ea50bb8cc211a285bc6dd09da135a848c1150041423e44187d0a0eb1c0c16186d1060a42a43974ff3a15a15ca693c88310452db63ae888496a741d42894b2787960082541cff31a4e10747fa49d78e060d2c32682290e6642a418047e385d60e022fbc7e313ae2db4381908f21722dac54188730ec61f4440a888116be2d4c2fb86a321222c9a5afc70d0a4642da541d0b916d62db43818a830d8e0c8c38d8b5f0a322d4a84fc709213d42e631e87090656427a847c533211d42de0858551081a143a858c5830b352d063c4886b0efd2c9e593908f0e06255c8588b410d9e1cb42fb86410c9a2d4c51b870d081a0284289846508d2126c1f683d2a1632c9c85890b716a542c6593908f216217da847c5370a762d4c5a0870d0216423a848c0f702162d4c28c84f88bef1c0c39685f90e620cb428c84f7212217dc5814b278e0614cc2a88b530a32155c5a086cf09122c9a85bc70d211d41e6384863b0e512c9e39685f909ed1f8e5b69079164d1d863b087e2a16b0fd437b4b27964e42045b550af81f20c12856d0871045424e06d816ea0ff1c2483f4b278a7e1c0c5938b0321261d8c43990ad215d42ce38e85f305f942be857831f0e3542be28c8b53063e2d7a84ec70d092e1524206850aa1270d3438187d111021cc439986a50d9e17ec5a0830501ee03e45a9907d8e1a125c2a4840d0a252c9e29f8703213a2c9c4398763110242ca593d07d0e062c9c849509b8b060ec42d050938e06425c84d80f721261a6434e8731110a04443ae8b53102e13e284bc70f046a0c5a849c70301ee426c38b85eb0be21ccc44281110eba2d4c40b84fa964f0c341858a830d8e2c9c191871a964f1c3c28a85190a3a2d4c593840720f541f611a870f0e060c54188907d15962a0c44088850da21b1c3b1875d10e6205c84d90930e36425c5a9509b8a32426a83ccb6d06820c6c5b6853f20f21c24386870f16d62d4c58180f9214941e65b68703215e2c0c85a876310e60ca45b590b70a2a146428e8b53164e101c0889078a16f0c6c856871aa16b22045b6853f0e0642ce39890b18da22b2a857c31b0a7e1c0c1958b6b214a03e45a990af10e61d8c3e888810e621ccc35285fb05f942be18d870316be42b63638a8296bf1c6c38c85150a3a188c3158b2716be020c1d88407087942ae38190aaa14b1c0c852876310e642643e9875d110a42ae39887330d3217ac38c509985fe1a7c84c50a9910a429e43b87d2a14b1c0c3e8888105fe1a9439850a385820bf2850c52f0e45427e2978728a13b0d4c565509b82222d4a84cc3010be61c6284bc70f0636044418a50958e06205440b87630eba21cc44287170bd61cb2849c70f0e064244440876310e61c5c2f884fb01ee420a848c70f0e061cb483e85f90c9a13ec51b80f704760c62847c40d092e144a846c603110a212643b88488bef1aac2fd85f7211a0c7c17e508d868e2b2a845c70501f20c02844c7df210f220c44050858a561ca2841c23506294206384852f20ff18f4394507d95961b4416289570e621cb4196835306a219044eb8a370476028414f829b042607d283dc5110d820c5a83cc4930a2141de288907589360082839c5210a15) (ReplayFast.packedGroup 6 0x20941ff91ce902b146424486d313fa192c2c08701133e014c5e885e3158a18ac362871710f621cc43a8859110621dc41d8815104a169c27c84b5028e15da7acc3550a8e498a035cad100d63d647a78c49188e07dc86681f9038a3cb400f86212212100c56283b30b1a3e8a7acc5bb250601340fb8f5906e2386c94052838b762b2c55986d313fa192c2c08701133e386c56983550a8e498c4448859107616ac1da928103f2006c0518463081a100c55e910f154d4a061b38f668eab1d54009406b8b7627f44cf8ad100d6386c56983551fbb0d9c7cb406b8b761bfc2718acb0b4a2acc36989fd0e02267c074827504e6386c569854724c62204443888b110621b4416882310121e7425e848709122af400ec01d00d63f7438681a9017a05c42bb8db91b8a03dc28a84510a21007600e81bb1fbb0df47848d8308b23c8a70dc6d90df12f466ad8bcf17a201a200ecda31fba028c00e83d280d7386c6d18fdd017a3b5c22c81531fe101a6051806900d618821c9c3d30b0e0e4c361527f8932008293ecee9202615c480c527b8c32185c0389124a4f33ba47e5837d1f2149de80385a51ec149d632485a8a4e708c406080c70532433413352718d621bda937c033006e0a62936c7050e0e2bda935c6f904364962934c5db0ded499e29f853713954996382870316b9469e36e86530b0a174c8d352638c961b3439a52018572480285acdb304ea3d9a2cdd0b50b35498636e84eb0df5497e27584d8a4bb103c04e8070a4b71ad492cc2f50df1495e329925588061192929c4930d854946024801703b1493e7308deb02b635f2926c65308f61a4a925c4ef0ded48063299200a493194c2f2847f0d191f4638087d0a48f160432586d5248d466e8cd8874a48f07842d450e58e024392922c7b104f9490e362862b0e331c0438c521f8b0a487a910c6d92441490636b80db0f8b21b43e282e2a47f1b6489a523d8366301a844d089070148ee3c880fea47308a4861471b8e021c6a851c2292145487e2e986db243d46961228620a1cb1c6487291a4a46f1504396523583660e028bac50302311f468ba87d0a46721fc3b0837ea27f1c0489f8718a4630b1c361522fa35648b615f82eb05c148ae30a8692a4531ecc3eb50bda17a1ab2913c58d198948960fe8c2ca41b48340225223808a483403c52218ca21d1290fc64f0b65487684787dea1db43b4211521b8b06176c2cd52198a5a10f290bc4eb09ad20d642c8834a42b19242d3476990d61da40224805900a01128ecc04523b2073a909c83310da21e2908c28503e52036406878590de1e12430c87710c21ab2907c04500ea48363b98766a41709d445d51f3a3e62c3419f8a0ea3e70cd48f95209865e2b52903c2c105862922902c2e3110e480e43687c4a403120434951ff8d92218e43688630d591dee437877aa3fb0a6414b91fb81420d8a8fcc33506762a6a8fac6cd0c9213748fa84daa3ef1b34324846508c647d629983b50e6a44a42d3480b8da612f440585a6a3e70cc451e477390e21dca8f8c0c900a547be19191ed863e234a8f5c31d11cd47a610f85e70d1d479e1fc86f6a3cb032c02951e3810209a28f0c323063e294a8efc77310e21e1a8eec537166525164a28052a3b701140e891d98f461d9a402c76910d620128ebc2b900a5475610f82f48f4b21ac3d251d392aa014a8e8c0c100a5473e89791a0a39b120402951cba1120dfa8e4c2b10caa0a6a8e3c3010fb613fa878c40d21e147168ca85110c42126c8e1c237046600828e0c393071e12b28dfc10921070c9484151358e16197c89a47db8fb61f9440f51bd8e161b7c32b8744a3771c1c1a39154a37315e4693cd271029464e36b9192a36f1c342908722845b08b40e750a18e124282399c7050a6e1cca8dac0c9037546ce4368808a0e7124c83951b1843e46be0668052a35b1f943ed51ab8f8e46a642c883aa1eb1c1c1a390f48e670cd439951a787a216c28d2c8810fa21cbe381872f0d4a0bf28d1d08f10e5430e383832f21e9422e383833301f2422c17f860121854686244853509ed467e38380f90a7213ea845c33321151d8e40a81b30ec646764118578a33721dc412475d90ea1d74412915ca3331b34324872ca32f048c21b51958c2e1af4288519381b60b9a893c82b224d46462de8668a31f036c715518d88f6118a8c5c3f700a541ee20384930a3e144283bc70f20ee0c5c83d82c522594216194870f0c7642123c8c86f0f211dae3b58044a0ef1c3c30f823f048241da3e7c8210f9d462624484bea2cb19148b251878c8a1cb28c2c84b0c05460e3288742a30318d48bfc40d228d45f632a8296a2f71b843a151798e021b3c398512b8e1e1b04162912b0a2545de3ae8874a21f1c14200862d221d45d63b188730e3145ce11d8620a2e31c3c11d83590cbe1d2c35a8318a2df0284232516d876210d28b2c705105645948935145a28a20228b5c70f04760d6432f83110d6a1d2a8b3c63f22cd45a611a832522cf020c1345165902a1cb43b1869910e61c5a8b1c8831029449e38284fb09f217e489351538e0a205c43a9152a2c31c0c399515f904a15e28aec1b30af1456e2978726a2b321d443b87e0a2af194c86d51558da21cc2415c701110222143b1875d10e6205c8a9475f8ebe20aa8a9c4fb09f217c434e8716a2a31254010514f8e1e)) (q (ReplayFast.packedGroup 6 0x122c66391550b76267c569835510d622243d98ab30c9623e447d855d0e1a103437c86b108ae18848588225158a0a042df8089010e4442663c9fd133e2b4c1aa8367205d20be1aa92808eab27f44cf8ad306aa2b2c43588892352007455986d30c96160447e85a90b4e077c0ee83b7077245a43aa8dc700a608846638cc500d220ba6e3cad30b0202fc417d0ef081a15723aacab301d227f447c88fb133e11744178e4d20ca371c06b80d9015a02243aa482f91fa088402980c913fa267c569835506ce20ba8b4c9fd133e43de569835521ed456e043875488c3184c230401d91fa454c00e4f6f9ede16948275155871e0f4a8a9c63d2141444606b80d90eab1d543ac50f786ce410a879c70323e943be38191f6a167008c91150af8e1a4712851c707238d426638290eea0eb1c048594069806601a25a9c2af24e5202e2c0880a8bdf1c345a945ed8bde17b2441c7012131166e2c1859a90ef189c88848718e0e42ba437c34720e921b62c0927490d71c0c93148698e1a494a433c707214521962c0921490bf00dc9084859843e47c2116c0250459215e38291a0909f18fc87b41e9847207a2421c34321e520c6381915486031c1c180458f8afe163a2d3c5810b4d074601281d083a700940e941cf804a073a1cec02707390e6e013839a873f009c1cf4075804601d203bc02300ed01e6011807881c300b407040df805a037a071c02d01c5037601680dc811700ac045408f8056023a046c02b0119024e0158092812300ac04841e5805e07920f3c02f03cd078e01781e28743009c1d043bd80620ef21dfc031077d0eee01883ba878300c41e047318e061cc22d4c5810b511fee43b87fa905b21dc418476d91061db23e0c8830f811e6644187988027213c00947a7909e1e9a3bbc84f0eed1ede42787b68f03213c3c047f5909e1fd23f5c86b10851f9643587ea8f5b21ac3d6478990d61e223e5c7e50f951efe3f287be8f3f1f943cf47ff905a1ffa3cec82d0f39211642c91849067216442b47bd90da1ef23f7c86d10651f763ee87ee90271f7440948078fba201a3fbc7dd0fed208641088448f7320843dc47af90421eba3d4c8210f511d5e43887568fd321c43f4479390e21e4a3aac86f0ea91eae43787aa8d5b21a4356484d90ce1ab23b7c8650d591db642f86ac8c07213430140458ede01123b3c76d00891d963b380448eb31d9402240138eb2004a3adc75b00251d5e3ab8012902f15141a680f905fe1aac38183010c021a942fd8735110a21dc40b84fe85fb1c1c17e43058e0e0c1217fc70705fd0c0e38383028e2f1c0438b471f8e021c7a38ec7010e391cd6381873489f71c1427d44ff8e0a13fa27bc70509ed13e638284f889fb1c1427e45918afe16422c9c57f0b2516562bf8594a26718d490051318e164882891c47b24ad4426319924ca20f18fc8b450838e1e420a878c70d21e1438e38791bea1a708c48e450cb8e16460a83dc70b22f541e601b9106a0e700dc8714fdd8e12456a7acc58322650c9e11a832697a31c3489141038e1a040a5e7c21721a5220606190ca83e300dc0f841f3806e07ca0fac03703e907e601b81f887a700e41e947478e161d1a3a2c70b0e891d2638587488e871c2c3a1474b8e161d2a0fbc03703ed143e386850e8a1b1c3428643198e1e0c62289c70d0a25142e386850a8a231c3428848758e1a41ca292c52520f11c9e3848726839716240e543978b0e0e5a2dcc5850b71039e01a80e681d300d407440a38066028a072c03501c916762c1859c8b3f160c2cf45b78b0a16da2dac5850b6916ce2c285b28b6316142d843118e1e0c42189c70f06250c563878314862f1c3c18b45a18b061682394c7090e511c9638487248e471c24391484b8e0249b241dc70124c920de386907a901318bc90d45ab8e1a4652138c03722610076568801d04e218243028ab30db21d0c20cc54f157a146431187010c7218fc5628aa70d8a100438b90e7234109c65658ab30e0227f44cf8ad31eb2220444188730c461c0431c863f158a2a9c362851d0e2d01ae31c85e8803b2b2c55986d313fa192c2c08ad1133e01ac32e8ad306aa151c89e88811112221c445888310b221b44168823107620243ce82710b761bfc27184190b5612f42438489157a00747de84571f4d00764fe899f01d209d400e441995962acc32e82710b4a27f44cf8ad306aa20dc0268418906f03a4559865d13fa267c5698355106e0d9c717814f03763bda41bc99f15a6151c4fe835506ce410c22e8db284e327f44cf8ad306aa3f74138899e883307dc940406b959627f44cf8ad100d6205456983551fba267c559827193fa2b4c1aa85810da644f44448859107649d4325883703b609c420c8ac50bc6014c1b390b5017a20be0d98ef6883344f4444885910962204441882f0b021c0431586c50b1e450430183990a2a10641ff8435154d20de1b39044902b2acc565899f01d21c2c36c87431c36153c41b8abd1c1614647dd8815029e056c76281211ce1205638586d90e8614cc4cf8d97102a02f40d98ec4906f1c2c36c87430a662b2c36989fd0c961604380899f0a9e2af4244851910ea09d42d4883710ee205c8a984f702b60ffc6fd8bcf0c4207140fc48758e161b643a1854f157a146429987450e022b2c4cf8815009a17a42c186fb09c60d7c0d9857721b6) (q (ReplayFast.packedGroup 6 0x2b4c2458ab30d9e4724867487590ea182c8db51f58dbe195c3a150958c7e020c21d4419a12a13dc2f885f90e2e43fc396436988320da48fa8ad086d3106400e85850db621a415e854f15a6152455986cf0926103438686590a66267c1b485150a3a144455380f702222a641a68731110a18fc853928a86d310642a792a715a6152455986cf0a66267c1b48aa7232a21cc84390cea54f1b1c52343698832007436d88370a3e0da408d8f1e86d315240748e470a9e007432c899f029e05446e19041022211641b482930b71106600e899f157a1064245855ca19f0d04398448ba546007220cc48b0aaa2acc24491bd0a661464867855515661b7c38586590a66161420c862108a2100c2d88aa70ba245a43628ac4a19f0cb447e8225254e2a6407c84f9103e08dc11991ad22a221c415e90cea54f0c2c11f824122a2433a952d08709ee17e439652a38db60f4424884eb064d4a7e2e8929ea543207427c529f8b6216dc302865b25373d6494d81f0a53b43fc38c529b8382167240ac81510f94a6638c9297a3460bfa94ac49109590e763f987e907394a4e24886c2a523085c0f8528f90fa1c5a945c305044a1882926c7e50741492e89784f6803b0074206924b2499007655e899f22f6492c00e8acb00d64a2c5698ab323924662945c4ed078a1d52942c39b0fba0112925d28b250a2b4400e804f133e492c2a78ad30a521c9c0dd81b306823bdc1948362a49703a45598051009e267c2ae86d909de492a946c52d08694a16299801d15964a2c55980e909de4a34569855d233222148bb928f154e147431692850e394a3e24983ab0a3e12b2946c4ef00a2013c4cf86d92497492c86881bb03663c2678c8f09096a37c2945d28b0039166e2f0859aa5171b742768051009e124492590d1064d0eb631b83ad21614a264308884a4db08ec14f484d903a21328cbc06701450c9e07284dc803b267c8bd8327003a2b2c8cb8ab300d62b4c8cc888d0ec2472455e9289081a21d456851c9910a44bc8e4921115a244445535197933e45ec193801d159601ac5699199232e223455e876125122b4429490f0864f14cc00e82e91596267c1938ad3233222343b0926d0aba4a2456885290e4e0c6c0d9834107014a2617481b306824a22936c533232e152455e519795964664446876105d206cc1a0838507020a8418d91971fba2b428cbd10f063e2a9c8838a98864f0c9c2a78abc864f1554559919715a22b2c369801d064e49b28cbc6d90cba1d14196870b003a267c28c919708320d7c0d982352516484442b8aa707fe18842968cbea5170ba440f876125134a141c052878e364a161918a46a5070a6c14e823903e94a068d98818a4eb080c3b4527384760c42936c01d0db244d637b857584460bd2193d111154e1bb42718533133e153c32e8abd0e8a12249088517065a206440f916323661e7c41184bd076a06cc2ba846b064e27f489a8a9901f205c404284630c164282193c6f50dda09bc1af92590436087c19352658bd21bda931c7e90735495e873871ea4a71034926c4930a46142a911c7850eb145b631b916ca44318ec391521b8db21d0a900c4e30dfd00764cf801d22f62b2c0358ad3233222148979261156648045689111154e484455e9215881a21d2908c5170802215a900d17b23922af420691f7154e1474291906ea3ef147c249850aa39345ec28c910f20de14b455351bf8a2e419200ed261003a46fc56891c923eb14a48e7c63d0e454726559899f22f62af42ae8489247e1b6454c86fb01f2138c0d99111154e145c27c8d270aed46fe5598661133e45ec565919715a615748cc870d081a22148bb91bf154e46543628ac5238f160c11891c58c7218828dfc8370c7e1c3447e810f224a46861188620a32f19848bd854f247e1b6455e8a990e8a122428c80f9065a0c7c27c90c521ce220a8cac51d230b18b438b482f8c6e20ba8c1c4e3198d00764cf801d22f714cc29f853d15a641ec55951698c5a146c87790f7a1ce1c5a83dc65d20f5386e0a48578803b27f44cf801d00d643da00ec01d091520563af8572803b267c00e8447089a110c23589fd159649840748ab3102a2b4c2ae835510d6222c3af84930a46144408883691c5e36cc817814f096a15ea40acab3003a112c47e8e1b0b76106440a80cd0442014a888c63b0a621c8a877c4890a36419620084f69b8f360c0a88d5a998f06cc2bb48fb844217a247cc40109f520be1d890b0901718b428e91408eab039426c401da4c20074245d15315a1021e1148304803b2acc4cf801d0a66151c569806b8db2115a00ec01d010e122c70d822100d5122e04386230c1600748638acb15661b4c4fe899f15a60d544358889110e22148d491b322ee122c2dd86ff09c620bc2d284bd090e1a742448cc70e2e2af48aa85150a2214748cb8aa6891727f44cf8ad306aa182c30286d30c9623f42d383b508c602fc029836704424112043c701003a2b2c55986d313fa192c2c088fd11f223ec4cf80870db2115c32e8e1b0a9e16ec1108abd00a6122428c80a5017e1bec271880b076a0edc1dc846307fe100c42b8aa71036206440e862d235246cc30185a9231208ac11381dd2221115e32e8742810f007486382a115962acc36989fd133e2b4c1aa886b110e46cc3aa85bb0dfe138c8b4882f0b4a077c0ee84bd0982) (ReplayFast.packedGroup 6 0x4adc0d9888d0ec200743f18a76a607196431052f98c9a1cd26bac15b1ae94b9e3de82d2a5af14bc29192d6933f0ce44cf52d785ca2d640d9855525ae1cf459a8145003a0ce406d9083024203a46f152d7966a051400e80db064a29dc07483231c4d4b3e104876aa56f051497c8b5aa5470b0418e82fe90231dac408480d901a13a283cc0f7062d267e06d86d7260d204640884e885cb14bc172452b8d9e1cc2193c62d0e390b9629582e516e213c41a08753028a0c9c2ae42e58a560b942968b2d2422267a295c1450a5641e400e851525ae2c2c95192f4a0f314ac17285150a5a4b3c95b848901f215545754a7d8d4624f62fc84f68a5714540a2801d14fa24f436883530ea620c49628885111a03dc8bb87610a56185422e86610cb20d9c18a83191b660c6c83c8149070642d43f189ea8a57145429692e685cb14ac40e930305ca1d4c40c9203028a007419c8555168a036c36b8a89260f0bac15f82e28a57207443e881f0ec246b40a2852b25fa00740d983390fc6295a96bc33901f24b5a295c81d260614aa982c235064a0c42981c88b028a4be2980c88b10fa4bfe8b087310bd61e7e34c871685cb207443e881f235a0b945b8879f16164bf607c833325f51e7e5b8852b828a29f2172d163104620649018515028a0b942aa865d0a5603e45848aeb0a5a06cc56f857722d21b6427186990d3e1d1437d832d003a0ba406d82e28a57207c28a8145003a46b43cf833925fa0b0c96b8305168a18040d980db0a554bf619c8aeb098706cc84942e5903246cc901881b235205142aa865d003a29f419c8b450912036c36b84c3097e0ed427186d9247e28ec37d86f705d216ec172924703b616e45b552fb863e220a96bc31f25ad4bbe40f881d235a222c97752f9a5ea007297bc6590dc60f442d852f586a620c2979c60106094bc61aa8730a5df0d348b087310bf61a9418252ed86aa19348b052eb846209a2974c23105354b9632f83590e9514ae29584fa94fb007449e83390a2a06cc2968b2f08024b9427b869d232a29f443f52e5903e29f63b087e3151524f600e893d0e7a29f295bc555256d29f60d98339210603dc09381331cb124f628a801d067224f407b852d0aaa19740d9870125d229f4972887310fe1d843f19097057a4bac2448a6ca5d713dc2fe84010eda1b5c58952e9903a21f4973d2e514fb1b1c3628325046a0c5c16288e514fa450c88147e386461f8a972d1950e364b8e1918a64a5c3086415d493d8a2a00742968555256e458c411881f0ec21e7c0d9857702de05c42bc84e307ca00b406a80db015a13a449e88110db248fc37d876b14420ba41518384a5bf10048cf452b8a5605ba96ec1e123254b6e8a18620a5b31c5c87f8730a547443c95152d7858642021b4c65906d14b562fe84f6a5a71b643a352d180be0082967c51509ee13e420080f9254714b456f52578db616e2268c62d24ad0c9e27584910dba1bdc95185bb16d6160487984d1064d4b368949246a59746ac17052c98b021b5443152c7868a2c2a962c82b0e614b0e1208314a57f16ec2d952b789f613e4200848916254a9e363871aa53f1db443952878ed21dfa90ac2c32325472630f8268a313036c36b9188a1e30b0c17f5081a18a0bfa4cfc555168914ae3cf881e8a5308540fb401d933e0074840852b0a722af429490f0a10300742959215133e4a1c569834123922af400e852b0366420428b8aa70c764a7c394832906c639fc08f8ef2a103267c9438ad30682472400e852b207e0d8c194908120354a1e95b801ca39314bc00e5171a1ce13ea0b9c3a5095900762958173003a2b2e249840d0a15007600e875302e614ac5688abd133e14e436c8acb156612248e4851922e24a9c94351718366146429c887310fa458c3af84f70af20ffc235909495971244275879981ca136a0b9c523003a1d4c4cf8abd0a2a2b4429586d903664afc2968aa7254e18b420086d90a721c048ca916910f621cc55991a90f32458c24884eb09f613dc8cf84db09ae03dc35186a71532034c1da917102e627f41e88acb0c96211413c913aa12f0c9484b52c184ba1882878c53d21e22aca95fc32d067a1d2c32f89fca57b18e42d05077822241da95ac407212914ae95a8ad10a564aee28a92b98c7a0cac39452ad8cc21882295d2b515a214ac290849325722b4c4cf81b306821034288811102364ab295cd2b515a24ade3a6801ca56b14ac00e87112567153c3a952b1846a0c42957c4070a4e1442955d19b0aed20164028476a1030c6c840517b903a222c398452b957a14cc4cf917b15a6157429585150a32145c5688aa70c764a7c394832906c606cc1a08131024a3962295cabd0a562a9c4cf849108022b4c36e84eb25562b440d98341255e03e454c852f065241fa957c4fb103e20743cf888b02de466406985f707a21372955c4eb0dba1244569910f233217dc1e883268a5700749558ad10c7614ac3948ad3133e06cc1a0832902624ab61b18ef0a5571c443a952a98c561b1438b529f8c7603e454c8329251714c4394517b803a45ec3a68ad0a2f7267c00e8abd0e7a14cc2aa8ab309121464953928710e6458c27c80f701f245ea8fbc23f048245428e4caa7254e45a28bdd0831531433e36d929e86d30f4422f401d86d2494c00e448b880e47da00ecabd133e00741b4917b23ea)))) (q (q (ReplayFast.packedGroup 6 0x517620e8076a8b712442705459888a113c310545787f21212a2ac795020200f43cb877700ed1fce1eb838b07760e6c3f487f2a8a719743a55451863a0cc443351cb86ba07c283dc55525c9116e2aa907a88a71b4419d82eb2396442a146c45308b61882141c283051a18820c6c18d01d1513e25a80dea89b00bc1ee85a50ece1ebc0f352cf804a03bc01683e9259d512e0fe81bf03a5000e3fa876b00060eea860c0cd2181512602d808aa88f07641324c33a88e30cc1be8c4aa88f0de41bd8c30a88b019c8925443896a4c960549324a86b1864a1a54418066011c14f82baa87f50fc0d989b2a87f0cbc0d989a2a87b0cd419d81b3132550ee01a9125020e0392a1cc1b3130150de0548ba8a86b09aca168268a8530de462752259066206a60cd429244a3062a19c0bb00be028aa18c0af285f016403a542d8b061624996542b830a0a7aa14c20904063022a13c027004a30428ecc1bf23b1509605780b71711508e05f82890575307660e8c4503fe30b260ec20d04063072a05c3ef281532be6578bf9180215945fa4caf995e32742b38ca4995f15c42b48caea843029c3b547858f0a0372a0fc5830b124fdaa0ed08f0f75506e2c68bf0a83303ac06f4bc5806200b45e254178d621af426e844709b5505604b8464a82716142c481f4995b504c2b8856f1959504e650856d193950462c18589043a0762a07c535091213e2a06c8210ecd502e2c28587098a0f4a917c6d5066e491c0f0922ea81310a4a03c3f30765501602287dd0741500e17890b2a8030fcc063842d09094ffe2c18585009601242f453fd97fa31641be8c408863031c21853fba1c20a5a9fcc5e50d19045608a9124a7ef086c0ec53f58d92163416853f3980e31741be8c46a7e30ac4347406180c244929f7c81f235a0bfa087c10f00414fb629d8ae48b5f00b42d78d5aa4031814306829a8b5f00c40178db91b0e48042d685af268e1bda9f5c1c7058d4fa687093e78c7242c2900c02f1b0e00c46dc8bb9176a48040fa81c7099e039a900c0311b7248049a38dbea40300bc6c38215042e4802267c4cf09aa1b0a9f2cd9706fa368a9f1c21503e94f8610982210b6d4f7e36386c513d14f760ec90e1043a16ca9edc2c5047e0c429ecc5b9252216c29ebc63f04d54f5637486c2a7a700d401981a6a7a3045c8958117279e0c62895c6c122554f3e30f823f048217ba9e6c48909fd4f2e06d8e44a7931b4488553c78c9e174c34653c58f021e5a34bc6cf09121a5a268d0ef0a3613429e1d29d0e591a5e28c84188d2b1a5c3028694a78316ac310514f8cba156c8a753bf87a24ef607284e083a308240e853bb90f620cc333512b8a26104c89553b987a21b8c26b52378d9e48da9dbd1770e314ed631c8268a76716ec33345218a421ca29d8d08723314ebe8d6888d22154eb608b927ea7570cec8854cc78a72331a9d4d10b0bf60bf29d3c3f707654cce322833526654e9606982e2a7470e6421153a1903a21f438e539f81f24a8a25fc69f0d321a7490191b305c612fc17484e30df54e7690e837ea7371914314846f0ccd4e661d88808a72f07040f8539586a6424a9c9c82d10a54e4606581ba90ef191429b88770e594e3e36383210e314e3645f907714294e2e0888836a71316948385387892e4aba41ec83d0f960b9a9c2c485018211a29c1c15b26714e0613d81e2a6070f4c2019302a343100c33091a08f071fdc3c1537f8f561d6221fd2570bd110de21f860b086d4df6162823f062d4dee3d487eca6f318e42ce5377800a01da3d5c7850f5603740f1814504de028a9bac0bd231519ce33e86730c41119e3fb878e88c3118423353738cae1d2a3dcc7670f720aaa9b8c33f06620cdc54e536f8ae241aa0e8c02f004a06fc2e081e50f561e843ac85c503a14db63ee8778a0db03342424f6f9ede41b2218c4310909003606e800d03c54dae11086f8a6d302349b3c77d0ee601d29b2c4930a46042c28652b58a4e4ad23a4c65f06ba1d229b1c6050c2610ea8d0c63f23414cde0af84f3266d4d860998fbaa6bf423c9aec7df0701476e09a82668b8300942e085bd23b5479e1fd91e6a6b70864135532b8c4e4caa9acc3dd0ed14d5e02882baa6ab1f8c8ac93538c4e1b1c1918718a6a3182c30f8264a69f081c012802d01da1daa9a6c63f08794d2e0e181d8a69313ac1e953478996039a9a2c14501c94d0e0df81d0a68313cc3ca533f85ba06fc0f3533980ae4ce299ec7730ef94cee02b808ea673023499c877c8f2b033c08080df0f121e5299cc77300ed4cde02c8075266b04043c887708e5f421c847872ea6671c1c35088450fae222439746a18d421aa4998d10b265f42a417e527f881a15442894b27a4fe2c9c26b532d84320762995d11b0e2d4ca615f82eb05a14b1628c853725894c9e0c391b4a64b053c0759319019e1dfc3c480de801f1dac022878b0fee038400783baa3f747ec1b053238a6e287a990d017201615a4770531f8d4a0bf298ecc6d0aca319a98dc0cf01b94c6602d808ca62f1ea43b353158ece20842e653138d9a44f48948864a6231ad436084daa61f08a4140515587d645520e7c1bf039d4c363638a72a3bb477459f51418d8a4502172c52305c94c2e0d99309a2c242b68568578a5af08d418a52b7a1fe1c72172c2e5256e14bc5ac52b785ca4b5c5ad8341028a) (ReplayFast.packedGroup 6 0x1bf23dbc2ab0f6e1e2aabad31901e255d2ac2c2eb05a5560e01b80390b71560630f8266aaff0a9c3238301261e05241c1557d84620d7aabdc401084955c6ab88f94aaf307040f9557786e20df4778557587ce4a1a3adc7af0eb51f6e3ed92a2aae7007c91854c9a9922142ab8c3731d7d0c061988229060155be19790f0aadb125c361556b89fa180418055698cc21034310556786ee0df477355659a3e106c68e47b184fa1ec42d452bf8f6620cc13e866903b64afa9cec229054e4e7417e55638f521d6aab0c6570dbe16caaafc7071032207c43191ad0bfe0c12aaec60b0c3e09aaaadd35f21e1556623283ff1089555e314862516455556201843aaaa70dec1b68ef0aaa33f8420e8d20aa9f0cdc1c1554d824609aaaa5cec11ca6057c6ee55499aee05a46f255479ae637840b48ee4aa8b2b4415389fe9c4b276c153897a9b5335f46f581691e3535366d48e2502ae35326d4c153029e36a26cfcd9f1da6377c0b48d709c2f076c9164d9f9b3e385c0ab8d4aaa87055c6a4554186b208ec18a512ba79e44ac18b553f8d66144aa9ec9d9134207844bd4f779f823ddc1bd8ec8aa77191c33455398ba254de36d85b2aa6b369c771814f1c4552e61f394b8879f00e41e78020aa6716f45b755318cc20a5aa97d52f06e20dcc75e552f9efa0dd476741a5806a00cc0d2552d92fa0cdc4d1552baa560cdc19c897aaa57268419e89feaa530d042a39178a2df19848b7552786764f22a92c23b06ae0c62a91c3410a8a1cc2925d237091215049258884908f211c42855218c6a1a4aa8fc22905860784a8ec2e104fa1ecc3e345c38c960a9c2e1551b8da2421c847910b0bf6430a352d24310e6423c84386c50c564a6418086a50bf6442aa8cc62b0d8a1642a39c64728e5545e208810f0827143c20980208823126c208850aaa2b101c041934ca2e3100428d91712551544e35e8620aa2318d4922c23504c9170e0f092450b85543e18f82292486468c8615503863e1c64439908f066a1b4486185fb2539177643985fb0bb9540611886350c41428e2a280f922c21cc42fd85f90d46428a8c8c2a723214f5e32585bd28e5455e31a840d22ad4cb631f93d7265a09a294ed29d22154b2e36a81e12596170e2de92468b83170c2e04b278aae2c9a879c58121e54236381908ca91f189ca81400187b60002a34c3d728d15136076948ea883080ca26543f80925102a1ed43d287d0e4e01c8392a133100484c53af8da24ebaa71c31d2a01529e1f494e2a8e7189ca53429d82b60a72136c0ad04d94e0e0569382a8cb02bca3953ed80b651929cac53727d91a862a393948beb17d435053c98c8a4f22a79c0ef29e5479601a91e4aa1b02b498c546187c65182a27c0ef289d47a631a91e8a6eb088c9ba42e58a660b92a85c53f25e916661fb8598a0f71b8483d41cf83fa073aa1ac60728694cee053933a90db1b3443648658d9a219242fc21310bd210e3838842801f02ec007539784224e5a2d7c02b0b5d4dce36f9372a51718ec94555098cc2028414f53af868e4ebc87a508d8b02423489e5507863a0a9ca804d9f829e054c6cf550586460a9c9199352aa074a749e4550186624e74a2854ff85624baaa7ed1ad10fe1c6a865c6d9219553ee0dc80528bbb423c17e43ad8bba0eb2a7cc4070a4e143aa7bc5eb0be64cc2a7ac21f00a5535618e94d4a9e712d406780e0801f017c33080a2800719848cb4001806212d4007800300021e2c07054f1805a03bc3b454ef840616349a154ed8aae1362a75c6db0b6153a6329869129cf182c23254e58cc2118aa71c20f01ea1da2a70c6350d21001e01387e50ed2001c1cd54df817e465aa6ec6150c3e11a2a6dc14928914306302861504c901be11090c080db01bc0368620a9b3032c24254d78ca6100c3198620a9ab0b04a28941da83a0b4aa69c62d0802146c21150cb8e9e432aa68c65f06ba1d12a67d09721b65336086912485070a0c05f8068a997446433554a7854e19a214ed463019e529a14ac29d0c2a0a52140c647050153262c08643108d531e4469160a98b221485390f0a987151ca6141cb83aa072aa61d2f5272a1e7444554c18c4e4e3a437c23700e1097e114886e8497097c12554bf8ee6526aa5ec62f0b3952ee02681baa91f0bcca4780dca97350342e454b780ca0f4aa5ac41f2967015ca59509b8c6e426aa59c0a700ed52c60df81e2a95f009c1ef876aa95b0e2c1eb839aa9570fbc02954a9804602dc075802d0eca1dcca185383883e4e0a136c1610119098e131860d04d9092e1258620a94f2d0406e54a5896a13a2a51d3e703b1528602b8074a93f06140dd545d816651720bac17501c9527620f949b80b201daa4cc6e10aaa514aa4bc22300a55256291949389261442a48c0bd0375523e3e7878ca673029c2109338a91b029c99c548b842a0bd2a44c0a7083a4ce2a43c057014e0232a42c1450375520e2ed94818c5e1a3aa3fc56f1f1944c63a79130a8fb106c1cd547b832a03a2a3cc21d21a151ce3b987e928e551de249850ca8eb22dc029547388420e6c0058076a6b300c49ac547183860b1aa37c01500a551b62108076a8d7013417a439187220ecaa34c03107164a12032c6590b65018e03180650c4116662cc83b2a8cf09ec045546582b609d4045546382b64c62a30c38b0b4a0ef2a2fc18f232d)) (q (ReplayFast.packedGroup 6 0x432c58341e9952e1b4485c8b0503d20cec885888522ee5904579968f2d270c8c52a56918a324aa2b47c5190e365a363638a54ad171d44b44c63121415a1e1538382a75704d421d525580a60fbc1fc846092271b449d545598dc215644899452a47711ac92a51cd892213ac26d4caf85d65412489d5a714162c0c153832d0ab21c2c035873b12262b7448a8b050c4e100c26a887b0f6620ccad8846b08ca117c04281830502089431f828d09d632ba48ac74d00d5244e581855900d6569c50582a703d218a4237866b10a645dc58184d50e9a2c1226ad35314a907a60f48b030c8a191c58395a7141507a60f48a0b0c9a2c1c2ac90ca83d307a426a810b15e513560f480f72b4e2c1c050855722462b742fc8a9708ff0cec29b851709f62db441841e98aae190454b81e903f611fc235891288ff0acc050846529d2187c10b963283d3155c050891703d2067c23f83c529f511fe2ab94ed08c20fe48e641e98142155c48b81e908c2120423f41e98aae028448b8641078a07a40298465056a186c30f8617228658cc0e384ce83d3132c1e284d5152e0284320891708d6120402981fb0566244c0c581e9053608f45934913ab4e2c1c36880a10aae448c56e85f90bd6051448a891320fa2bcc29b851706761cc4444888511161ff4897875f2cd2108c8df84fb0af215cc057805907c2123c079923b0eb15a1697b8a90ad071b643a551d983fa4762006c7890f5a0032b40c057011559fe192958aacfb0dd47e9567b880611ec21a484d8e0a4844244884cacf3004c3cb80feab1708ec084958aacef18fc11a8325109e020c1d881d5080a10f2aced3052b3a425ab3ac54322d14ab611d92acabc32074af056738b76484ea8c9213255159c641987d6acd70c7cb35566f88022112b36c4890bd959ae8539177218617cc38c4817869a205ab0bc2b72c2d45ce3879172aad31c34ab4426d80b609b29f6c0ab27d91a5e29b86968e8f1b843a344398c6610e2aabc6272aad4dd60199374a7ef070c9fb537f805e4dfab34c4010a2e1092b0ac2c32c2a48e2b33c3450609599605090baacc720942b95661a34648e2b2fc6430ccd593e02d964eacbb08a417e5297863e4a5c38d562d8dc658b2b2dc1db2c65596629b8b58acaf480cae95655a4261c5ab29c2b129c159461c783b2a5e7429c89792f2a857061ca154fef9fde3f9c2b78ed6a7e318d432a93f0ac9f056c3ca564d8ca6118a353c6a7237d592e23786290cd559263228666aa2b0ec4a8a52db8ca64b6ab23c52328ed4b6629b851925b1558e012956328955916017802d05cd4bce97984feac87272c06d8b36ac671984b1956418a461532851c3e90ed1205e40b90a9214558fe118865505620a5ab1ed1ad111a1f6440e84890a821cd4b1dc5f909fd58e630f8298ac6f14dc8df5635895e1e52b19c0a1053158c62b38380ac5f14dc8dd562d87a21382aecc2c3068e5762b15c2310531175630586130d1d090e12182530c4116c632785b487931754371864f079216c212fc64d04bd58a697b89ac881301f4204843aa76b08d49da5627a9ee4a72a9fc54f081a54fcae556258c6a1a3ab11c2fd23461c7a9dfc64f277d430610d90c0a91f1914a4743cf879e16e2b10c6270e2d587e2bf929f255158761e58396ac3700d4019819cac334b9c43c5617843643048f4561583c21f5490182e0a5ab21e4439886322c64b52b05c10b0a1d4efe317960aa17b042c37193be8bfb18042fe90bd10e1584e28a854caabf0d1416180f92abd58465b69236a6630d2c32682292661583e2998730ac1b187c14d447f88fe014ab05c5cf0d1d582632e8744ac0f4274090907cac0b185413456038c5e42c2b00c63504cd4ea64399087211e4ea2affc63504d157f61a595d4abf7149ca8a54fd864253f2afcc2c1253e4e3aafbc625108957d60e186c28a9b042c2a655f3866a4292af8c6e10d85143e20685510a1d15362a681029f9f54bc7e755ef8a1604b428955ed892e152c28955eb822241f2af4c54f28a5579e1e886e30cb24f62846c6492119579675a8dff029e3632af1c6b50e95578643e9184abbf173c97b55dd81420a52aedc65308f61a42356c7030d595766a7b9502abaf028489155d58c9a442aae9c7d52ba51ab62fa86ad10c646b4ae9c887275117d62ff85f4aba3120c86c54fda9fa219a8b9c65522e5540632a9500ab9f020c0a155cd865214929abc04f26ad4356385865f21a9572e2a784568e8f15643a3539f86664e7aa7cc553021653e2ae4c63308f65552ae3cdaf1c56053c778443988f6100c21c55c5856208c48b355c388f6100c84a55c1833a1cf40cf55bf86ba56f62ad94528f831f043ef55bb846a213aadcc35924e556de15095aeaa770a9ca9d55b588d61182ad3c6e10cbe569aad9c833105156c615395b0ab4f1564ad355b18c8e19aaad7c1b306720e12ad6c1b306720e02ad5c35b21c556a632f95a786ba1d2a8a5c2a70c8e452aad2c1c104cd4f06386811104764f02ad1c71b2b431efc43f559f8caa0d9aacec10906cd42fe15086908bdb0c7c380832f05861b5c2f690bf0e314ece9d986fc8d5317fc35482fcab3718fc0419599a6520dfc0e682a104cd565e2dd82e90df95656ab88f7eab272b0419b8a2cab23273419c8ac0ab1f0f9c3b4558d8476562e1ab8314ab13073499455878d6a) (q (ReplayFast.packedGroup 6 0x493e9d8811495bb1904329872d15ba24728c6c1b3249d20b632980390066100c8c644078c561b1441691770b1e4aa41cc85150a3210d4203890eadeb16f408a46df8cae1b7cac150918ca6182c221868c88270fbc1fc845e882310448488412ade7174ca7556f1a4222bd40c78af8addf14ec29b8b34add71b4419d922cadd35bacaf596e8addb00d401c84e0add35b74b7596e92dda14ec29f89c0a77b1ad49de56ed93ba14f4af58b46add35bac08b96e8add75b74585853b0a7e2bacb2089aeadd3124c93f529baa7218e42e8929aadcf148c84e52f1869a4bc48548086896312c425a8e4aadcb132407356e381de1e52b70c37b06ea3ff2a55c0392955587620183a52c395b7e0889082a17b125c85e513b83665b1241ec83d22755b3632596cca1cb193487252c38a36461290ac3452429028e051919725855b7624985230ab15b6e32e8468ac7b1504244963d25e60c1444285fb0e6944a689e912910d95b661f683d2adaf0b043639622adab1b3c2a38734ada71b3439a56158daa5852afbc5850dc60f4432c86c327d616e23e8c57f2bed01f603e843c86071f4418145958b2a1fbc43c9242ad535144b38953aaaf718b428d957aaa075aa4439532f8d8a540a872d0e52da61a7c99756d3a2161a6487256d1868e4f22b67c6270e315a8e40e888b103e46b4b5156cd868648e40f0922904f95b2e162823f06315b268b190872c7713ec27c85f90d461cd291bd08722c612242a0963b246d5b1e36693c2883312242a086cf08315b1619c87e2ad870cdca82517ba2f613ea8a0c62b228155b6386956cac4f1aac351869d063e177619a94f72c4e177438c56c188fa5052b5fc46f0c5256c28ecc02f23b15af68ac95acad77051c1c056b9891203e427f53cf861e4f3ab5bcef12d6b3c7c39e8f1aa7b3193c9ec56b38c96169aa7fc63529fd5ac63af81b30af55ab6b568578ad5f3e8c2c68f2cad5b466c95456ab863e0cd494e56a9a10e4522952d16325495a9e1e5845e82e303e40b856a5867620c2b51c335263d5a86326833f22c14bb629f92ecad3f43fc8b05301903a4c0298fd1610e6217ec98f569d8aa656a23d3c7a70f991a9619a86a4ad3719148b056978ebe4572962d2c523095a4e2a190eead1b16f4b2f5483854e191c312831f0662490c43d887310fe1ecc419908f0ec243f498795b12a760c041bf8383040602b42e2931901e24a1a22bc55b08ad50361e693d8a757153c28952fd8da25762289c40d0a254a3e43e92fca36346a42d350bf88d642fa582c87b106651ca57dc6510db246c2579d40d0b952b762378ff294ab149c84e49ad87de0f4a2acc40d0a9e142a26ac6dd0df9045608a90b92d1a2c1208ac55915ba04544d681b309aa2bcc29190b9160a147452a811b024a5a4c7714a5589aa2bcc48bc493081a14422acd28f0ab2245c52a83b115f61354579848b0a6604544d681b30646490c43e875f0af611ac95a491787622bec48b84d515e620dc1d2810f073204544d681b30a46295408d8123024a4a2c582862b0646490c771887b0ad620d476f859508560734119826aa51f1354afd8af2a1ef0e94afd4b0788961882581c13309592a5e31685170d461a6487b91be89ab13545838a9715ba145c08a89ad0a7206cc1a086310af211bc581863d2d162c1231ec517221e4c04398881d0d4658da318c825104644bc84396370d461cc226aca9715ba145c08a89ad0a7218c43a6874f160a2c0c0d984d508de4a3a318c631160618f454b8add08de145c08a89ad0a7206cc2bc882522ee1354a41463d952e2b743188b0308de145c08a89ad0a7218f458281b3251e1352318c6d9152e2b7448b865123622bec9d58b050c622a5c56e89170db219448d88afb2756520e8508b04a36318bc2ed94830b361a348d886f8a75704544d685390d8a45a4b4b528fa33615e28f1c63523c52ba60368118952f2a5c28c8558952f4a3c5748115135a06cc54b83390e9a2c14b4d887f0ec21f8c52a528f95d204544d681b30a5a14e4583834108062a5c1b192f51de2221444591770ebe5a6c2bc8b0508d618ec9d5928a95d314b408a89ad0a7241bc5748b0706820d8c8204ae98a5a155408a89ad15d24a3c72380db152d4b1688c95b0a51f045407451279056449c9629161103a1a642f5928ead3714b49548afb105e0ec4b4687170c4e2c0c0418685086d5a661fd9496ad2f116c57456959b8a053c725568f8c8a492aa89c55b122954262ad806aa9f31d34888418f8a761b3c8c34115a1722c14a7c818f15ba18b408a88732d1a1c5a08ac18f15ba0454574916324222d7c579418f960a063c583811515d248ec579968d0d2d53e628e851915ba2bcc91dc10b106d282e085927e831f2c140c78b0310ef156c865418f90ee1c2c08a8ae90c4e156c03594f9065a0d7439d8a0b054e135443d88730f6620cc8b195b108de2b74201923b010a063c14082250c02215c579863f2a2649fa43bc51d0a3221dc56e54f98db2514a43bd4f915e5156685c8b0483d318c43a88722822b245c2ab8a97092242e458281e91606156458386d10dba13ac26d84d707965a3c56e887715e641f48489695022a21a40c588730392071c84395092292282ab4ad68d23295a3e2ab90b9160a07a45818559160e2a5c368848b15e614dc8c3888522ee13520f4c55703d2) (ReplayFast.packedGroup 6 0xde45f254cd84de1614b9c94ccadeb2f0416e8c20aa3f1b5432583432a3d568e617973319054a7e24486d7253d120e85c84831937014417a4721ae022fca241c7210b06161c1d9852d0b06161c39083b30aea326c4b496f50906507c30786190c0e49c4ad1868b2e3d120e2c18587094a0fd424183b2adeb2dc43a997371989120e30786170c0e120cb8e8690993715d430786072dea5cfc64d86f30d19326e39096f507ea129464d97410aea1ac435f86b70b0a5cf2b9fc5830b0e1c84b7a83f50766129464d97410aea1ac435f86b70b0a120cb9ec753197e13ac1c9970316a62d5a241c60f0c0e120ca7a86f30d1d5bd62ba96f524e15c7e10f86170c0e10ec062805299670f741ed8cb2ae2702c485954098b06161ca04570197ca169460256f5a83e1d4c39085750c1e18642c186070b0e0bd4028821f0766568e348842d04cd326e39097410aea160c2c28587009600e44ad83b316a620b43a94b5399363312390d41f2e7a0c6c5a9857505d2183c2c186070e42255456482f51502087c15f868f0ea22da4b8086c7247b568c169472185ea5bd4ba097132e865cfc2d28585159e15d43038b530c1e087c347973d06360ba4390971f16de145431586c5247a2a1aba1c60f0c0e15d45a9821f0d220124b9e84492df95d062c2858927c55cfe642858d18255cf630c8607283e0bd410f8264a99f0c7ca674c9b985e169464d56f58aea331437996f48e431c84b8f56f585ea1864303821b043e5bd4132573b884242cab7ac6bd2de95ce6484895b03c2233a5a9d41f16a55cde2c185852a652d4e5a987530a5e5c7e35e86f3095948f615f871e96c73314648858d18352d4e5a985850b12087c0fa85750c2e160c6628c91183630bc2c6927116c62b240f085a5247a28d464d89d52e3e502c8b751e7a83630125a9c5750d62183c30c85830c0e16146628c911836311c2c68b6716c619941538cab146a479c5a990d9185e0a642d284491935044e0899124aa9b186435f86072a9a0c5ab8dc6190d7e5c6ab9ac18303755cce1398c4692fb280419c897ca23b186435f85890b0e2804467832f1422447418c5731863a2c32b97c323063e296aa67c60f0c2e1afc3038a5b11d6533ab96c0cb0d255cae10b81f2ae53186430397278276099ab92c21304e15c8e103820b18152e8e5cc8ba106f22e8a628cc1f0b4a3142b90c42d0765324e64b856f19255c562c2858709960f4a579c20f284e506c0789713005e5c5460a8c13016e169457957158b1a06fc6438c85016e5102b89cc090b1a3092b80c5832e25474e316851d0e392c9635885bb0dfa1be42c1868b2e02275423586170d7a12048e981bb2df22c9429985392bde2d42592c5850b062d8c2718c010af6502c4128bf322ee16948ca8be5164a08440419714a47b05148da923cae3f160c066821f07da474ab8ec43b018a53d2919d23324855c6ea668316a837506c5f15719825e046c93d57178a2e2d72b8ac6190c0e099c15882b704e154cea998b68ae27145428c970316a15c4628c851d163d01f630b860700f92d5e28c8b56a8f30874a3c970f87fa10fab81c5890b0e5c0ab2ad6550b1d5c36160832105a15c2e0bf81baae13085c13857078b061614b82c04f009a17a23d3c2f30f4e073ab81c10f0b555c060d989d4adff14d45a856fd824a04ec93d56fb8cca311ab7ccc3317d62fa41bb8be6adef31c462e8379180d5bd609f84acadb71bec1fe88faacc71ac42c18585042e1bec61ac3fd0bd12fb66268c3506fa2fb2adac60d0c2a1a3a8e8c3f923a1539e78f90690ae241829d8c60529cd4b0e2b7856d20b91c7eb0c871ea49f13ac37b51ef863e1c728dfc5e50bce014a263c3cf007200cc2638921219621d656e8047007200cc02593b0898f131c48f83cf09c6493c48692c3121656d429d8039006a392c82a8875096e243c8df851722c6208c8f755b5879e011c01c803300961d449d8c48508c14b0e927890d098e247c1e78039006e00cc88887510dce1bbc48e882f0b6e19140c78911022a22242de86251066497eada8666a49f0f3c01c803524bd47be01c80332b6a15ca263c3cf007200d4263890f23de125c36e84e0a3df131c48791ef12420f3c271890d0d9e14ec245840d276147be1e780390066147e20696da898f0f3c01c8033098e242c28f853712422b7632e840308d1147e263890b0a320f3c01c803309c61184201846b08d215cc32e86591046493c49044c7879e00e40198461079e138c23584070a6a14dc48689210dc21244b7644078a3224f4b3143cf89c614cc85c891f080e243c28c851f12162a5c1e7865d15ba24821e7c4e32172247c203890f0a3e242c2998037002a005c88791ef10e6458c877890d0aaa131c1e78921251b466408a51ef8c5a14648f7871c927b44bc8bb91bf0d3a4b0a28fc5190a6600e40198403105a2474313851f08c611ac2b98829104a20cc89791770e2e1a7449e96f48a3f100c28c85330c0a197432c844b124204548cc888522ee4aa448883b12519101e85c891f0a66138c2a4840d0a9e243449086cf2762147c416891d0c4e461c3228889110a20ccb7a86050cb2112c21a8115076224442de8406adeb20b448e8039006e00cc231846b0cce16ec41785b52dea24429d8c047007200dc019804b1216147456e846308d612142b9921f1046))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcca17427184260a1c138407580b202c403a42898512517a03cc41f00f12d5e39e8c90960300bc1018764801b0244006877e95e75d0451a8c4f06fa30e2567cba5014e015c0a2936883c7080416e81e2920f041c8924725867627c22e6c5850b1209bc13d81f91849120e05480b5173d0c2635896630df1044e5b7814702922e52045c08b065a120c2c285890e4a0c244be85cd022607d451a804d03765ca4b7c411381160cb430786190e4a0c244be829f120a044c35f82ab288a0c62482c60f0c3200cc01b829e8b9b183c30c8585219a50b414b43098116044c4828725065a447485c84830c1e18642c2832f14b62c3419182eb18960c242e68296920b022c19686190d7e43a2392c113066e022a2dfc4eb0df90c262c18b0121722c34362862b0b0a045415082b1161616f4321866922325b3a155c339065e26ca089c5bf21720aac0898309140116fe155811317da2802155c585159e160c564808b090616fc39289050b7a2b4c155875115a90aae30786070e4a161456785831592120c04589050b7a2b4c348846b065a18640898a01052e433435882ab0636490c43e875f0dfa138c5798c3106e6241a579c48301161c9448286b10dfa138c2c18ac90b0a183c19686190226280414b90cd05560c6c921887d0ebe181c56785bd15a61a442358375120f2bcc2be490598b60dc4622472581160cb4307861917820a5c0898a008b7f022c19685850b1216fc0fc95a3140116fe241808b065a1ac43078619052e2f0437c41139212022c19686190d7e4dc419e83190226268a045c4830c0e16fc392890527e631c404581390e45022e2c1808b15922b5439289050b7e31442dd924310f620d4a8c81cd090631c49f986190c0e476a392c5bf01162424303831b0e4a313456a49058b7e31c404590810b7e120c35886f90b7e2d5c34485bb0b06022c56486c50c56093c51a82a1120a241c2418c8318ba306c61792431956081c0df887b10fe20d43b0858f07060f7c07880b70ece1ebc0f1826f064a0d822dfc58501162b3c2c18ac90b7e16ec5ea831b21722b54315924310f620cc61082a10d0e53345694c218c32181c2c1808b159242e456a85bf0b762f5418d924310f620d4a8c81cd2e4d2f562df808b17aa42042dd8585159e160c56486c52426073415582a10d0e2b4c321932a97ab022c30385150e522bcc56a45bf8b0a022c5678583159232ec2de8ad30ea22b542df8af301162424b8d808b15aa160c564862b0d8a1c5c43f876110fa1d7c35884830b0a2b3c37e84e30b7a2b4c54e831f18be427c1b082b1186516fe0458585159e160c5648cbb0b7a2b4c3a88ad50d62120c37e84e30636490c43e887f0ebe1d84579909f0b7e06a4127813f27f92bce4848c208b7f022c2c28acf0b062b2465d85bd15a61d4456a85bf0d165ca22dfc08b0b0a2b3c2c18ac90b7a2b4c35884830dfa138c18d924310fa1d7c43f8761213e06a42df860f0c0e161c34882a1146a48cc2548bd515e5427e30786070afa42fc1c14cbb811632ec840d0b915a932ee0458583159218ac36290810636490c43d88350b1e0e6430b8607027e04ec65d8b91087a10845555081811624246378c4d863e5c6c54e4c218a2a1464b818ac085571864303826481173084155808b17db0ac45abc483164b1ac42c185852db61be251ac5850b12084c0fa430985621d4a045c08b055642e418485830ea60a8418d82b1146a28f44f782eb24650aae045860f0c3216242c38c2124de0aac5ab909f06c62c9414c809b00412c962c285cc8557120c1558b250c1e308485c808b06361ac430b85830c0e16ec6288c4d0dfa138c3a9869108d62fb4540924310fa1d7c2be85150a324f0453d4bed989a0aac6108bed06ae06cc4c84c4d811631346104c8189521bf2626c60f0c321614b9490cd23f92fb60d4848317d92dbe5dd815b17312c9685c8a8d055742e404582ab164a0c945864b25a1722dbc628954d0ea61ac45b7848318420aac37e860f0c0e1a441fc86c7057e1864045831b0b06161c1758c4d164a490c43c87bd26524fd40e68c4f22020eca592c4830b062c041ab8b2498a3120c35886f896df16ecaa64b578c1e186414b8bc119011ed607c85390a324202155c08b299e120c1758c5d09060bac61885bb2172022c30c860f184249bc18d83090d621afc35b85830c0e16142c387530dfa198c34883f909d60e4c3da86c70556313c25283b32e0631640418b5704ce433462847b5890616145b78c510b9b4334b9442ab87c6083417582bf2cd61f841c080b505561ed43f585cd248656849fa554d8116533e175848318b64d26a0897289843308484fc32501153086184848306c2313417589ee97ab0fbc9a44bc18b0a16245d1c21703e9022e184909f18be022c2418c4b299e5c6a045d54d2ce62f0424185850b120d8c0a2818b02fe06545ea96f917d62e8c02d885f01523084045877f0f4a50b40e78c0eace7120c62586190c0e16142c482dd184243740fa554d89060bac62554cf806a00dcb7a509f8b06181ca67925111d6427c4b483212a9a2482a67d0b9299e2a3418e971b1619533e19194cea99b190c3344c23ace61a42543d0b916dd0c262c2858904de07e41848361184607842418c4d05d62a1a184c6bf212e16142c4826f03f2120ca668c1f18460d9c18481791842) (ReplayFast.packedGroup 6 0x1840cf4c198da20b0cb1e4bd787f62f5a605cc0b01bd30361c583ba98171e2c3fa83ba8907120c6288c098066017c8924bc1841a083c1048bc11861023e51a8b7c80fb01f4254808e97ab0f743b54bcb86f231925e1cc1d04a230625e0d41f18150a2605f8288811f01f4255808e975752fc3b24aa5806a4492047c08f00fa2eac5528cac97572eac2c3807d0b060fdc1d9808f0c2e181c21d8bd7178230fc2b68c4097832f0403e8bab07ee160c2c383b32822181c30b843b18122f0c0478bd718a210542c29417179645545ea8c0d06fa315a606c6f1196930265eb85830b0a07ecb91820503fe17a460695d118112f565e290b307b615b464b4bc3985e023a5d5c07d17aa2a945d58bc18b0e162401a80212876039404e927a975701f45ea83f30b06161c1d98aa50c3216245d5808517824944b7e932c9783023c2c2807d282e45546138bcb178a2a94617807d154a2f0404780a90b06161c1f983b3082a16142c494b30eea1da40fd8bc297572f54047807d154a1614a0b9155184e30bc5d5808f015e008c2c2807d07e6505c8aa8bc50b06161c1d98415154a162401980c10042014c02a81fb1899314605a80af16fd31365e587650ee601dc617cb8b0ada2e32613ccb3192a0fa464c4bcb81e603ac5e54bab975615b45d64c11806200bc6134bd5995a023a5e0c02500462dea5c2c0b7286d023e04780f5826204bca1a408f970a023c03e8b990b06161c5e083f7076600cc30b86070b1212ac07a92d1087503d62c38583178212a45fc83f7076610542c28aa50d0a11243788bd716f217a45f98be917ce07ec01883db01ea5c4a5e0c03317aa0fcc0608c1129ea2f02608caa518212f562548bf917ea12ac5ea4c119822186430382669823507c5e0c6b119012e160478c0700fa12a403e9271170a4dd45da4b858d621bea219d4f50df1023e03e85830b0e023c5c28bf307d60ecc20a843328122a942238bfd16f23004a46816917765c542af8bf88867160c2c383eb07660214307861717ea1194a058bf9178210cc5eac56b17f92f0630b8607095610ea5c2c07d0b06161c5c283f3154a0ecc20a8bc1185e2e1a5e0caa5019602145e0803924f52f0601c8907920e06ea5c2c07d010a2f02047c07d170a2f540474bc1825e04cc5e04bd598222f52625c17f01c930e635886fc982330442c1858707e60ecc20a8c2fa91a05149c84c11954a30e45bf811b01562a945bb8c2f16ea056ca31877f0f123042617c085185d30e65528085189a2ddc02d8c25189600f461c808c98972a94a048b8d0196312c137972516fa09ec5c1970b16ee309402d8b75189e4c9c5c74c4f89e612e43ca4c4d876a183c30b939102f611a2625caa5010a2ddc612805b012630e63bf878918222dd4617c03524f53096065816102b62e0cb858b749823033ca2784a917152f5e2c1858517e1023e2c185850b0e2fd41f98aa507662de420a802300ae029c03b948d0eea1dc40a2877b011e09bc5eb970917ca09d45f38bf18d1223ea5ebcc0517ae12a45fc4bd787ba00aca538be9283e2f8c10494f101ca2eea5eac617076a183c0428462978707d460c4bc18c2e160c303858708760ecc0259718974b198c2f44b858c2e0ed4307808508d6118a5abc62b0d8a44fa579ccc52df632aa552c5830b0e0fccb9049058696022a1e7c6c50c5659520c6cb1d15c203e44dd407d97aa01f40c683cf120a2a94093813d24f6065c0724aa5831a1732482c18d12090f3e35886bd006a00e426e41cf819e037a0c6c4eb00fb2bcc0c680e91786073c03e85ab024a048ca1a407d97aa502c64283cf184a06340748bc3039e322c30786170c32160c30385850aba01f492880331822509c5d28463037e2a943918b570b4a323c37a93ff189e1a2416e8c3924de482a5abc9470a322562552c04700662f54a058c85079e30940c680e91786183c30c86f30e7a1d3c3778c4f037650fc64780ed05ba2fc4241944080fb2f540c6855d281632141e78c2501d22f0c0e78c8b0b0a449403e8b570dea323c2d28aa519220b7c39e8c74954b2aec28b8aa496af06345ea855d189e2d5c0c680e917860f3c61282dd01da073c892807d17aa1574a058c850d62183c2c185890e8a2e140ec8c11284e06fc27786ef00a6323c0529440970b06340748bc3039e322c028804d226212140dd8c870ade2fc21e7c18d01d22f0c5ea86b10c1e18642c28589006e0f3c2ae9741178207e451a86f9224a1cf404f829a95e7063407489059786073c2e6c6bd0959073e09381ce879f16242c39703021e073e0998bd717e230bc0e7418d97aa185c30c83cf006a06040c68199032e44945f88c7500e204ec1b78c60879f2f0c2e683cf17ad17365ea8c21020e064c8928ba518ea00dc4828c250b9a2b3e16f88ba879f2f5435e86190d7e03dc567812f026206140c38c61062e31d417c8b03079e49ea567c14517e22b3c09d8c61039e322c2b68c8919221bcca144acf97e205140e78b8519162f542b78c87089a2b3a0e7c0cf027e04f46308b8500b250c43ba87710f4a1e4407f831d06f22bcc6278c25283e073c6084c338d1641b2617c147029e2f5c6108ba497ab2f546458c33191a50d40988c2e986732345ea8c8b025e30be2b18bf097ab129c6468c890ace2f52610c03328892fb62c285872db12f560998bf096df)) (q (ReplayFast.packedGroup 6 0x2534382851708023da48268dbb0b4a09e4a648666990700cc01c846108c61034640c55d18ef00e401a86dd09d6445263ac6050c16118a632c1e9115d25464b092a912a131860aa81671bd1317e01980351c7636ec0a7857898bb0d4c1a688ec98af0cfc1a0889098a3337420f8e30989b011c0dd4c438ad63c3a620c47b0c66194c2018435073201f489b4c3fa19a174c9f8425d8492097422ec45d08aa188261ec9a50a3a26c25d5c023175530ee0a380de987318943138ac6873f0e2c1eb839e98670f7c01380b701e21d92618c38b28f930be01180a70eb1309e24886dd242d3096050866106ae49b2611c6610dc60f442dc966503de450a610c53f036642b4b4d4c1d87f230ca605c0af2935302685c8752947b42e451e4bf98dba493a5f9c63504d2098c30a81cd18452fb65f68ef706e23b5a5f6c37d2cf901fe31f823700fe099a5f5c18b01c92f6607780de80e308f404f807097a71f648d6881d10fe13f45e3c5f10e392ef68b1908f21152ed6091812f1cad2ec602994f526d510ce066806f0865167631785db0b392ebe01a8052975b009c20e83df25092ea6302861504d52c165829352974305540b38ddc973f08a4b664b9d883e3e6a5cdc2c126612e6618f8b8786962e1a5cbc51d08de41825cac40326992e163678b84971f1b3c29d93c29717193cb794b87845243925c2c53b0e592e0e0f096ea97030afc4824b7fa30e2df687f962096f7423c843853f069a4c7a5bbc889106659225bac6d1063e57625b9c46b2c912d86322866896771b6c2e986f6954b1b148ca4a358802146c9254a2f8d46461a4e7c46f2775241e201843c920b15fc8ff485fa3724842420c6270e3920fe0b1815b1bd917366bf815f1a8d138672c8d751bc5120e07c81afa7de13e2089c63f04cd026e02b80a726ce5a02047c0370066187c309829e81170facb284055804600aca10403f86820ccc508403b80c200fc01d812f177500ee01f8061025e00ec5fa80ad00a900ee030803f025e022c1288be302462f4c06786bf0c3204ec18b8beb0c0e04f43948bfd007601f41cc858517ae479c6048b990226016c0478bf30716026c51a8be50e4206fc08a83212ac5026e5e981130b0616142c489d316c2067442f8720811f018401e8bed088e12bc9a08c00811700fc030812f17ce02ac02acc09173100fe030807d07321af401f80b100aa022c5818be68117022c02a941717da0184052807d0732160c2c28bd7011e28d404d8bbb17f230143908bf3096a2ceca0f941a81372f5c93881bb043e1ac430786190d160aec85c942b2b521d4a047c08b17ae015461c408b80aa00fc05880a7016601840528bf5175230f41388c29193a2f1c358860f0d7a186435f9735037631dc0c2817705be329426d874b063212cc54883350115015601f80b1014e02cc0528055175230f4019808f07de53d435886bf011e1adc2c283ef072612bc01f80b300aa02c461e80a7175209c46148bc718a60b74059806117ea029c5d4803d014a1ac40dd8145030605dc0718c772b7a2f643c3808b019e01643c9833501fd023e01f80a7016601545d4806117ea02c461e860f0c2e117c0c291b480ab01f402a803f0162029c5cf844918762ef42268c4309721fcc21084a71881015601f80a7014a0154047844900722fb4a058baf172a12bc01e81bb028a241c5cb80590f2a04cc2798bac811f28d40478bd70d621be403e83990c2e181c345921928ad023e0dd821f07f2026c345808e8137183c30b8619057650acb32408f976a00cca7a4055807e02c4053806117322f9c226844900c22f5c1388721180a2fcc0198bbb00fa0e6435886bd0b06161460084e109722ceca0d821923a1010603e83990b9900fe01f8b8700722dd40308b79007a01f41cc86bd0b0a161c099811b171a2ddc256940b07de44945c783d300aa13cc0af9634807f2dd4020803f014a01f41cc86170c0e023c25c84b5171e2e2c04d8b73015a02ac5c48b7f07f22f5c51a8b91094e2df42d2843d090a198ca30883f0b95023e03e838b16ea023c5c480ad16e630845bb80cf035e2e3c0af8ba0835f02b45b9809b80c22de4052949e811f01845bc807d07162dd401e804101362dcc0558b7f17ae2e4408d8b77019e309406f878b0fea0efc2d2808e813701845bc807d07162dd40528c2116ee033ca428ba080c3010403e80af0152120c030942516e62f5c1388b9116fa11245c3838b0b4a026c5ba8c2116ee033c0a381af077e119ca0c41af88922e1c25c844d171d026e057806101522dcc019944500c202bc24180a916e609c45be942517ae2e442248b870b4a00cc03e86b10d7a186435f85830b0a2ddc04d8b81062e045417c8b83032a51ec22684d7171e47440a68219139e16345bd409b954a0184057848301522dcc1388b7d284a2f5c5c88449170e169403e85830b0a093c5bd858d013606540d789ce81372ddc358860f0c321afc2c1858517060c640a58115139e065c04d874b120a28ba030c06118122e12030c483146a02a46048061174e01f42418bd7176209445cd858d008200fc5ce85a50b9221043d194ee974300f40208c0a80c301f42418bd7015230245d882511736163405283ed088e0184218868b1769018601c807d07321af40309715095901865d781a90b062e540a994f5174228d45ce82dd1336) (q (ReplayFast.packedGroup 6 0x26fc29f853d0a722ce24dfc9bf139a14d44e249bf8a7614dc4df505d8ad2159c82e53f588de2c2a682c027004a008c6824ef58da20b82775cef50b1a3baa9f9c01f058d4c562c683e326294fc654782bf14994fbe54e82bf14b54f0e14884450c414f06200851709f51c4e2f8869d0e2613da9dec6c706424bf29d0c53f2d35449e1a6853f01f2449a9cec0f72c8d4d7e9af92a2a6cb03a471745538aa64d929bac2c1063a0bf29b5c51d25fd4d9e237851d233715e48cd871ca5ab146c96a534da98a5b42430c339057e1c1424480db10c21f0c9835341926611bc4b1532f83e2085410b86f8a6573d640f852ff86761b4418f82c3116e53dc97cc87323dd11fe200847e83cf00440f34ce39c82107467152f189020ad404c92ef98ea1a4a96ec6c522d14b5618f92c4a5a318a4237965ea58b18b49d09210a56f17449f352ad81ce069a5becb7d031d4a8632490e499232ab46488ae4a4f70b0448252778a7614dc59b5271866a442c85492a2839708cc0e5526d80b203fa927c21f0436098a919c0a7285d488e01180b10ed5487601694f307b6488a844c33b21125a9290bc31726fa1afc96d520d82c2026a1dbc321076d322e645907ca4171d3422d51ff819e056c08051fd8b061b0a8f3c52b0a6e4a8253ec5370a561cc48b0881d14f900360ff800ca3b7060407451d986964be23cfc6d10dba13ac930849117f20ba42dd82e301a643ca295c53711161cc429b888b22c2476c29b888b236e5a6c395879f0a5617dc36d86412b061b3c36891d8a3b714dc445969b0f3e14ac32686d113f91e7e445887d0a6e146497f452b8f3e14ac44585370e6220c436791da8f3f14ac29b888b236e20c4566452b8a5607a238bc6ab05fd14ae29785150a6e222cb4d887d0f3e479c295873122c21a642f5871723b62b42295c537111614aa8f3c537111620c23cfc537111620c429b888b22c21454445887d0a6e17ac8f3879f0e61479e29b888b236e2b328edd1a7156947665598c23003946de32496d2a247448ca1995c8a35f08a418f8647054e189c95f87d710f659748c8c69f2d9d46261089578a30b521c02b9366a2db1204a0a4b4181c62d04a434107846e01ec083925c90cf0e0c90e8866990b0fec242475b805e1d6c642427d8452189c32382a70e3a21ec439887f0f6620cc8478761050209f4ad8953b06020d241c1837f015a080caba515b8e0a59ba8aac0330176525a88ed2772039446631392b7031d1a362ed868ca20317c427b50ff8db21bea874c21b05e9439618f833522162214853917720eb1c6c34f9074a17f17cc9c750bd86624e72856d14321b5427e19d913ca09b58e4a724fab86460c7c5264e57819e057407f4d15816207fc9068074973b34545ce8fab083a3e725cec4211739345668a8d13083634426e3c6512b3d36ee38595f08d771aec162823525b535fe2bf86c9057e21826bad69f2d9d33161fc91ae9977371c0b381551be132d607680dc996718b49624c3f987e4e5a656c3212dad3296367963c993b1b049de4c97804a4762318c5370c6118f629b863c98bb1b1462e49d78c4a275a611c5571845325638792ac992318ac9974c8f8d8e5c32155c33b0555323605e97349917152485e4c8988065b02643c54323110d0e1a19614981b0f5c6064071881e01c2642c1fd2961320e05494da89331264b0e451f8a9e147a62fc0a72d010d261a4957e98bb1c04b0f4bad8e0a4b524ebc6432321254636394fc918f55dcab845c3866e170a45bc33b2a3500060778000911f009ca34486b806e50fa292c5272a2914861fe822123e10ee620e80070eea01dc002800b17590ede8bb90a705824e3c2f982fc85ab540c8c24129a136073416a40d78d9e1772044c033007211842998c75011231dc2ae840d08c653943298659076e035c464893f0bee0d544358887110a480c8bb812912c20cac290412986aa04a41dc869f25ba00721dcc71112a246548b6892e8253147495a892e81af00e4019846118ee157495a8033007231d4044846118ee157420694e508c619041db80d7025214cc8cc8889110a45dc1dc90a71066524c07b81110a4a247c09287288a4b0d3444789310c521492447c72906360bfc4eb82c111711496466893108de56c21dcc6cd0c4e465495a949302225aac48541298112035c63b8039006611842ae840d08c6196449d818f110a45dc0948959232a4ad44964129811200e4019846118ee157420684630cb224ec0c788891066539446396bf025224b206bc03900661184299808918ee15741db840d29ca035c34c918711161d7c1dc86c711aa11bc28e8c5e87730ee495c88cc87734ae434f8699292603dc08892f1123d035e01c803308c231dc06b4129807200cc2308c770aba103463a843b01120edca728525006600d4ae68129026a0d9462e81b309c10ede4538039006610342318653115e063c44494e5112220ccb5f92b5114909e67238dc3029e3c7a0efce4702b6370a0eec1471c8d036607c92ef233d022663b803300720224499846101af4ad42ae4089990619644ad865312c61984467888f116e00cc01c8c7508de09e484e8943011214744b48c09236d022601c8037005200cc01a8e3b1ed241346dd80d701b2077c0ee83b7077202248ad42799906194c4b1862908de19644ad8661119e19040198039006e) (ReplayFast.packedGroup 6 0x163420d81d326f60e82b31ce551bbe35c476a8e952cc63b2aa25cf5708d63c0ca1080252cca1d9c6f78ddb1bca1ea42c6944aaccb4d3c3e68b031ada39447568ea52cc7056c2c68988acbf335c6788b0319d959563e68b02aca315bc69056499da233c4a5a8d70ac7b3c746c094b519fd58e62b78e14ac6b37646ef82cb1bc1412e0fd8faf209558b62b88ec4ac2b585473581671b95587e6cb8e7102b6382ab0ec52f0ea558560b0815b1bfd339ea43931919cd57e676281471c15473636c855523993ece2b885691f654dbe65d8db31dee053c717505da0ba4dba5c9cb9301362ee21fbc3f7011610faaf8c41d28ba0ee43ba85c7249957660158d46a9fb1ad437d504ba9fa412a8b7cd0b1a1b0de4686483fa2de1cf441f55d181da0ee2a12c033284957360528cd10066014a7d7c03700a53e6e7d783e31f3536961bc8da483c706fc0f155a38d6a1be269ec2751a7a05540a88d448b9b06cc2e6559f9d8a3e441bc8f84ab1f1d4c36c95bc989f057c6275583ab0602bc05b8d12ab0733bc0598ebaaaff450c85d53379ade33bc6ee93371d6948969128d6f014e33ba668ccd12b0655faa1fd43f1af5560e05980ad199155fe67c80a71af5334605780b701523342abcce671b06056c6f8408d8152015c0a7808caaeb3eecab1c5631f7950fe6308eec9b27053c0a98d92a81336f40a78e40a7ff12e43f940bb806602ec029483f907e50fa9adc3ab00a54cde0b3948ca63b35bc6ee81691d81489605780a91995448689094d2a2df09d4a1f516d8ada3eea12fc8cd1206097c4b450b79f7619be2b68fb48cdb19bc2f5866c9f933e1476283731f2d39267dd8cc38ade3ec265cc5192335241e48384848c37182430d843a996f0d7cb044c9f8542327a658c65b2b05329e1b08bec99473a1c78981471c81327e93c8c7986f60ddc76b4c6da5a248949084c69875e014a3bbc7772861319e0a4948698ab02ac0588cc89857055c0a78e489807020c2424bff86f63f0a5eac03117a92fee1bb8ede97ef031c2424bdb86f63f225e4c0cf266d2c0e16e82f289af18ccb3d441388262c0c2b3856909ae129c64f4b038826329c2b8856f1962129c65c441388262fdc6018bfb0ac2129c5ff4ad5a8124ffa26bc5690ac6328a209c6b90c36184420984d716060fac22f44d789ae2f242098bdb0e1a1c2c30d86110c121c243a986910bce2b544df845f22da434256acbc90e121c2c3a9861109ae104c5ed86090d22179c56a8cb10ad632e430d86111856014c05e846498571c2c30e86110e1e00cc023926f03760d8409092ac97b71c2c357861b0c221c243a986870dfa2164019846488272f2430d861108be104c01c870b0e121d4c6338c2a97932b545e48cc30aca129c65b44d789ae2b5462a813117b5315626b8139263a13ac63444d798aa55d435c86af2dda1c2c38484d70ea6319c27690b707d62c0a633c0c9056e014a26bc0e509ae1ae435796ed0e16184430487090ea61a442f394fa89af1c2c30886090e12135c348875298ab319c56a8bc9026e46d462a4c6795aa2f2435c86af2dda04dc0dc8c6700a6135c27686f689af1ae435783fd07e2135a633c31b0c3a18249ad8c5586361874304826898571c2c30886090e121d4c377869097b731b42b08c6a979333042b08cc295ab558caa6817717b605f40c18c79194e1c34385861b0e1245bcabc8bc905f2319c1978ad51582146409c8ca29793329cabc8bc90e1a1c2c35c870f153a509c16f82db2c5a30ac2948c54aaf31c3438785372af22a4c1a88a06aaf30d1c1a589f6aaef2be41978ac0aaeb1abc8e65571a9221192ab1d4912a9b186c3088464aa371c2c386855c97f7300c2b28bfa8f0754343c18c0caa2b3b4c76083771dc9540e03d80209eaf00bc0158d6c9e9b3d34a81820d03fe3d5aa81cf4d1e96080c7c14f4d8402083c1058f4ca9fb080c1078ea0a0973ab41008ed4899f133c0745047841e563a69ecdcd1cb2053c6b0427584ea05840a5815d1a8d09d62708149028e353a006c275001920fe2e6883f028e05346ac45cd9a7a20fc2e64d3d9aba37240b48e629a7334f48238d41083634e2823c41d083e412a69ed0471a7a108483054f38e9a454aa6dc20704163cb2a67c3df07714b7e28b92de908f1c1c1148647108e56c2a66c3a50041532629b96a50da235fc44240d98a72145c20080d895f71d3c57d54c5880a444aa5fc6c71015306607c8c18a963032cb4c44f98912150c27c51c58b064712a4fc51729654b3696691488d4f1c1423784010cd6214c89786a71091526e367853b0e61474601991d0a8fb0fcc836547b8d8212b21dec6170c1e118a136c26d0f060ef2a34c0c100665a623fbc7f70ef1467e38095f88fb70ccc8cf80f90fb5035e160831d0d8e035aa2fd5b30af1219e198831d10cd511632d9538907f052441f543f9abe394c0a78dcaa8371984a0d543b80360b1aa1bc1c703e94fce1c993f307a550ae16082c314952ac636886cd0d9e2ac2a14ca4105862932a13caef0a6a2be2a12c0bf00a550867488d6b1bb2393c16e829c842f00dc10b8052a837028494154198cd6445c8864ff39fe65a6aa0bc5bb17f150563058605006600e423454098a6e14ec53553ff94f614d4538536fa6de418a426c6d71099480636e91cc9d1f39c474386651d1d2ce60509200937f)))) (q (q (ReplayFast.packedGroup 6 0x40422e0c1c7064a0b1a0e8c0f103a211543d38e3e88ab081c07883791c4200b48068d291ffe02bc22a41d1840e03c4092832503a238ec7188e3f19be37e41f18421015e00bc85941d1aac203c40e88e851a763db40a380cf28620b748ef80dc83a300b410380f10f0a02bc2e081d1055e1eaa2e0c07d1942115621087a883a31c2c36187cf028a02bc01680f10e160dcc22a873d058e06f42e081150f9a00b416e81d11586520c566478581e234d46748d0929de051c06782dd0f0a1e823e7c3730e160d7c22ad3f308a91f367348f6917923daa3d5c70b04de0ab402995cd002e0744614923088ab03c47b28d2f20520b740df80af2881074e37784a90b3e017c008874d09de048c09d825503a60de479b41d383a60314b3280f10f4e2f2c12c8247018a599422a47a7840e40447b682cb0f4d1156041870b0f9a188422a90830e7a1eaa3e6c7390f5511561ff87cd08aa555cae08da5029e0de40788c63201a3d7c61e884703a11f360548da508ab11543d5c379201a158c80747a9804a16341f1940483a70de4710405f894e004437386f30dde1c2c02f84a109520bcc3d48cfb03a51ea61448ecc83a712a4008805f03a60a246f441d389521c2c37786e709420bcc68284ef005a03b43d481d28f4f0b743d341d383a60a2474d47a9806e084ca128cc52b9a35ec7868efb1e0633e43d1c76900ae1dd4a3641d38512074c7884289972a30720e9cf0d1df63c0c67c8ea70b1a10843f3410581160e3c981405f8de613bc37780c504a2412cb3284a9024604ec12a8de91e223a6c77d858d1d9a397c0678ea7037e3b7c08280ed05ba0b2c02f87ab0f42074a12ac083183904167538e5f1dbe35ec16e80cf0596056ca264011894e1d3437386f309de13ac377870b094212a4179801104aa02fca12966503f604141448ced2c720f7c05b80eb07725942144c0b701e20a2467080f1016e11ac7198df719ba38d46288b03005e0f9c5d581251b9d0a2607880b71a6e15bc3d1828906e64092082c0bf2cca50940fd813b020a58e405b802d01d633b401383df0ade1d9c7988fed0f523d52082cbb501e250940fd80bf2cca02dc0168105004e0f7c2b7846f111e4a141c494b706f2401a082c02d01e259945808ceb004a0b2c3e787cd02090956008870b05e609544108bc30ade340e79882091fd92f0e103820f0ade3d22410c8212c72341405b846b005a03ac67683df077201146818d211a461f742c695650741208668280b701e22f0c4108ce187be0ee42b78ce09043354466e8e351c6600ac4104bc381e202dc5e18d3787be334e1dc8d36999f054c0a8814f199e1cf46694d3786e615a42b78d310e7a34fa5e1c02d01e202dc5e181251ad61da43ba846f0ade34dca598db49ad70f9c1bc9002978715bc3d1d0491a6e1e8c7414821a08e1dd4a5a47a387ce52a212ac0110e160bcc3318123018a0954b3287a303f62f0c87c80530d86550400b82c68f47031441087a30ade3cc23d1d639004a599405b802d01d633b41ef87650f4615bc7aa94ef1fd933b62b78fd690430954410856f06f23ce2675c3791e69208612a80c510422ed62b783791c452c0e1bc8e1e904300940789665016e00b441082cb160252bc3c5856f1cee3d84a9a80cf05ba32d2580c56f2001208601680f12cca1f3c3e68b0306f215bc7b047cf816e11cc3b5410581e22c0c1bc8f5c80231c2c179859f08d6041405f904b2cca004421b87cf1da233c476a8e951d96107c2c68b230a325b7458c47cf8b3e1f3c07682f128411f3e682846b1e06167c3e78b0108ea208466b83b91bc92c066758e9901660ee2410c02d08d63c0c165847510421d9c02287690f5e1f743ba8bb51db604945804bb58772106c67683a119fe16f499f4b0199ea527472d47cfa84211d43e74011817e11ac781813b00223b4476a8e951d423b2c2c6841b0fcf0e843f687a98f5253ba008c7e701da00423f3c46b1e0637ac6f7963526f5004602f812308d63c0c5809635005a1f9c74e8e991d22393c013841b05ba033c23a937f00224a123f3c05f08d63c0c1658bb51dce3a8c7718edb019e0b740df858d08361eac3f383a0960311ac78184750f9e37bc6ec8ddb1bca00940df8b010b1a1e8c0e947cf805a1f3c74c8e91295e59523e7c02d08d63c0c012934f008a1f343ee8b031d5a3aa46b98ea4820b1c2c1798d6b0f9e041467dc207041e3a7a179d42d043257d4a51410599a2167c3e782f305e20412668c02d2bb11f3e2358f031da233c476a96491d2a3b2c20f87750b1a4932179cd0508d6334478180450ed21f743ba963d10420bcc3e783b919d5208667d83b91df91f3e6b982f399ea52d46bb41059a0a11ac6688f030e16508472a802d01da512c3b3876904261f3c410877528260bccb1e86c305b650dc0e385a3020a17247758e969cab11ac21b8ed119e23b5474a8e551d95512e07687670f9e597c58183b91d49508623584371bd6335c6f78dd91bca395620f858d14c135ae09180c504a20954ae0904b0b3e5994a2596351ad639546b88ec71daa3a54765815b0b1a3d5e19189d29ad73d5c2358f0301da35ac0569421004a0b2c0228ee71dc63b6c3ee8d738b1a106c1d04d6b9ad60b2c6b9544b8b3e512cb315665806e084c029544b8b3e11ac7818475289603b46f58def26f737646ed8de5037e) (ReplayFast.packedGroup 6 0x4c400247b588de29345338a5f13060ccc3da4bcb88de27ca3e6c55b0f992b767068fc105be3d423e6c7cd0cc600140dc84eb09de1b9c8a7945303062b7437795612b524e5c32e8bcb026a020c9a88bdba8ae11925e5c0050262098a5e4c60b2b012b7638593f303562b74a2b47cd8dce001427784eb0dde06e438596652ac256aca29818327e606ac56e8c1c893f127c3e64bc3854e219a5dac02122a20e5a581d5b30cd520fe41f8fcd06de3f0a580c62727762c02002c4eb01ce0012580c6c72d9d220618694708fe3528c9a587f08f470854a1b47858f461e1241fc37306f23fd2410c151029e36b23f3c7e70296051c6ff47e79cd605446e547cfab063ac47498cef1bba3adc77c82072ba11f361d083b28f573bb4766836b1dbd1e9e3858325028650d42e040078842001a3d1c0b52b051e16ac180b9016233e22e0c30d0d85167e201846289c3340c103820f1e910f7e16d82df1d41017e69e805e8773145c28e89ca8743161cab941d183a23f0c1bd8f7a8513071c01042759d762fec76642559aaa318471441ab8cba1194048c46108160f4a046d3730cbe4a0a02fc4e104ea35740b38dc88023372c0a68e068017051c0a881531cfd001602f84a90fce0012003c0070f9a5cea002c6ef0de6004425480050122198c02f800b011a0952048c20d040a082c2cf408d8de61bbc331808d03560f7c1f1828928ae03041be8d231c3202446d0428986fa3f920d5c1ab06fa38420d5c6630742515c060837d1a3a3664048c14f054e026a046c663051202441dc9457018217041be8d4b005602342538e1503564ce22e0c37d19b50ee61be8e190cca384a048c0270cc600b407583b928ae0304048973b011a0df42538d9c812303ac01687690efe333c1be82a7012233321dcc0eb005a1704b9d83b906fa129c7f045c186fa347c3328d228513198c14485c11c2238d407886651c62515c0608d51005602322e0c663005a03ac1d09457018202341be8d9887430df47ea86651fb10a261be8d1c84ab198c02f84a9000a002c00886f30dde437c14482551e063c1c1f18449088e37bc67f8d811e4205a499c84a71e39095637786f300be12a400286630016004486f82890dce1c2c2e08255177637bc3328de928ae01340608d4700ae128425386c31bd61084a3687750fca0e842c5858d2696376212ad0df0cc61e1407682551d9a129ca2b8ed1018235c499c8d9f02ce1cf47644785805a198c1dc973b0f0a515c060808d094e35f23c2c4a71e19170614480270cc633c467f8cd70cca00b40768cf90ed2515c3bf80c11992518c672812506ee33ca144c66319ea37947808ecb005a03b43328efb28ae03046bb8057011a3c1c2238eff2a924da2046c0570046483a005c0a5016a02e405580b1199233d466b8cf928ae1054226844919fa4ffc67b40058952017c2538b95094e12a402f80110de613bc37786630f0a00146858eb11ef237f47c18f7f004600b407583e328ca1eac3b240058cc613bc008805f0f0a129c25486f30dde0a2400294570182002c07887a3024a02343d384470b820f8c68b8fb91b2a30ac99c408d81e2023466c8e051c023524011946500561d92046c0f1005a170401387590eca1dec6869465011a36423d1c83f0f9e1e8c3d3844710420f8c68b8fb926723652410cd111f3a39b45e48f9e8f9f33647028e01267235223d1c02d0f46009c3ac87650ef6339c6c8946519951e8e0168d111cda363ca31877b185d002e6778eb71bba3b0c75f8cd11ade008c07683e30f4500165ce882101e21f3c0028881024a17040138007250a1dd400580771a1900163e7802d000a33647018e092be238023e7c7cf1f3522060788b9d1102009c00392850eea002c58080771a252c060788cd2910334445d58e6c904333bc75b8ddd1e06574475d47e78a5a2e523d5c2090f551f363ba93768f571f9c79347a78f4e3e841eb8fa48f4f0f8c1ee8f988f0b0294242958285131f9c3d5405f80221b9c37984ef09d61bbc331813d094212a409d805f0f9a1e9c144878517fd1e9e3318f7f0ade1e9a3e6c6ef09d613bc37986e7002204f425084a90276017c1be87cc8fe3162436147cd8dde13ac27786f30dce004409e84a1095204ec02f86630f9a0de43c28f8a8fcf4fa47a647cf87be0f9c7d047cd86f251fa3d5c207041e3caa2e0c3791f11017e33190df00be09543c28ecc80bf198c2e0805f0f0a2fea2e0c70b0cc637745f38ebf005a03b436185c11d863adc1f18027083611d4022888f250a1ea43ee8eb907123a4c1d083d30386162c32b93dc8f4f3dec3c2c0c71805170675d88811805167e7a693e91e650bce0e194a2851319945ed42559d62199476a41d186f20df47c5405f8cca559a008c6e70de61bbc008805f05e6074412a84a9094e0a247098fe51faa3cbc68f8fe1005a03ac1f18209015e5cea12ac6ef09de1b9c3a682f30de61c2c06296650952167c091813b04aa39cc7098fc31fca3d4c7ea8f2f028e16342e095c118a6091c12c94ef0f420a343f894611fb517067ab898885e71c2c25484a105e5074625381d083a70f8c98b94ee83a3017c008874d0dce13bc27586ef094212a40e9828903a11156a1d811883a334142cf80f103a237cc7a18d071e7e3d1c01680af07c6083ca32876483a31c2c0e8821328261b0c2e0845506f2)) (q (ReplayFast.packedGroup 6 0x125caf74d718c4e446c4204d6b8c4e4592690cda91a4239140a78dc09ac7189ca658840902b205438e4277a16a09cc13b8d869abf4aac38e426d87b209b26aecd5d1abe05740b08d5a9abf35a40b38dd69abb36cc717815b1d0134a6b0a8d289aab0304a2b4d5387160f5c1df4d519aa235e46f3815b1cb935466798d63029e3742679c149028e354a605c773181530ee0678c3a973f0a9c5cf4ce799ce33ccb4a4d4da082391c0b38dc28d771afc35d4c21868230826a5c0b3299d35263228d749a8f14b4b3b4d439a9a551a03cc0b300f1332e1098cca98330d1c60c4d41a8564fba69fc519224d34f632a92f0987703ac61d4c3187ae30c20fec1fd267d1a9618f86a49a7707f49a145e38bc6075a69bc647257d10ce1fc8432975702bc5d5471f8d8e1c7a69acf971ce205947de4d2f882a10fa694cd8d1a9205746af4d239d5e37ec0a78d86974357945d08d4902a235ba690c15302ae355a01fc33d007d347e0c98bec9a3b3e5c70582db1f09062e0c58bed97da3f2268dc55708c11e9e3d383609a2f18fc5e4843c9a27016c8ff4d118ac63b12680cd83291a3402686d27716b910fe21f8dc2922f245c2ae4d0b8cc25834a724d099c96350c746906f1b8a4e0c8314d07815202d46c84d05a3ba14ecb7f4d03a21a445c5b04cffaaca107c2108fd48c0b1814306829699fb0abc156805299f703c40758e148e5b0424088855c89831b3c3969145098133e6a3882c703920992437c30d06c50f3689694928513103c43741d783ae4de2032c03900ca0f341444cdd99f233740a681531ba533e67308deb02be3c6a3a0c7411cce37c40af8f2299ef03048cb47418e82051c0a68e4a99eb04ec1834cf382ae054c6ad4cf1815a02e46cb4cef87ba488a673cdf11e4605a46c14ce3a78601a265bcce31c6d0316062800500d52c9631394cb2d9d2206440931c8f9f1f3c91248819b26550c70347419bae054c746473fa4524c3a184c6d9196d0046008954a818b031409180c5000a198c39f86f518aa1d044408ce70c0e1864b838b25061251e41334ce7800a031439f866318aa22040c984ef09421b6438586c3061a339c092826311f6088436f8053055e0d7a673c21d2695220606284a109521b6438591fd11024af239fc6d90df2049439f426ba83e09aa39fd24f05e90e46045839108c5170639f85c099cb02a40578cd499bf147428b8a2a9993108468c4ca3a8123c4a62ac6d92c1130d620194e48eb71d6c7df49798c86191c4bc40c5818a020c062852d09522e523e7c0b518a91ed631f82688eb73d3c2d28fa6890706fc3ad400d8156003213acd811cca056c6f740c5894e0312122c2eb29c503162a7800509de091413a8483028612843318bf70db21c2c0628cef0dea407c63c8fba890709d46738005292206ec06580c301d212a469c8dc303be10fea468d4084eb339c2778245000a3f7413a814309421b64002870b0cc610fc062c0c509062ec491f80490dbe339492c443f81d2198c5fb83b9136e095c8aa927918f210fa13ac245000a339c36c96090e824c9c13a44739262145c4a54275800a3f741dc86d90e1652440dd804d0196030c61a80e909521284361847304ea48fc3d3d3eb058e072414c42759a7209d415387859436146450a4483818a43e40248bb088e736f4743815b1c81077e0ef8e8a860f327cacf425d818a2ec212bccdf1d1e051c651843f0cca3932122c005027e0974331813b026213bc83684a109521b6409f870b2a12582432e87a704ae091212ec25d089a110c22386d9000a198cb0484a109521974a2b8047009a1c2cb7e86c3060e51ac37c8c2f27d64af4b87425d8db2001412e8cf12925097612e800520c242e4002813119ce0974074848284bb339c0748005026204ec23990b904b911ce6778f1f08e61bd47f78fbb1a823a2c723820b2951097600284a92a7e04ec09884a119ce03a41dc89b70ade001460386d90e161b0c36c80052c120c1c15e870b19be1bd422c8ef919921e1418d825d0f6a1f3c1548d011dae34e4a014cf18b56184c434874502760c1ca388bc899df41847dd866520e126deabc89b71ad2053c6eb4ceda91a365a675d6af1f7d33a61538280986b198c2c28583186a2bca4dbc149028e356a241cca307730ee44dd8519136d09d66cb8d191c164e0c73840bf817e2ec20eec1dd2d6909161228275164a00cc05f94f488a31224241443fabf239c20eec1dd1d150916122824f0c424af4228835f23aa0ab4142843f0df1339e002950899cb014c2f48017058e47f2670c5d900a5337e7928ec499bb3a240a38e4499b714649624cd98afe1b149548705253d335e6f581671af9334e75a815d1ca5185e2498558886b181c30b843499a30dc47594bb58c0e185c21e4405880a53345da45ef846617ba667c46f149933366798cef06ee33c2665c28505753326018802d1bcd318eaca88c706ea3f42008c01102a6051c7374c6184ae469241fc22128490ef61be8d1a84eb502c1de41d183a209d23d5c83f0f55314e4ce85bd133509ae303861904d5314630591c8987b1814b024c2f84924b0221dc63f087530a61558993066a268a5fdd46f02311f3632f8298800b00143778bfb0f9a1c2c25084a9025e30a2615c46f14cd30a69f394350dce06ec8da86c3009a4d2c1314c0394ce2ffe28c8a5e97f7) (q (ReplayFast.packedGroup 6 0x12b4074870d122e10343d4950104660d94087812323820e8c1d48d9d04c60764870804d03f6493c8cb87cf17fe3b846f08ed91dba0f7c0004bff8ada50f47fb47f9a07a15b477b450782de1fe4634840d0c6a194c857870d0f5208cc08785072a020d9409184ad07460ea46ce826303b2493c5ff4c6982de15443fc4bff97fe310e621836d06d63ac2621cf7706ee3ad2620c56d06de40f260bd2c31e3215ac7894bff8ada0dec1bc8f7c8ff305bca8b872d8466135a147c28f18863c5a26bc70d2301109e3fc84d68813157c2b185611e150a3e2b6856f20b505be0b7828f0ea633ec80f428f82de0a3c20490151dc6159c213901a88130a3c20489bf021218d435d9096881305bc1478409084f109c2ae4409881241ba213c70f046a18d435d921703264ac2204d0671e3615c41bd905f0d163eda0b7c28f084e318c3a9816f0a3214742049711161e14ec3678cdf0aba562c9c68aa118060cfcaea82eb057e18ce3638479a5ce221a213c28f02de109c3fc84d7064618cc21d442782de0c8c213843b8a3a2ffa213c43b0ea505be147816f166e145c58a8c41194905be60b828f084e2d740b7875316b2135c322818f0aba2224419872d2b16050c51582a708f2592c12895bb163905be213828f0c6a08d45ae86cf182e1c3c35d87a9242e4c1407b872d02120cb44e587310366222c78b879d0ad605bc78784b508823c12213cc17051e145c21387531a0e31a45984d07884e1d4c2448517182e0a3c41d86cf09ae15746528de70e5a562c8c3937d1436300c443914315520cfc90194c9245a2c8c0f091030cb22ca2652cc170ea631a626b86338e5a573a23cc66f1d89109e2448517051e109c23c8c41166111e628b8c17051e135c2ae8c412b16286c19f847889af3c8c2b6906a884f145c14784d7084e2cc226bcc17051e10ec26b832d0682438c1dc44d7891211e6295881d0c6a08d438792170f5203dc1ff84fe88770a3c213d10701061a2c15b82b926b610da204c6330e1e11ec26b94d708120e9411f8020851f109c21d828f15ee2c345768479202a3b8c80f85710ea64034345847b1f1a2b841ba847fa42220742954479884e0a3c57b8aed161a10ec67d87532b862b84908881d23f214aa147c427182e10ec23c8c6b202a3b8c80d85710aba407c8068443089a1d4c3458685088e304c6d3847b1f1a341c80e90071716083423f828f16a911fe6348e23096a00045a4932508fe2c52634c19906ea3fe260bd277194a2d2223cc479063a29e223cc31d14de0c745468489063a0cd429591e7103a03dc90881430106299a21dc427182e2bdc5868aed0a2e14ec570843b18c6570c3a9443b961a1b3c2448083028603dc91b88512b861d4c5848645230e221489784ff0be20ffc21d846b08fa11e43358053249e31e260bcc69182e35d62af85631dc1305e634842718c61d4c60b8b370a2e570c58a4c1799be157460b8b5d066a1b3c3988885214e29e41608b9b05fa28ac11282b129fe58cc31a808104ca43748708053075e202260bc83b0a2e122460b95c31661305e19a86cf0e62221cae18a6705822e6c48287851646305ca7f4d0d9dc215ac76f4cdf9dca15b480b4ca58a6a3432634c42714b60c7453c831d151a145c19a831d1806020c0a180f7240e329252dc31d14dd1fe62af85631e31109e6348cdf084e31ac80a8ee3203e159c2b887532036403422386850d16110c5c58f8d18260454147c37506fa44747fc8fc5051e14a2213ccdf0646109c528471586762a4a213cc6919be33ec3a9832314b60c8c9ca8a4f06461b3c2448697254a1b1438a87f914a64e644048a4d073228d420084270c9a01cca7f89e299f73c7c834836f0ae2159c820906120de111c2ae9053032606640cd8e47096a35d266fcc69063e407c80a8ee30ea615c42b3900d20361a2c2ae8447089a3e348038da706ea3fe40c981991cee510c7114c698a3231a45728cdf15f214ec67d8c630ea64e64578924310e6421cb528a9299f70c8c5284c698a3a14646348b1f063e318c3a9939916a2490c53d8873211e5144ae28a2c98d30c7c6318753063e14646348a6b0d8e4bf45564c69866a0c7c28e85190a76035c8bc8c03110a4e648bb924314e5318e80c856d1dd1305e40485e3010231a2609c6751bdd1ea631a9146880b01f43d4888f182501fe03f84048dc71b8c9ec48c7918e318c7684b8980fa108420d8b88840f305c62c820700fa2ff45c68cfb1a9632826f7c67f0c4137a671c8e4d0b4a37ea6e9c16102ce374a66fcad90a3a2bda3c2ccdf0f09379e6f38b2d02ab146458d415182aa05440a78dae82ab38ac0aa8d569bcf145c28e8b589bcb194c2344dd9889e4d8a6ebc07d07c60f5c64c4dd186660edc3f096c49b9f46b4a634dcb806600e42304db58d9a4a826d6c1b306823bca6d4d05327123dca6d2d14308c90ad60d98d7a85670acc15a80529b43469c08a4d9d856e475a53ec51914f936661ad87469b2b2bd451492391579364e19a833f12dd25f619e897c8e271c74389871a978f1c0c36692892331025604a92e894fb589c19a853714fa5a8c44284f722ee2f1a6c7d1090dde360631995da9afb0cc4b2e4d7b85d642226bcc88514f935de29b85190ae52d4e5a9894e98bf52cc99e8c5e817f00cc05f4d759b86391c74593251e3d0f3629183cc9ae7) (ReplayFast.packedGroup 6 0x10d402084eb0d6e1bcc9fe813b171242e43f8c753018a2cb449785192e062c6a35bc6070c1e2e9c348813f00fa0e6421a86b10b061be45798cbf0d6e04ec5c487f116412e9e09f80410dde231e65f8c070ade32aa3f8c07d244e306a35ec1b5118d010635e804084e32e9c1388c108d7b04fc09e943484d704f413546b780fa0e6435886bd0d6e160c10d87f0988f311c1bd8c7097cf01845f380b116f12e9e018802b174d25de9098976999b19848264be58096011c2424bbb979627f21dec3bd19991d9e1f494f08e432f945dd803b00fa009c5e287670f5e1c840fe4bbf977e2fa40768bba977f03ac0788bbe99a7546c6694e938e1a435a6eecc3d04c6314488181d899a745fc2ae47e78fce334c6ee4e918ca61884349c4430d253a3e80f90190ad6404a6fecdfd20793a3627580c49d171874134445d987a31442314439887212acae442918522117270ed20117f2309c1f88bae89b71244a2d94ab09b537d61018bd495bb37d456e8e1d05ba3d6a744ce891f6109de13b8f971e9e09ec6cb4e899f4e365c7d187831ce11836306922a89bb137404584ac9beb2b7416d82d91be916fe36e85be838b0714ad24e778b5a5caa72ec5711db119969908e771cb9172ea08824a84c3172c2e48f410cca3ca2126c24d04c21882743c5651d793386670953689db13b40294e858ba242c2741c33b0da248144894ce18bae3382392c3350e4939f610a90729cef159c2b28ede9ce70d6c8984e6f87da5362736c55b2b1e4b4a734c2a72a9d395636a864b1ca9045e2a8840d275a194c08b8de50d7a4f3c3104e678c02215a42fc53508de217a732c46f1605398e853937496072c0c2bc4e61865e0bacaad4e5f85860b8272ed00f0ae23b926e7c34b1b9e59722e4c58d0b912eb6244853517591a3625a85728bc318bc34645d98bb21bf21d7c5e1075e4f9a6f2c03300723792204c4890811396e00f83d29cb30cfc19d89f69cab078419b82bf05d65472729c6d71701393e32d94ea978f16045e34e4dace256c2665cccb044255825ffc23917fd392e8fc92089c7f1b4cb5943c78cb20f1c2eb94ea83db07b42ec953699d308a41988ce897a71964441c6db1a6d1c9619f87248e2f589c19a8bd31106439c38b4e3b8b764f9a71bc65b03de16e204ac65b012938d619891ae9c672154a9d47178e2e55aa718c2eb2d8509f6198827c9c431964a9b4e1f903a21f41934173892a05ca08bc11727a64f4270cd0191c4e12cc8104e15aa0e565cb544e13833658aa708c2c32cae3bd2706c6c7233d38263228b009c0f1b5c16188629c0b19541589520810f4764854808697bf2f7ca8a4df9838e4cba18cc6c10631372645b82eb26b933e6848964c829733e40a58ef297bf37e47e3837d1f1d2f366688e5902d637220a3cbdf028e2f32701c0a7053905260a4948c9bcf33940538d829ba72dbc3b24319a3ee0c626b2cc9b28d612126abcd571b5e38ac0ad8e7c9aaf374c6b2815d1aad2b2e565831f064626026acd5531f2a0dbc75f4cd79bce335a0b0c1611b6205746ac4e01a38e08c49fd4de7a0ba379a66bd05d1e311a0e02c805b19a90a0e22286830cf20a0a0b0c1611b6102460488cd729d10246329846529d2174c0484cf9829633e26d8cdb11cfe056c716400388be000c2304dff88f6194ca4094069bfb40dc2b590409bf73f3ca978eef06fa3e4a6fcc37b06f23e026fbc7290ea5052e0a5800b1baa05646e64c85819a1a246424df3987a53826f7c60d0c2a1a426f3cf230aca3c4a668c15f02ca378a621cc431db233447634de1adc23e441b78f96877b45bc1bd83bc9aeb1a2c3a94d0da0420dec7de414b8296051c7164d07814e340668993c528c517be386840d0bde1ea265ac2db1969335e1f8846082a3054466b95c6960f0fec5fb442b88562c1a2cac62b0d8a1652181c6c705820c0a67dd0691c8e12d48294cf99cc605746f64cdfa72a509a359c6b30959021e1a58086997718fc6289167087a310611b823329991f3e62087ce994b33e43614c639066592a60bcc1718c531a633091c68dcb1b943614b7796ee5a6a631c01d258e277260bc01d068e318a54ecc17153a15ac2b68eec98c70d4c4d74c419882159c2af8ef0988340e42b18eee982f2a74818856f1ddd2ffe0f78298953b40e481985711de113fe9d394070d210006020800088131914b0884fe851f0a3c2044a5b8912479a284c70724f510462088508800341fc00047f986662a723e7cef3207615b481f416fae0a3212000c16f20ee00043a983a302de154400087530f9e05bc3868a5b063e0c8c3fc94391e3d1fe63e783a3084e113428e8fab2342020c1b287f9188203a465d8d0094b71d4c3e78a5b1e3e06cc5654a5b8ea6109c1d184470f9e03a452d4acb93620c744c74a5b95963c2452d8aec95970d8c62047cf98c6407a213cc1729cd0e8e21383a28e5b07542ce4509a02a3b8c2b8900c8813102428485670ad24162204cf151e361594786428f88120a3a208cd0d0ada15bc805400182de41dc000816f0f9e1cb420848c784124c523e7c0010aa205ba284d05f0ae2419a1d1cf1f20d2159c8374001800205bc5658493095a141c38685090f52540411983650246043c1d183a91b3a231c131924f03b1141e24983df922e1432000c5071aea337c0b785510a0e35d466f816f0926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c3e36e8b6295af07346474a9f85820c7419a864505d622dc9a68e830fbe5aea52ecd8906f2362a4dac57310522094419912f220256c20a9c3530da21b1c15f832305d6054c38c85eb08f2442a0a9c3530da221e4439887f2406421c3b0930725ea054c3f1492785d60c8c363845306fe17ac9db87e0924714fc1a6832116f60edc4398885215517d685c8b150bea2c5c49189272b5626d2493ca5d0646249c0d98a9f06720bacad693550fc22c4c8bb924315f62c42491ca5d162a1b1c1918ad712462c3c4da81b31ba22a7a587c35d153e44c458796cf162517d65de85f515ad2ef652e90b9162a0c8c5de89b5036614fc6bd8a9e988f14644154bbd864a1b1c191967f21c6284c1968a9f195e19348a48b1308a6221c31a82a10f7a56249224b9fa35a2234399492392462c52492d0a722ee46446be492395ae0c7c5098229124a249c4918a9f0586430c3eb91ad211e1ecc419888d0fbe2ef45889149162e2bec58982a70c8e189c85e8b9f1cd233a4a39866b05da03c405494b8977b2a7c509950f15ad2c3e6238b0f0a322ef2623c873211e48e4509887f0ec21b646234bbd90e6423c91c8a130db22ef4adf89b4988f5a744da95ad05d629722faca9f0bea0c7c85c8b148beb1b441a382c30bea53dc85c8b152c4e383452e45f7a33217da622c143286603948c6485f8dba217a607d371181d30be16086c706425864a604c2d910e4bd260fc2c313c1307687b91c2981f1c9460741598c1a0a620a5c2152a61002e0a581590015306e31a8720840715fc3648202982b450cb5380209827522c37f4c118646297a607ca01065e284238ac3350e29301e7028c05918e11148694c0187fa56725ffc07d005633a230ac2250c2a187c8a6828097fb549c549430381ee0c0a5fac31f0646295a5f4ca5715d6394c57e4be7a2720452301c5810c96180a5f1ca2b054e2d623e2c7c510f12f765fc926104463872003c0071d250a4600382908ce7001c3394bd7800e334a5e6c0071d212f160038ca4849b001c12645ef800e17ba141c007050510ae003842a8dcb001c3724bc1800e304a26bc00709ad1ea600387a8977f001c9ea4bb5800e338a5d5c00718c1041600381048497001c1254ba7800e30ba267c007099d2e4600394c4971b001c8564b89800e3252121c00704852de60038dba96c7001cab64ae9800e2ba25a9c00725b52c86003913695e7001c8b9406d800e01b253ec00721a926b600391a0925f001cab448c7800e5402434c00722ad018e0038062851b001c1464861800e516242fc00725251fc6003930280d3001c0344729800e21a2391c00722251c8600390da8c43001c31046c3800e1b0a38bc0e5240113562dd82e909a91afe1c583be8b930c7c2e446bd8d32588235dc65d1b491ade32a96528d630d4c9e445c1800e1c2c2e046a78c5e1a42347c635046a051a30cc6c70d8a2982307c54504f9181e322969f108117265de92f8829b0ce4849400b829605345e6800b1b9905660ac8bcc8b57145c42f458d809a332a204c5410811162618e8e60841308242e4430386420c0a2c3c64d1b9d161667c84608b070c7c38b416181ee058224fcdff0d290abe29f8dac822f1c3c08b4095855e02520a6c14d19a1120e0398de688e70b0cb334435814e4612219c31f2be5101618f8a7c80c3191c03043fd8c6a1aea178c65b17fd07b632d81ec84fb146c88791870d32100435195e109ed09c61fa849e84d718a4353420780463452101c6d710c1051e387921681eb03bc90e407d863e09f2032c6b500c9018619890ea80830094241403b819a0fe4a7a402988e6146428e8928800f03d4003806104d6010413886ef05e200dc1018039006a2efc303942d094e1ca40a38415183a00ec01481231712081a014c6190d7e0c5c01484c68077375c1018bbf17d21c845f140298072375c03e8027005200d401d87650fd2324c1cf83fd063e47aa1fec07d181e163463742f1800e50d42c485872a05080e178820f0406307a178cc5b040230b2138c26b000e5bda135c06100821ac437986f5043e507c13580cd2e8210cca55807d0732160c2c28b6316a509ae13580410de6231a135c00704d5051e01d807d0b0a161c275888f135a32645e2840480c3010403080070de65be2030c007188e301a003c07d073204fc579813f125e42e4020813f000e051c12785850b0e13ac4d6827102761bcc3778c1d1bae0ff45c48c030fe2198c0308bf517d230145bc80b3041e0bc4202406180fa009c030856f182a1af465443fd824a01f45fe8ca118b213845c68bdd01e210745d54147800e1ac40a38bd70415051e00386b1028e082e8ea86f8828f010409f86070e46001c09d83fd107e32fc5c481252dfa16ac23985191251001e09f807d07322bcc307804109d616142c389ad0dde375c37986b700fa04ec5f3814718b630145c88c4501e2082c0034147827e1adc307868f0ea204ec5f3874f008213ac21a86f30b0a161c4d68583178204942d58147006a00a49288473177e14742024147824a186489296fd24ba11341dc80e9137e051c600468f827e01f41cc8af300822c8421a460f808210d409f807d0732183c30393490d1e2bcc590cd5517ca5bf2579c13b17691ade09f80410d6e1bcc9fe492f824a16aa35bc13f197d10d6303860f174e1a4409f807d0732) (ReplayFast.packedGroup 6 0x15e00c85571f79010e3a38e0b00323ef40bd81871f2e06146cb8009028a02ec02180cb00ad010e0a280191f7a05ec0c280bb0012010c01c94fa808700647de818502f605142548e88803300240218fb50032365c8e88fb10ac24d8200cc0431f6a1d1c7058009003212e47d3803907de53ea00cc0850236010c7da8145003202ee1fc83f507de3a2200cc00929f6046c3a38e0b1ce2033c004814500723e9c00c878b037e0bd47c240198f021fd4a43950d181a34647d880191f45015e7d780531e9e0a5413d8ace808716643a38e0b096614cc0a280cf17b21e1c3b98793025e346402b81832466365a018cf4f052a09ec4604009801239c408d804305d200247388125060d002602182e9006200247de8ec50ac60794183400981c602ec68c80311d8a00240fd8449032e3ec4705842d2951038e0188ec501763464011804301e200242d78d970312365c7628447029211b47d840bb8062010c1748141017600c40048ec5088e392205dc04300623b147de82df032100c602181450e8e326470580311b2e06140c18f97196a1e1c3c98057025e346202bcf970e8e382c64c80f700b2015c5de8c928063010c3a38e0b01da0ba40978d1900623ef40c38d1d1c0500c63a38e0b26c213cc683400980863e9c05d8e7103163b143a38e0b019e06fc3c38793006234640048185030e365c7cb805b026a2ef47c84009828a3e9c05d8e7103163b1402187471c16033c0df80311a3204dc7dd87870f263ef427980e303063e5c09a800905f23e42018c0431f4e062c76280bb1ce21d1c70580ed03a63ef411080311f75088602c8c4e83a7010c7d3818b1d8a02ec73887471c16033c0df878b0f0206146cb80a728c500c605d8e7100b2008c0218fa703163b143a38e0b019e06fc3c587870f2603b401880a71b2e060c7cb8bbd0bbd00c601881fb03a61daa0dfc7471c1603b40a28cb501be3e5c25c81871f79062e021818b03520ba409f83068317062c68c80af004602ec02180f11ce23e9c0fd81451f7606fc6cb814926321dfc9ac82211f7d06fe0c58d19017639c402c804301e23e9c0df8e0b189e0dcc7de819b1f2d06fe02181a905d206fa16fc1a905d205060a083068317010c0d482e919e902ee093804305d23e9c0c58e0b01da02ec7058145023a05dc0bc817b1a32365c68e8fbd09722d020e9c3db07ae3ed42528fa28317010c1748747031506fe0ca8bec8177010c17480bb1a3e3ef20c8c5631f75038e6cb805b0086382c0768ca080af39c402c8c9480873e146528ec50086015c09e8e4880af3e1410d8223008600646758fa300ae3efc026805121b23d3c0718485082a06447d3838b073a51820c8cf85008601446528ec501c610c47dd84472ac5038e32991e880335004329801880af3efc1f383e307ba3ec47d18fa728020e3c24f40439f0a3294762821b1e5a0094026805121b23d3c01782231f7e346402b804301c63ef40c9819b1ce2365c0c483e707ba102c7d84189815e07ec3ac877b18cd038e7c28ca51d8a088c7df85671f6a038c1f18ca881c707ec7c28223009a014486c8f4f005e086c7968025194a3b1468c80af00ae010c3b287730ac63eec3d681271ce1010e762804301d603cc7058fb517d639c40739347095e3e9c3ad87ad0fee0f0202bcca51d8a346410d8f2d004a013402890d91e9e06fc1118fbf03f605147cb80571b2e038c705819703123ef473885671f6a12a47d187ad0eea1e94a7740e3828a07ec026805121b2088c10d8f2d1e9e06fc0128ca51d8a34647cb80571b2e02bc7df80eb05be074c7da92cf0f16038c5b184b31ce206447de41d381d6346405782231f7e013402890d91e9e086c0fd8f2d004a00bc25481d31f4532a62548fa28f5b50c468c41e5827e3eea02bc0af1e9e00bc7df805704f6519c3bf87ad2702079416f875b1c164d1c7da80f321453296098812f249d32866278fbc99331d1c70580cf0b3132567388fbd1a6a13cc0804c939f2204e47dd4c4984c630f46288e008e8f03946258f97023639c40be81811b2e3ef40738747028a04cc09781310a9a3eec68c8f9109e6029c17c80090f2e1e04a24826f1cb2564a5eac3fb042d1e861078bd48bbf04e47c84599823639c203bc41f266a01da2c5c4f300b25b8a216c3d908b23e9a205c4471f4d0ece07580e51c15006621696250032110c2058fbd0b324d440a08135017734447dd40199892093405d842d07e60ecc00c80c72c4a5a6409783068177312406383f30f5208cc1258f2d118e58942c593bf0bbe5cac7a78d3b0f421dec8c580bb006a365c705812f02463b1473880a928c5323e2268fbc98e333c498c4c6f84464342110c221035231bc337cd1908423e8c254866e98df08841118cf49863370c6db8c311b79127624e85c0819b033466282b728ad318647d95868c27184c5904c5b8ae23fa233cc5690ace3f7a309c613064a316c9ed8679109f14b484a4679a20e0a2c1928235109e086406686790575316e11a83250106351c9964c598da24b6214cc3671b8e0a62187d18d02a20c3c5fd43cd82220f3219ec33d2d0d2e8e5d193e30df92ef617c8e5696c7033c16f80dc8f63192c0f087b089b7039426d4b179b0e0b746ad4b158a0626da349c2b10e16231c3a790cb0ca21a4a589c1bb01925cb239fc3310e7e35f2588c3672105)) (q (ReplayFast.packedGroup 6 0x13da0c8c0f71055062e862908b103a4a3a0c4c3dd0b4a079c1df4141a87e208412a40ff809e014426d40f59dda1cf4789407188de3082031c06300e10386072849109b902ee2998717137d024e200840880af051462640318062368c02482f48063015c0498d850062096c1288dab00f30ddc004403199aa008c01b8035162e361c10080391b72356c01884a70266049c6df848301ea35a2018ccd5006200dc01a8b171ab603b401c8db91b8602ec6c18131023636ac6b486830442033c6e280e10f0e1dcc3c98079177a36f46d98187272102ee05d83791b55038e023804b090a022205dc0931b0a0ba412793e4812700c401a8d5b01da0b2c6d581310276049409f8d8319aa35a44db8dc30d0630ec3ca87870a2e302a018c037006a361c1008d5b01da00e46dc8bb3176e16bc25a84b9097612dc6df8057012611ac25484a71b6e370c1eb80311b0a0b2416782cb10c636ac413813b19aa5cec672857a8063012c023801700924944a5188090c7200c45838906812736f401a8d5b007236e425a8dbf006e361c10080ed0b5e12a42538db718621fa46a58c3319aa04bc6c14057806e00d458b88d0806300e46dc80351ab612d46df84b91b8a00dc6c38047009210545dc80311b4603b410084a91b6e0f5c1c5888f07361fb43d780570c6e4e642d089ad0806112c15d85cb001202c466a4057806e361c01a8d5b009649446c281e303fa0a942d18bf10011010e15d8008806312d437a8dbe805726b415d4013805e49d2004c0310012004c762874700565244b0f40318026046c762402b80563eec00981331d8900ae0098ec500124e440098ec5001200ac7d880131d8a00240dd841f00263b1405e8cec8057346400cc0c30375004e0098cc300623eea009c0191ce2049c7dd85631f7a11346cb802b1a32006473880131f6a00240d9812500863e4462f826f1bc21c9c2508acb0b820d9a021cfbb0cde00ae00c81231ce1006601580b701523ec400c8d968057004c7da80f7006212a47d18fbb036600242b18cc300863ef41fc89170056031491081e917ee33244dc402b80263ed407b80311f7600ac6cb81b30012158c7de804301d2245c70580c51a0213c428c83b92212276a021c0311f76158c7de80131f6a12a47d1802b1b2e016c00483b3036612bc26484c51c163e9c06780df0f2a0e2c1eb87870a2e498a018c013094e3ed2015c0131f6a129c724801980263ed42268fbd094e0642009c013003239c2009d16d027a346400980090366039470580cf00560bdc93687770f2d00ae7c880090a5e2b2a00cc12722d9004e09f916c801300646cb802b1f62004c76280091f6a159c647402b80123ed4009962c8013004c76280191b2e00247d88cc30ad23eec7de819b027e3782004c0191b2e00248e84019803239c409380131d8a0064738802b032655d2015c0191ce2004c76281251bc100660098ec5006202ec70580f7010a067c29980cf01d60cb400c826f00b602a40158145264a4c6414e8d0109121dfc3be86d70f121e4c07f8043048a0b0c7c2805706f20bb47a7809301c502ee01881991f7a004c762819103323ef40098ec5094e02ea018c01900263e5c13d81411e9d00660218f8500263b14641877d0ee60de47c8818929b63cb40188e0b028a1dfc3c4801905ae30ec36b80f7010a0674196819f0a66033c075879300b602a40158d1301fe0bac24480928313096c3d640938f4a0094116876905fa13943ea8fb5236612a425e83d71f4500c6018818903323ef4049948b1f09024e0098ec506f2024c7c841898062004c0a0d48b17d902ee2b38fb48127158c0f2405785ba0062018c0131d8a00c47a780431f0a0b6416e83791f2e382c7c88199027e55d2021c00905e900c60098ec5190605143bf87890032382c07b808500620cb40d18de100263b14b72813f216d00c60a280131d8a320c3bf87890032382c3be877301523e5c0cc8fbd00263b1400485670ad23ed47d883f9175e50bc0638d18803303ac98d40138e8e382c00c8fbd02f606140c38e711b2e3e5c02d80130efa1e4c5de81311f21004e0a280191f7a06140bd8e71030e3e5c0098f4f1b2e09ec02d8092802700647de8187030a0024018801305e2506a009c037001253ec018826f00261d1c70580191f7a05ec73881851b2e061c016814500863ed425a8fa707da0fc41f58fb11f7e3e8c678802728921dfca538f851cfa4ba2021c0191f7a061c0c2803107f20fbc6854031806e00647de81871f2e06146cb817b1ce200240188fb5008607cc2d180bb07f20fd41f78056808700647de817b030e5b2c00c8fbd030e3e5c004804303ed015e7d38fb11f460e2c136403180323ef40bd8e710e8e382c06781871f2e00240a280310f1632d47c281f10a525b2c0214031802612bc3a38e0b096a3e9c0188fbf00323ef40c38f97030a002402b83ed1f6233c496780e3a72e3cb202bc18702f607c400f96cb07a6010e8de8c0e80630fc473b85ad1cb5004e00c8fbd02f639c40a287471c16033c0218fb517b2004c7d881851b2e1e2c3c08c70802700647de81871f2e06146cb8057002600dc0184013802602ee00494fa802705143a38e0b00323ef40bd8e71019e010c7da8bd90f161fd40c28d9700b600b400483d507f60fcc1f68fa31f4e009c1c586bf0026168c3ad81bd03e9) (q (ReplayFast.packedGroup 6 0xa762ad82818e920d74ac741c7854e071a0cace8d1f65025e97b81eb07a216ec04b925e811b0654150855b05020d740508b39011a3d64aee4281832a0a9c17880130cba1b647468281253627ec14e81bf13e50a7618f851d108221ec43c88330f7a4b442dd86fd26f20ba456b89e085030a9c18f82c3037e5b743c2884110f221cc3de908f218617ec300828113ca1b1cac24281863e210443d88330ffa189c2378423046f199c1cc8e3a838f0c7c31387070c8e08a419881c6832b004c178831f0c4e1c1c2ad865d2d060cb40ca86470452071e0e387190d361a7c39f8d7d010a1f5c41988452b620ffc88f41c78452191c383887b10e61ecc419908f050256c4354808508d655620cac2f1002606542ad865d2d060cb436c95a900d6189c0e381bf1d1a1bf42dd82370a2a185c3c24237863e21046b888730bf6190c84790c313f5071e18f82e90de20dfc3f090a722ee4bec8f780f70a2a51dc4178784832b156c32e9683065a1b64ad4831f0c4e38d4a9c85d106d220bc174821506fe472c3f081c722ee1ca43c291ee802708dc0df855305e20654062855b00d639b41968737046e004c14e82e1054e08a4323835d0cba4a6c16b42e1854e0be4acb951e85af2d5459482d716850a76178819500260a9c1148647046e2ad42a98abf0a6a09ac0df8aa8802739b41ae8195144608dc19682f10cba154c4ff929b13da0bac18e8a2b091214d436b82c3119628e40df8a1b053a1e143148401242216ac84c81af103620648b181b5036e50bc3fe88332406208c3ba842325a20b842b983e1002508de17881950ab61b64ad4865d2d060cb4383870b0aa6481c11b89ff1456288c51989ed09121b5c2bf8b810d921f54426937514360916112838e846f0bc40ca86d9018a08dc61c8e15149108de15382f10452154c2ad865d2d060cb436c95a9048a29fc53c857f0c4a170c1e98a8514ce34dc64487d724720c6c1ce858d057506562ad865d0dc21c2c1fa819508060efc31f8621046e13ac59343bf8cba0654201870b076718fc1198620859f020c5ca41ebabce44e41e381eb1f5d06562ad865d059e5264ad5870b1d1a217c2488c2724020f140458195095a04fc09e94712aba098c8368464859f526419695a70ab6197437082f12b561c2c1f782c307660fd41df885f184e48041da80d3059e51c432186d505be4de44f685bb260e46ac2d343f5806600e443a42cf94720b3c54243efab4e19741f7929b15990fbe17895a713fe156c32e9641157e1b84385858112060efc554862907a50efe2018c89077e47121e9c46f0802211a1dfc5e3046e08cc2768b2687670f44867439d8106459c131823327b90be636a82a7248e1ec441c85f31c650bc62ad86d91cda0d74ad5865d028a1c2c178855310962bdc17c8a5886d31b6497b80c50df90be654d82eb141e0a9c323832d05f20da42018ae108de18a4b25885310ba1fec3b0966906fe01cc21a831b18a255748ea935720da0864a118d9a86d30afc31091c50c7e2bfc570857f0d924b2c426811515da0f1c1e8938506d10be654d82bf141e0a9c11282331caa0454af3929b15da2bfc36b84890afe18943648d370edd0bc62ad8e6d06ba0cb4ad5865d0e161c0417882f913c627c445e8a050d8e0afc9a986d710f20e6c503840d1416126c24391c31ca64714504439b8a322eb217cc0c50c4e197438582f9195e293c1cd881b10f65b74528851924224aa452681bf14a50e6e153865d0e161ecc41995b108d6333c30a838f880618fc31042f9854e191c51f86c706464d4c592887f08d611bc3b08a8f0706100c0d48fb317561992178c55b0e163a349008c2710be034c1da83d1057a045417889e313e20bac9a986d50f890bc632182df147e541426a8b0485bf1b540f0883c85af14d413542cf854e0b241228aa8859318a4237827b9c9a514212dca5914ce2a244f6846f0c5208a419895b1240e59c417e408785922b2c2a9822d063a07dc04382c9159648ec533810b054a096c13d83350c8a11ac2068bd114de14ec0c788891066592c287837b0a2a4c22164c1f7045a0c744738087054a0c6c0a2833303665b7412d827b0a7e19148b0846b04da222c28a875f0af6138c9c8909d0001021e043822c84f707dc11692b504f60b2404382a485930c7461542a5863a2a2214eca1b08de28ea13dc22d010e07dc12d849314162b2c1a0875304a9021e18e808684db14fc985425b83ea2a3212ac363206d08b60fb822d2dba2c32116c1fd16be2b2c0fb80f70366148c84e8aed29862a6a110c11b000107f6206949483ef2d7c18f832311a607dc0f28a4c83ef5b74b978acb063e0c8c28e8071010e295a0fad72f2e61079eb978a8c838318d4158962b03820992043c1e7010e07c67d58a6683d347b447340878a46135c11982250e1a103446386530c6a07a452c89ed11ce42bca8b80f70a66153c5468087149107a62068701063e18b446989e3215e545c08585330a9e1474565836528725cbc1a092ed18f63bc43268889108a047498484171a61079e29395c283cb1034929870d2bf64ad460e842a83c714b4ae141d38c7e100c24c91c30c4106fe041852d07622e520d1c4a7226a1bea0cfce050886231a0cbc629032d067629f8432810f0b0c368808683375a4c28d8e1e832f191c1538e64832714dc40d8889145e) (ReplayFast.packedGroup 6 0x134424490ef0636206c40c884510c608a415e8311124102b614e8141206e00e481783d9006600c401a8e2f0cc602b420d9027095212ac6fe40ad815a11dc40088030ef61dcca3194b31d02048c699441b88361074820813d1a650b8614e81412d1200cc01c964d011e10ac01980392c9a023c4668903006e3d9c01c81e105c110ae466833712051026462835912210f4e2bf8581129d0a7614e8039006614cc23043b192b223340f08902873b5a244b442fb8376348a14ec14105f60e7401980392c9a10342c2882d0bb60a74499894d12aa31dc362916912850a764168033007205042c285db05f60e74388964d081a194c9778dcb0cc61554a848029053a0c0618088a711524b74455429da64e05040198035053a049c13c439d806600e4b26840d0ca64bbc4168dcb006a5a244b485552a1200a49938941116a09e414e81b307a6127478442fb905a00e45c5872b065a050402380330092012c2c2964d0bb60ffc30f840d2d1231dc17d83b1110a44bc8bb839d0052443c1f7d2a912890ec68cc87310d9e24ea17dc931125a24a449585f50d9a19248cc86c50c561224442929d178e4234897831b057a0bec9e6907912150e761d88930828300e46e5853302821c441f7875317161024196842b073a20b4640842d007200ccb268d1b07fe10f44a38929297e235a21ec43d260213da21ec6a309121cc488785f4885b25344998c771286336c19188ea88571c4428a843d0aa20222204c1410e220fbc3a98dcb081210ac216843d905a00a2215cdcb02820fbc38887530812011c0dd817b0a6610f4215831b08ba120c954832712aa4e644994483806e21cc84790e3124258fc4759451119d117601c8b8b08ba21cc84391992d4a23da22ec31b0e3a1c6c87185eb0d321b1c87288d2887b372c0a083ef081210b60238551037510ae01c8b8b0a6600e4019882d2c9a346c30f8315084a256c4a384050229109620b894d124224cc96a8942882f1b34324919921ca243c887890a88131c443a98533006600d420480890a2a105c02f85031901105e01c8b8b008e00dc01a8049009651d445686cd0c9246648728885114645dc95488ab0b3a0c948748897113a0c8c56e440980721c443a98b8b0a66586c07b810b021210244ad84330229102607b8533081225344908519063e4314ab78908881310cc8cc8c47121d0fbe01c80330a3e372c39c873d0282011c3a783ef0376105c4a485190811105e02381bb0e2200e401980350816118c014861f011e21ac212805f082e0542212c897114a2244363846f1965105e00a801700920464095812d1bb9102e01c80330b3d102600a8033006a22bc02f815105ca04621f7c74f02821c44046439ba6a61b1c15f839a87a700548ba43c7929a243c1a588c2828342e40a043bf8c5200e401987fd10661094b258073054211721b4c531257105061b48dcb12c21d4c39e8739077e050404688b48283011c0198035028a06ec0a043bf807200cc237859f12610ec663b89412422252c1cec5230926282c04443699b9614cc01c80330ea21d3c5c5896912b24664442912f18ee250441689312422252c206964c860322bc41688a485f300e401b895b0cb2495a178c52d12650b865c5895885bf1b6c65842d7a2721572152c039006600d46a8429d806600d43a789b68087198c023804904de0a9c0214281881a142c090851284c30444b23425b8cc6092ea89808c8413156c43b89150119074e2b48e8682ab598438d408d8ab60a04046409787a2309a046c70b0cba56ac009808d15a2154c5ac8097082a2c241618a3b054a096c6be82eb0fb20d0c40e8b6b24222d1424895f6812f2cb44b0852d071e3104167408d8aa60234ad58013141a2bd404b8adf15320cdc0aa8aeb038f2fd466d41558ab656ac0098a0d15321c2c2488b792402309c15e95f701a60ed408a864b05bd025e201865d0e16025c31b8208812f004c28c95ab011a2bf495488790cba2a64380870b123a074c575848917d10236009855b0cba1c2c18f808d06620fd40e3950f24721f648d6881d10fe154c0aa8403012e25448f786230be229dc42b820903a62cf2104c3b12136092c90c40978a2a146404b8b4c82ab082428e815484130c7c91c91ad10fe0cc44a8832714c9071e046831f0026156c0e38abd0916185cb238aa70a2a03dc19391a30601071e009808d066214644a88a46811b004cb6e8a290e161974ad5831f13fa0cbc0468a190a3618b42ad8cdb0e3a288443c84912402480cafb80d3146e1b5498389ea811b100c2968519011a025e31b83b12136092c21e408d858628c4362862b048a588a009c55b0cba5a0c196829d05e2004c046870b0aa6025c0e3831f27be5b3c439908f0412091417e42098582307a04bc55b0cba5a0c1968e8d0db20a741788013038e023418f86270f0a210443d887310fe1ff44199163211e1d8417090c321e217ec30093df05ae168c04b82f908de108cb2584250cce0f8c15082a900ea16ec3ba956106d21fac9cb82e91aca082413096311e890be650a966d14250b5e0e3831f0f0a210443f876110f61ff44399163211e0b8486185fb1066189c16b82f90dfa16ec333846f13ca0d761758c2e85f30ba41c081a9051e04fc33242e1977627cc4fb94d324220e644fa9295092204fc09993b90cca0b5e0b78d650df9)))) (q (q (ReplayFast.packedGroup 6 0x20b422189330a3a09144128579036651d42a8855718361092122c82d126618b428e9177127a47bc4a688691241053e044801505f2011c0258485029e0da44b4414f802a258c2d1808908d6189c0a7882f12aa1b14b4685bd10aa214c3f791770b1e4aa41cc8515059d053e024804b05e1052601c80370d0a16c200ac24500621d3c04480470072005401980350092012c24283f5082a147c32e873d0ab604640a781bb00be224415d8083115e228c15383311cd64cdc68781491b190916018874f008e0224025848503d31974590404380920bd402382bb006e07a4021895711fa2394464832305d607841928f508087012417a8043064a22e445d8323048907a601b89611206239c17588cd07620a9c7a540ad83d202b418e891e853b247415388bc848b00dc01a8e27040b3d8c16e8fca829f00dc0198231053d02b619181e8811f00e401b82de8063023c122814f011202b4b44887708f600e4019851f08b61454385803108d61b6403591310a66110c14e84e30dee16ec3448673001208941028941114e24e449b85f5127a45c44128e1a840b00cc01880ab0072116c28f829d10ee198c27382e1040a22d449883018ec64842102c705065a00e4019851f0dbe0c04102894f12564844200862d22d2207c40e86030d3e46b44388408840b00e401980350d8a4aa490983cf22d221cc43e820522c61d7c447940f19e615e2170c0470092012c454894b128a24a43ae8aa4853b011c024804b053a15cc412912f22ee0b8490883ef12950b8649892a912550a764a08937080e17d2122c14f015a09142528808848b053c36c9268832324f48af414f853a02b636f8089008e012402580ad08b6053c242911112b225844a080c5037e06444a9414f807200cc28f845b015a0224235847b10ee5a240198031006a24c44a0894b005222d490885351c8e458c0a7919c832317a42de8354815b31dc0c882450bea01ac2ad851d015a229a122c6d903221b7c024804b105a24fc0df80c524c9064604480390066091428f80351c8e00e482984b908d612d42b9882522ee4aa4897906f03223a3438886df006600c402380370092012c170847b0ab60c0c4a389450bb636a2181c573104a44bc203940f02b62292170c08d129222bc0ad940e848b1c4428c82451d1a01ac2a78029105a2522122c089007200d41708e391c8615b425882451be10b8628c871105c212e425a906b0dbe00e401b80490096153c0148947105a3dbc178c1bf0bd10b860448039006a413c2af856d20aa3c24122c55b2721064601c803519f5023e0a08089011e25348a989690322091428c803920a600d4723846b0a6a12d420381bf1265091628c803920a600d4723846b12aa4aa443e875f18ee250c29a868c832323ac0448047009609148a989690d8e0644047894d05c20224235852d2c0624cc1cc912123290b862ed819085bf173c2d8429d8112011c02582458a5a12120c8c08f22a60bc44b4894d0a322554954887322c648440a0cc771285023e047839d0112023c23d893324a60124023804b0aa251d428e8523015b00cc0448035272209e2047d2530112112c206870d008e012c24289630a4e0b8412285270c4e4e2ca4988eb06062482044c29d028202b40c880430112233c11880330062011c01c8037006a01240258c751b9630d44978ccd011e14cc9a08933129a4c9c31485171946026ca3a90991a3612244a14089807200cc1958c3506560504056829d03220efc04482a10c8a00e40198c751b96023c299832d2d362224419964b214224c2044c32b01120504056829d03221c440148dcb011e14cc196860706360c7c16f8c812b16105c08a43bf865600dc019803919990cae0448141015a0a740c886450086011c02482bb118614dc1e388bf08de145c200827d0326233419583be878f441c45e840522222332044c141015a0a740c88089008600e401992b5117e1034a724089828202b414e8191008600e40198dcb0aa2103404494e50a2a01c444842fb8db616da170d1cf12d106460c88961007200cc170419192c6011c01b8033006a372c29982fb2272155c2a48957115e06ec0448949233226dc28a819085f7372c4b1893f05f615444a486970d8e239217dc047006600d445781bb01122c542ae408f807200cc04794e4853b02b40a082fb078e0a7445743c780d615541e380470ab606ea1e3c0c50dbe00e401b8033084e335c28a855b115a229c32e854f08c6190c02188a908160ffc44888a510ae333440d82a118c50bee023814503760bec00a8033006a372c2a78119136d0d5601c8037006a415c7b784b51bd10bee62a83550dbe0d6c1ac83c712ae23240f088af008e00dc019803505f50f1e023804906b20aec1ad8355006600d40218891037601ac0d98ca31be211bc06d8555220e17d21aac8fd18aa0d6402188ba85c331d4850429d8ab6372a056c141053a0b8405683d92262011c01c8033006a0124025964d081a023c1aa90e318ae2534a3a851b26de35740908d4c86ab00cc01c964d011e10341e383d3124222f432683551146346c51a890c87a70cd41e943d9815a0a741ec8039006620b4b268933011e0cfc45f43d9853a44c21e9c0330072593404788cf081a253441689330c5a187c1ff8dcb0a66194c3808b8b0bc20be41e989550c961b1463b89430da6) (ReplayFast.packedGroup 6 0x97216ec00d1721051e006814685af00345c642a5801a0ff214ec00d18450a4e006852084f300345d84275801a525a136c00d237d097e00694fa848b003483b41d3801a2bea0d2c00d24a9059e0068b5282a30034895414f801a53d2087c00d021d01be006806e829300348c54141801a2c9a08bc00d0729038e00691f0815b003442c408f801a450a044c00d22a10086006802080a7003402940579f663ea2024cfb31f59011e33c8c5b1fc500de36b839a806b00cca7989a080671c4432e8047006a5a0c01b8033009601244cb404b801a44e41e8829303de55fa024c0350c4e19743888047006e5a0c1ac899323de21cc8b1832d0092180442b96dd133101263138cad12fd011e4d085550a9e265c4cc8047132a336c191897e808f268401a803700871c2c4d6403989ce06d42bb40358a3200d42a78998806f25b432e8039006e265201cc46f19661b1c4bf40379132226c03e8b21132500d628e8519132a122c4cc40338cba1c2cb41835913260c7c4ce8627135a2654237851d108221ec3fe883325a216ec6298c6927ce0ffc9d140319d82074c75d402b82ce3752014c53b0e56063c2fb40158c4a5a32006d0b9005200ac00a89030676239c006808912b2192489e8887111a480c3b096eb076200c448f8033063656349c8804b116900ce17580370066114cad682a1116a0d5c14a40318056239c1758015006e47ac9d784532b5a08941509633116900ae00a800d005200ac17b8047015a1b1c9de82c1006223da015c0890052012417a8015001a11ac01a803911be234c468802b0c921c3c021833b2282244c46e888b0bb61d7c84b823524b6561c5e084e3088635dc92988d6807300d401486c7007223b447b8043002a022401b847b184a23bc45d833f1015010e01480150e5600dc3a98c25008500a632c802880730c8c36380150676523c01c805712265a9432085330a6e00a44a38957022a505408b405785d60afc191863280730cec17582bf06461b1c23c913c806b02249c880150072015c3638323006a227419d948f124e22bc1508b8b115a52fc4529107114500d600a800d0e560224019803502a626dc0258753029223da02bc08927220054006872b006600d444b89b700961d4c0a488de80970054006872b011200dc0198035136e0a940d987530d0a09d42d28ddb1ada056c7284047805636d446f40318d9a1772015c5190a3a235c41b88d4805300e401b9256802f3434791400d802e003401488d30222235c28c851711ce421446a40298062005c006802b105a00a4088891f0a3a242a015c0150e561d4c04480470096121400b80490056015c33082bb220e0a740044057880600e4019872308d2247c48e80ad022a14cc36386450c4e5b1a015c403002a02242358039006e196439185b5123e247405685bb1c11005e00680f7002a02240238039006e00cc02583350062038c95191ad111a44f40158017090a100c32c85b908d21b2cb0740178e5600e400b8057011e097c37186a501ae24e2071c0f7002a239c0ce8519112e042c46b405784620ac432a926e805700544ac88df124614640154031a5760032015c947021622b2006c02b0212042c006853301ee005485c8031121e10cc4a540318a6600c448f882b2d4a23b2018c3350b06296c2ab8940805700ac006853301ee00543958047006e0124025803117f622a416b88ad23322214415912f116a13ec194840125162292018c53301ee0054281811111460cd421988b5006246b4446969b18c900c695188968057011c0a281bb028a003400a872b006600d4015850302220d8c0a8402b828a0034023804900962fec01580310092011c0a280350066012c187870f002a1cac044844b088609e43108bc101c618ec3a94031828a00543958089006e0b5c299846b184209b40d982e50c9215e441689470c6224b2015c3410029003607b8015006600d4006802b1a4204b40a08341006a0054044846b0072015c26c80310d9e151c39896971115015e00a853f006a00cc6738d2101120054395852f1aea1bcc5ef4031802a022423589370a8a5b24411915c8057015c006c11b002a0034015833b113900ae00680150e5600ac454811102820d8c01841418112149c2828de517c900c601c8035207e38ac81584b9213a229a015c00d01ee005452d8c77114d003607b8015007200d40d2810b02120cb400684c7121e136452d890c801b069408580f7001a14bc00a803112964bfc47a400d834a0cb400691ad111a0054044802b227a251c0a0969b20de05244a44141806e14ec89c8936805714dc8d6888d0fb22074b1d400d834a0cb400a8089008e00dc01980350092012c0a080310e12053c8e782451ee239146e08f1b01d600347db868b00561212122c5370029053e00a86d105860c14300853722f500c61968a5b18ee00c20a0d2a311ad00c62c18940802b0054044814f006205045f289331bca145c206894c828300c40a780150282122c4a641418a3242e44b44031829e0054018808908d600e401994dd048a253416e8be512661a2c3a88969028218b429a848919b6426418d80732bfd0b7600a8245129a02240a7846b007200cc01a847b0806258c85d88cf0a5a31dc4a185350912391482884b513690916929814f802a00c404482f9029e19d43a889690a6611ac02380490096)) (q (ReplayFast.packedGroup 6 0x9679d82151ec6088c8118051015a002401281fb023604bc73c8d2d016201d43ba87a529de40141398e2709521d9c80c427398963ff413980e5241a05f46d5441b8266407a1c8c08f18d10d96a0084310959084ea278467096a354a071c21301c505a66d8816382d2058c0af8d4e82d335840b48dcc860321ec44486bd230d01de02c80b300ed08ae28b822a83eb0ac4118960083cf07d40f342f9865e0bacacc42b38a865ae2116c3252a2107760ab8da681e7100407941c796664bdc5a541598bb61a9a025c1c705660c0454d81dd00962bb40ac8b0908de1b64ad480e91362036c0d98ded272238f20acc74f02b1012e18081c72b4e26c415986e10366197c3a581dd05f2012c08a836515ee10346b99607045a3b921b2c46f0c52100428b915d10521ff441984232d1a4b441cc8e3b15fd0be60e382f902b1077618081c703ba2bb4ad389b10a725b7457b41dd8a7a0772180c74d02b10ace0ac81c705660be63a7874d16110aceb6e81590e9a071c57b82b30aaa2bb2159c1c70b5606cc0eec2091361071e0ac874f0a3a18b438886d903ba14ccad481c7135e00cc565898105d60afc38f41c783ba06cc0e385330cbe5a0c19682b315d62a449aa8a4e8567077429986d92b520a46299871683bb14740e3820903ba153c2aa8aeb134e2b940efc46f22ba24f441241dd8e2208240e3865f2d0607744d389af00960454565864308de227c450851d0c5a0c9c8cd88151ac621ec0da81b7055220cc96883e91021077632f9683065a14740e3862d036607740ef8327233621f443f847108da11bc3af8761123624642bb838105de0bb440841df97ea0c8c28e871108de4574412893d045a29420eec51d0c5a2a64237919b064628fa0e3c1590e9e082428e862d2dba071c57a8a51135211bc19181b30a7a466a0e3c71119b62b2c0d985ab038d056632f86d92436534422d854f03be05644c989a7135226ac90886d70e0a122440c8b81130105660ef865f2436153c22d85330db253440ac8ae703ba2b940d985172d5a11bc1e98aea82b3077c32f921b0a9e056454980db0366116c36c94d10cbe10540748df10376030c027809901960e4465b41598602116c32f86d90e8a0cb490d853305f20a4427782b302b21a5437c95b5089a522c3e642918db21bdc2ba90fe82b309b424080991a7a2f3c0ac41df8cbe486c2a7845b0db21d14196853329a21c2c0e980e906ca0e6420d81df0dee43fc2cb8ae9052226dc212d46b0375106e4d389a9135e484428b846f080218a4876436583a64adc08a93e70b760d944d389a918da26ba1b2d3e70b764adc08a80e903a60d945728aeb0366145c237945f25a10d960e9836515262bd406d81b308de37c49c88e4086cb074c63682f98db22a6490880db103212fca7991691611077e27180c515322bac57a8c87250248420eed4f315d900fe28c8712802700fc0ee8a0505f2077450281df141a5a2c507841b10e6421c0098a110a6e0d9220dc1df141a106c5049399084a280a20dc1dd140a00fcb4892a92c26281a1b2d1991b41077e01f81dd140a077c17cd641140d077e4f1842d0026284429b81df0d8e2dfc36889f083bf0774502803f0a2a15345038519085907760098a110a7642e450786cf03ba28348c3888522ee10aa0eec013142242e4507803f08361a5c503810b0aa2041c17c403f80260d94508803f12de0774502854703be42e45079529208622148bb8753084a280c296912288574d4c4f141df92de004c50881dd140a00fc0ef801314221b3c2a3873111161e744429177085610b685c8a0e885706cc0098a11084a280c41b80f70d4227c2212d19508371b1c4f141df802615740eec96f0e2e1524503801306ca284401f90b9142206cc507863d0a32280c29690411de204bc21c87528027004ca4c845b24161d3c046835e80275b745038a050a6a109450681dd0e9a283c009862712de06cc2d5841a83bb10ac50186d908ae25bc32e87452dba281c502853501d244445078519085a21cc8b1940f01ee14b40ee8c8d03bd10b6b6e8a07141e5a440df8a0888571b6422b896f084a2834b6e8a07140a0c0629a846f0a2e0c02212d0cb0ab60d7c898441b9406100c20d841d88d6213a20dccb90646278a20bc4890a822f1a205c537078d00fe01f8d92881358dc55c44078cb250321feca5d1add09ae4408d9f06ee350a115c46f0a72457469392de844f18a423795b110b61d7c429912f054e191c200826b20ca13ec8ae822704561234247967881e718a4322924b0a6e11bc2958ff326122ddc40e87ff01e60fa427481b709f659a45b7880e850b0a141324047808e3b3c76685651da507460e88dfb0ae2310a182c109046a051a0a0c30502810fd6b778b5b0a6a2d1a1f7c0c117690f6691687c10fc50f4e89886350d260d7a03ec627063e0cc403e82a707a61f8442983830ade56c21e9c31f12490f363288c1a878f0b0418e8586877f0ea40104221854e0022006c00d0441079600681e4819b003406643b1801a184a1cec00d07990e6e0068c1c872b00348e14369801a30521aac00d18010cae006868e8653003435d403b801a00ea18cc00d29610c3e0068ce0860b00342764303801a0c6217cc00d0bdd0006006800080ff003403f42f1801a32ea159c00d05650b860068d9c85bf003467e425d801a) (q (ReplayFast.packedGroup 6 0xd6c387885f1aca51ac64d83930005016661e823504c64ed40ba817f062e046c9da8c3d217208d43da95ff04c607348b5939702ea0d6c3a1817f062e05bca9b86ef0e1e1b942dc8077024e16ec02c828f19ee09aa02cc28f19ee016408883b9037a26344e089c913b626e41918cda837b0ef421a83fd054e25dc712416f987a08d413193b518a21ed4aff817502fe06f410e85e902de0fc422f41bd8e1e062636184a10df905fe1ad830d26964fdc10e94bb2b0e129c0a14175abc64ac20afd7112e2e2cc20adca2d0a6a2892082c2e12c49040e2de8d02820315bca6140f38d9e122495288730e3a17ac2f8924a81d71674121815881c7145c07940698ca601a206fc3970041037636282d4818f0c9418240b78e0e381a059c655038100ce104803280db0bdc72540558da20152028c08300a1018e0368062806b082401a40a98e2207da053c01f080d01de35c84ce80b713ac9dc405987a213ac3aa4055868e3842028c52d05e100be0178206808b0fac082403d962e368a01dc4ef00a5009ea7e86b505261be2012c04502b6011403b9013019652140128e27019e009c01e803b200900f603b9013004a389c254901917b2513c0bf8e18807701140978d2d00b2008c099901f004e009471380cf00ee404c06580a9005a108401d87750ee21e4408084f3204200f480c83f900a602cc10d81fb111e037406f8768807b01dc80980251c4e513c0bf403b884201dc80980251c4e51b4a59803d016236ac06e8f9100764064a278102807701dc8098045004a389c1fc803b01c60812013c0450f0e1dcc3c98027203212a42539005203e04bc696805900b651b2013c04508361e1c3c980251c4e03bc02a8dab00a240141f0878f102601dc809802707da529480440278f0e1e4c0128e2701de01546d58051200a0f84013878b008a01dc80980cb005a014c05381fb0ed5029e3c98045041e016e0128e27019e0164059810109e64082028c0251c4e033c03b9013008a04bc696805900a2407c08084f30445014603b901307e601140128e270852014202ac04500aa029c107405580b6009471380ef0f161e043c380cf008a01dc80980cb005a512413780551f2201bc81192cf1e76086402983f307da401480480270716084c6fa87570b463d8c0de81f280ab009471380ef0f02011403b901301964fb47b18bd520460fa41068055041d01de0228133203e011403b8dab02ea39e40128e272706083a03bc0b7004a389c0ba8e79019e11ac0228133203e01dc0c2812f095234b4802843700b251743b88791018e040427887270771031e02280251c4e05746468ffc80ef407c0128e2702ea39e406780452042057c279812f00ee34b205bc045026611ac74740a9808a046c05b901901524084022855f083502a60128e271cf2033c05b80a9200a12bc02280eb025e34b402c8189028a031a0c4d01f203200947138bd90f0e1dcc059946c81d704cc02240b78152401402284a7203e02dc2629009023604bc73c8d2d00b21084059818928d902de022815b2042129c80f80a9200a12bc02280251c4e04bc696842100b2033c0af84f328a902a62548045041e00940549021203212bc0228e27023639e420d815f0b1502a60548d2d203212bc02280eb016e056c02280251c4e03bc0678bd90f0e1dcc099844d203e36aca4f964e82eb046c02240eb808a03ac0adc11b1cf103ae0a28045004a389c063c15b292236aa05bc04502663a3a054c12f008b05d477480b7203212a42539005203e15bc809804507ae05fa022c0b72032096477484a7203e15bc80980c707f2014c0fd84a9200a009c0ba80a9004a389c075802d0ed201143bf87dd048e105410a4247816e406477484a7203e15bc8098175015209640128e27048e048c6d594631cf1037e06f9008816f096405b8ee884b30964253927d203205d40128e2704e612d40bf427384e639e477480251c4e09642539019095640141f080eb101a30ea139c12704b33ba480f82590ada406212cc17509524014774901f0ade404c6968421089a36aca5987750fca0856a56817f888e40220bac1751dd1037e0128e27095240141f19023179e1bd41024025804a3ba406f8175a042158c2b3901f094e4062012c13301be408480f80250abe4062081c4492011039e1548dd2804b08541fc91e5019605d473c80e7099a132c06f902101ca05fc099901f020613cc0128ffd20123f2c13982932cca4f848118f6305b2169455d421582ea39e407384cb201212bc06f9021202603940a2817d1b561e0c8028561094a407a107c12f1a59037e06f818101c9037e06f80e683131dd43f294ac81bf03942698ee9099206647fe927d06ea3e4403786f6816f15b409e901e815302dc054821480a3032c24282471a5a008c2249009089a408425c844f005a31cc067815f01be1e2c12c8fcb00a20a0c004827301623ff43d083ef0cfa408a028c4492012113481084b9019e057c06f878b0fea3034802878d0f5e060c0508ffd05b609cc6429023041e0f740c483bb07823d8c1c485a323120142139c3710011096618c80ad204600241068cee843703b40298fcb004b086c0124247825e091c22690211dd20964004844f2c4a51a464f42599aaa159c80c424798e6091c12c88608447113481040b38166029c10ad013089a36aa028d4bd280d) (ReplayFast.packedGroup 6 0x42e48f94505a1722b2a281d0b90f09057e85c815e8a0342e460143b9a1720ee227cd0b92b1d063685c818c89ef42e4b2c44eda172590a274d0b91c49139e85c954489bb42e4a9544dba172499a26cd0b91075135685c920689a742e48fc44d1a17222ca267d0b91161133685c8966899742e44ae44c9a1722da2263d0b912c9131685c8900898742e447f44bfa1722b3225ed0b9153512ee85c8abe896342e455a44aba17228aa252d0b91471127e85c89ec893b42e44e1449ba172288a24cd0b912f5123e85c89a0890b42e45764483a172296223cd0b9139511a685c8af688cf42e459b445fa1722d5222ed0b91511115e85c89de889f42e44ff444ba17226c2222d0b913b110f685c89da887342e45a44433a1722c32218d0b9168910be85c8ad0885b42e45b2442ba17228ea214d0b91661108685c8b70883742e45844409a1722d72203d0b916b10ff685c8b6a87f342e44af43f3a17229221f8d0b915190fbe85c898e87db42e453743eba17229e21f4d0b915090f7685c8b2c87af42e450d43d1a17226ea1e1d0b916390f0685c8aa8877b42e453343bba1722b821d0d0b916510e5e85c8b4e872742e44e9438fa17228ca1c5d0b916450e2685c8a7e86e742e457f436f8162483a056c0ad0926148c092813b21d214448ea8bc886d31ca4163c2c5073908fe2178d6483931c3424d83a0815b5b7485c80ad0ea5042e85c92b2815b02b408880ad26fa0e72056c0ad056202b432a810b0de25382056c10b0de202b432994e0815b42e43a78361010e1bcc6078ff702163fd464d80ad1cb9042e0e4810b092649fc0e4d0b90e1a19fc33a840d0c420724043823f0739072637983690e9e4e44000870d0cfe19d4206862106de0aac1b18ff71db207245df85010ace3fea0e4c1c9058d0dbe33f8675081a1c821b4c67f0e1a19d42068621161e072439082c6803342e411a80bb030e1cf43a980192bfd0c6609791b52bfd08560648214861f42e4a9e4305a17214fc29e8b4880af0c74175941d218501263689306806300c4024856700ad0bc69fa8ae2843351c4361420784324d2a0b0cc43040e05841b9837d1f0d0b6e32e838e84f711ac312827a85b3155c1b442d5a0be1cf481942ab855630a41a087f8856740f482185671ded0a5e38a9576852b4984149c57517f10a0e27185150ad60a3c0c1903484e714f4261414d83660532081c6cd020509ae2dd825985d216fa123c10b2929090e18e80f906664d7a107c705041d088e67f95511fad086e5b696d4829b0b0c19c84890a8603e4979879b0299085632f92e11751084e0258012841f0b0c1a284890bfa0acc244955e82c30ba418d8379188500ae0b081690056359a106c65f2209081e6218f7706de0dd47ba41f7a866537c00b41ef87ca53c20c5c66326ad05762eb804f0cb6393c18783c303de008203bc12500ed01260248ec080c71984031408d81f2146429c831f031500ce0468ac7006607dc564403380662b143a78033158a0234563820907a60c94012832314890236019968b158900ce1038ac9006608340ae899b040e2b2404686570066155455781b30b562a8c1078ac7187214642e48b211529083e019820715921554557815d133606cc2d594f9154505761038209159102361038ac90412266c1038ac90cc61b64046815d0366083cb82845b155e03140748f0918de1bea107cbf9040e2b2436c80c50ded05760468663040e2b248da81bb00125c1405e82a713f2197cb158e8d182502364cd80330a66081c564870b0e9a2b1c61c81b3148a4d4c046832310fe1d8419e89f902ba466c23789ad1545057628c851d15722a8c08d8836811b081c564874d158e00cc39e815d011a1464106c54f157105761039499159102364cd8207159206cc3a68c39158e00cc39e8533155e2914074832326a6466c439846f22c62a8c2a7852d15723bc46f5815d09f100ce1038ac900d600cc3a68ac68067081c56486630e22189c36c808d006606cc1068ab9041e4b9454a831f14fa2a8c28e846f064e466c43e853d0ebe2abc2be849709c61e62107c20d1572081c56486630e221b64a29808d04c20d7a106c207159200cc0d986d90c4e146429c85c9152a4b944fc819703d22a8a103c1f721722b1a0fdc341274107de0fb8a9503f62ae4102c11103f907ee29b81fb15462a5c31e910f065a0814a91899a840b07dc8718a9483f707dc1d88a9483ef07ec55181f70d8e29120fdc1fb2476101455c41fb933634fc0f28ab883ef4654439908703ee266c29f8d3f069a4bb4b4d8ab913f22b14386840d118d07de8ca8873210e458c5af8ab908121a5c29b8487155e46642ab805b158507ce2aa90ca815702aca5040c18e1e11140608af300d107063878167048200820adc15b0a764c8a0b6c557184d05ae170952082cb1b643a795ca82c7058c0b5816d02ca35120ded1f508b606aa0bfc45b14d905d69ed8ddc801f0a54007829682df08c41348609189105467db901b06ee3faa05dc12f002f005c0888150802f005c00182352bfe42e43a9823504c604249be831721d2377410e95a2802f02ec11a90b92bfe000c6288c3d0ea605bc00b40bb800602ea0b7d3912ae101660128059001101de093800080b30ddc7f840038db208d413193b5187a31443da95ff02ea05fc18b805922d64e5c3a186f12a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x12e191831f06361c0405481c317ea189c0ee80150802146c02580130c8e0a9c667866b19662154429869d0d321a6c01486c5107244bc3fd88490c7213f4abd94d3044a178c039839904d242c474282bb0b76045405296b3285e4db41cf404b863e0c8c05481dd002a070c5fa804b03ce14dc13e41dd83ba5cbc38580830c7e070c5fa8627063e0c8c0548519049626b44c09439002614e432382a7160611ac296955483bb07740e1872b063e0c8c0548c090a3226b42968cc083bb0c7c00981c317ea189c19180a90a3214dc180883308061074ad841c3863e0c8c054831b0386079c29b81dd149a571400996a1110a45dcb4891e1075a0b8402841dd8386079c18f8323015218f419d8a3e8387078c18f8323015208244c081c3002a012cb3a8a4f03930d7ca4c41c383a600a20dec145181203a43a041b18cb24a6a0d6c54101e5054618f864d02a2439443986990e3506ae257819181b64d920c7c9cf232906261db888506424c7c8d190aa830708d431c85e321f64912099c1331c8d05e629b853b08cd05ae80d8ee3286607720b4c51920810546114834b0c9a1cba0a7d12f22ee00fa0a3d1d50f5504a6192924f02e9043e29e93ca821756ac4c241018a460912054c0a914a1032e28e81b3032e14cc90040c38a3a279c4f5853908de0642014c6c70d8a294a00aca8f0776030c57186d101962b6c362812902162b64206870d0c8a18ac2498015022a196464585f5031e14ec5c78b7d110e0c6c28a92032c16142ca4989a501ee29349f8800d06a6036c8c994c30db6138c17181db040206c42b781ad03921ca413884c1059616e44478447021e070c79f40158776030c57186d101962b6c362812902162b6420686450cc6168c2de81470bea00a45be88890a2a20ccb059493002a269407b8100828f12bc84e851525520f3c43d87f3236104a656f80cb15b6030c57183bb067604a4442888b22ee1e7495485152d222b64206960b213a52544d285f501ee09ca094c6352292427cb528013022a08c48d3892f2729032e0618ae3077629343638fab0676523c56f859d039a4ca43dd87bd210e21e4065410b8a6e14645bf40cb8e3217ac48940c38196030c0b28ad8818708244d281b3021617d429e86d90776030c28c8adf0e9e44c40e9832d15b64aa4b56887b10e621f443f88352352458c3af876110ae00e466385f909c6139487f8b3b0dee0ba408a85bb07020e1436985a92a320c8c05c8c968217030c0f98ade81972b7c061c3bb0cc629349a9887f0ec2092c4d2913b151d016602c8a7a80cb2c84145910680b31024363832300ca030c204805907622c7c31683230d8e1c6443c887f0f7a1d8456080c985d64ca41bf81cd054208b2061c059065a438cac8409190f21ef4027406596b64d4c43c87bd009e2b0202cc05905d62b0202cc40906461b1c02c85f30e3221e43de8af905820b4a02ccaf90582102419186c7052e4dd43ea91ad10fe1c64921862d16a22c7c3de8128809f0afcac2402780e655ea00cc0270196032405e814709521bcc02c811b03720064074832d06d60db48648d891ef63de469494888033016418d8027028e1b9c25384a10216053c04884a90186032c21b86ef0de602f4064804f023606e4074801902a226fcaa680650d85006618d83b90a0205a4191831d00320eea02cc027028e1b9c25384a10216053c04884a90186032c21b86ef0de6032402681b9026203a402c8df3181203140bc405998d6016417986c28217051c01384a70306476c04881470952009c06180cb094e10dc05e8c09018a1cf408d81b91372042c0bc8d568123009c0a384a70de612a406480c301962e74111837706e2024406180cb02d6060e3a781b90236245a0b5cc090e7a04c45414091804e051c25086ef0dce02f406480cb009e553404886c300ca30220a7c11b28ed019623083290356006c0324147804e032c05e81b901d204c408d84a7018612a421b84a10192013c69c81470c1a0c620a3c025028e245c06292e307b9051e28681bd137e3422076c65102d501662708e23200240346958fc501da352a013c1bb028e009c37395bd004e1b9c277812f023604c40a38c0905c2128413190832bfe187410c4027894204bc08d81330262051c0c181890a1a00ec2778027002e00941ba924f00b1009e012814f004e0c4c1ba81e7055a1c9482141898952051c0988133023604bc27781bb030a085435786eb031213bc17085d52b6a1ea210ac1bb030a09e40c4826d0df243a41314189804a06240d2c245010d06260128145059e515c69c843f0a020c7419190830775060e27786d90e8a09e461e4179963614641ee41478262051c10a84ef05c1051e10a81bb030e432c0dd8215025e05e40c18187034a06242f386532c4a18d492786e7028d062630e95fe828f179c32981890616051c3d3430b86161e9a1bacad5063a337a10ac1bb042a092c60442158376060c0c38215025e014461e8c5117b5085609783750a4206ec0c38215243514860dd8183030e0d8415681a486eb06ec0bc818706b6302400b91d5004e425a0ccc5210dba391c37b8f1f084e01bc0048375208206641d145219c8e0604290906920de1594830452181962f7228fc41b058610ba0f8d0b903e1079e85c81e6810f42e40434513a1722f8a036d0b900d9144685c95328a1f) (ReplayFast.packedGroup 6 0x8ec699831b1bc23bdc0ee903d03764e4405e90371b6602ac3ba87710ef21dec40383e5001202c4011933b054e0a8c23b81ef01ca107c0994075801208ec69980790636378477b81dd207a05140dc817b208606040be81771c5e3a0425980ef00ea477c0e74181886a36ca0bdc1451a66008c0ee903d001205ec0c281811d0216bc6d986831c5e026c07782a304ee0dbc1ea90d884770c6c6f0812f1ded01e603c8fd284470c740094219877a145c1f541f7887207dc10c849a83ef09bc0fb421989620424ac5823b2a4a0d5c18d82bd07da0bac258833b040220c429980a12559080619d8887111a480c3b08ef506fe076c150917c83ef56ac1aa41f1a4a626fa0eec4eb0031072e0f8831d002906f601784568347005c012400d8a460f7c092800c805f068c01784e9037a20cc21e84990c8e592c1e881cb23521ecc385865d080607a416d844b00c233a40ed80852a7211140ea85bb0cda11ac23181dd076a38fc24e41d58c6e42c41d383948397068c01784e9037a20cc3d9843d0932191c1c9862513ae19a422285bb2ac2076c030844b2c9607a41e841bd8f8e06f429981cb03aa098423c41d5805e137424785330a6a12740ea8097088a1b5491683ee83ab076c89c830e839706f43eb802f039611e429a81c90939072e2258533005e1264247939d1085070e36c835f2bd106f60de844b040a06f422581c307620ee20e1c479037a068c21e802f0932133c26881c3044e0f420e1c1bd0762112a0dec7d7005e1264a2883ee805f068c21e804307a218a401786d906b241ecaf4849d018a11bc23c83b90802484440d87fd08460e640de84ad28f60c0c0929272837b04fc0939540805f00bc0d7c5550e2d00be247849d0896010c1e881a3065e00bcb6e8478805f10f423786d708960b0c31485350912100428b92110b56426440d8819103e458c0da85050ffa480c3b0882307de06bc211922d0ae60bac1f0802f06fd068e1e981f3093a432c247816508f219440f486350e4208d419282a507a2110cadc83112422126439e881b212246a42dd9247278e11120cbc99d234e00720c1c0170a6e053c2028885251905fe00b814f1af1058632c83e88287148c28341418c5a14746af412990fe2234855403f903e21fc01f4077802e01dc953410b802e336a080c5330915037624b907d0ab202a607b8515252d01de8ac913a809718e411a82c527b607540e582852b39005e02583b100ee02a40258323002e03dc0848129038610ec06e85371ad618f453240dd864602a421d804b002e042409480770215005e00b8077181202a4025831b01ba04a4080851507720a5448b810f037904a600b807701520c8c02c8a691322077c545410181ba01dc05483230202042e6088a7700e2261a080c04b01ba420c196831b002e2c449be870f06460e4408540dd802e01dc604804b01ba0c6c9be90e3020204a40c380ba82531b74183946b1aca041c16c90c1028104068ea926081bb0c6c025958b002e01dc60480a90646438c84b832d057a1ad406e86390bc6166c0c1825f020209440d181428203178c18d93b50102014a06ec0dd02be040203bc04b00ee031e31a80c681bb042c6088a4313ce29cc28e80dc821718f430c8a61148218ac62c407780960c6c11a80cb037601da061d5872b3901de31a804b046a030c387831b00ee1bbc08586b7018202cc0b3410b8096005c588959d0096030c03b86f3063608d4065801710de058415b803a80ef012c00b831b021600040948077162104a6a7f812b0655042e18d804b002e042c094832b0636048ca7f4129ab3a0394988410b846a18d43878bd7054a217a061c31b0096005c0618129046a032c01d810b065504a615b9617060d042e08582b70562567417a94fc821708d409195fe81970ae48f140c38c6a194c58940178096005c865874f0ca2306c899826d2121005e0bf810b0a2a012c054832306360ec400b8c11130e290c53b81b3067211bc06181972d5a279c539954106b20ebc090812920da3bb2061c323015205fc00b8987036629dc02583b118220c6c299853d22d629ac06180e50195005e085804b046a05fc191831b002e07dc093831483ef0ec41ac935720da46d4093835901ca4d5c8ea83b10db207dc90084a7008e1bf41bc883f0b9a260c4c685ab1309005e18d812903ee04f400b41f78db21cf40d14129846a0c540958121025205820bfd5ab0095042e02595ab0215051e8b58d2103ee3372087d1b50175042e02583b10646080428c810b003a263419c80e5021e15540a38a6d0e7a463a0a3ce4701b605fa087c10f240229b2085c04b0762080428c8323063e3a3410c8893112a260c2378223028e0d644b582270a6614d407292010215051e1d8831b260a3564a3d947d028d088e1d8898303524e4407285ab172e042c900811b0e7a420a10cc04b0762080428c823506460c6c0d9853903be290419c96b701ca086408d83148433080429c81b30a320c8c0ef8a4106725adc74686d904321cf4900810f0be9086621286fa842b0b5483041df8a7214640ef4201809602a41918c11130e290c53b851d08de06cc19c82012d6e065c9c889e706b240ca100c3230152261c29e80e5239a29aa0eec55508c9070e19d834112fd040653880591502336452540a980960c6c08040a58c560a9c9eb8bd30229)) (q (ReplayFast.packedGroup 6 0x1d8401a81951cd1077628c81dd1c6209844cc41dd84c2261a0e7c1b72b561b6400e94992bd200d419b8e31130a261c0858519130614b47ca41b78e5656ac0de406b836e01aa0dccc5506b60074a358c9b01d235940dd827504ad06de00e822123aa1b6400e8555018a1bea081c625020506ae19c827280af0b0402b414b843e052a02dc31d00b50676b0e8df68337005c89f417b887608620bbc6b51bf102ce11c80b2825b005c5ab411f8e160b6a079c359041902e600b884081630c7417c4065828a311202dc33b1b91008e14e81ea803b016c0a2802306720072011c06500b60514058802301e62384471801d0a3214e40a781b30fc220941c083830aee15e417682ef01720f94408819b100903ce011805b028a03cc03b801c81e7008c28c80b0816f14640bf405b80b6092c05b80f318124982079c0b718120a4a06ac5572401016e02d8291016d016e01180b10a3202dc032805b065a05fc0d789dc80b7008c058814f110a526402d89dc816f02c401180b7138203544ee86970d8e263206ac0b7138203544d78023016212240558cdb137206fc4e886c50bda007206ac0b713820354011862d076226e206ac01d004602c428c84890e02005c66d871d137221e40df89d11ca6263205bc24b016213c41fa80230a3202dc5a3817f06762aca05bc0b10046042c05884f107ea008c28c80b70d8a035400b80f281ab2cbc0df8b66816f02c4011851908322cbc29680b707622c2a05bc0230162106400b871b10f2302465e8489016e2b4a058c0d502ee05ec058814502ee035408f8110816304b40584191802e30240bec325004902c60588023002e03540bb82f72dd205ec4ee96a5110a45dc92189d1037e474c4dc41118222050a0bdc6d906d105de0bb96dd01a905de0968c1701aa0d8c604817702f6047c01189c113ba035c4c6417b9812047c058802303222d1c0bd819c82ef047c0588aeb035626ba099c53303e104b65af80d58046005c0968af502662724ad58b5b025a2bd409989c90162008c53b86c701aa21e44399203210e5bac8a481db184a28a2096c17d16b605dc096417d8266092c4e44177865e02c2096c0b10586047c59a86d7275204b2099c13300ca04b2099c11f016221e49018b35133e29da08fc0b1004604cc08f89c9002e29dc36382eb2d7a035208fc13302fa2d6c0588023002e05dc5149149110a45dc08f4177acfe05da0bed5ab02ef008c00b813302ee02c4011812d10e621fc84787611b2a569c4e4913b14ed05de0998af502662d6c0588023277a29da099d6dd18120a52058c0b11579035601192430e322d3431680d4825b008c08fd24323a62d3406ac1bf163502c65af801c80cb005c011405bad4a0072011c023087a06cc217805b080e019420d80f902f901ee27584910dba4a545e2813d1d15008e011806508360c7422e402384961084011832d00ca106c099805b080e02c4257842f0a3e58bc36885872ba6221490190a72ade430c22e85fb1af65bac9838453036e30ec0ff87b68047008c032841b0266016c20380b101aa108460483351d02410c07c85570879008e03d843d02ee047c1258022823f01ec21e8177026602c42ab8ffb025a047c27587ce82ef019420d80b1066a0cc421095a7085501ee09281b300ca106c19981450162046c76c949902ed0196032870f016201ec186885e8303155404b407b80f60356a4c80b080f7019407b81b9087a04cc02d840708420d04295881d27820602032d08300ca0d64215842f037210f40d981330162035439e8325212e4df464e95e707960ff40fc802103c201ec755949105110356032845b01610196841832d037210f40d9813300b6101c26583f9084214ac3af842f06ce542c368826f08ba221c44682bf05d6480c3b08ef505c656bc0ff80d500ca0f7428b8cc70af20f9423887b8837302c42ab81b92b5630220dcc0b1085e04cc6cc842106761b44b5288872406117498380d3240104ce02d813309ee1082099c05b080e092c29c843c80b7016cb748133087a02c400e81b320fa03dc0bec58908b905de210843d003a0d4c1b180239812008a02dc0b10a9205dc21080b1092e016c1fe8133087a05f420d834d236e2214853907d01ee007404390f082fb57ac0584177816204cc21e81b3213a41f42a584970502044409680871dc904ceb2080b1885e04cc058843d02ee56ac2104177826610c40be840702ee10ac1a8847f03030ec41ee4177826602c421e843102fa101c2a086d706761cc44439203184a076c916845c826710c4099842108360d1c0bb83dd08fe101c0bec0b116be10f20bbc133084210c429d841b068e1c1c058843d0dae1cc444281bf085a48ec20384891afe1172099c0b1049610f2058c43102ee1084058841b029a04ca058c14502ee108421880db01620d640748145067206cc6f1845d05d6109470740b188560d3c0bb84210162051421880db03020b942a784070e7a03a40be8e2a830310c406d81450a7a06cc0748ded021f0c9408740b1828a05dc21084310162036c03582e501d2391c36c95cb080e05f628b81e907b905ee07b814282ef10c422e899f0a8e480c6164133adba101a058c4310db210f420d801d2b96053420340ab8e56005c0de40799d9a3a6c1658ede80eb1b3c25840238236008c77b837923aa3f4a011c0750012) (q (ReplayFast.packedGroup 6 0xfba095c48f037a112c14688b70fbe0cec095828f06fd04ae0de848f0da2112c161802f051a4cc424c833b06c604ac2228649227a4ebc1128201051f0bac1f7412b837a1b44161933109320cec08e813d03b601541be812b056e52445f7828e851b123c22582c3005e0d8c0de833b06360a341bb82d71dea480c4438831227a14ec222817509390a3605b831b005e0d8c24781bd06760b5411881f1025601e41328c37219a0a3410642d58896123c0de833b0da2126432695fd11121ecc87e81db05a90b5e0ed82a1001e07a416ac13d061d003e1188605001e4baa169c3c105d60ef2165c48506e6120c10184bc85770fac17584ba834b0c6c29181a4803b39cc00e40038cc6000a100c201003907de0fb801c81db03b400e40cb8196007215cc3cd00390326064801c847f198c11f42b78d6e0072158c66305e107ce0f9801c8383070400e429985320072060c0c100390416082801c82cb059400e406980d20072075c0eb003908b6116801c818f031c00e42ad87a600720fac1f500390a9660d801c816702cc00e41e383c600720cfc19f00390a8e891801c853f301c00e4293a2fa0072148c35500390a3e602801c8517198c289428986560072143ce05003905660ac801c850b2f3400e42818cc639ba13ed5ff003909e6aeb801c833b198c0ce42778cc63592139cdef003909c6396801c84db2f0400e426989ae0072131c4ff0039095e170801c84a7363c00e42519b020072125c66309f108ee3319704847330fc00e4221854a007210fcbf3003908662ce801c842f0f2400e421584da0072106cb8b0039081633196f083ff53fc00e41d383a600720fcd5df0039059e0b3801c83e358fc00e41ef95e600720f5d5c3003907a633184e883bb198c27341d1918e00720e7d511003906e6865801c836f538400e41a9a73200720cad3f900390646331906c82eb469c00e416f8cc623ea0b5d1330039055e404801c829744c400e4147a492007209ed21f003904ae869801c824f173c00e41258bb60072090c663181104762e9801c82371d3c00e410f8d0e0072086c685003903fe340801c81eb19ec00e40f38cee007206fc6710039033632a801c818b194c00e40bb8ca2007205cc64f003902de31a801c815718bc00e40a38bce007204cc5e5003901e6158801c80ef1a2c00e406b89020072033c47b0039019615b801c809b1a4400e40318a6e02da008c0c70021009e0d487e28023438c1928109003a00443228003065a302401281a3089e4f241d890971112222c1eb86c110661d7c237964b06f64eb425585030a6e15e2008c003032228f2001d5ab040a004403383b10a06000c150872b003a009c0de897112ea02ac085846f1ac625cc0c08978804f1974026800300ce039419283b126ae41b48da8011065a081400e802729be01940d9803080cb068c00b873d1a8500c625583d70a7211bc07a8f0e804f0c949ab906d0a0600748ea937d01320b5c12981b300f22f2c237807707ad008616280208007081403380272b5608d4192803100ca000c39e806b04c64ed405194bb02424d2c18b40a3864a007400883b1004e019400180310e7a009400485330aaa31e405180f7037101ae09b812b286603944db4003864a04f40014065864a00c4196801d07620044ad586d90e5606f44b8897512da02ac4b5810b03464d544b9873d000a06a424880ff00060d94332402780220ec428195ab0e560074192803100ca06f44b889750172068c237887b0e7a1ff4013800280cb0c9401880110762140cad58065004a1cf4001810f02d50196192803100220ec428195ab00d602ec299810f028e2fac03240bb864a00c419680112b560ec400e96b501764e44072873d042a391c5e580db0aaa068c24d406b80220ec4281837b064a00c4ad580091f1a1cf40558fb70006043ca198ebf02ae3642033c359009b0c94018c01d009a4b5c36c80112dbe197403580f70e9614cc051803100ce08d40a582f480cf01ac36c874b25621b0411a93db0e1e00742aa808f18d2031437e806703a204740b74067811e0ab4066829f07ee019c22c80de819b0a1c5e794e480630074008804d25ae03dcb6f86d90cba01ac3a58533014608d42268d6501e60a7c0668030817b4d9c55040a38a06026405189f700ee12aa051c1b301460f5c23791b911f1028e0ef807713e5026624f89e703be2792026c3b1009901ae9ed82dc809b0134ad580aa809b4b5c026946b1aca315437981090376049c208404d803a00d410486d928a615540748add0cba0314018d3db2562561c5d185d72522085c16f809925d1004602686d928a609bc035804d00220c9405180310e7247549ed930526ae00742aa808f018a440c630404d84de0044ad580a300d61cf48da801d0e7601340938e8d051d028e008826f00d60c949ab801d212e420c8ea937d07621cf48368329107e0014ac3404da6ae2c848364031a7b6043401086d9014d004600e82a700d6065402680110e7a0514087401180d6013439e8195028a09bc00e80a30022220467b80050061028e9a28194809b06540a280a3009a03945d0404d814606540a2826f286602f43f39197009a04940ba40bda93203a2051c195028a09bc08d80bd0262028a08dc195028a039408d8d28832b01ac0db95ab003a191c05581cf0e7a07746b1884110fe) (ReplayFast.packedGroup 6 0x39c07885bb2a6e0bec308885f008903c63128593272654ea073d34b27ee1762064c52d0106032201ac52d010600d4064cd1702260e941ca4005800a048201ac0070492047c05780830a5a06fc064821d047600d40a483fb086d0326090926a815f02bc15086db0db206fc29680830c7e048406481730d660eac1ca826721d200d437f40c98db20ec409080af0d5e001c3768131135a329a057c00702621b6c36c8007076202a40df80830242002412780c909de1bb437582df181e0d848638f671a663f4c77b90451e7a03c405785c5192d032636d852d0d660eac8ea816f0dfd001e1d880a9037e14b431f80b500a2032400386db0d660eac8ea816f033a1bfa003c3b1015202d402880c9054218940df8083000e2ea4103872901cd001e31f810309264abc245839b000d040e1d880a90c4a02d402882a10192039e09080250dee079c2dd80170c8a2d8424183eb10a2421c39940c98542189427584ef02420b7c01281a503ce0dd400b87252d36120c24f8103111208a40b0888307d102d62968e8d02e60e5408f40a9837e0e2446d83b114a6236403e89e9015229cc0468405005e096c54040a9846218fc49740a5846258ca048c003024102260448511150e0fc4917908081130a9c021c64515625062005c00b034200ba01ac21d174900be0218035055a00bc0218035002e046c0be4035808600bc04480a5067600c401a8091057e0bac05481db027a02d429981332402098406989c70c923a0a05ac02f0d8e0cec021801702521efc3b080c881530cec36880172dd60f643e187cb22ee04a42b192a6812302240528035005e0cec01889872bd6044201ac043005e00d400b898101521b1c04840a5806a264c0448043016a02ac0ab81a907521c3c021802f002e26548e98873210e029416281c0816b0224021802f002e00cc9218873210e02d407389990a6e46640cb40e78e1e00bc00b924310e6421c16380a4816b00bc4bf86c70112265c34b811113310296017897f0d8e217c4cb8b850d2e19244cc899d0db61ca2044c9a3005e264436380351366010c00b808913aa490c43c887f0f7a1d8499481cd045a032403c952c8113264417582bf005e1b1c0218017043206a40e689bd05a256848ca40438086000c090802f002e00941928043805e189c01a801713021b1c02189b3024219145c789a7011213ac0178017004a2fe42dd8131160211ac2134043806a029410980150086004a052c035005e26049a9887b1066191c153964b002a189cad88475160a0f9c2dd86d910fa1d7c43991630f66227c450811f044a07544d589d70b8e029408a9629065a4dccab089a72bd214cc0ed89a904fe1464a07931900724a1a054c02f006a005c92191d3135606a400a40898a2a00d401789b30a4626a429b82ab02fd00d60178017025600d419782c301521c6c0aa929710f221cc07b87bd211e430c112808901ce25ac05a892e81cf005c02740b58c165252044c02f002e00d409580a90e3621cc84790c30bf60b0c197929702aa0224385966b10a61f843e181672cda07bc4b5819f016a592c4d68982816b26144b585f3005e005c38d88790e161c0405a837d135a06044c1898b08de4b2427a8cb8816b0aa44b58893112a18042f9802f002e1c6c43d87fd0e160e0405a81b5135a260c0de81e9031e108c1f180e683df00d4017812b0152005c048871a83d359a40dec0b508de15a42368a972c8a1ee20b3c02f002e1c6c43c87bd009e261a054c02f025600d4b3587e105ee005c054835f0462059c28c83b9130e18fc04180b10f761ef48478879217e430a0b3d6dd011102a6044802f0a3202a4b6e8986815300bc044803505d630bc0a54089805e04ac01a801725fa264405489c52cda01640de9243271e059c3168088837b0bac1619618815300d4197802f0256005c97e899105d60b0c04b89cd247a14640174097a0fa02a484e403582560bdc017801712fe0b0401a82ab1346589c06b81890d5a265c29986cd012e267201ac035033f1c2c17b81b90236067c184418f8bf617cc0c7802e82cf00bc00b803325fa2752095c12b005e1b1c3628017112a224c4bf89871312059c4c8870b03a6189c03e851912d61c7443d8873135a1ff4419908f1306430c23785fb046e534a0b3c405005d04ae01786c70d8a059c095897f131214949b5898282cf00bc36386c5112a224c4c4863903a601f44b58231125d04ae01786c71321022629289bc801b124c006404b81120efc256402f83d2012c1c9812b091e00bc1f781bd0da21c0c6bf8885016e059a017c1e902561aac34e802f037a07bc36e86db093a111420b811108f107be243870f04421b0a0f4c04b072604ac387848f037a0cec3688703221a22141f78d7f090e07a422286db0d860b141d883d1037a0e74071847883d306f419d86d1221a221c90183ef260e034c44287031afe121c44491a90b7a219425b849d0dba13ac8794167837a0cec36888312baa12640f7840d09b5012e10081e9025618e411a870f005e012c0b3420183d204ac24781bd06761b44322910d11121ff4419820107620f44314964b08de0a849da80732cd2069423c4201805e0a340f4c325025700bc2478363025608040de86d1067644340f482310542221c90183ef2dd6076ca98428d82420092100c48f025614140de864508a6)))) (q (q (ReplayFast.packedGroup 6 0xfc2fa95ad0fc2429c87880f7031a1034af64069800e00ac0348428812f001c015842901de0054034c003007e07cc2fa403f800e00ac214803f04b600ac0038429007e000c00a802f00fa0534b6e83c2807f001c015842902ca0f0c00e802f00fa074c1c5820307790076003802b041210a2003c03f002a0c9400e802b14d21b1c034803f002a005c003828d254e5b7c19680af155501a600e802b012d00fe00e80170056032c55582c3065e01a458f815f0a6a037401f8873235a458c73382fc80d301a402240cb8196145406e8873211e007400b802b155648e40678a1c81bb00740158017254e29a2067c017003a00ac555832f0196145483a88792406430c11282c30bea01a4017802b0aae05b414e9201078a2cac06982df0daa596c17340cb8bea00ac00e8069005e153404bc15f002e29a436392a710f21ef40278aaa80d301a42fa8145003a005c015808d163e050c07b8aab2ade1f4c0d54069803a00ac04696e7163d007603481b9003a156c03e401d80d2025c00e80150db2046ca6881f30bea06e429981d302ca0b0c36b80170196033c244803f18ba46b491c8a16819f2c64a878a1481971464281950f1631025e03481f30bea046c00b802f01d2036c0d98025026237c2034c003002a096c017808d00d21b1cb6e8a5e80d3000c00a825b00fa0b0c01783330c4e005cb3592990fc203dc03480dd275617d424380ce80d344ec52f403d868a036c714402b812e00ac192872b01e600f401a8069051100d603c83250e1e07449a8823501960a7c01a8239053100f6395802b01e6025c192803d162201940d140f38e5600ac04b967f052103c629f8d4881af0d0401740bf867e004204bc03d00561cac00dc121003500ae00a803d00564ef404b8a5f017e5b44445879d24a62d7c0fe8549005e03dc0d585f4817f005401e802b277a025c52f80bf02ea04f42fa81db0a7646ec4439203242a011205fc015007a00ac9de809714be0d1c531913d110a429c1348225039643d204bc015080a00f2015c02b002a290401e80d70bea0cd43638405012e2a82022cb5f005d00f61e08045063603c400a88b70fbe0cec16186d12ba6480c99883d7007a0ef4169922d2b5a02fa078c325008b0f041de82bf05a600f43688045002a072c998805b00aa0f5c0d980bf83b608c403c9633005d011601e83bd07821c3c05f83d72b1600bca8580ff008a17d205fc03d07820cec36895d5110e480c9168b8303b603c201ec3c106761cac32281210206044c14680ef002a0424ac583d72b3a0a9c15e86b502ee00241de82d31d0647540c580d30df239d412e80bf01e63494683803c82270f040819527110e480c322833b0da20c6c1de922d08a6076c15082a7014a0f5a081c3c1005e14fc0d98103063635ec1de4103805e0f04a93888724061cac09083bd0206267ca5d82f524c217d2081c1030e560484150802f03660c1c64d946b04ee09d47924103878200bca93888d0ec20b4cad740ff910e480c4cf83bc81e70f5c38783c10da2443444491a9110e1c0c2dd924707421b6c2e8838b1702121c24486c30bea0b14af340f1827a0e82077c2f70395039e70981f081c3303c1b082b2819f17b403e4093a10212ec2588093078103269d292008187005c0d640bd868200c2057c2eb10f221fc3de876126520dfc0e682a1039d027e12d802e81230f8c1b74063813e018c11e80ff053501f6b6e8091002e02bc001870b005e06cc03e949903020cb41af80bd157626b4550851d108221ec43f88330ec24b441358380817b077c04689ad002901f601781b3002e01f40ef808d0a72053c00a87e1067a26b4009407d805e06cc00b8627152623cc55688f100fa14f44fb89ad017902460578003005e12f40d980c306be113c0e19499178612ec04884b081871c2c01780af000612f406196dd0975030e11589ad078102be0a5811b015306e438580b701520a1411a957c8153046c05b814704ad02460a683f2805b06cc2c4402b802a0b04a14401980f258aa005d20100160064015802f034e00b47168e7f019e40fc81d828320760244224902c812303bca2783db096a2032016d201005600bc104800b005600bc0d3809128ee028405480af005a030c28c85370871030e50f893508ce14742fa908303d601f466f40af9b9a13cc23385610a3a38bc71485f50496019a054c0af01523732057c4b3015e112400c8561206102be25c8e7b015313cc29d80588123002c015802f034e38aca3b80a1012212cc00c9038812302440ad85370872420c66f895115a9024602c8a1f08ce05448418ae480570514005949102c600aa034c09100cb0c9411a8065024609f2032c065046a032c01d80a904421ba407982a5164201a408d870f177e128c08b800104e20382054c079021e046c0614069846a032c0dd40458442217a01ac0b70e1e01a4060828680370c940d140078a2a09140af4005800e02bc01a801b000a082a01ac0070a5a020c31f806f2aa9006e00380af23aa1bf2003c035015e001c18d80a90c4a06fc29680830c7e011411881ed0cb6099c0ec934b039a438400f801b1c6e16cc0ae85bb01920e642ca85930fde2154073870b0c362dcc1f840e790be1fc2064c52d059d011601a80af000e0c6c05481bf0a5a18fc06490e104920b3c0e683990b2a127c1538009000a) (q (ReplayFast.packedGroup 6 0x1f4017800505d600ac01681b3048500b6004807d000a0baca83870b135a12aa015c00900fa00bc41b80f70059008e00d80030046005401180090e1600bcb6e81bf08d20b2ca4c89ad06bd008e004807d0046001c0158017005e0ce436393531c620bac43c887f00261ef43b082312b3500ae01f8023802e002403e84150426191c1538e31199e024200dc00300360fc42198015001200bc0d98bc3147a048401180f70b124202011c02f106e016407c8be11359006e001812100120aac1b1801b0046001c291851d2081008e0f2801b800600241b182ab024200bc02c803d0a5a05a2001c0030036000c004802f024206cc1d88325000e0a340d280590b560a5421c401d86ae12f2008c17909360f1c1f6400984b6008c090803700220fc451e82a70012062c00e8007032211bc8ea908105d63f9a00ec4030a5a06fc1d89095099209ec219401184b60484011803700a22d7c3228073003a100c29681bf0c7e020c00283b1059e42541d5847d00560044255838f063a1ccc31286c92666221c44682250f7a1d8402180b103b900ae0158625072e102c1b9402b854e010a00ec00716be00dc12d8121004600ac22784bb07e6130c26282c90a6e0072015c46f0c52549c4448885106644bcad8939b282e00aa01bc25b024201445af802304de0284b3f8231006e0054003864500de02241f5831d057612ec03484528113008c12d8121006e59fc00a8b5f00a209bc050800700de0cd4071406f8c52051423485370a2e11bcb478193090a1ff42ab966901363712028cb5f00a217e43008023006e001c200806f07d500de050825b028a048401b406facfe096c011805908d20c749d784ba80a317e42f8860104b62d7c0118051000e100414584ab07d6016419f806f08d20c7416088670e5e161c2b484de80df041c12d8b5f004612ac145959d09761ad40108e55014e117a028c52d0bf20ffc2f8860104b62d7c01183b1037e001416790950a1e04841d5847d00860a84153828b00a228f4008831b05822e7c17e404388d6002403796651c422fe40218089147901860718006807f0014003402384b62d7c00b802300b21914146803f0d321b1c192800514a205ec872403f84b6005c1468b5f0046016431396cf10f621cc3d990872a4e00fc039910d1a92066c19286cf012a027c89c81db13ee01845fe409fa72a2e6450f403f96be096c0118059007e096c5af802300b259fc38a403f802e5b3c43990872a4e4434367803f053a2ab204aca27170e0452039c0bf0e4901a6150965b00a900fe00b8627291e066c55d4027866a0bfa011c0170c4e009c28c871d10f620cc01180110c8e0a9cb258068804759fc00b86270a321c744399087004e00fc0c180312232549c1968a91012a008a01fc25b0242005c146826f0c4e146438e8873210e458c43d87fd004e2d7c0a280a1006e001c15882052af62bbc04d84eb0aae36fc01f8dc50ace360a008c011002500de13780ae804f0bdc12d80170c4e1464202871d10e6423c6a08d7d004e01cc500809f006e2892039c0170c4e146438e8873211e096c20282f71a8235f40908145014208c40398007015f020c5c989ac80e7005c31385190e3a21cc847840505ee35046be887f0ec221e43de887b0ffa04842378cdb2af629c455b807301361b1c17580b11b8636f411f8da2804f005c12d8121051a13ac2ab8027014200fc09f83a2807f051409a81391a5e00fa013c0170c4e1c74439908f05ee35046be887f0ec2280404f8c0f004e0382034c069000d027e00b86270e3a21ec3d988e917fe27ba04bc3250519024628e8d6280ff425c98280f7065a086c9e64069802e14b431f8083082a14640348091080655540a2825b024210fc6608dd908922eac1d98ba700fd024628c884110fa1d7c01785390122001c041863f0a5a5554235915c8123077c0174069851a096c05a802f007b077c0034025804a00e65af800c804b10cc21c8015000e10249088819103e480c8d6802507e2514451e80790462420403696330dae385a012c409005e10e40a69080802b00e401e800708de00542198121004a5904017833304aa4e442a483630565009600a8121007a001c219840902be08ac01781e7004a04fc01fc00708de066483080d329da155c14083a2807b13ac01cc015087200e4182908108660d140a286d70586001c1f8803d09c60034204815f25be083c2288819059a490201ec01500720c14003846f007a5ac43e4403d802a10e4840803901b61b5c2198345007900e6017801508722d7c003846f002a131c26684330c5210240af84010a6a484424490991036458c3fe88331046108c01f85fb045e592c33380390552024201fc629080211bc908881b0ffa108c1cc84330e0e00fc8ad87d10b02132495b8a86807f10cc3238a3d0c862a1c24490810dae0fc4840806d26ea1f549018509245a13240ed9444807b4c1c1f8402b893648442554015adba005401584690976096c276803d01d200bc15d939104ee06cc6ef403d800e11bc25d84ed005e119c01f80e9007a38f439e8e40807f14f404f402b802a00ac24280070456027a015c02b04b601f2015c0070056084c0a6809e8057001c314846f2296484200ec517044d005600a825b03910056ad381ae800f001c1698007003a00bc0348015005610a403e80970672) (ReplayFast.packedGroup 6 0x5b9c12385330072460c01740378006078a019c175157500ae0d98140804f000c05b40138006004c02c8125004e00dc00480590a32005c065871b10f21ef40278032804f000c00485190dde043c08680f50b760f3c9098399039a08540018081043e099c09f8395092a12b200ec031017a060c015801a8027000c2dd80df021e1bbc092811d01ea026401d85370de2028c08680050306004c1f48115063a0f1c40b84a5005e08c412f801d21c207d409d8264803b000c073804705d612fa009c003023a16ec06f810f0dde049404c803b000a060c29b86f1014604340449199111246a443681db004e120c00981f1007e00bc12f80e7003a0bac023403f800607c40a28034802700140c18013259a12f2013c0030b7614dc8cc8889235221b444290a7106a221c3668125066a00fc02192a328a20c7416080fd01f60e3ca7b89050d92164424680270081010e24f92cd07e500fe00183350b7614dc8cc8889235221b40ed888b0f3a043c00c8085014a00bc0d981708077001438a8005003e0e5c22f83eb08d219243669129227a4c4c364831d05822e6c93886ad2ba62214a7b838d01a21fbc3de90a70b220bf402e804f0081007e01d801f227a04b42f9888514e6398c578403b94ea04543638b75157500aeb3f802e803f1b343248017253a04b49864009803e0024024802b00a2001401f80608013000c00f81f90006007c021812703ae06fc05c80ab2536083415b8441171201ac01d8008808700ac00f804300a3000c03c80cd015608640ac90cd0526006404880a10181010e001804900c2025c01fc03f00ca0bac028809b068500ae001801f0156019411a82310466018404a80432656015c02481e10055015e00f82310361010e001801f04920862015c07101363d6a00fc005000600fc028802b0086015c067806100f201ec0f1800300f2033427586dd016e001c04984010fb600bc04182630116007c6138ba301cd01ee00184eb092202dc256813f00f5020e001811d042e07b42df946b00a5015e001802b0086020c01f86c900ca0afc2bf8057109a078c003402b8006033c0158060819f0144032803f05d6020c36494d4802b000c00a40cb8d8a1b1c01b40758da201d205fc0b70462437400c40bba2ee053c921805923a6001c4178af1066a0624539406d89a601b402840259a6210d46d7400f800e024c281800f078e05ea004c009004900e60048038801b002400640b5801204ca058c009028502be00481f680b3002402c40a980120a5a053c00912f9027e00482aa813700240f3409780120a42036c00900d90256004850e8003002400040938012057a048c00923f5023e0048d048113002426c40838012132203fc00915dd01f60048a2480e70024538407180120d82037c0090ab901a60048ab680cb00248404061801228f202bc0090871014600484328093002454340438012102201fc00907e100f60048b3e806f0024540403580120d8a016c003005708c41344019819a0062013c6d1009e015c3dd85fb0bfe421c847876d0e6a13d401340238012044200dc07301ad005605b80c502d6051c10a8104801f147428b84688013000c0a58003023608240544005800a000c0dc80bb0572046c22180b7032a03b2002c003018e000c1108003212e567403280348007005400d800f002e00240178003068204040028d488037002401780030a7e001c0078017001200bc00183410a3a181a00ac00f001200bc0018015002e00141a080f0800b1b1c00240158006003c00b8009005e0d040788003001200bc00780070c1e00543638a42802b00240178003001e054c0028003001200bc00786b1110a45dc00b91d3000d003e0018009005e07ec44388852406429c007870d002a021c01180070c7e00ac52a89ad0036127c91c8482805700bc0fd888d0ec2221485388890f660d041f984bd06924dd42278225125d008e00480030e5600541b180030e560484004802f068206cc2378ef7272240da00dc99f153e121200ac00f001200bc001832507620914003851500e1003e004802f000607ec44290a7110e480c322872b0e06003c00d801500460fcc258939f0d9e122425e83250762001c049840101ee01fc9be8b11057a023c3308905220600ca011c009000600bc0fd88872406003c00a834100460fb460c8483076211fc0034023801200bc00181fb110a429c44392030682267c9cf802b090900560178341097613b402483ea801f0024017800303f6221c901800f09760facb7581db2272117c001872b001200bc1f584bb057e07ec4439203068204843cf400f80460024017800303f622148538887240600dc9cf802d097a003cb75801503b62e0c5f3400f801200bc00181fb110a429c9cf831b111a1d8444392030e560d8c25e96eb05d6076cadb800e806f002401780030a8a07ec44290a7225e0fcc016848301f211cc300800502f613ea016c009005e000c1a0802b87620182011c003004600ac004802f0a8a0ad4004802f0006205c3958097090500ae004802f0006205c39580970979008e004802f000607ec446876109760aecad6401b8a7e00ba00ac223093d000e004801b00fa008c001835d0012001400380170c4e01f4017846f0a3a1c7443d887310fe1b647468833211e1d8486195ad0bf60ba49d940038036008c00180150012))) (q (ReplayFast.packedGroup 5 0x5e40378c7f00c603a408c800a802300140008034801f000c006800100de003c003852d0545003e0108005001200040178341001a008c06c8009001a00840028001005e0d04011817909560f1c1f54001800a0034004802102f200042968007001e02540118025002211fc1e384aa804b00941f5400f800600042968007000a0034004802102f2028400c807500da076c3988023110e480c0078e5f2dd60aec012c47f07d9003e25d847f096100060018001004e028400780b7020e01e400c813b03ea071402590e0801f000c00080a1004e02dc0838079016608c405f804b288d00060138005001a00240108179012a00c4000800303d6003c0158145030e061409780248063000c0028021012a009c0a2800d001205e40f5800f006200dc0388003018a2a7463e8443089a09340124037828a04d40c38185004900c6001800d001200840bc800503d6003c04a802b80e240fa013c003002a13bc271800d002602dc12b8027056e08c4050963300d6014c05f82112e4d009e0018257000600140108095001a00240bc80150026031412881b7000e003c2358573104618c4843949b08cd008e234847f090900860028027004200ac003851d002e0c9c4399087004e0034004949b00462b92015c017000600540d48027001a004c0048715005622148bb80bb2486023a015d49b227a32440e34027802a00340098009003b146405e8031003600bcb3f801c80474bfc5564021801a02a200ec0c3080a0074018833b2d0900360068007000600e412984ef04ad00365af8021034a00bc05a800d09c600aa010c0030042009c24280af0045009e1f680090962016c0d98044804300145af8009005e0d04a4d888b0f3a221485380870e1a0054249800d0162008407b82bd05fe06ac25e40218dce1b0a004c0030012005c01b80070a3a0c9c43e875f00760164085803f0042009c063807e804f000c004810b002a147400b832710fa1d7c01d801310e6423c013806924720adc03e40278006002428e8017064e21ec3fe810b10f21ef423594d30732055c01e806900121b1400b804f00e50086001803f002a002401b80070a3a005c193887d0ebe00ec02c887b0ffa0084013846b00ee534c1cc807a804f000c00a803f02da0f140048037000e147400b832710fa1d7c01d8013018a009c12b804c8043000c2ab816d07961c3c42f8021058a090404e840f038209b49d8403f800600dc0038009002a147400b832710fa1d7c01d80590216004c43f87610c5a031401781b3011a14e465c846b007e4bdc2df82e9070e0e04150832d009a09cc304885f0f460a4c053403f800a01fa01dc40d24a6) (q (ReplayFast.packedGroup 4 0x221c90186d10002155c26a80c8801f000c00784bb0576117c02a834303b612ac050801880230044003806c80230024003800d08d214dc241800b005e000425e86d11062221c901930701a60352003c00b005e0004b2080070022000c0048405000205d453a86cd0c9243940f1843a8023000c0048007080a0cd400083b7277a221489e8032800f000c0068009002a004c00e8a51001600bc00080c502ea155c08a8011000e09e420180670036104c075801e8023002400a8013003a02a4a5f400d808a002e005801700060044006800b001200541a08021021a049408e8029022a202c95a80068043005400880ad0b7e0002008c00b001214fc000801500260d040d981290ec209641c0400d8016002429f8001002a0d3400b90a502522dec07b91ad10e64c7c8e98885000e4e1c00980ba80170024006800b001e2dec3ef83410a7e13542c38011004600240d98020804713542c3802d093d008602d802d089d004615d9234801f021c18e83ea801b002c004853f08d206cc24180871af612f2005c01509e2004c00085bf028a51ac0dd84eb092200d404f86dd001206cc1578bef01ca1b0c88a845508b2017a000c003001e0024000802f001a01bc00882af001604e409b81fe8017000c0078011019a00340108009000a00040178341002a) (ReplayFast.packedGroup 1 0x2800900220cd40018011002a00340098007001600bc000800902ea003c29b801707e60f1c22780a10b7e522c00c40178002096400485371062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35765 : (runProg 6 (evenMask 217) (s35765,get4 s35765 0) p35765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h78 h86 h91 h96 h103 h106 h112 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s35765 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z7744,(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R Z5221 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6338,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),Z7230,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3880,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1153,(R Z5407 u90 90),Z1153,Z1153⟩,⟨(R u103 Z2066 103),Z6594,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2900,(R Z7369 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R Z621 u14 14),(R Z4363 u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1471,Z5576,Z1471,Z1471⟩,⟨Z2322,(R Z6792 u64 64),Z2322,Z2322⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7466,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z738,(R Z4938 u90 90),Z738,Z738⟩,⟨(R (R u32 Z1629 32) u64 64),Z5990,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6944,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,Z7640,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3756,(R Z7767 u64 64),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u68 Z1015 68),Z5281,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1942,Z6410,Z1942,Z1942⟩,⟨(R u117 Z2752 117),Z7251,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u103 Z327 103),Z4067,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1182,(R Z5446 u91 91),Z1182,Z1182⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6658,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z2920 57),Z7412,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4420,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1507,Z5694,Z1507,Z1507⟩,⟨(R u106 Z2380 106),Z6835,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3200,Z7486,Z3200,Z3200⟩⟩,⟨⟨Z754,(R Z4964 u91 91),Z754,Z754⟩,⟨(R Z1738 u42 42),Z6058,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2611 u122 122),Z6990,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3488,Z7665,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3794,(R Z7793 u64 64),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R Z5315 u90 90) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2004 103),Z6478,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2806,(R Z7282 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z4220,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R Z5487 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2214,(R Z6700 u64 64),Z2214,Z2214⟩,⟨(R u121 Z2944 121),Z7431,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4616,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1563 32),Z5807,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2413,(R Z6880 u64 64),Z2413,Z2413⟩,⟨Z3257,Z7552,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z840 65),Z5025,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u39 39),Z6194,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2672,Z7031,Z2672,Z2672⟩,⟨Z3572,Z7688,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3835,(R Z7839 u64 64),(R u65 Z206 65)⟩,⟨(R u86 Z1122 86),(R Z5357 u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u103 Z2025 103),Z6538,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7303,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z517,(R Z4297 u90 90),Z517,Z517⟩,⟨Z1363,Z5530,Z1363,Z1363⟩,⟨Z2241,Z6760,Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z7448,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z719,Z4716,Z719,Z719⟩,⟨(R (R Z1601 u91 91) u96 96),Z5855,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u48 Z2456 48),Z6923,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3339,Z7593,Z3339,Z3339⟩⟩,⟨⟨Z935,(R (R Z5193 u90 90) u91 91),Z935,Z935⟩,⟨(R u4 Z1833 4),(R Z6292 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2706 124),Z7192,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3615,Z7719,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7753 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),Z5229,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z6350,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),Z7236,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z295,Z3884,Z295,Z295⟩,⟨Z1163,(R Z5413 u90 90),Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z6610,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2904,Z7392,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z628 78),(R Z4368 u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1476,Z5582,Z1476,Z1476⟩,⟨Z2336,Z6812,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7473 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z742,(R Z4946 u90 90),Z742,Z742⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6971,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,Z7644,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7776,Z88⟩,⟨(R u53 Z1038 53),Z5288,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z6426,Z1961,Z1961⟩,⟨(R u53 Z2756 53),Z7259,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4092,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),(R Z5452 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6666,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z2927 57),Z7419,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4484,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),Z5700,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2384 78),Z6842,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3209 u122 122),Z7507,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z758,Z4971,Z758,Z758⟩,⟨(R u106 Z1746 106),Z6078,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,Z6998,Z2635,Z2635⟩,⟨Z3495,Z7673,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3803,Z7813,(R u68 Z162 68)⟩,⟨(R u86 Z1107 86),(R (R Z5325 u90 90) u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u103 Z2010 103),(R Z6492 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2817 53),Z7290,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4240,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1290,(R Z5498 u91 91),Z1290,Z1290⟩,⟨Z2222,Z6716,Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7435,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z707,Z4636,Z707,Z707⟩,⟨Z1567,Z5816,Z1567,Z1567⟩,⟨(R u103 Z2438 103),Z6905,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3261,Z7562,Z3261,Z3261⟩⟩,⟨⟨(R u65 Z854 65),Z5032,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,Z6212,Z1799,Z1799⟩,⟨(R Z2690 u60 60),Z7173,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3578,Z7695,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3841,(R Z7845 u64 64),(R u65 Z213 65)⟩,⟨(R u86 Z1126 86),(R Z5362 u90 90),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u103 Z2029 103),Z6552,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2881 u64 64),Z7326,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4309 u90 90),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1394,Z5554,Z1394,Z1394⟩,⟨(R (R Z2266 u42 42) u60 60),Z6773,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3085 124),(R Z7452 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z723,Z4732,Z723,Z723⟩,⟨(R Z1605 u91 91),Z5862,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u48 Z2463 48),(R Z6931 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3353,Z7619,Z3353,Z3353⟩⟩,⟨⟨Z944,(R Z5202 u90 90),Z944,Z944⟩,⟨(R u4 Z1838 4),Z6306,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,Z7196,Z2715,Z2715⟩,⟨Z3633,Z7724,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,Z7757,(R u1 Z17 1)⟩,⟨(R u68 Z999 68),Z5234,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z6370,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),Z7240,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z306 u39 39),Z4056,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1169,(R Z5422 u91 91),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6626 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2908,Z7398,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z635 78),Z4400,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1495,Z5674,Z1495,Z1495⟩,⟨Z2346,Z6821,Z2346,Z2346⟩,⟨Z3158,Z7477,Z3158,Z3158⟩⟩,⟨⟨Z746,(R Z4951 u90 90),Z746,Z746⟩,⟨(R u65 Z1692 65),Z6022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z6978,Z2582,Z2582⟩,⟨Z3441,(R Z7651 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,Z7782,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5299,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1965,Z6450,Z1965,Z1965⟩,⟨(R u117 Z2781 117),Z7266,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4113,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1212 86),(R Z5476 u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2194,Z6680,Z2194,Z2194⟩,⟨(R u121 Z2936 121),Z7423,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z4508,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u32 Z1555 32),Z5707,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u78 Z2394 78),Z6852,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3234 u64 64),Z7518,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u48 Z767 48),Z4977,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u106 Z1755 106),Z6094,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2660,Z7006,Z2660,Z2660⟩,⟨Z3539,(R Z7677 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3826,Z7827,(R u68 Z173 68)⟩,⟨(R u86 Z1114 86),(R Z5332 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2014 103),Z6506,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2834 117),Z7294,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4256 u90 90) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1310,(R Z5504 u91 91),Z1310,Z1310⟩,⟨Z2233,Z6725,Z2233,Z2233⟩,⟨(R u57 Z3012 57),Z7440,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z711,Z4680,Z711,Z711⟩,⟨Z1571,Z5827,Z1571,Z1571⟩,⟨(R u103 Z2442 103),Z6909,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨(R u124 Z3301 124),Z7578,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z887 u22 22),Z5043,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u103 Z1808 103),(R Z6232 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2694 124),Z7181,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3589,Z7701,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z225,Z3868,(R Z7851 u64 64),Z225⟩,⟨Z1130,(R Z5389 u90 90),Z1130,Z1130⟩,⟨(R u48 Z2045 48),(R Z6566 u64 64),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2890,(R Z7342 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z563 4),(R Z4337 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1406 32),Z5560,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2295,Z6782,Z2295,Z2295⟩,⟨(R u124 Z3096 124),Z7457,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z729,Z4925,Z729,Z729⟩,⟨(R u32 Z1611 32),Z5871,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u48 Z2472 48),Z6935,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3372,Z7627,Z3372,Z3372⟩⟩,⟨⟨(R Z964 u91 91),(R Z5208 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),Z6318,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),(R Z7201 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,(R Z7731 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R Z7762 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z5254,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1929,Z6394,Z1929,Z1929⟩,⟨(R u117 Z2748 117),Z7246,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4061 u91 91),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1178,(R Z5427 u91 91),Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z6646,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z7403,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z651 u73 73),Z4405,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1499,Z5681,Z1499,Z1499⟩,⟨(R u48 Z2351 48),(R Z6828 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3180 u64 64),(R Z7482 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z750,(R Z4958 u91 91),Z750,Z750⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,⟨Z2602,Z6984,Z2602,Z2602⟩,⟨Z3460,Z7660,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,Z7787,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z5305,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1973,Z6462,Z1973,Z1973⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7277 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4192 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u86 Z1224 86),(R Z5482 u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2207,Z6692,Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z7427,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4600,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1559 32),Z5795,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u48 Z2405 48),(R Z6862 u64 64),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3245,Z7527,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z786 78),Z4998,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1779,(R Z6100 u64 64),Z1779,Z1779⟩,⟨Z2665,(R Z7021 u64 64),Z2665,Z2665⟩,⟨Z3550,Z7683,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3830,Z7833,(R u1 Z180 1)⟩,⟨(R u86 Z1118 86),(R Z5338 u90 90),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u103 Z2021 103),Z6518,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7298,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z506,(R Z4289 u90 90),Z506,Z506⟩,⟨Z1346,Z5524,Z1346,Z1346⟩,⟨Z2237,Z6752,Z2237,Z2237⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7444,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z715,Z4704,Z715,Z715⟩,⟨Z1594,Z5833,Z1594,Z1594⟩,⟨Z2446,Z6914,Z2446,Z2446⟩,⟨Z3323,(R Z7587 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5049,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u4 Z1825 4),Z6270,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2701 124),Z7188,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3595,Z7710,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),Z3876,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1141,(R Z5395 u90 90),Z1141,Z1141⟩,⟨(R u103 Z2057 103),Z6580,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2895,(R Z7361 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z615,(R Z4353 u91 91),Z615,Z615⟩,⟨Z1450,Z5565,Z1450,Z1450⟩,⟨Z2318,Z6787,Z2318,Z2318⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7461,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z734,Z4932,Z734,Z734⟩,⟨(R u32 Z1618 32),Z5970,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6939,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3380,Z7635,Z3380,Z3380⟩⟩,⟨⟨(R Z969 u91 91),(R Z5216 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1862 68),Z6330,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z7221,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3671,Z7737,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7746,(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z5223,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6340,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2736 53),Z7232,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3881,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1158,(R Z5408 u90 90),Z1158,Z1158⟩,⟨Z2072,(R Z6598 u64 64),Z2072,Z2072⟩,⟨Z2901,Z7373,Z2901,Z2901⟩⟩,⟨⟨(R Z622 u14 14),(R Z4364 u91 91),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1472,Z5577,Z1472,Z1472⟩,⟨Z2325,Z6795,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7468,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z739,(R Z4940 u90 90),Z739,Z739⟩,⟨(R (R u32 Z1630 32) u64 64),Z5994,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6945 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,Z7641,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R Z7768 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),Z5283,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,Z6414,Z1945,Z1945⟩,⟨Z2753,Z7253,Z2753,Z2753⟩⟩,⟨⟨Z328,Z4068,Z328,Z328⟩,⟨(R u32 Z1187 32),(R Z5448 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6660,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u57 Z2921 57),Z7413,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4477,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u32 Z1513 32),Z5696,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6837,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3205 u122 122),(R Z7487 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z755,(R Z4965 u91 91),Z755,Z755⟩,⟨(R u106 Z1740 106),Z6062,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2613,(R Z6991 u64 64),Z2613,Z2613⟩,⟨Z3489,(R Z7666 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3795,(R Z7795 u64 64),(R u4 Z156 4)⟩,⟨(R u86 Z1103 86),(R (R Z5319 u90 90) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u103 Z2005 103),Z6482,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2807 53),(R Z7286 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4224,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R Z5494 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,(R Z6708 u64 64),Z2215,Z2215⟩,⟨(R (R u121 Z2945 121) u122 122),Z7432,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 Z702 78),Z4620,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1564,Z5809,Z1564,Z1564⟩,⟨Z2414,(R Z6882 u64 64),Z2414,Z2414⟩,⟨Z3258,Z7553,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,Z6202,Z1794,Z1794⟩,⟨Z2673,(R Z7033 u64 64),Z2673,Z2673⟩,⟨Z3574,Z7691,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3837,(R Z7841 u64 64),(R u65 Z207 65)⟩,⟨(R u86 Z1123 86),(R Z5358 u90 90),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u103 Z2026 103),Z6545,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2859,Z7304,Z2859,Z2859⟩⟩,⟨⟨Z518,(R Z4299 u90 90),Z518,Z518⟩,⟨Z1364,Z5531,Z1364,Z1364⟩,⟨Z2242,(R Z6763 u64 64),Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7449,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z720,Z4720,Z720,Z720⟩,⟨(R (R Z1602 u91 91) u96 96),Z5856,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u48 Z2458 48),Z6925,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3341,(R Z7596 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z938,(R Z5194 u90 90),Z938,Z938⟩,⟨(R u4 Z1834 4),Z6294,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2707 124),Z7193,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3619,Z7720,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3721,Z7754,(R u1 Z14 1)⟩,⟨(R u4 Z987 4),Z5230,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6354,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2740 117),(R Z7237 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z302,Z3885,Z302,Z302⟩,⟨Z1164,(R Z5414 u90 90),Z1164,Z1164⟩,⟨(R u57 Z2097 57),Z6614,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2905,(R Z7394 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z629 78),Z4376,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1484,Z5583,Z1484,Z1484⟩,⟨Z2342,Z6818,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7474,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z743,(R Z4947 u90 90),Z743,Z743⟩,⟨(R u1 Z1663 1),Z6010,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6972,Z2560,Z2560⟩,⟨Z3427,Z7646,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,Z7778,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1039 53),Z5290,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1962,Z6428,Z1962,Z1962⟩,⟨(R u53 Z2758 53),Z7261,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4100,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1205 u22 22),(R Z5453 u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6670 u64 64),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u57 Z2928 57),Z7420,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4492,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5701,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u106 Z2391 106),Z6844,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3211,Z7510,Z3211,Z3211⟩⟩,⟨⟨(R u32 Z764 32),Z4973,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u106 Z1749 106),Z6082,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,(R Z7000 u64 64),Z2639,Z2639⟩,⟨Z3498,Z7674,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R Z7814 u64 64),(R u68 Z163 68)⟩,⟨(R u86 Z1108 86),(R (R Z5326 u90 90) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u103 Z2011 103),Z6494,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2819 53),(R Z7291 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4245,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1299,(R Z5499 u91 91),Z1299,Z1299⟩,⟨Z2224,Z6719,Z2224,Z2224⟩,⟨Z2999,Z7436,Z2999,Z2999⟩⟩,⟨⟨Z708,Z4644,Z708,Z708⟩,⟨Z1568,Z5823,Z1568,Z1568⟩,⟨Z2439,Z6906,Z2439,Z2439⟩,⟨Z3263,Z7567,Z3263,Z3263⟩⟩,⟨⟨Z859,Z5034,Z859,Z859⟩,⟨(R u103 Z1802 103),Z6214,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2691 u60 60),Z7176,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3579,(R Z7696 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3854,(R Z7847 u64 64),(R u65 Z214 65)⟩,⟨(R u86 Z1127 86),(R Z5382 u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2030,Z6556,Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z7334,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4312 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1395 32),Z5555,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6779,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z3086 124),Z7453,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z724,(R Z4921 u90 90),Z724,Z724⟩,⟨(R u32 Z1607 32),Z5864,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u48 Z2465 48),Z6932,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3355,Z7620,Z3355,Z3355⟩⟩,⟨⟨Z947,(R Z5204 u90 90),Z947,Z947⟩,⟨(R u68 Z1848 68),Z6310,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z7198,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3635,Z7727,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R Z7758 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z5249,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),Z6374,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),Z7242,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z307 u39 39),(R Z4057 u90 90),(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1172,(R Z5423 u91 91),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6630,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2909,Z7399,Z2909,Z2909⟩⟩,⟨⟨Z639,Z4401,Z639,Z639⟩,⟨Z1496,Z5676,Z1496,Z1496⟩,⟨Z2347,Z6823,Z2347,Z2347⟩,⟨Z3175,(R Z7478 u64 64),Z3175,Z3175⟩⟩,⟨⟨Z747,(R Z4952 u91 91),Z747,Z747⟩,⟨(R u65 Z1700 65),(R Z6028 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2583,Z6979,Z2583,Z2583⟩,⟨Z3443,Z7655,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,Z7783,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5301,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1968,Z6454,Z1968,Z1968⟩,⟨(R u117 Z2782 117),Z7268,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4115,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1215,(R Z5477 u91 91),Z1215,Z1215⟩,⟨Z2196,Z6682,Z2196,Z2196⟩,⟨(R u121 Z2937 121),Z7424,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z4512,(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨(R u32 Z1556 32),Z5790,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2401,(R Z6855 u64 64),Z2401,Z2401⟩,⟨(R Z3235 u64 64),Z7520,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z4978,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R Z1761 u66 66),(R Z6097 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2661,(R Z7008 u64 64),Z2661,Z2661⟩,⟨Z3540,Z7679,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3827,(R Z7829 u64 64),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u86 Z1115 86),(R Z5334 u90 90),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2016 103),Z6510,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7295,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z493,(R Z4260 u90 90),Z493,Z493⟩,⟨(R Z1311 u10 10),(R Z5505 u91 91),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2234,Z6728,Z2234,Z2234⟩,⟨(R u57 Z3013 57),Z7441,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z712,Z4688,Z712,Z712⟩,⟨Z1572,Z5828,Z1572,Z1572⟩,⟨Z2443,Z6910,Z2443,Z2443⟩,⟨(R (R Z3314 u96 96) u112 112),Z7582,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z888,Z5045,Z888,Z888⟩,⟨Z1815,Z6234,Z1815,Z1815⟩,⟨(R u124 Z2697 124),Z7184,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3591,(R Z7704 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z228,Z3873,Z228,Z228⟩,⟨Z1134,(R Z5391 u90 90),Z1134,Z1134⟩,⟨(R u48 Z2047 48),(R Z6568 u64 64),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2891,Z7347,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z564 4),(R Z4339 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u60 60),Z5561,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2299,Z6783,Z2299,Z2299⟩,⟨(R u124 Z3097 124),Z7458,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z730,Z4928,Z730,Z730⟩,⟨(R u32 Z1612 32),Z5954,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6936,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3373,(R Z7629 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z966,(R Z5210 u91 91),Z966,Z966⟩,⟨(R u68 Z1857 68),Z6322,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z7209,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,Z7733,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,Z7763,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5256,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,(R Z6398 u64 64),Z1935,Z1935⟩,⟨(R u117 Z2749 117),(R Z7247 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z321,(R Z4063 u91 91),Z321,Z321⟩,⟨Z1179,(R Z5429 u91 91),Z1179,Z1179⟩,⟨(R u121 Z2126 121),(R Z6650 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2916 57),Z7405,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4407,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1500,Z5683,Z1500,Z1500⟩,⟨Z2356,Z6829,Z2356,Z2356⟩,⟨(R Z3181 u64 64),Z7483,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z751,(R Z4960 u91 91),Z751,Z751⟩,⟨(R Z1734 u42 42),Z6046,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2607 u122 122),Z6986,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3462,Z7661,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3789,Z7788,(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z5308,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1974,Z6466,Z1974,Z1974⟩,⟨(R u117 Z2787 117),Z7279,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4196 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),(R Z5483 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2209,Z6694,Z2209,Z2209⟩,⟨(R u121 Z2941 121),Z7428,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z4604,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u32 Z1560 32),Z5802,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u48 Z2407 48),Z6872,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3246,(R Z7530 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5000,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R Z1787 u39 39),Z6174,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2666,Z7023,Z2666,Z2666⟩,⟨Z3563,(R Z7684 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3831,Z7834,(R u1 Z186 1)⟩,⟨(R u86 Z1119 86),(R Z5339 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u103 Z2022 103),Z6526,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2845 117),Z7299,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z512,(R Z4291 u90 90),Z512,Z512⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨Z2238,Z6753,Z2238,Z2238⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7445,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z716,Z4708,Z716,Z716⟩,⟨Z1595,Z5834,Z1595,Z1595⟩,⟨(R u103 Z2447 103),(R Z6916 u64 64),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3325,Z7588,Z3325,Z3325⟩⟩,⟨⟨Z917,Z5052,Z917,Z917⟩,⟨(R u4 Z1827 4),Z6272,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2703 124),Z7189,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3596,Z7712,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u86 (R u78 Z262 78) 86),Z3877,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1146,(R Z5396 u90 90),Z1146,Z1146⟩,⟨(R u103 Z2059 103),Z6585,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2896,Z7363,Z2896,Z2896⟩⟩,⟨⟨Z618,(R Z4355 u91 91),Z618,Z618⟩,⟨Z1452,Z5572,Z1452,Z1452⟩,⟨Z2319,Z6789,Z2319,Z2319⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7462,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z735,Z4935,Z735,Z735⟩,⟨(R u32 Z1620 32),Z5974,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6940,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3382,Z7637,Z3382,Z3382⟩⟩,⟨⟨Z970,(R Z5217 u91 91),Z970,Z970⟩,⟨(R u68 Z1863 68),Z6332,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R Z7226 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3672,Z7738,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R Z7747 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),Z5226,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z6342,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z7234,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1160,(R Z5410 u90 90),Z1160,Z1160⟩,⟨(R Z2082 u112 112),Z6602,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2902,Z7386,Z2902,Z2902⟩⟩,⟨⟨(R Z623 u14 14),(R Z4365 u91 91),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1473,Z5579,Z1473,Z1473⟩,⟨Z2330,Z6798,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7471,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z740,(R Z4943 u90 90),Z740,Z740⟩,⟨(R (R u32 Z1631 32) u64 64),Z5998,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,(R Z7642 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3759,Z7772,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z5284,Z1023,Z1023⟩,⟨Z1948,Z6418,Z1948,Z1948⟩,⟨(R u53 Z2754 53),Z7254,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z334,Z4076,Z334,Z334⟩,⟨(R u32 Z1190 32),(R Z5449 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2173 106),Z6662,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2922 57),Z7415,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z4479,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5697,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2382,(R Z6838 u64 64),Z2382,Z2382⟩,⟨(R Z3206 u122 122),(R Z7488 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z756,Z4967,Z756,Z756⟩,⟨(R u106 Z1743 106),Z6070,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,Z6995,Z2623,Z2623⟩,⟨Z3491,Z7671,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3799,(R Z7796 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1104 86),(R (R Z5321 u90 90) u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u103 Z2007 103),Z6486,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2808 53),Z7287,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4232,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R Z5495 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,(R Z6710 u64 64),Z2220,Z2220⟩,⟨(R u57 Z2951 57),(R Z7433 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,Z4628,Z705,Z705⟩,⟨Z1565,Z5812,Z1565,Z1565⟩,⟨Z2417,Z6901,Z2417,Z2417⟩,⟨Z3259,Z7554,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z849 65),Z5028,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1796 103),Z6206,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2678,(R Z7035 u64 64),Z2678,Z2678⟩,⟨Z3575,Z7693,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3839,(R Z7842 u64 64),(R u65 Z208 65)⟩,⟨(R u86 Z1124 86),(R Z5359 u90 90),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u103 Z2027 103),Z6546,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2878,Z7305,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R Z4300 u90 90),(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1366,Z5551,Z1366,Z1366⟩,⟨(R u48 Z2247 48),Z6764,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u124 Z3083 124),Z7450,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z721,Z4729,Z721,Z721⟩,⟨(R Z1603 u96 96),Z5858,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 Z2459 48),Z6928,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3351,Z7599,Z3351,Z3351⟩⟩,⟨⟨Z940,(R Z5196 u90 90),Z940,Z940⟩,⟨(R u4 Z1836 4),Z6298,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2709 124),Z7194,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3620,Z7721,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,Z7755,(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z5231,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6358,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2741 117),Z7238,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z303 u39 39),Z3886,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1165,(R Z5417 u90 90),Z1165,Z1165⟩,⟨(R u57 Z2100 57),Z6618,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2906,(R Z7396 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z633 78),Z4388,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1485,Z5586,Z1485,Z1485⟩,⟨Z2344,Z6819,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7475,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z744,(R Z4948 u90 90),Z744,Z744⟩,⟨(R u1 Z1674 1),Z6014,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6973,Z2576,Z2576⟩,⟨Z3428,Z7648,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,Z7779,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z5291,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,Z6442,Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z7262,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4104,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1209 86),(R Z5473 u91 91),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6674,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2929 57),Z7421,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4496,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1553,Z5703,Z1553,Z1553⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6847 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3232 u64 64),(R Z7511 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u48 Z765 48),Z4974,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1750,Z6086,Z1750,Z1750⟩,⟨Z2649,Z7003,Z2649,Z2649⟩,⟨Z3501,Z7675,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3808,Z7819,(R u68 Z169 68)⟩,⟨(R u86 Z1110 86),(R Z5328 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u103 Z2012 103),Z6498,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2821 53),(R Z7292 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4248,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1301,(R Z5501 u91 91),Z1301,Z1301⟩,⟨Z2225,Z6720,Z2225,Z2225⟩,⟨(R u57 Z3010 57),Z7438,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z709,Z4648,Z709,Z709⟩,⟨Z1569,Z5824,Z1569,Z1569⟩,⟨Z2440,Z6907,Z2440,Z2440⟩,⟨(R u124 Z3291 124),Z7576,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z864,Z5035,Z864,Z864⟩,⟨(R u103 Z1803 103),Z6222,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2692 u60 60),Z7179,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3585,Z7699,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3861,(R Z7848 u64 64),(R u65 Z218 65)⟩,⟨(R u86 Z1128 86),(R Z5386 u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u48 Z2041 48),Z6560,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2884 u64 64),Z7335,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4316 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1399 32),Z5557,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2276 124),Z6780,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3088 124),Z7455,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z725,(R Z4922 u91 91),Z725,Z725⟩,⟨(R u32 Z1608 32),Z5865,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u48 Z2467 48),Z6933,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3357,Z7621,Z3357,Z3357⟩⟩,⟨⟨Z950,(R Z5206 u90 90),Z950,Z950⟩,⟨(R u68 Z1851 68),Z6314,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z7199,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3639,Z7728,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7759,(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z5250,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6378,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z7244,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z315,(R Z4059 u90 90),Z315,Z315⟩,⟨Z1176,(R Z5425 u91 91),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6634,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2910,Z7400,Z2910,Z2910⟩⟩,⟨⟨Z640,Z4403,Z640,Z640⟩,⟨Z1497,Z5678,Z1497,Z1497⟩,⟨Z2348,Z6825,Z2348,Z2348⟩,⟨Z3176,Z7479,Z3176,Z3176⟩⟩,⟨⟨Z748,(R Z4954 u91 91),Z748,Z748⟩,⟨(R u65 Z1703 65),Z6034,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6980,Z2585,Z2585⟩,⟨Z3445,Z7656,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,Z7784,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5302,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1971,Z6458,Z1971,Z1971⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7270,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4116,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1218,(R Z5479 u91 91),Z1218,Z1218⟩,⟨Z2198,(R Z6686 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z7425,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4589,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1557 32),Z5792,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u48 Z2402 48),Z6857,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3237,Z7523,Z3237,Z3237⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4993,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1765,(R Z6098 u64 64),Z1765,Z1765⟩,⟨Z2662,Z7012,Z2662,Z2662⟩,⟨Z3547,(R Z7681 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z175,Z3828,(R Z7831 u64 64),Z175⟩,⟨(R u86 Z1116 86),(R Z5335 u90 90),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z2018 103),Z6512,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2836 117),Z7296,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z499,(R Z4268 u90 90),Z499,Z499⟩,⟨(R Z1313 u10 10),(R Z5508 u91 91),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2235,(R Z6730 u64 64),Z2235,Z2235⟩,⟨(R u57 Z3014 57),Z7442,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z713,Z4692,Z713,Z713⟩,⟨Z1573,Z5830,Z1573,Z1573⟩,⟨(R u103 Z2444 103),Z6911,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3317,Z7584,Z3317,Z3317⟩⟩,⟨⟨(R u86 Z897 86),Z5046,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨Z2698,Z7185,Z2698,Z2698⟩,⟨Z3593,Z7706,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),Z3874,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1135,(R Z5392 u90 90),Z1135,Z1135⟩,⟨(R u48 Z2050 48),Z6570,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2893,(R Z7352 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z566 4),(R Z4340 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),Z5562,(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2308,Z6785,Z2308,Z2308⟩,⟨(R u124 Z3098 124),Z7459,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z732,Z4929,Z732,Z732⟩,⟨(R u32 Z1614 32),Z5962,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u48 Z2476 48),Z6937,(R u48 Z2476 48),(R u48 Z2476 48)⟩,⟨Z3375,Z7633,Z3375,Z3375⟩⟩,⟨⟨(R Z967 u91 91),(R Z5213 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),Z6326,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z7217,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3647,Z7735,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,Z7764,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z5257,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z6402,Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z7248,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4064 u91 91),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1180,(R Z5430 u91 91),Z1180,Z1180⟩,⟨(R u106 Z2163 106),Z6654,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2917 57),Z7407,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4408,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1501 32),Z5685,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u48 Z2362 48),Z6831,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3182 u64 64),Z7484,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z752,(R Z4961 u91 91),Z752,Z752⟩,⟨Z1735,Z6050,Z1735,Z1735⟩,⟨(R Z2608 u122 122),Z6988,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3465,Z7663,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3792,(R Z7790 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z5312,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7280,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4200,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R Z5484 u91 91),Z1235,Z1235⟩,⟨Z2210,(R Z6697 u64 64),Z2210,Z2210⟩,⟨(R u121 Z2942 121),Z7429,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z4605,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R u32 Z1561 32),Z5803,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u48 Z2408 48),(R Z6873 u64 64),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3247,(R Z7538 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z811,Z5001,Z811,Z811⟩,⟨(R Z1788 u39 39),Z6186,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,(R Z7026 u64 64),Z2667,Z2667⟩,⟨Z3566,(R Z7686 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3832,(R Z7836 u64 64),(R u1 Z192 1)⟩,⟨(R u86 Z1120 86),(R Z5354 u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u103 Z2023 103),(R Z6530 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7300,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z514,(R Z4292 u90 90),Z514,Z514⟩,⟨Z1349,Z5527,Z1349,Z1349⟩,⟨Z2239,Z6756,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7446,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z717,Z4713,Z717,Z717⟩,⟨Z1599,Z5837,Z1599,Z1599⟩,⟨(R Z2450 u112 112),Z6917,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3331,Z7589,Z3331,Z3331⟩⟩,⟨⟨Z924,Z5053,Z924,Z924⟩,⟨(R u4 Z1828 4),Z6278,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2704,Z7190,Z2704,Z2704⟩,⟨Z3613,(R Z7717 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3878,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1151,(R Z5404 u90 90),Z1151,Z1151⟩,⟨(R u103 Z2060 103),Z6588,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2897,Z7366,Z2897,Z2897⟩⟩,⟨⟨Z619,(R Z4356 u91 91),Z619,Z619⟩,⟨Z1469,Z5573,Z1469,Z1469⟩,⟨Z2320,Z6790,Z2320,Z2320⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7464,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z736,Z4936,Z736,Z736⟩,⟨(R u32 Z1623 32),Z5978,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6942,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3384,Z7638,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z973 4),(R Z5218 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6334,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z7227,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3675,(R Z7740 u64 64),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3696,Z7750,(R u1 Z11 1)⟩,⟨(R u4 Z984 4),Z5227,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),(R Z6346 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),Z7235,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨Z1161,(R Z5411 u90 90),Z1161,Z1161⟩,⟨Z2083,Z6606,Z2083,Z2083⟩,⟨Z2903,(R Z7387 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z627 78),(R Z4367 u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1474,Z5580,Z1474,Z1474⟩,⟨Z2334,Z6800,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7472,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z741,(R Z4944 u90 90),Z741,Z741⟩,⟨(R (R u32 Z1632 32) u64 64),Z6002,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,Z7643,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3760,(R Z7775 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1036 53),Z5287,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1949,Z6422,Z1949,Z1949⟩,⟨(R u53 Z2755 53),(R Z7256 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4088,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),(R Z5450 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6664,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 Z2926 57),Z7417,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z4480,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u86 Z1535 86),Z5698,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u78 Z2383 78),Z6839,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3207 u122 122),Z7501,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z757,Z4970,Z757,Z757⟩,⟨Z1744,Z6074,Z1744,Z1744⟩,⟨Z2634,Z6997,Z2634,Z2634⟩,⟨Z3493,(R Z7672 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R Z7807 u64 64),(R u68 Z160 68)⟩,⟨(R u86 Z1105 86),(R (R Z5323 u90 90) u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u103 Z2008 103),(R Z6490 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2810 53),(R Z7289 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4236,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5497 u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨Z2221,(R Z6712 u64 64),Z2221,Z2221⟩,⟨(R u57 Z2953 57),Z7434,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z706,Z4632,Z706,Z706⟩,⟨Z1566,Z5813,Z1566,Z1566⟩,⟨Z2420,Z6902,Z2420,Z2420⟩,⟨Z3260,Z7555,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z851 65),Z5031,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1797 103),Z6210,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2679,(R Z7036 u64 64),Z2679,Z2679⟩,⟨Z3577,Z7694,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3840,Z7843,(R u65 Z212 65)⟩,⟨(R u86 Z1125 86),(R Z5361 u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2028 103),Z6548,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2880 u64 64),(R Z7306 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),(R Z4308 u90 90),(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1367,Z5553,Z1367,Z1367⟩,⟨(R u48 Z2249 48),Z6767,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u124 Z3084 124),Z7451,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z722,Z4731,Z722,Z722⟩,⟨(R (R Z1604 u91 91) u96 96),Z5859,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u48 Z2461 48),Z6929,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3352,(R Z7604 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z941,(R Z5200 u90 90),Z941,Z941⟩,⟨(R u4 Z1837 4),Z6302,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2710 124),Z7195,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3632,(R Z7722 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3726,Z7756,(R u1 Z16 1)⟩,⟨(R u4 Z990 4),Z5233,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6362,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2742 117),Z7239,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3970,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1166,(R Z5419 u91 91),Z1166,Z1166⟩,⟨(R u57 Z2102 57),Z6622,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2907,(R Z7397 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z634 78),Z4392,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1487,Z5672,Z1487,Z1487⟩,⟨Z2345,Z6820,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7476,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z745,(R Z4950 u90 90),Z745,Z745⟩,⟨(R u65 Z1689 65),Z6018,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6974,Z2581,Z2581⟩,⟨Z3430,Z7649,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R Z7781 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z5298,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1964,(R Z6446 u64 64),Z1964,Z1964⟩,⟨(R u117 Z2780 117),(R Z7264 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4108,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 Z1211 86),(R Z5475 u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2189,Z6678,Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R Z7422 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4500,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u32 Z1554 32),Z5704,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6850,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3233 u64 64),Z7516,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 Z766 32),Z4975,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u106 Z1752 106),Z6090,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2659,Z7005,Z2659,Z2659⟩,⟨Z3505,Z7676,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3823,(R Z7826 u64 64),(R u68 Z170 68)⟩,⟨(R u86 Z1113 86),(R Z5331 u90 90),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2013 103),Z6502,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2833 117),Z7293,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4252,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1303,(R Z5502 u91 91),Z1303,Z1303⟩,⟨Z2230,Z6722,Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z7439,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z710,Z4676,Z710,Z710⟩,⟨Z1570,Z5826,Z1570,Z1570⟩,⟨(R u103 Z2441 103),Z6908,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u124 Z3295 124),(R Z7577 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z885 u22 22),Z5042,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1805,(R Z6230 u64 64),Z1805,Z1805⟩,⟨Z2693,Z7180,Z2693,Z2693⟩,⟨Z3586,Z7700,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3866,(R Z7850 u64 64),(R u65 Z219 65)⟩,⟨Z1129,(R Z5388 u90 90),Z1129,Z1129⟩,⟨(R u48 Z2044 48),Z6562,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2885 u64 64),Z7340,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4324 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1400 32),Z5558,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6781,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 Z3095 124),Z7456,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z728,Z4923,Z728,Z728⟩,⟨(R u32 Z1609 32),Z5868,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u48 Z2469 48),Z6934,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3359,(R Z7626 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z956,(R Z5207 u90 90),Z956,Z956⟩,⟨(R u68 Z1853 68),Z6316,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2723 53),Z7200,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3641,(R Z7729 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z7760,(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z5252,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,Z6386,Z1928,Z1928⟩,⟨(R u117 Z2747 117),Z7245,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4060 u90 90),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1177,(R Z5426 u91 91),Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6638,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,Z7402,Z2911,Z2911⟩⟩,⟨⟨Z641,Z4404,Z641,Z641⟩,⟨Z1498,Z5679,Z1498,Z1498⟩,⟨(R u48 Z2350 48),Z6827,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3179 u64 64),Z7480,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z749,(R Z4957 u91 91),Z749,Z749⟩,⟨Z1706,Z6038,Z1706,Z1706⟩,⟨Z2598,(R Z6981 u64 64),Z2598,Z2598⟩,⟨Z3446,(R Z7659 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R Z7786 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5303,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1972,Z6460,Z1972,Z1972⟩,⟨(R u117 Z2785 117),(R Z7271 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4120,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u86 Z1221 86),(R Z5480 u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2204,(R Z6688 u64 64),Z2204,Z2204⟩,⟨(R u121 Z2939 121),Z7426,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4592,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1558 32),Z5794,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u48 Z2404 48),Z6859,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3244,Z7525,Z3244,Z3244⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4994,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1773,(R Z6099 u64 64),Z1773,Z1773⟩,⟨Z2663,(R Z7015 u64 64),Z2663,Z2663⟩,⟨Z3548,Z7682,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3829,(R Z7832 u64 64),(R u1 Z176 1)⟩,⟨(R u86 Z1117 86),(R Z5336 u90 90),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u103 Z2020 103),Z6514,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2843 117),Z7297,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z500,(R Z4284 u90 90),Z500,Z500⟩,⟨Z1344,Z5523,Z1344,Z1344⟩,⟨Z2236,Z6749,Z2236,Z2236⟩,⟨(R u57 Z3015 57),(R Z7443 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z714,Z4696,Z714,Z714⟩,⟨Z1593,Z5831,Z1593,Z1593⟩,⟨(R u103 Z2445 103),Z6913,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3319,Z7586,Z3319,Z3319⟩⟩,⟨⟨(R u86 Z903 86),Z5047,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1822 4),Z6262,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2700 124),(R Z7187 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3594,Z7708,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3875,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1137,(R Z5393 u90 90),Z1137,Z1137⟩,⟨(R Z2053 u39 39),Z6578,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2894,Z7358,Z2894,Z2894⟩⟩,⟨⟨Z599,(R Z4352 u91 91),Z599,Z599⟩,⟨Z1447,Z5564,Z1447,Z1447⟩,⟨Z2316,Z6786,Z2316,Z2316⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7460 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z733,Z4931,Z733,Z733⟩,⟨(R u32 Z1617 32),Z5966,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6938,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3376,Z7634,Z3376,Z3376⟩⟩,⟨⟨(R Z968 u91 91),(R Z5214 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),Z6328,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2727 53),Z7219,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3651,Z7736,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3741,(R Z7765 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z5277,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,Z6406,Z1939,Z1939⟩,⟨(R u117 Z2751 117),Z7249,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4065,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1181,(R Z5445 u91 91),Z1181,Z1181⟩,⟨(R u106 Z2164 106),Z6656,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2918 57),Z7409,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4416,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1504 32),Z5686,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u106 Z2379 106),Z6833,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3183,(R Z7485 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z753,(R Z4962 u91 91),Z753,Z753⟩,⟨(R Z1736 u42 42),Z6054,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2610 u122 122),Z6989,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3467,Z7664,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3793,Z7791,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R (R Z5313 u90 90) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z6474,Z1976,Z1976⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7281,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4208,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R Z5486 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R Z6698 u64 64),Z2212,Z2212⟩,⟨(R u121 Z2943 121),Z7430,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),Z4608,(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨(R u32 Z1562 32),Z5806,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 Z2411 48),Z6878,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3256,Z7540,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z814 1),Z5021,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6190,Z1789,Z1789⟩,⟨Z2669,(R Z7030 u64 64),Z2669,Z2669⟩,⟨Z3570,(R Z7687 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3833,Z7837,(R u65 Z202 65)⟩,⟨(R u86 Z1121 86),(R Z5355 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u103 Z2024 103),Z6534,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2847 117),Z7301,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z515,(R Z4296 u90 90),Z515,Z515⟩,⟨Z1358,Z5528,Z1358,Z1358⟩,⟨Z2240,Z6758,Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z7447,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z718,Z4715,Z718,Z718⟩,⟨(R (R Z1600 u91 91) u96 96),Z5853,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u48 Z2455 48),Z6920,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3337,Z7591,Z3337,Z3337⟩⟩,⟨⟨Z930,Z5056,Z930,Z930⟩,⟨(R u4 Z1831 4),Z6282,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2705,Z7191,Z2705,Z2705⟩,⟨Z3614,Z7718,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u86 Z264 86),Z3879,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1152,(R Z5406 u90 90),Z1152,Z1152⟩,⟨(R u103 Z2062 103),Z6592,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2899,Z7367,Z2899,Z2899⟩⟩,⟨⟨(R Z620 u14 14),(R Z4361 u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1470,Z5575,Z1470,Z1470⟩,⟨Z2321,Z6791,Z2321,Z2321⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7465,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z737,(R (R Z4937 u90 90) u91 91),Z737,Z737⟩,⟨(R (R u32 Z1628 32) u64 64),Z5982,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6943,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,Z7639,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z976 4),(R Z5220 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6336,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z7229,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3677,Z7742,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35765 ok35765)
