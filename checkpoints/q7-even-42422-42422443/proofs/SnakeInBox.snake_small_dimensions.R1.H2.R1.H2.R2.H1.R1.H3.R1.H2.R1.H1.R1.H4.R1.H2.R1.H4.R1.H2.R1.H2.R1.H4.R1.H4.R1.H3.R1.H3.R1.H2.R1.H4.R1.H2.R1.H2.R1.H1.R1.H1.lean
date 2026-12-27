import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s37237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2072701) (lf 104464745218086) (lf 90117)) (node (lf 99517413499043) (lf 1144016568860000314) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503794375) (lf 117660227125306) (lf 15503794375) (lf 15503794375)) (node (lf 53332690018385) (lf 16845881406) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1646737) (lf 3260709) (lf 8191327260602071187536) (lf 1646737)) (node (lf 26941055082509) (lf 1135026961187028999) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 131955757547606) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870067985174806694) (lf 6493929531958414721038) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 3539291) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 123156845821996) (lf 16174686381) (lf 16174686381)) (node (lf 6107586627) (lf 9298240003512342544486) (lf 6107586627) (lf 6107586627)) (node (lf 8389500973) (lf 999880487445430292) (lf 8389500973) (lf 8389500973))) (node (node (lf 14832378005) (lf 918828890909671468) (lf 14832378005) (lf 14832378005)) (node (lf 1126004372998078634) (lf 9298194936729743179822) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52233044189267) (lf 1022435873004388378) (lf 52233044189267) (lf 52233044189267)) (node (lf 2007267) (lf 8191345245313766752282) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 118759067680816) (lf 1138823)) (node (lf 10847144904496058220550) (lf 1117004866700378188) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 9298140900131284402234) (lf 7047094345) (lf 7047094345)) (node (lf 123710025113761) (lf 16846028880) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13624270987) (lf 3260721) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1135032459483644004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415695) (lf 139653010145376) (lf 14027415695) (lf 14027415695)) (node (lf 132506789404873) (lf 7010483402019495477262) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12147957909) (lf 3424615) (lf 12147957909) (lf 12147957909)) (node (lf 12550824099) (lf 9298167914032467279916) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1022435872064864268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735143) (lf 6493974572352735019030) (lf 8523735143) (lf 8523735143))) (node (node (lf 4228128783) (lf 1144008872278605868) (lf 4228128783) (lf 4228128783)) (node (lf 12819325103) (lf 112162266251316) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 1044959918857977888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121131061) (lf 999887084515196960) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1220741) (lf 3383707) (lf 882809985133166652) (lf 1220741)) (node (lf 7046766629) (lf 15301910628) (lf 7046766629) (lf 7046766629)) (node (lf 6107521091) (lf 119860458373196) (lf 6107521091) (lf 6107521091)) (node (lf 1859779) (lf 15571116136) (lf 1859779) (lf 1859779))) (node (node (lf 3154239499) (lf 3547567) (lf 3154239499) (lf 3154239499)) (node (lf 97318524477583) (lf 8264925065921484406828) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770662473870) (lf 8265123247394833252438) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9150666052578913616040) (lf 9529950222) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3825475609) (lf 3539313) (lf 3825475609) (lf 3825475609)) (node (lf 1098977826827436180) (lf 8486313017503677579310) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 1022399588717477908) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129454063665) (lf 10066821142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960982613441822734) (lf 1135002771930857479) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4765294659) (lf 8265123228703135580212) (lf 4765294659) (lf 4765294659)) (node (lf 16980353243) (lf 1022424878693253158) (lf 16980353243) (lf 16980353243)) (node (lf 17114800375) (lf 127554087092256) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 598033) (lf 3277077) (lf 15570108476) (lf 598033)) (node (lf 3959775243) (lf 17046741118) (lf 3959775243) (lf 3959775243)) (node (lf 51132458688581) (lf 9298167931624653324364) (lf 51132458688581) (lf 51132458688581)) (node (lf 1892455) (lf 8191147079233580695564) (lf 1892455) (lf 1892455))) (node (node (lf 9731956877) (lf 3211601) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 8043618180232095678508) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 9150621008329054142554) (lf 14027432081) (lf 14027432081)) (node (lf 1958059) (lf 6051252713483388846100) (lf 1958059) (lf 1958059))) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279119897) (lf 126455514972206) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297584074776) (lf 1022425977131155478) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8892402629997261095088) (lf 87971265249306) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11208532131) (lf 1080962875541815348) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 9150620987438333214772) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8523604055) (lf 124807857881144) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238745) (lf 8560145024297365651492) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 548871) (lf 14020088513050675347516) (lf 127554489745446) (lf 548871)) (node (lf 125906229469349) (lf 13691297868) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 126456320278586) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332555800609) (lf 1022431477910601798) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 7379454317793767374980) (lf 3309863) (lf 122059750096976) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 1035951068658057312) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301325) (lf 123159932829786) (lf 121510062301325) (lf 121510062301325)) (node (lf 57731273498697) (lf 7305586271203111387150) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 136350985551916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134467) (lf 9298276037806919712880) (lf 14430134467) (lf 14430134467)) (node (lf 16175177933) (lf 107762072190996) (lf 16175177933) (lf 16175177933))) (node (node (lf 990879889287708812) (lf 11543830572) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227823600260169882) (lf 9298276001523035996206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961290) (lf 16845586458) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023651) (lf 738678303577374752) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204363) (lf 1148555360443678910) (lf 104457765879864) (lf 1204363)) (node (lf 11745419427) (lf 1144026464464650316) (lf 11745419427) (lf 11745419427)) (node (lf 14564270279) (lf 9150593969139103825978) (lf 14564270279) (lf 14564270279)) (node (lf 123709622460577) (lf 15235481688) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155085) (lf 3178809) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1135033558861054054) (lf 1433647) (lf 1433647)) (node (lf 14966988943) (lf 138553766936676) (lf 14966988943) (lf 14966988943)) (node (lf 136905372803301) (lf 8191075022739054264334) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10256777027746147745798) (lf 3359083) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286629) (lf 8855473077860397006892) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 16845471756) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114734831) (lf 8117288050842128351254) (lf 17114734831) (lf 17114734831))) (node (node (lf 4228079639) (lf 837765197128482862) (lf 4228079639) (lf 4228079639)) (node (lf 17114325167) (lf 9298077846437966217268) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956382669815962) (lf 1022413883442593828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980582645) (lf 107762877497376) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 122887) (lf 3260681) (lf 12751192124) (lf 122887)) (node (lf 11342766245) (lf 16107044869) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 131955086458956) (lf 13758980291) (lf 13758980291)) (node (lf 57731139018789) (lf 6493920523659648335884) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 783705509597364358) (lf 3260741) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403519221903) (lf 6862999537914772619308) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 9371954913417183887446) (lf 62128917192781) (lf 62128917192781)) (node (lf 909387) (lf 108861181181966) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 3252619) (lf 10805780631) (lf 10805780631)) (node (lf 12013854871) (lf 8043618181331607306286) (lf 12013854871) (lf 12013854871)) (node (lf 9076770979996205891734) (lf 124804502323220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13577312605488510795824) (lf 108861718052886) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1297089471455625232) (lf 837768495663366196) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97322144410151951708749891) (lf 9298140896832749518900) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16980353229) (lf 1044959919260631078) (lf 16980353229) (lf 16980353229)) (node (lf 17114783975) (lf 8560081973902582349860) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 79791760605869320014184452) (lf 3211543) (lf 8560262132181328658494) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 1035945571099918422) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 9150611993433217990732) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273252903) (lf 990868890009960460) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715085) (lf 3342675) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 9297996777246626889772) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206673) (lf 9372081016405773746266) (lf 15101206673) (lf 15101206673)) (node (lf 2056363) (lf 7010501419716539875348) (lf 2056363) (lf 2056363))) (node (node (lf 12550627467) (lf 3383707) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 139649654702126) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 1022439171270885398) (lf 123709622509721) (lf 123709622509721)) (node (lf 974965) (lf 8191147086930162090010) (lf 974965) (lf 974965))) (node (node (lf 8338730055520019054755) (lf 1144013270325116980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 9298239976024551850036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321431) (lf 127558583386168) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521933528) (lf 114360215797796) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 286739) (lf 1139548161054703836) (lf 1044931877553012784) (lf 286739)) (node (lf 8412526037914533249156) (lf 981896877879017548) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 139650460008506) (lf 4899528773) (lf 4899528773)) (node (lf 12986944728738600517664) (lf 1044959921408114758) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 2885787659) (lf 3522861) (lf 127557845188696) (lf 2885787659)) (node (lf 97318390292621) (lf 1144037459715145824) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 136354072559706) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500738633) (lf 5903651735997144842254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 9371909854331165917228) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 1022405085738827788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15906676909) (lf 122055723565076) (lf 15906676909) (lf 15906676909))) (node (node (lf 120957017686156) (lf 1008900883457245228) (lf 120957017686156) (lf 120957017686156)) (node (lf 68723570810925) (lf 102266661453876) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825607806998102042) (lf 124805307629600) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056371) (lf 91270202834976) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597587) (lf 3162371) (lf 491576) (lf 1597587)) (node (lf 8486285992611741450374) (lf 14630469637) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 9298185936127558189114) (lf 15638012101) (lf 15638012101)) (node (lf 1013431976446263456) (lf 14764761180) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11610988683) (lf 3309881) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 1144046255808168048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040845511) (lf 138553901154406) (lf 16040845511) (lf 16040845511)) (node (lf 136904835899561) (lf 91268994875406) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1253401) (lf 3506539) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 9298276000423524368428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 1022408384407977998) (lf 122610110881943) (lf 122610110881943)) (node (lf 1958119) (lf 90170020102166) (lf 1958119) (lf 1958119))) (node (node (lf 6375858203) (lf 11678048302) (lf 6375858203) (lf 6375858203)) (node (lf 12819243169) (lf 125356405981236) (lf 12819243169) (lf 12819243169)) (node (lf 68725718605901) (lf 1022425978070679588) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980549813) (lf 8191291205416773091360) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1171591) (lf 3244301) (lf 13288128572) (lf 1171591)) (node (lf 15637749925) (lf 16644087928) (lf 15637749925) (lf 15637749925)) (node (lf 1794251) (lf 8855401037858544992332) (lf 1794251) (lf 1794251)) (node (lf 130307766132901) (lf 84671790792716) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288473615) (lf 3227975) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 8264952087519248678956) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 9298276023513268551766) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958125) (lf 8117540248023215046670) (lf 1958125) (lf 1958125))) (node (node (lf 14563942553) (lf 3449251) (lf 14563942553) (lf 14563942553)) (node (lf 16577257623) (lf 9297996778346138517550) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348809) (lf 1022435872601735188) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192074417) (lf 8191345243114743496726) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15100813457) (lf 12080701492) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 9298167918430513791028) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701915) (lf 124806381404208) (lf 69825498701915) (lf 69825498701915)) (node (lf 2023655) (lf 990882084149461028) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1384583) (lf 3211553) (lf 127556100358206) (lf 1384583)) (node (lf 12550758563) (lf 1008926172358901850) (lf 12550758563) (lf 12550758563)) (node (lf 100344237589254090412032012) (lf 9298194953222417596492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407277777095) (lf 114358605185036) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14027071633) (lf 3227993) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914660876304) (lf 8043699245025388494892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353741) (lf 9298240000213807661152) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194661) (lf 91269397528596) (lf 7584194661) (lf 7584194661))) (node (node (lf 981886983751221386) (lf 3506559) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638710399003) (lf 9298140893534214635566) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 1022405086678351898) (lf 136904298930329) (lf 136904298930329)) (node (lf 974931) (lf 990876586591354906) (lf 974931) (lf 974931))) (node (node (lf 29140078370853) (lf 12483354682) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878649892996) (lf 112162668904506) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140202699612375) (lf 124808529051708) (lf 140202699612375) (lf 140202699612375)) (node (lf 1024123) (lf 122056797306916) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 107763951239216) (lf 1138821)) (node (lf 56628003282983) (lf 1026932871938015239) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416069) (lf 9371909862027747311674) (lf 5436416069) (lf 5436416069)) (node (lf 123710025212113) (lf 1022438075651555408) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11476770955) (lf 3522863) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 1080989262411497479) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 126458870415456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789404901) (lf 84671925010446) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10182836929063844724740) (lf 3457381) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 9150566939844758159404) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 124803965452300) (lf 52232775720983) (lf 52232775720983)) (node (lf 1957999) (lf 7010456384819777716246) (lf 1957999) (lf 1957999))) (node (node (lf 6375612443) (lf 1080958477495304236) (lf 6375612443) (lf 6375612443)) (node (lf 69823216705583) (lf 8412553066105004310580) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 1022431475360464928) (lf 121510733373595) (lf 121510733373595)) (node (lf 9224480056518695862450) (lf 87964957212704) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 172037) (lf 3326211) (lf 14496235576) (lf 172037)) (node (lf 3825541159) (lf 15033171973) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 9298276008120105762874) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811075) (lf 14898978910) (lf 811075) (lf 811075))) (node (node (lf 13758734477) (lf 3506491) (lf 13758734477) (lf 13758734477)) (node (lf 97318524510375) (lf 6641611587432091074604) (lf 97318524510375) (lf 97318524510375)) (node (lf 999913480043151502) (lf 139654083887216) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9150666052579048063144) (lf 972855590743638030) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5972893719) (lf 3408241) (lf 5972893719) (lf 5972893719)) (node (lf 99517749035156) (lf 7527082325669036064814) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631447) (lf 1022435872199081998) (lf 122609976631447) (lf 122609976631447)) (node (lf 1958063) (lf 972859988790149142) (lf 1958063) (lf 1958063))) (node (node (lf 6375858191) (lf 1080959577141149742) (lf 6375858191) (lf 6375858191)) (node (lf 12752126112) (lf 138550545711156) (lf 12752126112) (lf 12752126112)) (node (lf 139103322218715) (lf 15235055652) (lf 139103322218715) (lf 139103322218715)) (node (lf 8121147495) (lf 118757993938976) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 139271) (lf 3162383) (lf 999917870841004092) (lf 139271)) (node (lf 3154485291) (lf 16912523388) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 9371927886321861476428) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229092) (lf 7674584201973245181964) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5435957261) (lf 3195211) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 9371756731943835041836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 9371954915616207143002) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941675) (lf 122055320911886) (lf 1941675) (lf 1941675))) (node (node (lf 6107127827) (lf 3375485) (lf 6107127827) (lf 6107127827)) (node (lf 135251876954262) (lf 117659421818926) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526963769417) (lf 16845537300) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507057660081) (lf 720660606532976666) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1335331) (lf 1026919680013271092) (lf 1335331) (lf 1335331)) (node (lf 55530505150531) (lf 9150611980239078457396) (lf 55530505150531) (lf 55530505150531)) (node (lf 8523620447) (lf 15235153968) (lf 8523620447) (lf 8523620447)) (node (lf 13872496543863466164312) (lf 882795691481989156) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1384581) (lf 3457315) (lf 118760544075846) (lf 1384581)) (node (lf 26941055131685) (lf 1080983766396960858) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 9372081008709192351820) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805189808295) (lf 127552744914956) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 3359067) (lf 1812111379) (lf 1812111379)) (node (lf 11879702673) (lf 9298077842039919706156) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353681) (lf 9298240002412830916708) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389501029) (lf 9932570644) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094669) (lf 810742499852582956) (lf 10403094669) (lf 10403094669)) (node (lf 94905178115550791936065562) (lf 9150593962542034059310) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117012018962432152) (lf 124804905009178) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 679987) (lf 8191210137324945391642) (lf 679987) (lf 679987))) (node (node (lf 88253503491431971867082756) (lf 1035930177802911802) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736542807803314182) (lf 8855355991966666555450) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1843297) (lf 1859644) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 96768163708966) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 90119) (lf 68727329366109) (lf 118758396592166) (lf 90119)) (node (lf 125906229436579) (lf 1144016568389681159) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 119859250413626) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690018337) (lf 1022425980218163268) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1384601) (lf 3309861) (lf 118761215164496) (lf 1384601)) (node (lf 33538393350157) (lf 1135026961925505114) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 136353804124246) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 675618013189423118) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3195229) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 125355869110316) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 9372026979807314968678) (lf 6107586579) (lf 6107586579)) (node (lf 7315497005) (lf 1044916484390223892) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832377997) (lf 918828891043889196) (lf 14832377997) (lf 14832377997)) (node (lf 1126004372998078618) (lf 9371981913024715604014) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52233044189259) (lf 1022439171539320858) (lf 52233044189259) (lf 52233044189259)) (node (lf 2007251) (lf 120956614574106) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 120958090969136) (lf 1204359)) (node (lf 10847144907794660253702) (lf 1117004866834595916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047159881) (lf 9371927876426256826426) (lf 7047159881) (lf 7047159881)) (node (lf 123709890961617) (lf 1022438076188426328) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11476885643) (lf 3309873) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907596) (lf 1144039658604183652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966988999) (lf 126459138850916) (lf 14966988999) (lf 14966988999)) (node (lf 132506789404841) (lf 7674566188674247294990) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 810731505810817156) (lf 3457383) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 8855464070661142249516) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1022439170599796748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449927727) (lf 720658407509721110) (lf 7449927727) (lf 7449927727))) (node (node (lf 6375612431) (lf 1144008871808172039) (lf 6375612431) (lf 6375612431)) (node (lf 17114325179) (lf 8043699249423435006004) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 15235022880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 10737909792) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1351813) (lf 3178761) (lf 972881979022753852) (lf 1351813)) (node (lf 3825606697) (lf 15301927012) (lf 3825606697) (lf 3825606697)) (node (lf 6107521035) (lf 123158993305676) (lf 6107521035) (lf 6107521035)) (node (lf 1859747) (lf 639588116927201292) (lf 1859747) (lf 1859747))) (node (node (lf 9961448974183116652550) (lf 3359043) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 8855220876281263800364) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 909421) (lf 8191210130727875624974) (lf 909421) (lf 909421))) (node (node (lf 5972959257) (lf 3359091) (lf 5972959257) (lf 5972959257)) (node (lf 134152566636692) (lf 9297969756748374245422) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061571270) (lf 1022405086275698708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577312605488510992464) (lf 8191210135125922136086) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1318945) (lf 1135002772669693998) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8412697181293080428596) (lf 5033730115) (lf 5033730115)) (node (lf 139103322218701) (lf 1022425978204897318) (lf 139103322218701) (lf 139103322218701)) (node (lf 16712130791) (lf 91270471270436) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 335897) (lf 3293461) (lf 107764890763326) (lf 335897)) (node (lf 11745468587) (lf 17046683655) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 9371954907919625748556) (lf 42336231399437) (lf 42336231399437)) (node (lf 65428391796839) (lf 8560081960708442816524) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 10805715087) (lf 3244369) (lf 10805715087) (lf 10805715087)) (node (lf 26941189365801) (lf 8264979109117012951084) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206729) (lf 9298194960918998990938) (lf 15101206729) (lf 15101206729)) (node (lf 1859787) (lf 720657307998093332) (lf 1859787) (lf 1859787))) (node (node (lf 50031738707979) (lf 3506557) (lf 50031738707979) (lf 50031738707979)) (node (lf 1405154423310975000) (lf 131953073193006) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691900407449987383320) (lf 1022431474689376278) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1085498367919390896) (lf 90170288537626) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476967587) (lf 1080962875676033076) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 9298194940028278063156) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025195735) (lf 124808529051704) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531563521933528) (lf 104464611000356) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 155659) (lf 14020088513050675216444) (lf 1044931877552980016) (lf 155659)) (node (lf 125906229502117) (lf 13690830855) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 131953878499386) (lf 15503909063) (lf 15503909063)) (node (lf 53332555735073) (lf 1022435875957178438) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1138699) (lf 3375405) (lf 8191345279398627213400) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1080987064931844192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 125358956118106) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642343) (lf 8117243010447808053262) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1022395190134030348) (lf 14430134419) (lf 14430134419)) (node (lf 16175177901) (lf 114359142055956) (lf 16175177901) (lf 16175177901))) (node (node (lf 120957017735316) (lf 963864887183458348) (lf 120957017735316) (lf 120957017735316)) (node (lf 33539064504365) (lf 9372062977818008420398) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961242) (lf 1022407286104293408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023635) (lf 738678303845810208) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335435) (lf 1148555360443547838) (lf 120952453562424) (lf 1335435)) (node (lf 127005338427555) (lf 1144026464598868044) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 9298167921729048674362) (lf 15638012103) (lf 15638012103)) (node (lf 8302034753247350751392) (lf 16846094424) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9887652990688889487364) (lf 3211577) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189349391) (lf 1135033558995271782) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040730767) (lf 139653278580836) (lf 16040730767) (lf 16040730767)) (node (lf 132506789388489) (lf 87970459942926) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14429659287) (lf 3391851) (lf 14429659287) (lf 14429659287)) (node (lf 33538930286613) (lf 9298194935630231552044) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 1022399588314824718) (lf 119311441748119) (lf 119311441748119)) (node (lf 1974511) (lf 8191075027137100775446) (lf 1974511) (lf 1974511))) (node (node (lf 6375563287) (lf 837765197262700590) (lf 6375563287) (lf 6375563287)) (node (lf 12819325103) (lf 117659824472116) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 124805576065060) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 108862389141536) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 188423) (lf 3293449) (lf 1044942872669356092) (lf 188423)) (node (lf 11879653543) (lf 16107217008) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 136353133035596) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076773038304280644) (lf 666609714691473420) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187857) (lf 3342661) (lf 1187857) (lf 1187857)) (node (lf 105015105904807) (lf 98967589650476) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750395921) (lf 8486529212276024311894) (lf 53331750395921) (lf 53331750395921)) (node (lf 909355) (lf 7969930266636251168782) (lf 909355) (lf 909355))) (node (node (lf 14563877015) (lf 3375481) (lf 14563877015) (lf 14563877015)) (node (lf 12819161239) (lf 8264979110216524578862) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061472918) (lf 124804502355988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577312605488242360368) (lf 8117504223624242528278) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1319065) (lf 918833288956182580) (lf 1319065) (lf 1319065)) (node (lf 13356277955) (lf 9371927873127721943092) (lf 13356277955) (lf 13356277955)) (node (lf 1135030266232520908) (lf 15235072038) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114783959) (lf 96768029491236) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1106053) (lf 3227927) (lf 118760007204926) (lf 1106053)) (node (lf 11745452195) (lf 1080981567373705302) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140365) (lf 9371972922318135263308) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798918) (lf 9395732492) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456909) (lf 3424599) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 9371783753541599313964) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948497) (lf 8486529217773582450784) (lf 16174948497) (lf 16174948497)) (node (lf 1663147) (lf 8117306064141126238228) (lf 1663147) (lf 1663147))) (node (node (lf 14698111115) (lf 3408255) (lf 14698111115) (lf 14698111115)) (node (lf 1405189058262794264) (lf 9298122879135705120814) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136903762043081) (lf 1044959918186889238) (lf 136903762043081) (lf 136903762043081)) (node (lf 958547) (lf 96767358402586) (lf 958547) (lf 958547))) (node (node (lf 1351717) (lf 918836587491065914) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9298276004821570879540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202833862871) (lf 1859640) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905708339416) (lf 8191327236412815376420) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 548883) (lf 139105000128748) (lf 11811651632) (lf 548883)) (node (lf 8412526040113556504708) (lf 981896878013235276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 8855401027962940342330) (lf 5436416071) (lf 5436416071)) (node (lf 12986944728738600452128) (lf 15235334214) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5033271307) (lf 3359023) (lf 122060555403356) (lf 5033271307)) (node (lf 95119232770189) (lf 1035953267547095140) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 138553095848026) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500738601) (lf 693632411698937870) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 8265123224305089069100) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1022407284762116108) (lf 1761367) (lf 1761367)) (node (lf 16980484301) (lf 127553281785876) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214813719) (lf 1026915281966759980) (lf 2214813719) (lf 2214813719)) (node (lf 1423171021246464044) (lf 7896044232040197341236) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610379350227) (lf 124805307662368) (lf 122610379350227) (lf 122610379350227)) (node (lf 1859795) (lf 7305703374689027883040) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597603) (lf 3195139) (lf 12751192120) (lf 1597603)) (node (lf 1384489) (lf 14630821978) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 9371972912422530613306) (lf 14564335817) (lf 14564335817)) (node (lf 1013430876934635680) (lf 15235514460) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 13758472331) (lf 3359035) (lf 13758472331) (lf 13758472331)) (node (lf 91277957880799342247591950) (lf 1135043454465704056) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966907023) (lf 139653412798566) (lf 14966907023) (lf 14966907023)) (node (lf 136905372803273) (lf 792711603769704462) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1677910037) (lf 3539307) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 9372062976718496792620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 1022413881966198798) (lf 119311441649815) (lf 119311441649815)) (node (lf 16040911023) (lf 91269531746326) (lf 16040911023) (lf 16040911023))) (node (node (lf 4228046863) (lf 981880385338818606) (lf 4228046863) (lf 4228046863)) (node (lf 12752126112) (lf 126455917625396) (lf 12752126112) (lf 12752126112)) (node (lf 68725987057741) (lf 1022431475628900388) (lf 68725987057741) (lf 68725987057741)) (node (lf 16443547829) (lf 114359947362336) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1237127) (lf 3260685) (lf 999913472794427452) (lf 1237127)) (node (lf 15637815465) (lf 16643981319) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 8412697194487219961932) (lf 1663115) (lf 1663115)) (node (lf 134705812644005) (lf 8191075021639542636556) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5435957263) (lf 3293511) (lf 5435957263) (lf 5435957263)) (node (lf 131404458745999) (lf 8412526040109193527340) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396644407632368042000) (lf 8412724223781565628506) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941731) (lf 118756785979406) (lf 1941731) (lf 1941731))) (node (node (lf 972865490711134356) (lf 3506553) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 104465551376534) (lf 112161863598126) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526963769431) (lf 1022439171136667668) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507191877809) (lf 120956346138646) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1843361) (lf 981883683739484212) (lf 1843361) (lf 1843361)) (node (lf 14161600707) (lf 9371954894725486215220) (lf 14161600707) (lf 14161600707)) (node (lf 6510338139) (lf 1022431476434206768) (lf 6510338139) (lf 6510338139)) (node (lf 2023639) (lf 1044925280483213348) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1646727) (lf 3244321) (lf 114362363281476) (lf 1646727)) (node (lf 12550758539) (lf 1026940570734198874) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 9371981929517390020684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777063) (lf 118756651761676) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 3277145) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 8265060173910305767468) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 9372081019704308629600) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389533805) (lf 96766955749396) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805797013) (lf 3539327) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550665770) (lf 9371927869829187059758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570696) (lf 1022407285701640218) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974899) (lf 999883785980313626) (lf 974899) (lf 974899))) (node (node (lf 55528357437477) (lf 1008908580038639674) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 8043699252721969889338) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 124809065988156) (lf 17114587355) (lf 17114587355)) (node (lf 1040507) (lf 127554355527716) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 8117459201921619902512) (lf 1204357)) (node (lf 56628003266595) (lf 1035940073407561804) (lf 56628003266595) (lf 56628003266595)) (node (lf 5973286981) (lf 8412697184591615311930) (lf 5973286981) (lf 5973286981)) (node (lf 123710025212065) (lf 1022439175163199568) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13624254603) (lf 3178801) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 1080989263955099748) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 131956428636256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835916005) (lf 6493974567954688507918) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1243022086067363844) (lf 3506533) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1532083) (lf 9298140892434703007788) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 124803965485068) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211047) (lf 8117261029244364079126) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214780943) (lf 1080958477629521964) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 8855274923874838855732) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 1022435873407041568) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007157) (lf 972865486348288032) (lf 2007157) (lf 2007157)))) (node (node (node (lf 303109) (lf 3416479) (lf 14764703800) (lf 303109)) (node (lf 7046766631) (lf 15033475168) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 9372062984415078187066) (lf 1663051) (lf 1663051)) (node (lf 811043) (lf 15235530846) (lf 811043) (lf 811043))) (node (node (lf 7527046280383705464964) (lf 3522875) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155307) (lf 6862972516317008347180) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074081079438) (lf 138555109113976) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8855486620552901755048) (lf 9529917454) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214797333) (lf 3441009) (lf 2214797333) (lf 2214797333)) (node (lf 134152566751396) (lf 98967723868206) (lf 134152566751396) (lf 134152566751396)) (node (lf 118211661586583) (lf 1044959917650018318) (lf 118211661586583) (lf 118211661586583)) (node (lf 1974385) (lf 10066788374) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613844508694) (lf 1116988373152940039) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12752126112) (lf 139650057355316) (lf 12752126112) (lf 12752126112)) (node (lf 15101305051) (lf 16845668388) (lf 15101305051) (lf 15101305051)) (node (lf 8121147479) (lf 8191345248612301635616) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 335877) (lf 3178773) (lf 14496235580) (lf 335877)) (node (lf 3959791659) (lf 16912449543) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921925) (lf 8412724216084984234060) (lf 44535388921925) (lf 44535388921925)) (node (lf 8707908163813707907236) (lf 90169349013516) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288604689) (lf 3375437) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 7527109346167288709164) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 8855464095949909688410) (lf 14027432137) (lf 14027432137)) (node (lf 1958115) (lf 127552879132686) (lf 1958115) (lf 1958115))) (node (node (lf 3959644171) (lf 3391869) (lf 3959644171) (lf 3959644171)) (node (lf 135252682260630) (lf 119858445107246) (lf 135252682260630) (lf 135252682260630)) (node (lf 66526963769369) (lf 1022401787874983958) (lf 66526963769369) (lf 66526963769369)) (node (lf 132506789224625) (lf 7010483408616565243930) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2617548835) (lf 1026919677798285319) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 9298185932829023305780) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364451415) (lf 16845766704) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466164280) (lf 990882084149493796) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1646725) (lf 3178789) (lf 120959567364166) (lf 1646725)) (node (lf 26941055131661) (lf 1117012563415990362) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 119861129461846) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870068535266394310) (lf 81373390077966) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570207763) (lf 3391835) (lf 5570207763) (lf 5570207763)) (node (lf 16174686383) (lf 9371864818334892130348) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609772716176) (lf 9298276031209849946212) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7315693645) (lf 855765297222090772) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832328853) (lf 810742494416699399) (lf 14832328853) (lf 14832328853)) (node (lf 94905178124557991190806554) (lf 9298167915131978907694) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9150593986187843141784) (lf 1022421579353014298) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 111830139851395718072385586) (lf 104463939911706) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274414891845003001860) (lf 1080966174210916410) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 9150503897146556252218) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690051161) (lf 2056252) (lf 53332690051161) (lf 53332690051161)) (node (lf 2089211) (lf 1044926379994841126) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 155655) (lf 68727329235005) (lf 120957419880486) (lf 155655)) (node (lf 99517413531813) (lf 1144016568994218042) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430036163) (lf 123157785346106) (lf 14430036163) (lf 14430036163)) (node (lf 53332689952801) (lf 15235317828) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1646745) (lf 3162407) (lf 8191345275000580702288) (lf 1646745)) (node (lf 33538124849165) (lf 1026943869269082208) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 138552827412566) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454243941) (lf 675618013457858574) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 3342685) (lf 12013707411) (lf 12013707411)) (node (lf 16174686377) (lf 126455380754476) (lf 16174686377) (lf 16174686377)) (node (lf 12470404365078690807826) (lf 9298276032309361573990) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175177957) (lf 9932603412) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832279693) (lf 11543814188) (lf 14832279693) (lf 14832279693)) (node (lf 1126004372998013082) (lf 9298239972726016966702) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52233044189211) (lf 1044959918455324698) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007219) (lf 122056126218266) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 122057602613296) (lf 1335431)) (node (lf 11745435815) (lf 1135019265209892940) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 8412724206189379584058) (lf 13490512069) (lf 13490512069)) (node (lf 123709890961569) (lf 1022439175700070488) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 13624369291) (lf 3424565) (lf 13624369291) (lf 13624369291)) (node (lf 1062944631225090188) (lf 1080990363466727526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027382927) (lf 131956697071716) (lf 14027382927) (lf 14027382927)) (node (lf 136904835915977) (lf 7969714093854136991758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1237015) (lf 3211625) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 9298185928430976794668) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 1044959917515800588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523735087) (lf 720658407778156566) (lf 8523735087) (lf 8523735087))) (node (node (lf 6375858209) (lf 1144008872412823596) (lf 6375858209) (lf 6375858209)) (node (lf 1564847) (lf 8265060178308352278580) (lf 1564847) (lf 1564847)) (node (lf 9224371956933029609626) (lf 16845635616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389566517) (lf 8191210140623480274976) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1613957) (lf 3211529) (lf 999903577189630012) (lf 1613957)) (node (lf 7046832169) (lf 15436128358) (lf 7046832169) (lf 7046832169)) (node (lf 12175256454401242972170) (lf 125358016593996) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069))) (node (node (lf 11745239183) (lf 3195205) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155279) (lf 9297942734051098345516) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395977) (lf 9371927891819419615318) (lf 53331750395977) (lf 53331750395977)) (node (lf 893003) (lf 104463134605326) (lf 893003) (lf 893003))) (node (node (lf 5973155865) (lf 3391859) (lf 5973155865) (lf 5973155865)) (node (lf 12819259559) (lf 9371756733043346669614) (lf 12819259559) (lf 12819259559)) (node (lf 8191327264458147414166) (lf 1022407285298987028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13577312605488510992432) (lf 104463671476246) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6509830169) (lf 1144009971790233646) (lf 6509830169) (lf 6509830169)) (node (lf 5033746499) (lf 8855419039062914973748) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 1022431475763118118) (lf 15101305037) (lf 15101305037)) (node (lf 16712130775) (lf 792723698129174564) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 598041) (lf 3326229) (lf 108864402407486) (lf 598041)) (node (lf 11611234467) (lf 17046757502) (lf 11611234467) (lf 11611234467)) (node (lf 51132458688525) (lf 8486529206778466173004) (lf 51132458688525) (lf 51132458688525)) (node (lf 61029942616103) (lf 96766418878476) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879456911) (lf 3260753) (lf 11879456911) (lf 11879456911)) (node (lf 26941189365777) (lf 8855274919476792344620) (lf 26941189365777) (lf 26941189365777)) (node (lf 16174948553) (lf 9371981937213971415130) (lf 16174948553) (lf 16174948553)) (node (lf 1859755) (lf 720657308266528788) (lf 1859755) (lf 1859755))) (node (node (lf 12550627475) (lf 3539325) (lf 12550627475) (lf 12550627475)) (node (lf 1405189058262892584) (lf 136351119769646) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 123709622509769) (lf 1022435872735952918) (lf 123709622509769) (lf 123709622509769)) (node (lf 1085498367650955440) (lf 8191102050933888303130) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013838499) (lf 1116991672560844852) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 9371981916323250487348) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321435) (lf 124809065988152) (lf 15101321435) (lf 15101321435)) (node (lf 136905708437736) (lf 107763145932836) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 286731) (lf 14020088513050138345532) (lf 11811618864) (lf 286731)) (node (lf 6641602578041397330052) (lf 13691314252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 136351925076026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332287299617) (lf 1022438074980466758) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1006739467) (lf 3440941) (lf 120960775323736) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1135030260326170720) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 126458467762266) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454243881) (lf 8191029986742780477454) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161207443) (lf 3473761) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 139649520484396) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1022399588180606988) (lf 14698569923) (lf 14698569923)) (node (lf 16980484325) (lf 118757188632596) (lf 16980484325) (lf 16980484325))) (node (node (lf 120957017735308) (lf 981879285692973100) (lf 120957017735308) (lf 120957017735308)) (node (lf 68723570860085) (lf 9372080992216517935150) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357895706) (lf 1022408385615937568) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023603) (lf 7969732118148251156512) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597579) (lf 1148555359906676926) (lf 122052099407928) (lf 1597579)) (node (lf 15503515811) (lf 14362386518) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 9371954898024021098554) (lf 14027399365) (lf 14027399365)) (node (lf 1013431976714764448) (lf 1022439175968505948) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 9887797105876965343236) (lf 3227961) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 1135039056419192944) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966939847) (lf 131956831289446) (lf 14966939847) (lf 14966939847)) (node (lf 132506789388457) (lf 7969732108252646506510) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14429642899) (lf 3441003) (lf 14429642899) (lf 14429642899)) (node (lf 31339638464533) (lf 9371981911925203976236) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1022401787338113038) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194287) (lf 87970996813846) (lf 16175194287) (lf 16175194287))) (node (node (lf 4228079631) (lf 918829990421299246) (lf 4228079631) (lf 4228079631)) (node (lf 17114325179) (lf 119858847760436) (lf 17114325179) (lf 17114325179)) (node (lf 53332555817037) (lf 124805576097828) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712114357) (lf 7969930276531855818784) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 319495) (lf 3326217) (lf 13153894460) (lf 319495)) (node (lf 15637749927) (lf 16107044871) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 138552156323916) (lf 13758980235) (lf 13758980235)) (node (lf 107598678076773038304280612) (lf 81373255860236) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1140973581) (lf 3162439) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 7896017206044386557996) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 9298194958719975735382) (lf 62127843418129) (lf 62127843418129)) (node (lf 614443) (lf 8117504219226196017166) (lf 614443) (lf 614443))) (node (node (lf 10805780629) (lf 3408249) (lf 10805780629) (lf 10805780629)) (node (lf 16577454247) (lf 8855274920576303972398) (lf 16577454247) (lf 16577454247)) (node (lf 9076798001593970114710) (lf 1022425976996937748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577312604388730732592) (lf 114359276273686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 15100813465) (lf 12080685108) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 8412724202890844700724) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 16845684774) (lf 1826911) (lf 1826911)) (node (lf 2089207) (lf 90163980468260) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1187975) (lf 3293463) (lf 120959030493246) (lf 1187975)) (node (lf 12550791339) (lf 1135024762902249558) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 8855473095452583051340) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563847118798886) (lf 104463000387596) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940557) (lf 3490135) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 112161729380396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 8855464099248444571744) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224444023323630321834) (lf 8560027921910960783380) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698373275) (lf 3441023) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 8265123225404600696878) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 15234940950) (lf 136903762043033) (lf 136903762043033)) (node (lf 958515) (lf 999883785980280858) (lf 958515) (lf 958515))) (node (node (lf 55528357404707) (lf 918836587625283642) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026930679425286276) (lf 9372062981116543303732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114603743) (lf 2056248) (lf 17114603743) (lf 17114603743)) (node (lf 136905574121688) (lf 118758262374436) (lf 136905574121688) (lf 136905574121688))))) (node (node (node (node (lf 548899) (lf 139105000128732) (lf 104465416306736) (lf 548899)) (node (lf 8412526040113757855876) (lf 1008918475643289676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 9150548933142830039098) (lf 5973286983) (lf 5973286983)) (node (lf 12986944728738332016672) (lf 16845946950) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 9597722763) (lf 3408175) (lf 127558113624156) (lf 9597722763)) (node (lf 97318390243469) (lf 1035953267681312868) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 139652607492186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807751456828358694338600) (lf 7010456380421731205134) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 8486484153190006341676) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 1022408384273760268) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980484269) (lf 5903651740395191353366) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214813711) (lf 1026915282100977708) (lf 2214813711) (lf 2214813711)) (node (lf 1564735) (lf 8043618184630142189620) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 1022424878290599968) (lf 122610379350171) (lf 122610379350171)) (node (lf 1859763) (lf 8191147090228696973344) (lf 1859763) (lf 1859763)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 13288128568) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 14630469639) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 9298239979323086733370) (lf 15638077641) (lf 15638077641)) (node (lf 827491) (lf 16846127196) (lf 827491) (lf 827491))) (node (node (lf 11611021453) (lf 3391803) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 1144050653250650119) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845455) (lf 136355548954736) (lf 16040845455) (lf 16040845455)) (node (lf 136905372803241) (lf 8191147080333092323342) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214797335) (lf 3285391) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 9372080991117006307372) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1022425976594284558) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089199) (lf 8191147084731138834454) (lf 2089199) (lf 2089199))) (node (node (lf 6375530511) (lf 1026916381478387758) (lf 6375530511) (lf 6375530511)) (node (lf 1556656) (lf 131953475846196) (lf 1556656) (lf 1556656)) (node (lf 1567305453124927564) (lf 1022435873675477028) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2023543) (lf 8117540257918819696672) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3293453) (lf 13959299132) (lf 1368199)) (node (lf 1044931881915957412) (lf 16644104312) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14698504387) (lf 8486484170782192386124) (lf 14698504387) (lf 14698504387)) (node (lf 128108474179749) (lf 87970325725196) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214731789) (lf 3342663) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 8486313016404165951532) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226405969936) (lf 8486511200076538052698) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056429) (lf 8191345238716696985614) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 135252682358950) (lf 8265060175009817395246) (lf 135252682358950) (lf 135252682358950)) (node (lf 53332287348761) (lf 1044959918052671508) (lf 53332287348761) (lf 53332287348761)) (node (lf 132507057856721) (lf 122055857782806) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15100813465) (lf 981883683873701940) (lf 15100813465) (lf 15100813465)) (node (lf 8338874188302428700867) (lf 8486529193584326639668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701911) (lf 1022439173015715888) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 11006312484) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1187973) (lf 3277089) (lf 120959433146436) (lf 1187973)) (node (lf 6862972516324592599178) (lf 1026940570868416602) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939107644646129676) (lf 9372026965513663807564) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608413863) (lf 120955675049996) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 3293529) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 8486421102795223040044) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579089) (lf 9298194966416557129828) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194637) (lf 855765297222058004) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805797005) (lf 98965106622469) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550665754) (lf 8412724199592309817390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905540248) (lf 1022408385213284378) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 811091) (lf 10335256602) (lf 811091) (lf 811091))) (node (node (lf 55528894308389) (lf 1026922978548154426) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 8265060181606887161914) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114587351) (lf 124809468690492) (lf 17114587351) (lf 17114587351)) (node (lf 1007707) (lf 792724797640802342) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 108863462883376) (lf 1335429)) (node (lf 10846892702916925472774) (lf 1035940073541779532) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028805) (lf 8855419042361449857082) (lf 7047028805) (lf 7047028805)) (node (lf 123710025179345) (lf 1044959922079203408) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10403045515) (lf 3211569) (lf 10403045515) (lf 10403045515)) (node (lf 792728653582860428) (lf 1117018060974129252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898083468) (lf 136354475212896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108608659657) (lf 720654009463209998) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268876947) (lf 3539301) (lf 10268876947) (lf 10268876947)) (node (lf 1466531) (lf 9371927868729675431980) (lf 1466531) (lf 1466531)) (node (lf 65427317907527) (lf 1022425976460066828) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523751535) (lf 8191048005539336503318) (lf 8523751535) (lf 8523751535))) (node (node (lf 4228128791) (lf 1135001673023848492) (lf 4228128791) (lf 4228128791)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 1022438072430329888) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389599349) (lf 10737877024) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 565253) (lf 3514795) (lf 14898937912) (lf 565253)) (node (lf 3288670245) (lf 15033171975) (lf 3288670245) (lf 3288670245)) (node (lf 5167996995) (lf 9372080998813587701818) (lf 5167996995) (lf 5167996995)) (node (lf 1876195) (lf 14899175518) (lf 1876195) (lf 1876195))) (node (node (lf 1171471) (lf 3309885) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 7527055302971760164908) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159822) (lf 139654620758136) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9150634525732254580904) (lf 990869989521588238) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3825410069) (lf 3457393) (lf 3825410069) (lf 3825410069)) (node (lf 134152566751380) (lf 8264952088618760306734) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804653068487) (lf 15234875406) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856913457) (lf 990874387568099350) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551960982613844508686) (lf 1135002771930857477) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1441952) (lf 9298122882434240004148) (lf 1441952) (lf 1441952)) (node (lf 139103053766861) (lf 1022413883576811558) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523800679) (lf 120957017227296) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 204817) (lf 3195157) (lf 14764703804) (lf 204817)) (node (lf 3959808043) (lf 16912539772) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140427) (lf 8486511192379956658252) (lf 51132727140427) (lf 51132727140427)) (node (lf 9003056068993060733092) (lf 91268860657676) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5436088337) (lf 3457357) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 102266124582956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206733) (lf 9298185953719744233562) (lf 15101206733) (lf 15101206733)) (node (lf 2056431) (lf 82473304375316) (lf 2056431) (lf 2056431))) (node (node (lf 6107127819) (lf 3416479) (lf 6107127819) (lf 6107127819)) (node (lf 1107989973884518550) (lf 123156980039726) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691792317210438467608) (lf 1022405086409916438) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1085498367919587536) (lf 8117288053041151606810) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2885984291) (lf 1026919680147488820) (lf 2885984291) (lf 2885984291)) (node (lf 11953832472922519257092) (lf 9371972909123995729972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6376087639) (lf 15234203704) (lf 6376087639) (lf 6376087639)) (node (lf 13872496543863466033208) (lf 11006345252) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1253521) (lf 3195173) (lf 122059079008326) (lf 1253521)) (node (lf 33538124898341) (lf 1135026961187028997) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394278) (lf 5682272792713718054926) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812127763) (lf 3473755) (lf 1812127763) (lf 1812127763)) (node (lf 11879686313) (lf 117659287601196) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 9372063007504822370404) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 972858889278554132) (lf 7315693613) (lf 7315693613))) (node (node (lf 14832328845) (lf 837764097616855084) (lf 14832328845) (lf 14832328845)) (node (lf 105015911276699) (lf 9298185929530488422446) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454455960) (lf 1022425977399590938) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023669) (lf 114359544709146) (lf 2023669) (lf 2023669))) (node (node (lf 88255274414894044227608580) (lf 1135009369605242938) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736550504451858438) (lf 9298077849736501100602) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332690051153) (lf 1022431477373730878) (lf 53332690051153) (lf 53332690051153)) (node (lf 2056411) (lf 11140530214) (lf 2056411) (lf 2056411)))))) (node (node (node (node (node (lf 286727) (lf 14020088513050675347548) (lf 122056931524646) (lf 286727)) (node (lf 125905692598437) (lf 13690830853) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777987) (lf 125356808634426) (lf 15503777987) (lf 15503777987)) (node (lf 53332555800657) (lf 16845930564) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1646761) (lf 3260711) (lf 120960238452816) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 1026943869403299936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960662733) (lf 139652339056726) (lf 130306960662733) (lf 130306960662733)) (node (lf 66527500755045) (lf 7010438366023221690382) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 131952938975276) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 9372063008604333998182) (lf 14698602707) (lf 14698602707)) (node (lf 16980517101) (lf 104463537258516) (lf 16980517101) (lf 16980517101))) (node (node (lf 87971266199692) (lf 11543085063) (lf 87971266199692) (lf 87971266199692)) (node (lf 1126002723126591642) (lf 9372026949020989390894) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909905947) (lf 15234973722) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056439) (lf 127553684439066) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597575) (lf 1148555360443678942) (lf 127555160834096) (lf 1597575)) (node (lf 15503532199) (lf 1135019265344110668) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 8855446063959214129210) (lf 14027399367) (lf 14027399367)) (node (lf 123709890896033) (lf 1044959922616074328) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7453250302387237781643) (lf 3473717) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693858444) (lf 1117019160485757030) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845521) (lf 136354743648356) (lf 16040845521) (lf 16040845521)) (node (lf 136904835915945) (lf 8117288046444081840142) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838675991) (lf 3309929) (lf 5838675991) (lf 5838675991)) (node (lf 31339638579237) (lf 9371972904725949218860) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110882003) (lf 15234859020) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175194343) (lf 7010483406417541988374) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127759) (lf 810743599364210734) (lf 1812127759) (lf 1812127759)) (node (lf 2089151) (lf 8412634130898297126964) (lf 2089151) (lf 2089151)) (node (lf 9224362949183415074970) (lf 1022408385884373028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7852564533) (lf 104464342564896) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1105927) (lf 3227913) (lf 1044939574134423612) (lf 1105927)) (node (lf 7046897705) (lf 15436144742) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 126457528238156) (lf 1679563) (lf 1679563)) (node (lf 59930430971941) (lf 6051198665889813790732) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11745222795) (lf 3227973) (lf 11745222795) (lf 11745222795)) (node (lf 131404458762415) (lf 9371729710346070769708) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 9298167937122211463254) (lf 62127843418185) (lf 62127843418185)) (node (lf 892971) (lf 107761669537806) (lf 892971) (lf 892971))) (node (node (lf 10268893333) (lf 3424627) (lf 10268893333) (lf 10268893333)) (node (lf 12819259543) (lf 102266258800686) (lf 12819259543) (lf 12819259543)) (node (lf 9076798002144061571222) (lf 1022408384810631188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111225344864161882050265136) (lf 107762206408726) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6509830161) (lf 1144009971924451374) (lf 6509830161) (lf 6509830161)) (node (lf 5570617411) (lf 9150566944242804670516) (lf 5570617411) (lf 5570617411)) (node (lf 16980386013) (lf 1022438072832983078) (lf 16980386013) (lf 16980386013)) (node (lf 2040055) (lf 7010555471708161441828) (lf 2040055) (lf 2040055)))) (node (node (node (lf 598057) (lf 3162391) (lf 114361960628286) (lf 598057)) (node (lf 12550774955) (lf 981902375571374166) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140421) (lf 8855464088253328293964) (lf 51132727140421) (lf 51132727140421)) (node (lf 65427989127239) (lf 9395699724) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14026940559) (lf 3342673) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688749) (lf 9150422824656682041388) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079633) (lf 9372063002007264231514) (lf 16175079633) (lf 16175079633)) (node (lf 2056395) (lf 87970862596116) (lf 2056395) (lf 2056395))) (node (node (lf 14698111123) (lf 3359103) (lf 14698111123) (lf 14698111123)) (node (lf 1405189058262892568) (lf 138550143057966) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 136904298930391) (lf 1022438071759241238) (lf 136904298930391) (lf 136904298930391)) (node (lf 1085497268139327664) (lf 91269800181786) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476983971) (lf 1135006071070359604) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 9150666023434607001652) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202833862875) (lf 138003608223800) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905708437720) (lf 108862657576996) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 548875) (lf 114852565098911132447113276) (lf 990888681219260464) (lf 548875)) (node (lf 8412490009117514285188) (lf 963882479369502796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 138550948364346) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517712) (lf 1022439174492110918) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1812045835) (lf 3457325) (lf 122060286967896) (lf 1812045835)) (node (lf 97318390292645) (lf 1135030260460388448) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 131956025983066) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642341) (lf 82472901722126) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013756563) (lf 3490145) (lf 12013756563) (lf 12013756563)) (node (lf 3959840803) (lf 9298122878036193493036) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 1022401787203895308) (lf 14698569875) (lf 14698569875)) (node (lf 15906676941) (lf 120956211920916) (lf 15906676941) (lf 15906676941))) (node (node (lf 120956615032972) (lf 981879285827190828) (lf 120956615032972) (lf 120956615032972)) (node (lf 68723570860077) (lf 7527109350565335220276) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584816600607743361050) (lf 1022413883174158368) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056403) (lf 90170691190816) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 127550328635448) (lf 1335443)) (node (lf 15503581351) (lf 14362402902) (lf 15503581351) (lf 15503581351)) (node (lf 14564270277) (lf 8855464078357723643962) (lf 14564270277) (lf 14564270277)) (node (lf 1013431976714698912) (lf 1044959922884509788) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9887797121270329483268) (lf 3277113) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61027123585063) (lf 1135039056553410672) (lf 61027123585063) (lf 61027123585063)) (node (lf 14966939791) (lf 136354877866086) (lf 14966939791) (lf 14966939791)) (node (lf 136904835899593) (lf 90169483231246) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 963853893275631750) (lf 3457387) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661720085) (lf 9372026947921477763116) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 1022405085873045518) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114718439) (lf 7969732112650693017622) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375563279) (lf 11678031918) (lf 6375563279) (lf 6375563279)) (node (lf 17114325167) (lf 123157382692916) (lf 17114325167) (lf 17114325167)) (node (lf 68725987057755) (lf 1022424878559035428) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549861) (lf 8117504229121800667168) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 581639) (lf 3195149) (lf 999907975236206652) (lf 581639)) (node (lf 11879653541) (lf 16107233392) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 139651667968076) (lf 1663171) (lf 1663171)) (node (lf 107598678076771388835266596) (lf 82472767504396) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731791) (lf 3211591) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 8043591158634331406380) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192777) (lf 9298239994716249522262) (lf 62128917192777) (lf 62128917192777)) (node (lf 109412288176133264657432618) (lf 114358739402766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877013) (lf 3424633) (lf 14563877013) (lf 14563877013)) (node (lf 16577454231) (lf 9150422825756193669166) (lf 16577454231) (lf 16577454231)) (node (lf 1777753) (lf 1022431474555158548) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 118757322850326) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1319057) (lf 12080021511) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 8855446060660679245876) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 124806381371440) (lf 53332690034775) (lf 53332690034775)) (node (lf 16577781975) (lf 855774093315080228) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1253511) (lf 3490079) (lf 122058542137406) (lf 1253511)) (node (lf 11745452171) (lf 1008926172224684122) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 9150621000632472748108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108203214782563297027211302) (lf 107761535320076) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879587985) (lf 3211609) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 7896125292435443646508) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579145) (lf 8855473106447699329120) (lf 132505178579145) (lf 132505178579145)) (node (lf 1941613) (lf 90169885884436) (lf 1941613) (lf 1941613))) (node (node (lf 120409073868939) (lf 3473791) (lf 120409073868939) (lf 120409073868939)) (node (lf 1531963) (lf 9150566940944269787182) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 16845553686) (lf 136904298930377) (lf 136904298930377)) (node (lf 974947) (lf 10335223834) (lf 974947) (lf 974947))) (node (node (lf 55528894275619) (lf 12483338298) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 9372080995515052818484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 14967070935) (lf 124807723647036) (lf 14967070935) (lf 14967070935)) (node (lf 2056315) (lf 120957285662756) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105000063196) (lf 7674728336952530599984) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008918475777507404) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 9298122885732774887482) (lf 7047028807) (lf 7047028807)) (node (lf 123710025212121) (lf 1022435876628267088) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 10403029131) (lf 3457327) (lf 127558247841886) (lf 10403029131)) (node (lf 130304007577765) (lf 1080989263820882020) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 125359358771296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751488355205487591464) (lf 8191048001141289992206) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1243006692703223812) (lf 3424613) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12148170915) (lf 8855419034664868462636) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 1022413881831981068) (lf 52232775721031) (lf 52232775721031)) (node (lf 15906480301) (lf 693636809745448982) (lf 15906480301) (lf 15906480301))) (node (node (lf 4228128795) (lf 1035922481221517356) (lf 4228128795) (lf 4228128795)) (node (lf 4228341807) (lf 8264979113515059462196) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439179) (lf 1022425977802244128) (lf 121510733439179) (lf 121510733439179)) (node (lf 1728691) (lf 96767761055776) (lf 1728691) (lf 1728691)))) (node (node (node (lf 106501) (lf 3260675) (lf 13959299128) (lf 106501)) (node (lf 3288670247) (lf 14630838362) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 9372026955618059157562) (lf 15638143177) (lf 15638143177)) (node (lf 843875) (lf 1044959923018727518) (lf 843875) (lf 843875))) (node (node (lf 13758505101) (lf 3473723) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943849737030778894) (lf 1144052852743716988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978771065159878) (lf 138554572243056) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9150666052579048063176) (lf 96766553096206) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3825410071) (lf 3375473) (lf 3825410071) (lf 3825410071)) (node (lf 134702322458773) (lf 6862999539014284247086) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631495) (lf 1022431474152505358) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114718383) (lf 96767089967126) (lf 17114718383) (lf 17114718383))) (node (node (lf 6375858199) (lf 1035923580867362862) (lf 6375858199) (lf 6375858199)) (node (lf 1556640) (lf 136351522422836) (lf 1556640) (lf 1556640)) (node (lf 123709890977997) (lf 1044959919126413348) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523817079) (lf 8191327234213792120864) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1630343) (lf 3326221) (lf 990910671452045372) (lf 1630343)) (node (lf 1400875) (lf 16912449541) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 8855419052257054507084) (lf 14698504331) (lf 14698504331)) (node (lf 9003074085041039229124) (lf 7010501415318493364236) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3288473613) (lf 3162443) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 9297969755648862617644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078722576) (lf 9298167939321234718810) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941707) (lf 120955809267726) (lf 1941707) (lf 1941707))) (node (node (lf 3959644179) (lf 3219847) (lf 3959644179) (lf 3959644179)) (node (lf 135252682358934) (lf 9298077843139431333934) (lf 135252682358934) (lf 135252682358934)) (node (lf 66526426882073) (lf 15234924564) (lf 66526426882073) (lf 66526426882073)) (node (lf 132507057856689) (lf 127553416003606) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15100813457) (lf 1008905281503756340) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 8855464075059188760628) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 1044959919931719728) (lf 6510338135) (lf 6510338135)) (node (lf 66527500640313) (lf 855774093315112996) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1253509) (lf 3359011) (lf 122058944790596) (lf 1253509)) (node (lf 1417261) (lf 1035947770123173978) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 9372062994310682837068) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143297191) (lf 122055186694156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 3342681) (lf 1543675923) (lf 1543675923)) (node (lf 11879702697) (lf 8855355984270085161004) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353737) (lf 9371981942711529554020) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194605) (lf 990873288056438804) (lf 7584194605) (lf 7584194605))) (node (node (lf 14832378011) (lf 783720902088310828) (lf 14832378011) (lf 14832378011)) (node (lf 94905178124558541550600218) (lf 8855446057362144362542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570648) (lf 1022413882771505178) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 811059) (lf 7969849208440028119066) (lf 811059) (lf 811059))) (node (node (lf 55528894341157) (lf 1026922978682372154) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664485213765386246) (lf 8412634134196832010298) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1144037465621479638) (lf 127558583386172) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1007675) (lf 8560081975002093977638) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1597573) (lf 14093884496544902529086) (lf 114361021104176) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1080976069815566412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 9150566947541339553850) (lf 5973352521) (lf 5973352521)) (node (lf 123710025179297) (lf 15235416144) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11476787339) (lf 3244337) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907620) (lf 1135032459349426276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989003) (lf 138553498501216) (lf 14966989003) (lf 14966989003)) (node (lf 136905372803303) (lf 720654009731645454) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12147925139) (lf 3359079) (lf 12147925139) (lf 12147925139)) (node (lf 1466515) (lf 9150593961442522431532) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 1022431474018287628) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584210991) (lf 84672461881366) (lf 7584210991) (lf 7584210991))) (node (node (lf 6375612439) (lf 1135001673158066220) (lf 6375612439) (lf 6375612439)) (node (lf 1564859) (lf 9371783757939645825076) (lf 1564859) (lf 1564859)) (node (lf 122610245001371) (lf 1022439171941974048) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121131109) (lf 990879885126238240) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1155205) (lf 3547567) (lf 15570108472) (lf 1155205)) (node (lf 3825541157) (lf 15033491552) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 117661435084876) (lf 6107537483) (lf 6107537483)) (node (lf 1892579) (lf 16846143582) (lf 1892579) (lf 1892579))) (node (node (lf 3154255887) (lf 3350935) (lf 3154255887) (lf 3154255887)) (node (lf 105015240155303) (lf 95669054717996) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065127054) (lf 139654889193596) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9150666052579047833768) (lf 999877188910546958) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5972893717) (lf 3482023) (lf 5972893717) (lf 5972893717)) (node (lf 1098977826827436180) (lf 8412526041208705155118) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976533143) (lf 16845488142) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129722499121) (lf 999881586957058070) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613844475918) (lf 1135002772535476270) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1597507) (lf 9371909858729212428340) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 124805710282790) (lf 14832853197) (lf 14832853197)) (node (lf 8523800663) (lf 122056528871456) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 335889) (lf 3227925) (lf 14898937916) (lf 335889)) (node (lf 3959775267) (lf 17046683653) (lf 3959775267) (lf 3959775267)) (node (lf 44535388921869) (lf 8855446073854818779212) (lf 44535388921869) (lf 44535388921869)) (node (lf 9003074083391570215076) (lf 792710504258076684) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219409) (lf 3490125) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 7896044227642150830124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948557) (lf 9371972930014716657754) (lf 16174948557) (lf 16174948557)) (node (lf 1958091) (lf 84672327663636) (lf 1958091) (lf 1958091))) (node (node (lf 6107389979) (lf 3441021) (lf 6107389979) (lf 6107389979)) (node (lf 66524279119913) (lf 125356003328046) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495359512) (lf 1022413882503069718) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1085498367919587504) (lf 8191075029336124031002) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 87650737709102135901454371) (lf 1035926879268028468) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11953940559313576148996) (lf 8855473082258443518004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8523604059) (lf 124807723647032) (lf 8523604059) (lf 8523604059)) (node (lf 136905775456473) (lf 8117423166527531106340) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1384593) (lf 3227941) (lf 8117540284307098763344) (lf 1384593)) (node (lf 33538393350181) (lf 1135026961791287386) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849485) (lf 125358687682646) (lf 121509793849485) (lf 121509793849485)) (node (lf 8781695141208057757862) (lf 5903633721598635327502) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5570256915) (lf 3490139) (lf 5570256915) (lf 5570256915)) (node (lf 11879686289) (lf 119858310889516) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 9372081021903331885156) (lf 6107619411) (lf 6107619411)) (node (lf 8389501005) (lf 990873288056471572) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805747853) (lf 837764092583575559) (lf 10805747853) (lf 10805747853)) (node (lf 105015911211163) (lf 8855473078959908634670) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 1022431474957811738) (lf 1794139) (lf 1794139)) (node (lf 2056437) (lf 118757591285786) (lf 2056437) (lf 2056437))) (node (node (lf 125905424130211) (lf 1144016568389681157) (lf 125905424130211) (lf 125905424130211)) (node (lf 127007083520195) (lf 9371864826031473524794) (lf 127007083520195) (lf 127007083520195)) (node (lf 53332690051105) (lf 1022439173955239998) (lf 53332690051105) (lf 53332690051105)) (node (lf 2056379) (lf 11140562982) (lf 2056379) (lf 2056379)))))))
set_option maxRecDepth 524288 in
private def p37237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26561c7804115a6265404491e9039e0ef2569c6e906020ef40bf82a293bb27745ed89d9071e02248f48ad3016a0a8a5ccc7910f0e1ffc3bf91f50d5237ec3f38ded02a2053c19e8d5906562f6c5cc83bd071e0c0456951f58f0e1dfc3f24a8789d61d8a539ca7514e60222542ca85150e02228f9c9f713ea47a28f8c87d108921264248117126a2182894c069225223ca8f6d1ed108d47be47891ed9292238a181c303011121fe4a4887ea3d7039c04451e9860e0c1404451e784b60e3c1bb51e585ea0b6e39682daa3c70ddc8ed8590a3c3470c2d386ed0a1e143413491df84ca00d28eec323064245b28edc8bb118224028adc7fb0f921cbc4144381870220a2475c95111d524a6367874322b624a28ecc0f30111475e46088baa3ab0bcc16d4923927e248a8a0c6cf228222da4b3c40b0cf5207e4b388b30fe6207c3b98372a3a71efc2f0881ca3a3439c4ac51cf8e8a0b8416b51cd872a428a8e5c4ff0b9e16228e4c7f702be174c2c651c792ba242a8e2c7bd0e4220728e1c6e30f26169a8e0c4510dd9459e4879166a37f1ffc8b5c26d063645aa8dec707102546ee26f84baa373111c249516f8862022284ec7ff213a0e1c84f8321064645ba86fc7ff102a205c3c290dea36f44a4034509d8ffe1bac1388273213946d643988ad929222b28d9c8f51163241c458452389fe148a8d8c1d30c5946be33a86bca35b1c243ae51ab8e3a23e21c0c78d070146a638e881ca34f1cb43b1492f925e1b3a8d2c729104d468e38591a188a246328cfc5b9102a1e0c2d0519d8f96209a41dc83b12b5455e3fa843f0dfe455a420c84112b220228cdc7ff04da0e841c2519984da1bb247cc7f5121e23e48b351958e2e46528cbc267232b02e415148f991f22074420876912b2201a8c9c96911f1459e3fa858d0b161b248b348238fe6208a0b7c7ff04e605bc1c3519188164262416c729105946061cf9180a31f1cac88651818ffe0c6c1c1490f8fe2259c4b588411076256447d9180907b20f448751818b1a162c362876b100d15de17083b28ae71c048c0881c8a9715cc04285768a8b152c3c58544a31b1cac376518b88a6113c01a51898fe6201c8c3c899230b1fcc3de8721103d19be31b866ea30718fc398840b0f9e1a028c0c899101945fe12682490cb145f631f8643046145ee855881ca2f307541db513988e644e446d877522ef210449486cea2eb203c8b9c6cf12b225a449448ff907a23fa8b8c95d11f545be22b8455006945b62268449006945ae1d08380a1c7438c47d5169a29a25b28b3c7711039459632086430069237649f88dc8b87170c3898816a2c71d148b0c95b12ba24e28afd0a1126d457637b91490e8a224c8adc969126d456638b910ca2af25ac41d88fb12ce21044ac85b1100e1dac2c451558e3a454e3f9881ea2a318f43d7870d0cb1453e05e84ba913344d44b3483f907e226289fc31b227d45364a88920a2970974158514984b20b9c15851478dc21b741c050a9a1521b3a8a2c82522620ac28a1c6cf11fa450649f892ea27f1b8436e839f070144f605c82a4a2771b6c368913a903b1fcc40e513b8f5e196289cc58908e623e44b488daa26f23e489ac96912b1225e49f8896a2671fcc12e8399056e2094898c897127e25ba897c101024544b63e387e8a2570dac03488af225324d44245127863e1e640868356a24b015433982c304610d0e021824903c2084219cc3390f0a0d0a891c5070b45041608381050f31016e02f805b011e02aa890c3150701447e3e9812ea23b0c4c1ab50998fa2426288dc1110b3a144233bc63f0cee1bb288cc1e1041e083488bc7b3067944560f0820ea227092c124829e85970b2c1bf81e704e94446256910f081a128c1e58492a21f10942138492a21b1ffc13386eca2171cc4884c4470dd9441e121836280030034000823f03f144162cf86eca207112c376510192ae227287fc53d0a6e1e6287ec0570856022287dc17f068121f64ab887c919b255446650f98ff61f0487944ed89da022287bc7f121ea16341ba88f90eda21044ac880ea1eb1fc445988b9108220f44ac88ff0b1616343b586c5101d43ce39b83a9105143c63fc870d0f5e204a877c7f90b8e1ea440a50ed874a0eda875c4350111431e3fe85e5218d43a639c84c0a1cf25a445950e5a19e183a871c83b12d5426e84d85a8a1c31c5415150bb8c6a1e9c37e90baa1bf1b641c050dd862a0d0286dc63d0cad43663e98798a1af0b8414550d58ffa112c2d350d38f521fe42e08814a1a3057c1bd50cfa1422422866c3e50069432e0e58205011143263fe85070bde431e22885a0a18b1ff428385ef08a216a285fc7a50e020e4440450b98fe6431245ac7f3217e21044ac90b9116a20ec4b590c59042208c3b486c3101142e61ba876d2171430e4b590c192ba22d285fc7f31166259c1ba8773104142f61868372a17707dc32750b986ee1b1c40450b7863642d63ff8380a1671fcc47c88fb108220ec4ac896b100e1b0c40e50b182be09742c5877906f542be3f9882112d620ec47d843f0e0642b43ba8588a15b1fcc3928259103e42ae367896b2153257449550a78f3a1bfc40450a5879610943d583eca1471fd40af8376a14325a44b3509f8b4e1e5c1c3509d8b4e426e286850f0069426631f8733045e1a0235cc7cd105d1ade35b80870d71) (ReplayFast.packedGroup 6 0x4292924c38f02be43d48515247850609fc72d48319062005a922c0c9013e028437652439ece3e440ca8eb0a4833b6c0ca8f86a47f103432083d30f3148f6372827304e21e6491dc5090a1600d291bcfa320aa183482d52338dca1b8c0539164a46306440c58097017548be390866ca44b1e043c487e2a443014402a82d8a43718fc117921aa43f1bf40fb8286a41717642ef8cd6a3f71fd43f98ce892cf1f14395863f0d3e259a8c3c0570a8945ae31a863719e92a8e3de87bf19992a1e0958358938b04ac4e247ed8e4a1c845c047eb8fd61df43f641538fc2054a500c9f50c6527e6214842f07a927d62b7920a93e7052c3f349df8e56111c25e49c58ada15124dfc7c70d6a1f924dac071004a08424cbc05300aa0d724bbc72b09be1d8a404c5730086010452c897722d6202419c8a86901301040218339101121063f88840901320242b9897705f61cb444a869f22d61a0c87c8a59008a195c1d283bb03a6265c4da89f507362a8a4dac9b5073629824dac7a30c6a1c044e489f9140227cc0fb85d90c9a47144d3d0a11225265e380899713ea27645498aa304b61e944da49978e021fc43d1899704b6269c4f489df136b1c8440f49a784b607dc18689bf2441265e02191c7139120262b98977112a1a7c8b591fb14b2011432b899713261be44bc87a521f226844be87f110120e6c8c349778082010c19c857314b248940228657150e487c9118977134e27644e489e90df226a63d1825d138925de2b9921f244629649128a87008a195c3d289770e0226a44da89f5154609644e2c399246d26a62b98a59244a2a1c90f897703ee488c91889a9138a0e6c91752318ae6488c9188397073a2802918c043238f07dc7f14977807e010c918897692b7471c4ad5231a44a48c41cb9232a43f29649128a87243d48e6341875e92ef48444bb5233807e010c908897c950f00fc0219211150e27241c8897ca43f0e5491280450cae48cc380921f134e27644e482590f460e9c4f492378e4a207e3f8881ea46b04f48955233807e010c919921112f148ce1ca9231a44a00fc02192110f4a1fc4022865712ee25f44c990bd0df22102912c06b00f2007403d8077244948be0218fe2a45b18d4489864d0d061f92915c7a30df248a63f88808a44f18fc90d52258f8e0c6c1cf8a2906ae45f4118869f0e4e1d743f5867b0a66139c2ba52238f8227da910c6351226222c32682870d060b843af488f927e223a90fc041008648767ee8f05065a40c2405c7f1101542f612e90bca4371a7c3e18920a4330b8415852178e56139c3b151358d3e1c9c3af504789fe176c2c5481f901244d440f5041a08e192482052158bb62072459c59502e1210642088b2a4230c0415352058082010c19c50dd8082010c86e49198662229e48c893f114d47ee01f804305ea098c150488d922e254444651f58dc21d8a8f6c41f1c0d45d62f48630912725a4449514f846a3722703d20500d12aa60349205015d28a61cf835493ef1ca441449bf92d222cc1b949958e56139c3ae492d8e561d7a490c7270cf9225639682fb0ebd1fbe3e387e48caf18f43d586a90cad15ce4fb803f008647d44ca86e9112a1d6c15084df0d3e1ff43fd87ef0ffe15cc52c86fb0c6a1ff43fd87ef0ffe1e8c490492b927e24622b9ca29143627ac512898114221ef4390838f0ae6139c50a45738b5e15ca44ac9f7007e01148fa869f0d06265431a87fd0ff61fbc37386dd0ffe1d8c24b88950df21e8c18089208ae717442b9492193de26145048a61148a28cc1c7825b0e4210fc2d89174912b0b8431a8a7f156e27f45548a250f7a1c8418082fb0df610fc4ce89bf04b60e64367892d125625444ae8921112a36ec15a83f3229d36ee390866a908f2524423806895a747b403449f78efe1e1c4fb91f50d6a1b748fd8763132a2b4c906869f0c8a1e4439d87d51c42369406e92111bda050418380890ada052c0a78d6f1ab2012c01c8e071c2a104c19e8301042a36ec11f912aa3e301a48f881f8a427245c4a8895e9c0f356401c80dd081a00cc1e58e0708320bec6b7804b1bda05041188dcd047244aa908ce210efe1e1c9068da501ba1f54715841f0286183426b88e311e325244788562a41f0afc118520d964a1f9a433c95510cd482e2b88088928b25744a2877aa3f726548fa89f70f0e1dfc8fd87e690932124034510191de21764ab885c98c716c4631484f909e44041784ae3871a2b8a904cad9071a2baa903c069015648165cc8844a40723c44a4920190e607228fdc4eb23f547f62d791fca3f71d6c35a91faa3ff16c42d78a16a3f719143ea84df07e237b46ed8e0723f6090c01e80890262052c0a78d6f1ab203dc08b885d12ae22ac1b551fd8b62310a8fdc05500a61e1c3c88358a3f3324c64f85ad189913e627c8088928f25444a3877aa3ef2524478485992aa21625edc7bd0e4215245ed8546a3e71ef439084bd09762f6e2e683f3104a45a43354ad38dce1b745694b9992ae213a592c15101de0222569c05100ae12ea543c38f071a25e24cac7870efe265435487e493ef1e1c36e877f0d661d7421987e293bb03c4044499597321e1c3bf87e50d6a1acc6f68dfb13ba26541c5838d06562c945698d5893bb1b743ff89f713ea47cc5438088932b1e4437486dd0efe277419e8041132a2a8404491e9150d)) (q (ReplayFast.packedGroup 6 0x4b8e03e84faa5c30c5419e52df88a2168296ec3a307054b6e1d4882ea5b3217442152d787464b0a96ac70f07d94b4e22592b8a5a305b496552cf8e2a2042966c26721694b2e22585bf0b4d4b2618a879895a72b4c26a52c791fe25c441052c58df21e8c40352c384ce4482925c44b24954b0620584b6a57f1cc43c1877d081619ec3f08542a57b0f3c1f452bb8f921cbc4135273874249ca95cc7170172126295bd0b30b121b1436492b5900e226440e52b38d064ac62a787d8a55f226491452ad83ca0832955c16d21394aa60b685a6a4a7494c4b152a7a45247441ba52a5886e19ea951c6810cf6093436052a18ade1a943f1529f92c6201a94ec109223d4a6e8b88588a533074c318529787ba232c0345295950e12ea949cfb91f56146c796529183a618ca947c70f07ce436a4a2c7f307360c34412894512d549a63869268a51b0274064528b8f5247cc21b87e6a51320ec4a652878f3e1a1c3ed528584ce0e1a941c8a310894a0693b858c91770e6c45d8376a4ff07dc888527d9f823ee43eb8f9ca4f7082c19d5133a266425a93cc88507b949de89b880ea4eb1714319527384da42d2938c1c7225549be2df8492a4db1eb419e526b8252219c41c52698f5e436a933c7c1104d0be617c82f7011124562d6843f122949962d6924ca4c70c341bd52618b66497e37f8806a48b1144922525d8dfe16c4927925ba26e201a92cc553211d495e2e48713102d4956296857aa4a720f430752518e261724408524f89fe16c4926c43f0b11492e2db85a0a4931cd42f68826a48b16ec2d0522f9d560674747522d8f9617d488c5211848644aa907c24f042947ce3d487e4a3cf094c35d51e385fe0bf404451e1887e16328e5c84511460bc28cfc6ff0b6646228aec5e30a0e16828a4c6f9101d45162a987d8a27b09741bd44b98dbe12e289cd0030cd241e2899d03d0fae423a88dc3cb0819446639a8826a2231e9c9164bdb8fe62f6a868c7f323e542f63fa9138955300dc55450b18ffa478284fc7f723c5426e3f99144a08f0e5c8584dbb84b64922543c051248925a6173915c92bb1ff484d4957808644624aac7fd233d0e063fd838092a31c94899494f80ae44424a4c7ff213d250e3fb90d0927f18dc917493d8f8a2a1a49ac7f7217924ce31b8dba92631c2c908492f80aa483a493c31b1451247e3f99046922f1fdc8f349158fea472a488c71f2291241e38b913c920b149c88d464b8c6a192a335c6370cd507ee01d81fa83f300ec0fc43dd807a0f721efc03d07bd02ae01b80aa815b00dc05640af806e02ba094c04b0251046601c811881870124061421f809a087a110c04d04410876026821c823700e408d43e1807a0f820fec03b03f9088e0268222822f00e408b43f9809e0fe21fdc04f07f50fde02783f687fb013c1fe48218fe62082336c6370cd9240e4ae89148ef725a43bd43c992d20f22425c969109523964b4891e906f24d441b48c9926a2322443c935110d220649a888090a724d442948a1926a2282468c93511c920d64a48834918f2524463486b929221aa42fc94910bd23064a488d09123230444848ed922223b246fc91111bd21be488886e91f724fc49741df927e077a47bc93f127923a64a8894e914b254445248bf92a2245a282c8bf0a09239e45f8904919722fc46548d9917e23da46bc8bf11cd235645f88d4918b241c49348bd920e22f2451c9071145222648388889107241c441484d92ae2132419c9571065230e4ab8902910b255c462444592aa1112418c955106121e64aa88848ef7250c3bd46cf92661b3a43bc9310d9d14164748504888b235c222484d91b211121e4c8c30791077e43c81de909721dc0ef4069909a01a2422c84b00d1210e42280689073210c03440179072005a41bc837002d20d641a8016906720cc00b48bb917623044b9882486ef177c1cd815f06ea1de43f983770d9a1dcc365882512d6257447d859086e71fdc1b9437b8fee0dea1bac7f706e90de63fb8378900f1fc4403480f8fe2203a406c7f11019429e3f890a6904b1fcc412458d8fea16322c8c7f50b2116263fa85888b171fd42c5458f8fea163a326c6350c99193e31a864e93f319044fc52238ff6488a4fbc7fb13ed248631f892093bf137c4ef49778e1225da8cbc717232d15ce3fc8572a3cb098c8f2482d8ff620b28dec7f9237946963fd91a4a33b1fec8ce511f80a6447a892c24b224945fe31e917ea25f010489745c38ff2170a891c7fd224544863ff9120a22b092488a42cb81460b2a879c7fb21e508c602a8230881b015c206482b8ff620aa414c7fb1051209e3fd8826905f1fec41746b98ff61ae2107c043041d16963fe85a48b471ff42d143898ffe0e222d4c7fd0b5116863fe85a08b4f1ff42d348158ff220520f4c64303d10f5632083d48d0318fc340412f80a604ba064c051019102ee01f80ba8247010409146598c7a196232ec63d0cb919fe31f867e8cfb18fc33e467b8c7e19ea106c0430419085602182148423010c10842138086084a1f5c04507d50fa602283e887df01141f743ed808a0fb21f8c04507e10e0e3ff8382870b1ffc1c243878ffe0e1a85fc7f1217d196e31e865a8cbf18f432f48178ff2205a409c7f9102520463fc8810a3f71fc48fd49b5808626d232bc7050cad470e3fe91c2a2fb01548be50a5808a) (q (ReplayFast.packedGroup 6 0x78410653ab89fe4eaaa44c31b0fa20d5a190c32104e242d2a43c65f04a2436aa42c70f07ca197aa41c717054950ee3cf943aa90303ac0798496a8ff05b42df909ca8fb038c946547b8eb21d4c37654798c6207540eb94790d661faaa3cc0890d6a1faaa15c3010ebd252ea15894aa8ef112c2d054758e4e1a7c3ae54738e0e4cfaa37c7bf09fe51ba93bd24f0b6249daa38d2af103951be2d792b6a8db51b43f5856f0ae21d9e8f487658ece1b443b2546d8c3a1faaa35c70909e21d72a34c7a92379519e0a4812ea26f44dc2c75465874620a2a31c7bb0b5e154c944c80725121f62472c8e512b151864b088f70e85517e20587cf0a8548563df9214a403211c900545d8d1e1f62a2dc3d70c954d9e3ff9366a87350e4326524b8bc6492a44ec0d705da02ac5cc889ca8b31f6c474893aa8af1a64393875ca33b1ca48ce48df8c9611bc413c8df1235179e2f38826a8ab094410a54538d361fa2a28d1370b15513e1898798a89b1c7437a84c90e85512e12d8372a8931a0c1708744a88f1f443cc541f8e3a1edc347941f22a5511626e91b8a8870f5c24d544192de24ac32681eb067550fe3c6833aa86350c44b7543d84161c4414f4903920624e29d7d3af12d950ee347864aa873240c4a6535d92564d724a0c891128150de18c811f067950d615382a3040209a401a54338d0a192aa18c8f70e8950be3c587e8a85b1f1c88e542ba1422072a14c7a5071a48a2a13d15f103950963349094a8470c2c0aa837aa843141c96553078e224c1aa0fd15f0e8550765808aff0b5e2c2a404c6b510120222a0dc4fb01ce13023efc7e10fbe1e62885d10b08195066086810b0f314cce22387392665505e42888c107ed505639982d6a7a3052c9e8541381ee0462a08c6d10dbe125a24ec6bb262a1b02248c49d0dae125223fc49108fe1bb2a07c32104e20e1aa06c11906c6502e4588862a81310441e0811727e20f7210fc669043d44261f683e90e1e4422a03c879043a0aa406454058db21bac24c474f886a13ec3aa874f0dd9018e033806300be480e901855c897f1ecc32f44b9897212faa01c72f105d5006306908ea7ff0f74465c8cb10ad4ff607984faa7f744e484853f9a7e2045a9fbc6010bfa4232969c5bf25a54fd636886df09314fce584855315f94cce38b9332a7e3232c43253ef8e82425a8b1c6f322c54fb620b8846a7730c4c9dc53eb8fa21ccc117867ca7d31b5c375829ea7cf1c549f2c7b110210d6e23c848b0dd90d4e1ad878d06a54f8e09f80f70a3604a29f0c44709314ed607093b4a7bf19541f6410f821e1e629eec0f7022d07960f28210a7b7188c2ba53d984a200bc082833727af194c10853d58caa1b02441c06500c2019c0fc888310c621549e9c119001602aa9e8c533025d4f3e1a48798a79b214405553cba706045a9e4c0f9022d4f1e42e8116a78b088443c887a8187023406153c38f2a1e241ac53c1a2a64efe8618372a77b093c1085163a2c6201a9ddd18b270d4ee63e38354a60716bc2e89302a76f076c0fd82210c8a198435e516f808a45ba9dac09501754ece22393b18b8a4ae29d7c8e90fb54eb63d3879f176d4eae3dd85530b9e14829d4c77306e54e9e392825d103d4e9620f8e1ca74716fc2fb53a189fe3252499c7bd230a45a4499539f822600d29cec25d0569446e212911aa73723a44b6539983b607e29cbc295041d4e563d19188a727208c9c8d0cf0c254e36133938d26c54e3e3ff831b21b14e363c28386a717226440653898e6208b434048698232217443453878e621bb29c2c1a71d414b7618d92dca707214c430538187a614429bed1b726f94dfe3db8820a6fb23cc2af537b9902154c65a53798f8e4c2a9bbc7bf10414dd6117835ca6e71bfc4065371821204ba9b7c7710d9216229b6c97112c64dae41188210d864da63b48806a1470974851536786361e629b2c7b726454d4648088ff23ae25c49a853638e2a204a84dc72521354d8618d839f21694d7e12b8386a6bb07ac326535b8e621f3c205867aa6b307dc3d3864ca6af25ac8608942a6ab0e74410535382be4d461cd882310421b2c3b9837aa4f70c4c3d6927aa69f0e749a551178626445a9a6c38d12694d2e3928822a6930c4c9365347873e0eda975c39f06360e0c0bb83b6a5d30e8c97492eb10254d163e690f2a6871ea43f353418f72251a99fc7b110254cf618e8230a6770e5c12e8942a6730c4c19d45238326148a99bc26305454cd63d98798a667098c37652f58f9a0e9c97a533182be0de2997c7cd25e9451e1d6831b0f9a451a996c20b06814cae871858ca6531cd435c5327a3161bb2992c7b324f54c8e403889910414c862b3930ea63f1f3c3cc52c18e624b0298ec7b321b54c163d2870126094c6e3e0882aa633025401a52db8e6e4b6a98bc701100d4c563e1868096ff1c945bf53138f864c2a97dc3a125f54c4617983b8a61f1f14985530d8f824c2a93bc6ff24ed4c2e3d687e6a16742cc8b35309862a0e1a983c20b0cb14c161c8880ea607243c41053018d9a163297fc6830cf94bf60af837b0d9a472297dc26d22414be605c871704c60bcc15152f7810e020c2be52f58e6a20a2979d1db0b194bc63ce9260a5df1bac15152ed89fe32021bad0f506e94bae36886d907014ba63be8785228f451c41452e7a26e1632972c4070069) (ReplayFast.packedGroup 6 0x17249f2510da50a4434ad7c16902ca4592ad6c709088e277cad5c2bd2b53039454342dd8f061e2c3f342d585ba1b8416a55a78d364faaad2c8150f521ec45db55a38e1a4f3aad0d1210f621b64408559f92e6208aacec69f0fd54b3618d839f2599565e0a49597025e143c2d052d5a5aa126224ac49509321c3c33c559b86360e7c1ab54338de250caaccd1a9219e1852acbc1492b2b53e49b885a6ab2721bc4b842db85f60b6aac8c39b181d563e3c28356ab1b1e74a38558b84d2029aac4c7270cf54f7609993dcab0f447ca7c8798ab0b14fc0974561a36e23cc2b0558387d255341e684b6a2130f2c884556981b255a2ac0cb992a8555fe24280ba82235484206410f8222043aabec46b2af30234abc4e5f819a397aabdc7c50af955e606680acaaef1c3c32c557585261bb2ab9c3c12a7d55c60ed821caadf00f420c91b6aadb10a4044556b809e4802ab4c08f015a215cab3c8d709a5559641c88cd07f9558e22c80acaac3023caa4555f88520544296861f0ae9557604780d91c0e55223aac7550d81556e31281510af90a9e21b9556853b0a7436c82a6aab31f4435e555782a2544aa23c02f04620c7ca2346738ce608c439686be8abf157c9e388eeaaab0f041fb555388620fb2aa8c42b0819553e011801b085a277299ac313266955361e5842507d1552e2178574aa93036423480acaa8f0364aa2c46b0159550e04780acaa831f2c2fa882aaa7f104c1fb553d808a10bc044553b8d521c143af5539a83204baa9bc347069e1e62a9ac871039154ce23383dcaa630404097552f84a243f29f6c04f27d954b600d8023011154ae00c802101114f4e5cc93d2aa5304f419591072817502c08d55278026002c23693ff0159549623680ac87d70f341f55523809e0f0494b55218e6219f204dc09901361bb2a8fc5312a295476219814b0a6215d2a8dc039039221c4439885d108e001408b55198caa0faa9efc43127bd522e124948a909300e44245517807204fc20f884887f30f0433483f8aa2b052c9b85513807e03a40445511894212ac376488588220f041fb83dd110a233a8fcc739298d0b2616491f8a3fb1c144ca51f9a3f232242d98c40859347f48fc42bd857a0b24376550f81f2502223cc0ed08f2026c05d550d81f20cb408c550b8066101c11855098106021433a86bea7ab10c49ea55078ca60d0aa82c14b0a6204baa81c84511620d8aa80c04d082e19a44228889044153fe041808729fb0fb40188122a9f703e4880c13f022e44042ae54f98a72043409754f783a60e9c2fb94f588a2169aa79c231005603220fdc23503b607eaa78c709093543ae07990eaa9df00f420d91b6a9db146c6b55113a22624bc1ab54eb813a4592a74cd810c1a35faa71c6e529c5539e0298055278553963068de49a97352c6d58ddd065e352269bc0cf1a6d538e15293bd054553863a08d989a87350c09f8d9aa9bf1c54a6ec781102552c6a6a94b1194a536e3458ca2a9b30cac09e8118a9af10cc2be54d58c7e5354a584c6f8d0a31baa6ac68f0d0e32b2a69c63d0c7e2f665ea8bd90d162f5aa68c87d297b22ac1b1514fa97a453c6db54cf865e4e62a66c14302763542a65c861022d532607094c7812a0322a62c043007e0a92a61d1b70fae22bc1b654c1811e02aa9dec63d0c864ef2a5fc14f0af92f9e5f38be09a9752fc6a583291a8952fe195832d1b5952f6120823b1b4d47c60ed91f0a977035406e8d1ea973211c421885127a721749e954b7891a0fbaa5ac6db0dc612da70ece1d0c1a389a698c04d009234c2a52c4292949386e70d8d9b1b3e18046cc4e1ba96a385c3018e1aa96b18343028e24a96735443068d4ea83f1bc4a0f54b18c7a18fc65a8cef994e1a146574be78d0a2f9a676cced19d61a3c6774ced8d0e1a2c6764ddf9bc6377c2348d189b2b19246ca54af81b6472aa56ce411c521f5c6f54e199c3218343058e229c3338643048e16a95718f43218251042152a62e784ff0b15529e31e864107d923164628844a94b18fc320852d0819528e7148e1f0c1a368aa50c481293f10b41f5549180825242a4ecdb71aaa0cb46f4549b885a0fb2a4cc42d01da121427d54979b5619246ef5283a5060bb2a4ac34305ad383e6c88d8b065a350a6b4ce0f1c4a146c6b4549385ea1d7aa48c103012e4592a47c08501061aea9e7c7af10214c1e0b58167006948fe38e87b722a546ce3d99306937710ac4dd434980960d247475129a25215728d7c36b2366157a4edc8451162441a1a8c34329161c4486d4349809e3b241a48ebb06a21eb48528ed3235e10ac4ed51af8f661eb40268eb1009e3b244dd89daa14b052c2998ab5885215e21a8c04d1d623aec1a4804f1d92523473d8ab51da6052c29984290af242943d587e11d8e0d0c1a88eda956b523473d8ebb0692013475889cf065a3abc1a186530f56276e76d87d714a526ee12691ae8cf30f2c1f643519d5e0cb432489da86930134758804f1d9234fc33c814b0a6610a42bc805306a20d243f28675247d150629d85410f3119e60268eb1009e3b2469f8d3d0cf214ec2a093ce8cf33b4c0268eb1009e3b24a4786750cf23b6c1a5822f1d8a456c75d87d713760e7455a548f809a3ac40278ec91a7e34f4a47834b06a2449c097548f810a10341e98351279d19e633a86790fc552360a3912ea917)))) (q (q (ReplayFast.packedGroup 6 0x5a86137826b00695a7e22b8455063200d4100833aad3b1eb499c569b87ae5112b4cc6fd1256223cb4b828b07ae02a424856978dfa192ab4ac7b90cd55a4e05c94052329255e4ab8338ad23141c3cc568f80660f94b23568d863e00d2b45c3952c75470639c91c0a88710eca215689845e0d52b43c7d1045e0d62ad8c7132b615a16a1d890392061d0a97fc89711ee0ac43a2821725fd5a0e10b8354acf3171405c967b2cf15a0639787c90cf959fe0818122acfb10bc1f4567b839a0484b3156798e2e1b849fa9483298a08142764d098dae1bac1524495888e3422212c491084a1252b3bc043007e0a72b3ac171020606421d7c737075e1ae2b38c0b70166032222fc45f0e9112fe25f96710cb159ce1e7967188620fa2b37c4dd27c159b60188170acd7043c0b8532d8f664cb2881c709220559a607580baaccf05e41524f2584020a9274fce9f1e4a06d47d04ebf9d4e3ca40da8fba9d0b3a140cf819b1d7d59961028338acc7171405c81909d03068c74050cd8d161d12684c4dd09790e1613683849a031ecc8664cf99a1233e43438d00891f1a3c682447d88fa123c376566191ee1d22b2fc6f10d1e50ec4818744acbb10bc1f6565b8e3e1d12b2cc19101d648c2b2bcebd1f3e066c79e50cd8e1e436c8668658acab080c01a5653ac8e592c1f45567aace01a2b28c14f02454a9602b840900692ad62bc8ab52549450e8a1858eac9f1ce416b52958dc21b943759294ac9b052c0975415845e50529bac7d126e933de3458cf6a90f1afc32c513ba90e1afc86d4673a91619cc89d564bac8e021c218964aa2ff45fc118564b841a1962b24c6f70515433610190ccac8f197ca43820cac8b1edc3df8c82a537485427f85db253625aa9aec68f0f3e1bc4a18923f05c225bc9ae829eac870c04b20c70b0ec558fe7f182851cd950fe3be943eac7b24ac47b864d04fe1d12b1dc22f2c731f441aa54498e660b5ca24867cac6f07acb1a41e984d608a40f456358df21e8c32656338b7658c6b1793070b4616942878457006958be28684550b4158b6225962b817258a638b849aa5cf10fc2d892e72589589e31f8a4722c913ce18a928489db13cc27656258de21a3c49588f72876119c3a15621ac421e5c2d0562386724fa414e81790b4d58862d285a10f06143419d8201260d587e3858267053d5876347961ba75e48fab0cc79f0f4632eab0bc77d102550c638e86f1247e1a3ca1851cf8e664fac1178683239d58164ac86cb2c0942de13390b6ac2b098c38586eca13f177c0af882310421b2c3648771213d4ece26e93b2ac2716ec9555611a17e22649a7518f8e1611448c7524b8a0e492a940c43f0b624a02b07c71f0e4a32e2b06c6fb0dfa2bb2b05c6fb0de231224aac8170dae2552af3c37b0ef2163aa2cd4590e8957961c8825905ce42fc90f92af9122259227cd2af22a513de27b84f8abbb50a48e8934ca8970c341c5944aa9b71a3ca6d53b7846a4edaa8dc13b2a3546be0a291ae90131acc40453bb8c7e4eea5edc63717b5434631b90d0a17b10fc85e50ab8fe642aa884c4252211157e09f855eaa471044a91550184765402a06c13d281948f63ff923ca08f1fdc82348cb8832232aaeac1452bc9574621195d0a88f45f4a23558d8f6e563245dc5df117525a638f896892af09244ab55cd8272579aae4c2532bb9543602195cca99f108cae449dd80a6277299ac13d2a190fe620e83f8a54318f499a4673849a19ca943c235299d087e11d821e8c771f0c95046398f724a1a1e4c6390791077e31d81de909718ec42553cf8e1e4f3aa98c2512ba94f5e12893d6aa3b051ca9855198c3a54729eac25127a9538e2189518a73308d49cc543b8de250eaa2bc6d329c54e5e3829456a7131f449c440c3819a030a8fcc24f272d24fe3de893e925f092c49749278f8e249a482c3cf1209038607091f8869301241a44679884a19e2adac42f294d500e3e494028ae71b542b9511580864452855c6372156461218cc3192b6947768b691dd02ca0e1a9e7c5c9279d477e05c863d089642c424d86ed02ce05ac1f291deac130bd499b5607a3ae259440551a58f824692b02d0e706e552163d9820b120e52141348265006a0c6408f8340ac071704ad155ffaa9a19eaafed5ff192e57f458087010dee327c64d96018f5e46f2afed5fd193e1bcc64d83010dfe25dc62155fdabfe57f464b55ff8dde1bec37c8c43193e172440b50e3a1c62092afec6ef0f5e20448de8c9b0dea172462155fb8d861b1c9e055f986264c92afbc6a92beb1eac3f755f38fa21a02af8c4370af957be127820cabdb10d43ad82530d8157ae1f4957707d957a621985789197036423483e1119602baaf3c51b01fa04a2af2c7d706d5578e0258139108d4c76106931d041d578604380810e661c9c18455df8f561962aeec7572bb70a5c18455d98ace1512aebc7390975575632a8210aba703e409f8116aba3091cae7c145108d573688a948b0f664a3aae5c70b0ec157260a287d70ac5002601e88c7108e00241ee55c781ca4a32ae2c6e10dd61302ae1cb992af1570636886e1053d56fe0a880f122dd56f63e2854caaff03b4abf50eb84a643aaaddc0a501461bb2adcc0f304a61d6c18455b781e213ea742cf3f03463a12adac317006956ce39584470e121bb24eec14913b94b263ff92c8ab63) (q (ReplayFast.packedGroup 6 0x1c4c9f256558e1a5952b16d1950dc258b2ba3d6770ffa16fcba3581b8d32196ac0cc5e30a0e1144864945f0c464b02c0bc3f107a96056485860eb0271c6c3a1581181720a72c07c3d70d0649a28cec5c72fcd17ae2f5919caf971f3cbe5580d8b8e205ac05cc890aa631eabefd0c122e25f7aa49c70b0e5a524ac04c72b0975601e2618760b00b132437a8748b0071c743a14af98dea2be2c00c4a70dd95ffe223849aa8b71d84249868328b54c9e3959326affb11442d457fb8ba216bc99151c18ffa4702bfcd23f12da23a4a0f860728b95fde62292f916bd14160fc864e802f141400b57f589ce18c2bf9d2f92fe34cec5af57ef887e16b48e457edaec62ec2bf5c7f70e4a097447d57e9a8e62ebabf3c7b110295f962e3976aafc7154c63f545d8f3e5172bf0c79f2f2d5f7e2c886cd12855f7612d8ac4afb71e7c37d864cafb31c5499f495584c60a7a2dcc5b912a95f5e2a9860ea13f0ddc861909eafab098c39682f505ad5f4e8eb8973117223fc27f85db104a5f463648590af7f13c4bdf42d98dd60b62be7c5d124c95f363ba858eaf97102c2a648958e0e2252be4d6430ebe1a8c27b565980ee0484b2c57c7895e1bb2be2c6d70dbe1d7abe1c1d3076d5f060e983b8af7f1c248d355e98c5a57a431757bd851e0a5c37657bb82e6599404457b983a60ef2bdbc1032ca15ed6180870b242d5ece35087cf0e4e100c33d57b18b8a13c431757af913e0bb2a24c7d90e86153ca2457ad8166113424c57a98e1e45b4bd48034ad4705b4b5157ab8b764322bd4c3e509255b964b0916312560b84b7296348b7b1c4c2de8816897f1c143d984beaf4f57ec27c57a584ba5e8a98fc63f263d5e3e39595acad87008cbc7509d82da5b0c0c6909d00da02ea865c301232a1b84865562d8e120c04865962d0ebd5e8e1b991d1101d5d863939760a1971c2c180875f2c8610d405c84f51262432c1de57a18246020c108579f8b825e7638a8816af372054b6cc77d2de5588eb6c9622af331a3cb425747ae8e477abcbc68f2c7958b618085bf01724654b1689312f2b0994a9856fb8b7e5bea952d2a50d015e4e2e092aaa3ab1cdc8ea57918de6201abc7c06f02455e3603e8308a32f0c048cb578b880a0f52bc4c045007e126abc3c57d0a91587e180961ea87b0bcca1e5763aec648fa98fc507263d5e1622585bd2e0e1e0c2d057838b825daabc0c14b2be108ae135822aaeff0e4427c57618e0a5d82a1ec26328795df63db91a890ef1bf443b577b8c7e1adc720521fa22a0d62446c88d243d5de63e896caaeef04bc1a948a783ee4d644538332aeeb0e748a957078e265c1abb9c39b2895469e17d91a6a7830e64392825d27815dc6283938eaedf0b9c3a24327864e1932bb6c39b247d5dae3838816aed344541a95767a1ce244abb2c31306a95d8e4b590c128955d8634c875ead431cb43fe87092d415d7e17d82d4aebb43240bb90c4aeb716fc86457598dc20a8aa3bc5bf28ed5d5e38290daaeab1e5cb4684550b515d4e1f283d4aea30d54ba7c2172e955d360b584570b515d2e343893ea5674d6c959945eae931c2c15157478dc24652ba2c68726b119be390866eae8706948e2574182e615dab9fd1bf064208c2b9ec16d23015b0604196c0ae770c3412e837899d71a3c6755739a91a061ab9bc5770e895cd62df962c926b0e3449a541584c60bcca0a573382be43d485157318de223eab97c0f928195cb60c58191012e05c2a43c20d2c96521ab95d64b2caa0222b94c3972bb95c9e077972584960c22b91c7810c7a445419d57218f9a5c7e1d389f6a1470e5c851571d82da4a12b46c31d2d195c6e82d90610fae40c2b8cc0e725191f2e3e58798897f595425f57178dd6169a1a0c04300820d02b8ac5f310555c4e0aa90c4ae231c84855570f92c6497aaffc7272bfd5c3634c935aabff1a64aff90daae170c44187883110f607e2b84c15f0bbe4d442c54cc18bc23302b83c5bd10215c1639584df0ec15c0e3929152ae031f444905607849208c29b3c63d0f5e4d9a49ad60712695bfe76081a31f4546663969198ac2b1cb4b0a56fd885e15f2b7dc0b9031956b6ad68976adf31c24022803f2ddd5bdeadd8170adeb3b4c0cd8f4eade717cc88c56f1a0be3b040da8f40ad43112c2df92cb2386143428796a10dd94f8638484df27c15bbe26f96ed888e125a8eec2f504c64652886c4df088e4ae2483c31504ce4434483820123b95bae21683f096531bfc62d4b2396461a1c59456e99a12126ab73c2e12dcb07ac14e56e38626048419e56e18e5e19eab6fc8f712195b762058680acab0114021865e897f595425f56db8d064d6ab6cc29d030a0ce2b6bc44b09314ec622593b0adab1a649f553418c6e4d02b69c29506715b463e9923cad9f1b8c3cc456188461582b66c54f2d895a8e2dd96a2ad971cc433d56c986321e62b63c4510b495126261862a845708aca2456c58f8e1eb43f456c3807e01040c456c1825e0d5a884d109096d50be3c1942ead7f108442356bd8842134a596cb270d0a2cb2b5dc7c30cf55ae63c2878d0fd15ade38795dead6b1a0c9f556b380aa015c34050cd8e364332b58c199032a162436682b4ad5f078411856ad8e361a2c3dc866cad57133406a87492d531b2423956a781f20462b52c68b0f721f6a0f4c31d03d15a8e22885e50b49) (ReplayFast.packedGroup 6 0x431c64e52a3a5ae1eb460a8c912c8a1ef49518caea2971df4bb282170f5a61dc60a8c910f624b5c3c19245196a1c7465d8c9d076a41242ec82e1071e208c584896f05e6225c8a58b64b0ef4b5c3d6839b073a5bdc5b24b4fa38a1eb4604934f2cc62d3a951c73108a21ecc3d687830efa17bc20592c128be10cc9514c15a5ae177c96b87ad182a5a2c1d6879b193a51bc2d78c83258a256485091c5195e4644be0d34f16c9579e3c2877d268e0e7c8c081732bcd30563d687b119765f0496b87ad182a5fecb9f8c0c982b1eb43cd8c150f7e13fc2ed92b7181a16ac1cf9876aff71cc43d987ad0f061df42f4945f081615949514c158f5a1e143be8c15073e4474bb2951d30f15f0696b87ad2f82312cbfd93b316115fee1c7909eaf831e6c2d8925f12b2428487385df26a55eee38e8822a5af5eec3d68c9d310a4b5abddd68b25ae0eb43d687850efa0e9cb8a882b2a8232442e68c830b5e13fc96289592326162c0aa815f07063032b7bd2fb18195b4e2df92dead171ec43d68cbaabcf61e4bb2524f8bba493a96bc7ad1979428e0aa9180866f1e0c19b92ca99471a14c0943ad875a1eb43d98ca6920f17d496d4777a45a31fa1d6c7b30eee301c4838cab075a4b5c3c2877d223a5d944ab95412a39241e3d98ca316be0e743d98ca316be1c943db90a319161ddc60396f714862904c3d879b0f0a1df4bfd9153192e25ac41d88070b6231142ef8907160609641cf83552f82085c170909aa1471ecc3bb973d180d1ddeb7b87b319462d7cc3d879b0f0609743bb8155214632ac3db87250732454c9d3896f12d60e3c44b883b1606057c64592cb188a4bc4b698c96a1471ddc3d9968b0eee05543c185f32ff91dde3d995e71916428c622987b19462d7cb7b87f10f361e0c3be83970eee497c97885ab218e325a3bbc95921ce428412e837b0eee1dccbdd86c922a65bcc65557bb92b2258412e91772fd61c7c65597211949579e3d990a3188a61ec6518b5f2dee09743cd85b1087e201c4ac97bb2326439caf357758ef20dea851c7b330f6328c5af96f706de290c520879b2eea322c851838f160613b464b85af0ba6201cbfbc9592326439c82357bb8f66328c1cb8b5ea14748a44ac90e721455dd63c192cb2dee1ecc6518b5f14862904c3d879b072e0cdc581838f1082245a19bc5bf01724b4cb9a842d2eea064419b812123c60a72bbac1cb039e5eeab7bc7b314862904c3d86f30dfe1c046528c4521962c0ab45c15f19155a0e4b089230f721e143be96830cd9328e3d98ca319565a263be90f299471eccc3d879b0f021dfcb318ca32d121bfc3808c4526662c0ab44d2fb180e0e943db839b0e424bec60382a909f246241c78b0305e65fdcbe085b3192d440e3969102acf71c94bba52b38f361e0c95949078e2e241ab3cd68b1041598e1d29688a76310ac12886c089db074c3c187810efe59e4b3d96632dee0cdc9d8962305fa13b2b44c7850efa5a22c48c7570dd9623e10b8950b11b139c3b24907acf2241ab9fc7850efa0e7c8c097652e7e61e41258173076542760e992d12139622e202854caf571e0c92256d38f0a1df40e985bb077a0b84bd582b1042e0d64a8e96d303216226308860f02820374a8158878b8a02e438b98308bcf1ca42f358858efa4922bead7d50e160bd4112875f0ec610d435e52458bca4912c41c959214262061cd8820b0ff1bcc4038959214217648d4587d8a62152a944c7b90de61a2c94448e58de65ab44728806b0f71ecc3d88ca8b0f34b344ab50e381c6032248fc5db21c6247ac3bc1d30f0a1df4bb2911d2f8254740c88339052a255a9d7c7b7275e5df2677d4db19dd33ee65b8cbb0d1e32a2462c68b0d0a33ea34bc8c50d2d61d68678820b0e75df426490e4b0e317cc847586f87ae5cd2c36c5ed30bd474e38e91d2b0d71f34b79586988521032c33c7c50fd15b9e379868f2c6a5b9c3a6566b860246529b6c3012e91496e37f85ad0ee21da492d9264a60716b48ab936d104223fc3b897cea53f256c3095167ab7659aa487c90f22ce4c0c41188ff0ed21b0c94f58658212618e04e8170b0c317a4a8e585f874e4ca2c2eced903363d52c14c1d33051616e2e08816b0b31754c2bc7bf235146e626191b8b0ab1f1c3f3585390764b12c28c68326b1613e2d792c4b09b05440448429086612e2c25c5f7096d47c611a91f0b0931ea44085847888e611626f8492a4bb177492e51ad89be1cac8d656a9ad521d0ab87c8ff2e1d610eb1a92132589516e45182eca1af1bf422384df27c21caca2d80a921ad610647b88b6b07f03dc424583d887e23ea8a8d151291619f284fc39b213d5d1637e9744aef718f4bbd57238f2a5c8a8ccc7ff23315a3e387968ea2071ff488155d5848e5752a37c5d128dd4c7e3fe931ea82b0e94a0a466f8f7a19bab77c7092ddd4d6637e9358a6871f1c9a154418f3e5102c1dc2f3077925561798954b07310fc2d68472904f11cc41397da92331bf49ac81f7123160de384875eb06b04ec4245833877a0c0491856f783a6171405c87172cc6063408196f6adc31f24b70562d860258b2c18c4f1093212449fa84492aa651aac17c39506f560b61288338b0570e2c59a582989ba18ba96fc5f325bd609e1d49714b04b093c1de5823832a4e72b55c0db2d5560862e692dab03f1a2c3438bd6b03b))) (q (ReplayFast.packedGroup 6 0x1e6c10c8cb7018250c4b0e941f028a107c12180df13b508663d880152f6a327a0b7c16f0f624bec222416f84324b3497d816f07862afa0b7d2fb059a0eb437c80150c6a1e143c182f102de16ac292909d16b914963db87f30e4a096440e896f11f610ec95442f1a5f60bc429285b107862d4a292d2fb07862d6a178d2fb0b560b341d686f9002a1edc31a82f10e1214941ce90ad0876137cc4c4525af7e2d72178d2fb059a0eb437c87b70a0a2074ac682f112dd141638e872516c50bc697d82cd075a1be43cd979707862d8a00ac0150a0a14942d7878525f60bc41ca839d070605b45ad42f18b6616bc2fc87b105e216ac1648a09141a4aaa178d2fb0f064b441788b5a8a4b1ec42928b67073a0bc400a4525a5f60052282c01525f6005410c87b1088b2d9c1e1c39d05e30b343db87850efa4b341cf91812eca4d8410b895704ae5d0484d4219859a1edc1d6879b0f0a1be4962932312b20e541ce90a125865df497d8b6307065cf44dd815516b64b9c5a940c18f6e5df49cd945c802b0b341d687850efa30544b7896b124620ec10c92f1258a48ac00a80c1168e0e94b3183552e9e3022060c5af059a17e43db83ad0f620e6c1c797f901820f0c1788b53282a2bb2178c2f12cc626c419b8abe87872d6c6478445188103061c787b1078603045ad8c8f088b4774a0e43c3859a0eb43c2877d16a65a2c62340c1871e0bc40608a4f131247744d842f1adf2292a060c2cd075a1e143be8337157e5a2c5824015982a25ac41d83ad059a086491592c50b5e16ac978896d11d225bc3db839d2ff2149400a8687181229146468a47188e0e3c19b8b04802b0b341d68c1512de25b4474821912d620ec978922b258a16ac2d787b7073a5fe429286930d061be4495863524f20e3cbf580151496323c5278c49066e2c1a00ac25d073a0b343db83ad064a1e6c3be8921042e426c4a880c1017e0bc444f889b10fe111400a83c30a0949e63c1877d13de27c45f88c0318164354393892102d6059c33d822d25c914961d686f912560b343db8635064a1e6c3c187db0fb258d432581450ab207ac11f83d7067214845f88c0318161c2422590d502f2126a290d7eb06c60f0c93c88aa843330544b590c112da23a4475896f0f62303cb09821919621cc412e839b059a1edc3d8877d2d2e1a0c33e867b042e0fcc4a8935b190a154c2928521034e5dd2b4bc25d07361ec452b8a5b059a1edc192879b0fb61f640a285592d2e085c84d8951048602fc4ed56978f620b342a98c850efa5b7210ccc1512de25b4474897110de1ec460796130736295c52d8923059a1edc1d683250f361e143be86872e9618e449987d9042e08640a2841506b204941b188af236e071c05f81beac271ec449182cd075a1e143be8b672c2632c4b45d74b042e0e941aa56138f62598c5b352d7a7d62daa60ac2cd0f6e4714410934f07362d3e6049663168d0b36b0991bf182a0b341d6968b169e48aa166c2cd25ae1764b4583ad25ae3054915895921ce4284ad45613859a4b5c60a85d92d164b5c1d6922b12b242843d697c0ab530e6c9d44c298bb24d3a5a7c95921420b3496b85d9169d3056614968b059a4b5c1d686f9182a1eb43c0877f181a0e3c584870b060256a44b0895912562374850961316ca1cb48ee961504c6312c21d93e9054616cc0f580a92c6a601c23956138e4a0e642ec8822ab531eb45288a552d160b341d6879b24c24b1462585af066e3242614d68b059a4b5c1d687ad0f060dbcb7b8b6518524d3c4b5883b258a16bcc4a8c9098534b5c2ec82cc96f322644114b1f82fa124a166c7ad2e3e32f4c498c150f021dfc3d69613310e626cad98257088e137c58f8709075a5a2c37c87b30f361df41668b790e4a26ec1ca839f30ee30a42e6838f104a5a5c3b984930b565e8a4ddc77d0f5a1ecc38487810efe56cc26f8447059a1cac3c29765137619e4b778493030a255a4ddc7810efe12ec94a95a9039e0eca166c72b05f60e943b0976513760b3425d589d8732208ac4dcc152f7f5efc27887090f661e043bf95b312ee0c1c94a85c50cf25112c43d893313630543d99886b1371eb464e58938f5a327460a97b50f5a312cb458b092f563244c4d838f3125626e3d695e71819624e1d6968b0df216c43cd880f12b2439c1bb56138f5a3274b4583ad12d620ec91592c53126584ac4cd6970925584e3d68c91182a1eb45288a552d16584c0e98c0d071e61ec58458938b565a2c60a87ad31262954528870909e25efc0e990cb16ca18bc58485cd2d2e5112c4bd7cb08164b049c4812d2315330e661935b19c14ea641188210d964ea2c03c683300d62562d992d11895624e2d88c4ab0f70c041de571f982a1df4b8f5879874627da93ac4f124e95a5e26f84470e561c241d687b30f361e043bf83d70cf212ecad487610d064d3c4d39696a73f137c223872b0e121e143c196ef092606140be96710b8a12ec2fb853f080a4e7ac3bc4df088e1cac4ef84b72ce219e4b7753a7a18a05ec19c52a38e1657043b15041a0823f5a434c0f7026621a2440c881115d452e1d297c2982b30543d68c9122965cf4606514bb0ee4b5c3d68cb50e3a0eb43d88cbb0df230546488a5114aa1e6c8a583a516ca4e9c1c78b09066e312cc3c92a322a561e63d887ad19760eb43cd878312d620ec96292610b56) (q (ReplayFast.packedGroup 6 0x543d88cbf0df2226c166879b1972077465092610b6613244b0892b11ba23dcbed874d2d5207ac17080a9218f0a042abc29d1619077600a87b1197e32e41d686f91136431c2d592c512c2237447b81dd099a1d3406b96a883bb0eb400a87b1197e1be444d879b059a32e486385ab258a2584495864b07b6298c4af88e903ba1c6c65984ed190e1eec3ed89db14be155c42288b1075a0b3400a87b1197e16ac96289611256257c474889b0f361eec3ed89db0aae0c941b141dd802a0eb416687b1197e1be447b889b0f3624ac32583db2fb6248c3f88a6314be18d419287450e86037c11e845b11f6077443d887d119a210c2ab8c872ae613b4b4a8cb28aaf1eec2ab87d8a18f074c00a87b1197e0b3465c83ad0f06431c64a85b1258a25648c9895f11d2258447b86f911361e6c9618c870bd213b465987b90e365122961d24f192913b600a8a6514c217a427652b38f724aca95dc5c530514ace391866aa5631c2cb0441dd847a09e40ee81f8a4df078c13a51dd88961c24937489b875a226c3cd82cd002a4acc95892bb23ba1a0c9ad925d190d4aee3438cb2a5630eb41668687002a32cc95880152f563252958c2cd2566226c8ee801519424bc44b1883d12be23a42d98a6314be0eb434986910d060c943cd935b190e1eec2a985d70fbb62243ee48eb8e1650aa44dc3ad059a1a3c00a8cb9075a0b3434380151966226c9588015192a1df434187270cf60fcc1d692b3002a0b3465085af258a257c47593ab1a074d6c643489b8d06340c44d8015059a0eb43478cb89a070eb41668687002a1a3cbdf8d02a5630eb41668687002a32cc3be86832d960b341d6868f002a32e43d986792561494e6508c870aa6494c96252b3802a1ec465f52b188a21c2426f926ea55316ec8ae51dd802a26ec6274b61860a596427b49bb9376621462149bba55247741d687ad0f621e0c2fc8bf113764ac41648c41258a057c4ac919321ce162c8e48b610ef21b34c1752b18be64aea4ddc5cd0ba6175c62089bb187d4aa63d88c4ca4f30e9c8ad51dd802a1df4627872f28c946d6347871f05ce458a5b0c58b09fe550461f49bba6b6517cc0c97812f95206e1cd838f09f113b63c197fb09ce625a1e1c9db06c5005600a85d9002a173416687b7075a18d43cd878309da206c37c83c3236a2d84392839922a625bc4b597eb107610ec4dd92c496c32d742f0839b16b24324c0c85ab23122d828dac3c309da46d4b9e8b46a36b0f0c166881b002a1edc1d6973d0bc259ec93c8c00878713b400a91b5002a177c00a910d0a260b3440d83ad0df21edc31a879b19120e74b3d896f12da25ac49588e910760f0c962973f191a300c34389332fd6192c2308884a36b177c5ad481b89da1ec464f87b1002a206c2ef8c9290371ec45b38725002a173416687b7075a1e6c3c1877d2e7a303c1cc85e1190a6064658868722a6477449944ed802a17343d887850efa13b452c8a5d193e0e941aa82290bbe58cc64944ed802a206c97d83a52cc646d42ef84ed0736300a94dc5df1911206e40d80150b9a1e143be83a52cc60d544cb822909da2914b198c9889db13b48c2481ba5f60e6c00a881b072a0b341d68c050bc23004c0c90c9181216ac3439683258949e6864896b0b56614a8eec3f312da150c47492b0a36b177c646510d8bbe178463d509d8e5612da60acc030b5e30125a7c28d01ae0a1a4edc693047e58d24ddc5ab0b41255eb12929a913f171427887090f661e043bf95b32cde111ca22826d2ce219e4c04489b8e4e51aa43fc405096d13b6276896c8a4316ec29045258b5614860b69717261113b68a682cd075a1e143be9750878717a495942f18a9e130c31942eb828207248da8362843306547d1416f8e4e1c2cb3b97c8802b0b341d683250f36086417582f107860054583839b0e3a148200ac79b075a0b343db821905d60bc41e1816f002a0c943c1839b1042149428285211936293c52584ed1892455c9228c8e8a431edc410896f12561be49918635018250c4b0e941f2c4a50ec0a2824301be107c00485212f5d14961798445874a0ed21e1c21905e21e6c1d682cd002a0f0c22282eb0df21edc1cd93230b565ee4580910d059a24ac1d686f90c6a1ec43cd87830592310cb1181eb2c6a193c343846119325faca0a8b5c888b1edc22243c385e20b343db83c3088b25bcc4043c385c20b3417882eb04320eb437c80150f6e18d43d6879b0f0a1df444b830116020e6c99185ab03a60bec55f872504ba5fac84d939d0876085c05e83590e56139c25d90a50c650bc617582cd04320eb40b78add07860bc460543c38df25df438e868f12de25ac49588f7107650ecb1a87430e8a4b141eb846703d6130c17085ab17e24fa438b849285e305bc00a8c0505d65ed456e42eb82de00541758c0505d60b3410c83ad0df205bc3db879b0f06491460182f1078620744b791572f2e2fc4bdf8c0a87871c843928b4e85e30b341d686f90f6e1e6c3c2922b28e22564390872521423024b3c8b4685d70b3410c83ad0f6e0e3cc41922a843305bc00a87b1193e303c10c87b10f360c941d682cd14b6295c1cd8b0b05d632dc37e87b70c6a452c5b390ad0f621e0cbdf9245189a10fc64942eb8f6e0304a18961d283e051420f82eb05d2540a10cc7b102de303c1cd82cd14ae296c3db83ad064a) (ReplayFast.packedGroup 6 0x2bfa325c77d002a077448387b318f5155e27681dd09960b341d6868f002a1e6c3be838f2456257c47481ed120e609c63d44ed83ba132c1d685212bce00543be8c05113e13b496289592326439c2ab8b0104b60e3c4dd864b191126ee96d85cd11eb057c99887790b15155e44f81dd0f021dfc99944ed913e579c2908c0503ba132c1d684ed24560e3c97c8b0089db14842d588f51912227caf38c0503ba132c16683ad0d1e00543c0877f0efa2584495963503d64ccc580815f0aae0e54aa084ed223923d600a878325bd227e29087b1113e1ecc164489f8a42310caf38c0503ba132c1d680150efa4b144ac91930f66322421f815f304216320eec4cb059a14841d686f90fe2579c31a87b10f361ecc0ee8c89180a2d7412e871f113e0b2462192c5087e45ca44fc68f0df2111c44f85ab11ea24ec49c88bf107650ec91583d7071e58ac58048f58e3e1d143a182e105ce130cb498b00913f1c7c34792c5236a458c4b08b0105c224acb1a81eb302107763cd83ad059a579c26585210f661a3c37c81dd182a2d1c96291b50e3e258456e9163125623dc17096350e8607ac264829d01722fc20eec79b0f620eb416684cb0a421ecc34786f9002a077416492c512c2257c4ac892b124623dc4749193287607b447a874309922d4c4dd8c47110a4aca0eec1dd075a0b3426587b3113d07763d984cb0a420eb43d881dd258a48ac1c7941c83bb1e6c3d883ad059a132c29087b30d1e0054192877d12c2257c4ac88e921ce07b44ed8b5b157e077439a825b071e473441749db91ee1a3c37c871f0e8a276c173941c93b71a3c495963522c608f4a1d803d0df21fc431a825d236a23ec57f89870882110cb85933a91eb1b2438f91c916b5227e34787170172227c9628961125623dca1d96352dce0f5c0f584c31a12125a44fc68f0df216ac2d78b5b088e1c7c24c849b09860f5cb42489b81721f7638b96e88f675b6400a4691a58a07ac4b0892b2c69192e00a87832da5155e1c7891723a248aa265c4cb0a43621400a44cb899600543be911889971ec400a84cb0be6324a265c7b1193e579c6078015059a1ecc3d687850efa057c2658b67072e17d42a58c850aa60e9cb90911d1eee33ec084937120d25b0404286c089975a2400a43c389460f5219bd2c512c620f44af88e90ba61be43dd94630aa61a4434987dc83bb17d45ac41598bea4fca00ac0150f6232fc0ac8c4f03ba02e45328a6111360eb43cd92f9066e2da464a83c31972583c2658ca10b5e5b9496244cb802a07740ac93b3189d0f0e5328a612195077600a8b0d075a00543d88cbf11361484608838f24562584495963503d60ce41d680150f6232fc37c889b0f361484608838f24562584495864b07ae223c26583c3197207740ac8c4f21ae0614b774521802a1ec465f83c31972056462783ad0f064b4464a92fb0a42258496285af113e3282290c01502b2313c3c192d1075a1ec465f86f914ca298444d87b30f361e043bf892b0c960f5cad9987704e609c49cf43c3802a0f0c265c25b04b2304497d8b6887871e6c3d883ad059a005444d83c30e7607740ac8c4f197e1e0c265838f18224b4497d8c9516d246d4b0785ab0b5e597cb4d8ca089971be491589611256223c47b864b2c921d341eb80a909865bb21e1c2e105ce11145b441dd802a056462783ad0f6232fc37c889b0e1232e40ee8c11071e48ac4b088f707862da426582e10889132e00a87b1197e0564627870919720eb40ee8c11071e48ac4ac919312c223dc12d86f911361e6c3a2874d0d92130cb4c85ab0b7e171464a91c919410f0eb07976e83bb00543d88cbf059a0564627870919721b641d686f911361e6c3c192d12612325497d8b69236a583c17385ab0b5e597c3a28ca107ae24ec26e88bf092258d40bc81eb067105660ee80150f6232fc166879b0f0605641e1894d1076497c85385b1192a074c290987b08b730441c78b0c8787132c4ac80150786321c0ac87b1197e1e0c22d44edaa3a0ce2265c2cd0f36226c00a83c3190e1eec3ec854f02b2077422c8a6514c21ec465f925f0b565ee40e9863306022d8222dd193249e491464a43c382b217e41d680150f6232fc37c889b059a0c943cd851308b632cc3dc86390fb205142a784cb258a2584495864b07b6157447a88b10785132e2d585b1192a178c8d8445b89da05620aec9592455056622c83ad002a1ec465f86f911360b343cd8ca124c225844af892b11d25f6c32581eb0aae132c22d81ed190e05740ac8c9483db1eec8a2415da18e43220acc6f924c22584495864b07b20f6cbed89592326257c47485b314c6297c2e9925b23924b9c3ec87db182205540ac815d028a276c2798843161a07b441950c7a74e172a2abc2cd11360eb43cd80150f6232fc650926112c224acbed81eb11ba16cc37c87830aae60e42398c950876431c9d38ca1190e175c92950c7a19216842e692528aaf0eb400a87b1197e226c3cd8ca124c2258449582cd2fb6431c9619013015207ac1428556a587005465082cd11360eb43cd80150f6232fc930896112565f6c0ee87b30f5a4b0caf68301161a0a1483052c3875a00543d88cbf11361e6c930896112560b34bed81dd015207ac82a828512622c32863c0a9059a226c1d6879b002a1ec465f8ca124c2258449597db03d60b8486341dd875a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ca48b28d1b047e022c44e4ac7966a52ac37287950c7a1b4c3c08395074a0e7c19d829f158e1e043ca833b2ada54a66a5839102fe36b46e882811a35318e31f8643060a0bec1184b35a9562adc3ca87810676318c6838301166a54a456c4b358f2a1e2455b8c6305f60c148be8355072a0c04372936129562cd43c094ab0f2a0cec5f7956d973e0e3c6fc4c638dca4d843c094ab0f2a0cec31e86d3053e0ecc1ca83a5158e2eec59ac63d166a30f46319662966b18f485f839112b236b487381f7289630ca563cb27166a2b645638aeb0df25772a55cab70db61b4cab693bd29561d7aab6cab70c7a190cb248ab70db61b4cab6875ead131e243c087e6ad0b1d6c1de56799b7e19a46f043038c7a190c021824f0606083a6e0c63f0c8214cc2064da79b4e19246e056718b66313ab24c24f0602083aad7c7d72255527685f942915d54f0e659868719793656ad783869a0f1e243ca863f0c860d5c49793c299ef36546c54b2d8b5a33a255bc78119722adc3418cf6956f18f4321949d064a59246f48ab729be084c5964ab7ac9237a4a4e83250f121e5431e8ab706aa0d0c596cdb7065237da55bcb2d073e30f45968ab72c9237a4a4e832529ce1e243ca863d0c8619046fb832b06520e2c6aa8db7166a0d0ca2b83590162341ab24d649293959be6318b352cc70e2c6d65649864a52acb249529a91a352aa4ec7890c7a18fc3c095290d6e5274ac6956da9ce1e541a086e50c7a1b4c3218781067650dc4dd916501620a8aa4ecb2d0da61e04a4e55298f021fbcbbd54dd8da65372a4ec81317dd318e67f81f716692cb65968c5918c655b46f48d55027a54a4a4e8db7047e5826a058362aa534ef46eb95291bed55b665c8c630f0233de3f78cf6a5cb0cb4a064c63965a3164a558d4b177531663ca878106792cb6596863d19552f9601d823f24012e0e5c185af18c52e0e66c85b318b12cb69728cb90f121b943ca863d0da618fc321948d06ae4f0cb2483a5125e0d0c118807f0106048c014810301920a7cab68685165a2f94af28b82aadb35ac6c281a71a754b9665c92e519ee5dea972c7810f2a0cec09087890db618f43f787e72ada582412892e5086e127267ec6430c8233f26dac32d1b69597e06d82eaac931e243ca835727860e94b095633861a0e3419856259b7237641408d26ac2709348be56098c7a18fc040807f0d75341e080803499ef18fc67b4cfda60e470a596c63d0c7e2cb267bccf70d1e1a146834cf78c7a18fc67b8cfcac0b1d046ec55fb820248caaf3c24f041d53866d094e11b1d5696371863d0da61904216849907dd56363f3843723cd53ae08494eaaadb1e2431e863f0f021adc12687e72a5f10dc35d546b86560cb47ed5465874a0eeaa31c43519f52fb65f68bdd0d0e2f92a30c6d90dc21d7a8f5ccb9197a1a3c6555169886647aa337d1c522d219baa24cfbd211a183484354458c16182484150d9ad1a4362a15c6ff0f3a1a2ca30925ea7d31acc35a8088a78b1df43c192dea77f3b5c7a9819b1f794a263ce9288a76316bcc0a9265a2e220ec932876b23614eae039806f0ae946ee395805700a2111c8dd53a780de01cc2be539f80de01cc2bc5241a4823f029cac72b0dae127c3ae5329885210cc25b53238d3e5aea972c0432a5d4b7e02980570a994afe95f9770a5b716dc26e8490a5a31f4c18e8798857b0af454352c787364d54861913ca587015cab652b78dd61b64bc452b3888e12141e584baa563174c2ec8ce6a4b71f44265525392da22944b7888f12561bf412d830d07161e9c0fb9359050e0cc45a783330c9e107412292348bdb17b499451f1871e096c1cc91cd8e4a207a855c72104b61c0c85551b58e025dfa8d8c5b124bd45ce00a82012671454e0ca8ec28bb7176c27f97d32fbe0dec4b586cb104945168c29169127d435e18687a52f45432e3b69228a18f00543fe86e308ae5b222d4c7fd2d9e16a2853c38b2b4941a63de88249eef18d4b9848418c6a1be48b9922a88ef21041bc447188ee1b142384cfb8c7e18f435e4c1586024ac41d2817f07652d864959358903f207c5b0876d277d2d868a98769103d29361d397d90f9a0054bb2833b21e24452524c6f3245121de31a87f704b621da4edc0152a820c4c3e6911d2a3a0cf24ddc251041d25367a0819b1d810f961f2849a8b17464c850858d0b161b243b88824920f42848c984ff0bb65f4490a489f8e3a51c23d9c4ff0bb61efc95b47b1812e00d23d6d2c70b19192e37c93948aaf1ff4b484521842e5b6c4b444edabf65e9cb029228868300541a044cba22a1a049d8867c875b10fc8544337874e4472166cebb1e76066c7ce41dd83b64f149cc4159809a47c200ac4ed02b2148426595e7002a0b341d683250f361df40ee8c9b1816292452685af258a25648c990e70ba60cdc8238c81120e2d8a276c159002a1df40ee96f3191d0776b90801482b3579c00a877d03ba05642769827180513b60ac84ed03ba132c16683ad0d1e1be4af380150f361df4a3189071801056627681dd09960b341d6868f0df200543d6879b0f021dfc3be85570b5e518c962895f12b223a48c990e7120e174c0af91c925ce162c3668c3f0ee223d41d7933328ba0e3c0ac45578aae13b40ee84cb059a0eb43478521002a1ec43cd87830c9607b44a6883b258a16ac96f82c925f2) (ReplayFast.packedGroup 6 0x332a1fccd67033e38b202ec05d00c2046431e811710b6218446688c907f2322c65485b107c10fe608c83d71b620fe46d343899ad6067c69c421f812a34cc6ad84a91aa2087c0cc8d84843f190c699863d23f2025425484a51aa2032c0cc96cb02321e2436d86e50f2a18fc6ba8d731afa0fe40ed8d5f0cd2234c41783891af63024444808b0732087a6afc2c50191354669980cb1aa2360a6adc4352e3d35460cb80c9058a37fa699c0db244a34cc06e8dd31aa2067c2548dd49aa3357c3d884a91aee06646ea4d399a7612a471b4d21a706550a68fc413236d33b620b91b68237046c42e953482333814ada8e052e2e0462246c0e52d310d06ac0884282333814676863d0c820d0408c848d296e349268cc0f9109112367028ced068204643c487810fd23584a50863d0c820fbc2468d211a3e34643eb860d0b8a32721a0c7890dca1e5431e86d30c7e190c1198d39048a091c120823b1b9e36ac6df8211041e59bc02a96cb0682444a69cc2330c7a190c6f48243047208fc6eb8dc91b6e0154b6582112cde341c1a0c17b068104666c08d612eea381467694a1274a04646b080d5006e381431e86792ad6384208cce0519da528408c8d811ac2035401b9775274a35a4ab58de0823336046b080d5006e1e243c087e92eea3814676863d0c8204646ad8d5107de19e422c8e0b27da214469c4d5b8fae3274702863d0c8217141f741199b02358405487890f021fa4bba8e0519da52849d28d6902321f5c6ad8c9c823304647054d819ac25dd47028ced29424e9431e8e1d1b0252cc6f18de5023219e47054119848e358406a80371c0a013c9f68851006e210c42e863d0c861904a5383ef010e11640568aa9001609dc08c820f1b69378e6b08e0519da528470e8d812966035401b9775274a01143068de3048e37bca728e09009e210c42e86db0dc64f746b1805329d612eaa72cd691c0937be6b08e0519da528406a94e91bde35a47044def811e00dc31e864127da2144ab14d819ac2035401b97751c0a33b4a50863d0c820fbc33c845902f653a404780ad10a236049f68e0b0c1a38226c0d77f048e539269cc0ad2af2023c69c8def1b015dfe1238de2a3df18f431f868f0d162a52269c41f09a647bc2ae4ced9c0a18f4320955319d95cc620a920099db3814b988ceca44b036c06a8d169c47050c09a8d649b87013c0268dc29c33388c7064ced9ac238640e186db0da618cc9128c9d0eba33b47205775828645f60a08de4a29f08cc8be914e9a6f037469b577199321a1c64b574f9b0a064c6b554ed9c4e53b470854d3848650325f3c63f29a62f9c697868f17bd5746192948caac7558c1f74d61ae9e368c70295b51c0a5c5c70297711a7a35840e995d097cf18fc5f394d2aba318f432084b32eea05dc0c195d108b20fbaae8ce131c3e38a47208d271b0e013c01b80d92a862144ae88deaaeeb1b4c36d875d244a38a470f8e411c66181cb734d6183a61b4c36d875d244a39046b096e6aee35cc4702576f8db618f4369863f0d6e52ac3b157678de25e62ba8c23705060ab444e49a98dfa0e3c4d4574f9c0a5cc470280bd0db61b8c6b484baae97214c0555741826660fab9fc6db0dc612eab8fc63d0c7e5c7aae7c4152b9d5cc621694a6ae3f1d6c8f357178c7a1904aa94e239c46146c6b3570b871e203ab02ce412c0a387a6b4c63d0cf1358670f8e3b0c0238a228bcd692e16145c28c8d60ae17382c28f8d64adf305249b847b180a604243d856f78dc61b6c25e4dc188523702b79c7890f26014c02b8548adcb1b8c36987812dc95ba6369878110215b9e6768c9cadcb05fc24d881105914c660289318adbb10cca5f56d9886615ea676c63d0c7e33b2b09c6e30da66112443c1372c260dac44388aeada70404a824def80a237bab67cb9929811ec63218641007e1ec2b65c24b058245f2b64c08f01ae02aab60c13d047e0cb41b148df8df6237ab4dc08d01555a66162928cacc703e4b3156978c3a15d2b4ac0f7026604a2b48c42b096d5a2e00680aaacdf1e543c0833d2779598e09d8118ac2708e410e4d33819e036c6994c638db61b4c63184452c261d7a222c2fb088934be3438685196934ae6978193032a34aa8b0c74522c22922b24c7890f021f943f3814f27d157ee36d86d30ec603c4404558d8f1218f431f87812b1a1f92697cd5d034e34ba6f7c0410c86190404e810300690dd60af85d30b5e0dd21a0c7950c7a190c3c0834106760cf48fc95fa97df37bc61e982b17dd380e7018d96a74b4e9421184211c2d4e969d28e26a94318f432094a09c0736343348da09b97372c7204db19c0619246d84dcb9b9619a47094d959c8238143248db8956f1b943ca8d9481172adc045878123795696448828caadb4d64bb3944aaa5310dca55c25319f5482631e86432bcd36be6d98d1308d236ba6f7d20907220e3c5cf4ddd9a3637bc2348df09ab718f432094a707de1714ad24d2d970633ca59acd5b1a5a066c6b84b27849a08c2575c43719f52b66125917c958f104c424408b956e2cd4563808b29561b943ca863d0da61e0419d9361053e2fbcb378c3c958f1e243ca8c6307620d52045cb352956539c3c486e50f2a1e04563835706764d8404595291775022e36986e5053e1e043ca833b0c7a2b645758b271342352c1c686f9020205fc6d68ddd1ba2)) (q (ReplayFast.packedGroup 6 0x2acc38289ad0f6e197c118877d0f0a260451489fc93030c349e047b18032125490289e708ca07dc2db465d873a3f1a2dbc0431fb9125690284650086343c7ee8a4103ee2732232c03f008624c44c2407786521ec200dc7a926c5006653a89af240a01dc2328045007e006c379871d13020b9c4d4865d131616acbc8896111ee1d242619411131a29d403a8019269e30a406485cd0bbe125453740779302006c4c895e50de61c741738465135219744c585ab2f22258447b87490986263403b8075007e011403c807b089616dc24b870f18522a124c8c01b0e3a26041738465135219744c5898d1322274c2db8c2913ad264600d871d08ca26a44c082e713d62636379803f008a25bc4b588f710761d24bc884c30b5612424c0c01b08ca19744d4898112d620ecbc885ab13174adc9b049818036119432e8981103227ac4c689911316615c69189a09323119432e898113d626349258c29132127ae2ef934e93970e3425f49a98f361e8c6b98a40930300fc021826729051196420839d08ca006c4d489cb130228ec528923f12d620ec8d88da7146526064d4801b144248fc4c0896a93971e7452849a988ca006c4d48a15130225acbdd9155230a1efc50d8a0f0bbe60645084981a18220ec4c049a9a40a19744d4896b107627343d291b12e7a28ca4d4c01b2f7645548c287bf145a19742e685df148a28cc31f92be8cbb1974420ca75135d197600d86f3240a27bc1cc95dd139912fe1cc8de088cb006c38e84650de6010c022896f12d623dc41d8a09099249846bd87430f361972232ca75185226ba035c4a30cf5006e00d8a4a803f0e4437f863503ee007c85d8465260a2584447806b11f51196230846d2b4a1b3a00fc3910dfe244c48e88bf22ee22444af828d08ca4c1200dc9eb0dfe29d402180451bfa006c4e5801f0cae1c1432d8dcf139a29444d789850cbe1a0c5228391217e1edc39284f9072a5a0a00fca75135e37f44c28dfd0036007c52084bf0722273225fc2590e4a27ac3f9922b1082258449584bf08c642ec4e644bfa456258444789eb04b21c943f98841087e1bfc14681f72e7a274a035c4630519006e6fe89eb08b2006c6da801f94ea26bc4c28a41135227ba00dc06b0036006400f84be9bfb00fc02189309bdf1efc2ea947093d727ac5254de58e4e4c8a6f1c2672989378612e91cc9ba70e3c40f49eb807e0114b778a0893971e944e649ad8e0a373a4c0d20514ea26b44e58dd3217e27ac96689809bab1edcb3d4dd387324d326e7c043008a606a6dac01521b936c68d4889991325e426d5c2fb28c9369e020803f03a616ec0c84d83a1ce42842ec95a89b0325bc47b98029aff00543f2499d933a343c4c94d7380860114387865e9a731c743a24d13a60a484c85d4ccb8f8e426411793d106b129d66658d73240a01e403b807500f629d469c89cd14b2344c4c290bf12c2256449590a1238a2914ad393eb30a22902556c045153e195c5564d7d80965d026bdc7a324c135ce6be8d3900ee01d403c807b14ea35cc4b08959125642848e28d7b148935f669c807700ea01e403d8a751ae6256485091c51ae625648508d8114825b545224d739afa35fc3808a510f3a46fc9028d729b0301e403b807500f629d469c8a512efa292a6bfcd13130935f66658a589af70e949f5822f0fa250543419765130a4d644e64ccba40a27346658985237e27bc1c58d0f148207dc69c8043074a0e6c7eb4d77a40a279a6b9d0bf24520e3c4e44d69809649aa6b3c1f73085358618d963a9aa71dc48d44d518ba25df26a7c6f3101923d68e486cd11e9353637f92809a8f06bc0d38f2a9a8b3aa40d58e7e9a833e241978f989a7b3d6c9c28f269a734d145304d37850a25e232ec6830cba2902699c5c7102927a64f489d70ba2274a4d0c9a10baa2642446d35907162232692c7d3002a0c4c2ab4d23807e011496d4d1385e659da53aca75011217341d78a6114ea022468985d91475344e2e683af14ea0224689845114c217849548a2c9a3b1bcc8c44d1394ea022451985cd0bbe0ebc5304d0f8f5e5952686c39b061a0e34bd34d0b89ce4a62665c2630e2a531253ac5cd075e29d45324a7980aa014437586df05bd29d602b909900aa014402985cd0e7243a422884472b8a488436b82df05c20e5466587d30a9a4af42e693c500ae014425c80530bbe176453884e72bb244ec53c8a7b286229d2665c5e10bbe299a58fc0e52e492a4e126842b0cea1aea40dc701103521ee12583b106a520be121965e8f630cb478143f98fae46ba1c4c34306b1087e01f86430c824c6202fd0c90591017606a80cf00ba52ec685805f1a1a12a40cf8d2280bf035402e8d332976356c69280cf1a165b2c68a84a51a3a19a402f805129d6087a02fc1190c7a18fc021805f1525087e02e80d5019e342ca5d8d0f09520664691405f8c92344a02ecd3301ba032c02e8d3700a20254b658df11b8a017c10f8d7f1abe065c6fe421f8c8618f48fc8db302320f5c37186d32922353c9438277163e02ea02fc0dd00ba190c699863d23f236cc69b96cb1b8a076c04a805f0196501c43d405d819e34f425286d31a66087c3c0817d1022046402894910f261b8c25485a10f6200fc04a916501ea5b2c6ad86430c7a47e406787890c7e15341c483f900ba35046a98d451a8e353432486690a3e) (q (ReplayFast.packedGroup 6 0x1a1452e9269148525269308a0d0f7a4b4c4c4881b13e205b44a4481f80ae014425c86bf0bee114425d8731148d196635f805700a212e42fb845109761cc45238a3f00ae014425c85cd14ca288432c8769235225c441e881f141a13242d98a10903f1e6c4088a5c8cb31da402b80510972173453291a912de23dc447879b0d7e17dc22884bb0e561c6437095d71442126405489d925a6207c4e1899f0dee096417382890e8a07ac34186850cb22a8240fd2d30ed217348d4896f0de61e9450489b113a226241ce930904b228cc4f88805103d28263b687690b9a05542ce8a09258e26c24ecc05700a212e435f97070bed1afe35f89a9a19228da35fca3f14521afc2d68a0c8d7f28a451f8a6500a2015c25c85cd0d7e276421f89ed13e11afe02a892700a2015c51f807300de15f40138a2907d2015403886bf09761bac9b046bf8e561cc435f9095210e41ec76b9005211a41d411d80d3007a26a2520cf53034e3b5a4f6c15f26a247224ecc9ed02be5c249a8930113b128ee3e796b2934f5df44d3943a945328a402b8051088e12ec39887191442575c8dd8a65097217345278a3b12de4714411839d136d28ee523849913620e7405c8a33936223dc44b806d00ae01c418489890dee0b9c488901b0cd21d12514ca3f219228a4516ca370b5e2972514c05100ae2884039805300de28a2512c7a900de015c0298073144928a6c248811144b1df43c1978694431b4436b84ba943703dc0999408942b1df43c18548942301440298f4b1d9a066c3094a0f871a22d2504d0d502da27c24fec05700a6141cade49ef8c0e3ec24f5d1ad12ee137c38484470e56190431f8789023255441eb84b709765bbca409613298e0b144fb85c5274527a600c91ad12ee094c26f872b088e277c25b95ad01ca10ac87e87810f261e2467d856d13e6151a4f3c3470f31279625a97c6867f005419f49e1802a52324ecc39b0ee21de49ab882093af0a0cb6449d3806e0d024e6ce671cf21f5c73943df878210441ef49c9883200f406e8141108520e601b80cd107126be06a80dd1ce126b699785f6935318347de8413009e26a42348e75135a01a446a95730a26146c7a9951d28ce3c3c07a9516935b04fc0bf8f0e935322142aa95229343020403f86be933b0d4c99e835693331edc3de8ce093271e74648498d8f3a1e945db491d81aa550a48cc7bb0aa6517248ac4c9122a173c8c989092fad229e37b825905ce0a1a448ccab03ee1e9c37e832504ee298c186825b071626349ac888d114e2464489891d027a090c873889106f22d3c14680f927922124430840f10a6550c22c83db07e23f64a2a904a931b263465586fd04ee32fc1b78a63293a26461c5825b061a07dc3d386fd12c2257c4ac892b111e229487390bb050e2d3cb19833306f21074121813d1a312636341838b195607dc1928277131a47ac9e187070e4e1d7c18282151fb9263634187a90fdd0cee00a833a931705dc08496f928fa02748df90c902e1261613780c7014d25f63d486830d0a1f8c3e18c0892f31c54420c29d0546078c10848298032022412987e48fe3006487587e48d830d5c49783588cbb00b422697ad2936126a24ac03d08d2106494b44658da21b84152407b8f4a0e34bd240798f4a5e4203ac6f32e51011639a8043874e01063e08828807f1f04924401fa89607dc8739110803b1fc412c8723003d006697a8a61092a007400d801914a100764c28841003a481401f8041092a01140fb8464808327841738978807f0074902807514ea01e4184803f008601044bc80779f96262c732404180ea007453a8079061201040218fcb1de60cbc809404580ea29d403c83091a1e010c54b899313b20b9c7e5897d2025006624a807700321c546f1401980ee12544208725240a1edc03c801d00f6343c3ea86c1003201d453a8309008a1974520497d808200fc142832f1c91197601f80430f3e1bc43478fc928b2398c80883291a6d011603a801d14ea01e41848495240a343c4208043152e27844cc839f03ee197200cc49500ee01e400e807b1a1e1f543609205108200fc021804505c259dc00c8a9713c226641cf81f7073a41041418e5680331254170967700ee01e400e807b1a1e1f54360920510820064173899d12f20e7c1ce868f0f3e1edc02180452c3a41041948fe080ef01e400e807b092a343c3ea86c10f6e481442080190082010c4c6807705c20b9cb3b899d12fa25e43cf868f07322604b0d832906563bb24c6c01d149501de24a8d0f240a290403c801d00f6125468787d50d821edc420872500821e7c378868f28621d14a2c83991276272445f80770c99262e14290128b6f11ac80b449580322962232c5b7007e010c923401d88ca007424a838b13de11944c5801c8f630ca41958eee892b007424a947308ca1ec44e4898b908200fc021839f073a58fa3d8c49528e65dac2d5946913ca1edc383884110320e64b81896b2f0660348b890c113a627a48234495803235dc00c801d1082119401f8045071627f41ce849503a62a3461485d912d645c4b778a250f625cf453f47b18b5a5f3c3b890ae892b210400c8465003a0e2c4fe839d0e4a010401f80450322061c2d5815502da29fc2ef882312d645c42c6843f2dde289200ec8410e76006453a801d0086011403c9205092a279c3d88aad153e) (ReplayFast.packedGroup 6 0x3dca6c4ccbaef224ba22fc6f511ee117c47d43878f6e174440e4323870e503c3ca832322251afe1c686be98e317049674c518a0e17bc2a14957887e1c7490a895712dd304eaa0812e970b552423493fe96d718f43d58798923717441858821104623fc9b748178e22577a3b9c14f2a950c2e2e88971104217444b8830b10451b2e3e1869b0d931eac3f2430b8f7e17444b897bb0d960c2c8348cad0ee61b242d69191199e495c62846c98ba21b243b9897120d25eec365830b195a1c943df83ab13da2e123b9c6cb06161412365c97112c617442d7936a86170c2c3b986cb12e21744609430b902e2dac3b986cb061617444b8906912362e04604826d0e5a0e8417d92fb05ae54ec5f1834319ea587c595935903ee1a0c7ef98370b5a31c2609c82110461efc9404b6b8ba225c445c9352902f17444b8934a8ee71b2c2e8897126fe205c8348d050ee6208c3929268902f17444b8937f12c616bc5b546cb8e0e0c2c40b43778d3e47ca185c6cb18261ea42e889712f7651a4185894906ed32be3d491f30fce00241db4377a6c2302a185cc130ba225c483497bb0d9651a465687c300361ea445c881321e21c4c1bb8c49160e329421f825b071621dc5da8505261629fc4a1830b19950dde45c837698271dcc2e8897126fe41a46418caf10461c948c88b6496d720843df8b6a8d9717444b893770ba225c49bf86cb0b56258c5b5d0691042208c3b486c30e4a201c93546cb8b5617444b897bb12c61b2c3b9882110461da43618725100e2dac9409191199d1dce2e8897126ed1b2e2e88971104616ac4b889630ba21b0c365936910411b2e2e88971104217444b887ed0d964dfc45c87731286492c60952818e4a1a7c4b392d6a4d749a46824b85970a2d32609d06918125eec61c921b18692e168c88c1296d72dac4b38b84a4d333448c88b88a49746fc3f650698e4241a291ed099045e0bec1d291a7094a0b528d8c1452a05277e4ef94c927c144de21f91b10b6244da91dc20322fd48ce1ac833b24630924b5751698e0e1d8a8b2c09b0175089e11386a32e01271621a84fa8eab1f4439896b32306102c9ad822d049a150c3c78eed08a64b04260843501ce027c0448a870e9e271438787548a874d6c8c1824d045a102c3e887312d6645942a197cb025a052c7029169098113ce2798267062a4cb4388820b2ccd48be88d84baa44b0b9cb2d52218fea60f2909c0b91a124ae2906c3a3244548160e781cb231147f6379938b30b14756354875c88e300dc01e84709fcf3fcc7f386691f851f2e37c91d50f9547ae0758308a3d3074cc1d42d985b2575a082c1052ca1478e3d585670f8a1f9a8efc6a923f947663d78d3288e3132423851d5a42600ec01e87a30c9d473670396c8a35f08dc8c5c32b2819006600c9648a2d300648b44ab780322ada67ec01919f9462600c93e8a18f0064863516d80324b0a86cc01921b1459600c98968ecf00643b351498032613289dc0193065444e00c9326a2230064b1650fd80324a9287dc0192f5143ae00c9792a1bb0064b4650d780325d52858c0192da1412e00c96a0a08f0064b4f4d0180323402820c0192c61406e00c962689ef006427b5017803258824eec01913b9404600c94848633006418c4fe18032477a7ecc01925553f1e00c947e9f6300649834f99803251e27c4c01921d53d2e00c946c9e0700649dd4eed803248ea17cc01905f1398e00c923c9cb300649184e57803248ca724c01923c5280600c8a0093eb00644fa4e1d80324832592c0191649382e00c90b09c1300648f44e058032462a6ffc01922d937f600c916492bb00644ae4de3803243f201ac0190069022600c80889bc300643859434923f1c9448f45b788da16da6e7c28304fe39626dace6b05023f723e5c7a322911cde3fd87ca8e5f1cdc39782309b4f006421991d89aef48bc0d981a11e5905be180816e9ae71bf4bf04d618dea5aaa4c4c04f131101ee186807a9abf013cae748878472221a69bc38d21ad176e3df85da82b300ec0ac491f8f7e247a691c5d1260528a63748a28922b16b448a488d84b6223268fc7a52c653466380970a9a1f190c96841dd846a0772472c79d11c927463cf89d099c304cca094b4f81f2536258fc4112aa926162298984956703946af4aad85822c7a1d5c3ab1ac1293611a9570866f1f3419b45098626293224ac5092f150ea61d4849495430054b714a9f802a4b8254bc01525912a3600a9338950b0054a7f4a7f802a50da19ec015067929d60258f5494df00549eb4a61829e1faa52cc1972d61294600a944094971bc4b1e4a458e1e5d1a519c709306128a636c92949423005487d49358f4a24d2504c7052bfd27663db961a93a31edcb0e49c3807a548a24ac26323a9002600c843704a62c92001c469001221440568003001e12524d8c0152a0d262606e8d1e923b11a448e49498db2204a40fc81f1f4e3efc0dc8eaa903f207c83781a11db1207e0d281a31d891afe41d90c1061a50a436383728cb3014402b84b90d7e17dc22884bb0e56293c51f805700a212e435f85f708a228844c4849314ca12ec37087190cb2207c2e691c512d620ec4a4802700e60fb452e87af13b12626028805714ca12e435f85f708a212ec37087190cb2207c2e691c512de25ac41d894911ee009c03983e9141a132437a87430d06)))) (q (q (ReplayFast.packedGroup 6 0xa363a386bb056243c424e801f2502306ca2591d712e651a466d90ef1fae334a00fc747093a0ac437e86bb0f52204c37790f1003e4a04601401f83ee0e2c12d944b003e22dc3e087c31256223c85d828d08c622448558c8c8e8f12743d4801b0e8e34cc58947478e8e006c8788b0328d2127458b86fd0d761ea440986ef0da220542d584c90fc6010c58e47e3af76314c4b7854f11ee600c34186850fc61f0c58a4747893a006c3d488130da217349338b1d21de1764589449da50212745fa46cfa45a300224ec49d0dfa0ac435d87a9102a16aca3486cf1172302c3a385c7180922e624e86cf21e2301a41fd06128aa3f723a3c5d109925eec629897d12dd1b3e35d82b1289622dc12d86fd0f52204c37790f128d21b3c699843f0fea325c64d871d1eed1b3ea2591d712e622e447f85d12f9e5eec9768ca50f8a007a24ec6fd05621aec3d488150b5651a400d86cf107e0c342ef9343093a153c5808747160d127600d90f1160618d421f87a910261bbca348af5074a141424e483f80362b723a3c4c918a51b3e00d8add0dfa10fc15887a910261b4440a85ab28d2006c18686cf165e43e49338ac30b9a4cec0af92f28d9f006c586801b0dfa10fc15890f90d9e1c7c55f46cf861a006c8788b030c6a1ea440986ef093b1fd455f825d0d9d0ac6158849c8d9f450499d449d893a006c56542b1893a2eb4940849d28d22ed4158849d0f5234cc5d742b1893a2e4437e843f0fea127435d90f104b60ac438e85d117625eec7bb896e856312743d488130da243c4158804317b90ac63d486fd099210fc3fa849d0d76204c37782b1167643e45dd42b18c6a096c173871f0d9e45dc41f893705621d1c10b86830d0a2eecb408bb298ab51543f546fd893a1aec3d4925121de1bf45d04c53a1ca5eea5fcd0e114752fd63d488130da2010c870849d21e2006c51d44e984b60dea271c4e909c602225f9c6d70da2014402b84c095f7177c6604529a802422224ed69d0f521fbc878801b0f52205457d833d03024afc01983bd049e445453f90d310261b4c36894690ff22fcc3ef84370a2214a424e4bf38f52205400d90f115f60cf40c083bd02424afc0128f890066434c2e388130dae1b44986930f26265544c254afb8f1a0c5c4dd91f295eb1ea440a93430c4a0eda578c28515df19245814abd8102021c1844a3b97762c344488c10930717642eb85d319892526302860321051aee3d488150b8e0e5440986d121e251a44a493430f8e1fbc1db928b195e094c35d81cb147615d24a4c39507691bf600d86fd12d643044a4944b13060c343e38caf074a2af499d8af09293006c4a4928115b5252637e896f12561ea43f792810d064d648788bf68dfb2bbc4a490e115f61bf493c8bfe92fb153c495897d26b11bf600d83250e622bd43e187a92896439c37e927918d52bee4a48afb21c201145ff4afb92922bbca3487a92896439c5f98c7318da1f0437b927f15f631925f9c94928d22fcc0228c7497e72bbc4a4804522a21a14ab64afb8f522bea4a4caef28d2006c4a4944b21ce2fcc62f86f717ea461462e4bf5864a1ea43e1873124fe2bd462d4bf3a896439c192946900361ea48698bf318ae17448348cad0f861cc457a8c670dfb1bf493f4af58f862bd25f9d44b21ce1bdcbdd9155230a17443da8c5524fe1b2c6294949a1a62524a34928117f22fcc2e897ba92931ea44a48bf4a2a343c46354afb8e1a204a57ac69b22a12bbe00d8af3003651a457b87a910261b44577804315f52bc68698af095df6164bdd918515de174457a8c5115e14b5eab692d18d061faa964cf1d03363a5a961c087010615d259bc2cf09421bb255dc39d157527ae1ce8b3690070e5c5a246c58d8a1dac401858893d327a44f5978ea05313249c84fd78bb25eea77dcfd720520cb477d48b5873622d2487c39b0bb2057c48752c1862e083a0ebc1d703aa4b048c4856f0c521d9a960c1d703aa46243f5514d84864802863c455218d19ae0bb8f968a2b1eec8a688e9268219ac28a87d8a1c34384955c39f23024aacad050e1a1c24ba45dd52bfb04a083a95bc40707a94aae0bd8a9ea5531e7c45f864d228707ac19d50e1873e450a548c26721c128ae5158ab109922a428a1c3212286568c2e491d925d21ebc8de870d064a5cf40459361259a44fc37596472c96553495e938f0bee506cac15143a502450a94ac6d926c132be65783b4a2874b348a1528784ce5dac180938d02fa43828a1d14325d25cf464a5143a52a4a1c2d592e9228613fc65585c71942321c8c081550ba64aa447e858d087e172462752a992564d64341935b2785450e9748cab250e17249748c4f230205549b0827304e2095c8df913f252a1bf431a92870b564ba421f91430b1e23f449593590d0605945328b692c1e4f0c01a82270fa219f4a85867aa50f4a1c94a51438fea450a94ad2e916194a1e9439294a54b0e7c86f50a98dee1fd412c871f05ce1d2449c91712f9a42a294ad2e919554a1e9748cbd250e5dac9748cb8a50f1bf4974868f26b222fc49d91bf244a2da2940c7a9129325249b0526b9a5e240ca1942dfacc225ba04ec09d05bd492e04292e2972b1bd42649812959f2b3c1c78b9491332264c2c4aa7ad662a9a90ad3ad194d2dfe390871d16fd0f3e21883cf07d9444e2d3810702453f7e07c92e4999f) (q (ReplayFast.packedGroup 6 0xc6419f50d3a1a63f025b6c0cf01aa39125aacb7b16da16c45aa533da61a064274dce9b1f6534ae099813d1e752cd66958b34a6731c5c1514135826a050479d53339eae3cdc3a08f4ca1df4674bce90ef02454cbe9968a270b5a2a0a996ca17151e16c4538532b8f5220527bececf1efa069c7a64a4194823e0a73cce651cf21d047384f0b9e163bca15ec4af05793c2e78987411e15221e1568886a647421c8118741212947c699191f0a64f10cc27d5323a6463a640cd8f1ea64706540c98e8e9053039441453198d4e02227c0cf8103263d428d7c0f7235d4c3e22884470b954b5604b80ba889b1244016844d25a94c362ca85caa6134c1c0c28e86814f113405353078da61b8c24952c18da61b8c24d4339867a4b0419c4e7d8f2a1e4c73e530386320cf25c7cb8f09922e5a744c04b1d114af6040807d0af11cbe0f0872e9c8f391c95e8fc50482402a980c2530e8d4bcea52973ea5df111cb1452ed8da61b9415241e5a69207941c452e5aa4e11b4a0452e38dae4bba970c6d12eb13196347868b18c9126638b84989dcb078c1094e058de21e7ca1c945c975354b4a958170974b381425d4ba397522e8c2d78ba485370a6caba4b3196620e345734ee386563fea770cdb71aaa36147ef8de89a835b7c3a44af99a823b8477183291dc9231637986f715f1123e462848f19e929263d28a48a51700ac9704e89809e3a2292ace05096d391e95e928a9baf1cec31f86b729c1374601c803b006e391a6d4c02d2cd9345e08c829d1a2e37446eb8af11b51334e21492549993334c66452e1805e05c273ec1131bf934f60d18e7c897b12f425c844f0819332669e8cc91d2206cc78a52db80e2437295fc193033a067c7bc52bd848a08f412183511fa54a5e02492bc801f00f4423885108da54940079296a57b023401b88470186214417380aaa5170d447e45281ab7600d21a8c23306a2351a7e4c23f048e3f228a0c23f065a450241cc32b2281030e0618838a4ff501c4544f8b80aa092c0444d419a820cac1968f8aa4f312cc80e4fa7a4da1e349854d779d6e3dac0d38f36929335dc7628fa703363d12294c9490a51499e09e813f2071491e06c80cd1d9d42ae12390aa8e9b1d3464e4ceb81ba33aa5c2c419170937666ed8dd90f311d1e028874690b3015404440c390b2030a669ccc919a606840ce8e7ca3e7093c19c51f19ec23aac0d38f2c9e431f1c6bf4eb58336067c75a4e9b9d9e066c7a64ceb819e3b3a3a6c68b19d5074674d8f21036a3e520e6c1cd03a202223a5c4370af51b0e3a686c30e954586379879d22c1267e37986f7133d45febff84faa2cf090c8a051519efa3ecc0c98f4c9cff0ef40a88e7ea28304f4a05836c815f0a0c0574e8980923a22577c28115dd43be01480baa1a73d5c0cd8edaa197190c3698795263a0cfa676c04f19d9046e09d811aa163039c63a50ab8846530a839c0ed09f5272642e89c89ff704f4b044ff78e12611a7fac7110f56436a7e7c51b14d13a360a8954a9cff073c0444e6f88ce543a6e0c4192ab9365e3fd87fd0bed279e20c83c117091b9e73f8e6f0dce3a344f38dc11b2d279e4f0834f13ce5472746c3f31cde39fc26189e1069e5474a5a89e69d0f1b4c37184969cff1b9c6d24e6f8dce39bc3008fb89cdf3efc373c6e703024fdc847860721251b9e0808147223e519c26193d10dce52d46e946e789861b7636e86e7096d374ea46801513cd0cd600a83350f3136d614a96689a8f351c6da8245046e3fea6dacd471fea08ec8054d478472091c1218ff69a8b3ff411b900c99bf0cac1978fce99b30d6c05d4be58dda167c8b343dfa7e20f7a548c14117c922f60a5916c8ce7091cb5f4393ad4e0dc443188bd07250e16ad185c9070911ee18d90b0870b4b341cf870d0f5e0c84b2980312c8e592c95e8321070a1ebc8de870d003e18f49b3938f0fa2521c8bf80832eed0e161c283a1064209b4ad187af237a1c3400f863d0ffe2a44b23964b08f619ca548c63d0ffe4cca1c2c3a106420e1413695a30f5e46f43ff817d19b20bcc5484cd98f5e1c3400f863d2c8e592cb2983cd0ce71bb43998673290e0bdcb27488d8ba24cac1c345778aee2232669cf191eb6066c74a4cc9999206b40cb81a91cfd332669e819503263a1a32fc1e10cbd279e29589e692fb33144be819303323a32662ccc512fa3512662ce911e2a06d47af4cc1827a2122657ccaf198239d42338e6e998311a42359074995f41cc738846d210d21fe11f82431f95000e20c800280ef01dc9238db48e6b39ec76f81a71db917d639a85f510fd31d621684fa98e70e3c12d870121960dca4f6c5d30b5a10fc4f64c6d8dea23dc46e846f301e1d0a635c0150c7e1f44a2743778f860dda62fc7a5233d31761318c5698b71a2c28a4c578c7a1c443764bf584b6374a5eec01f19392ece2d6957896771c048f84b2f885a4ff258ac1e304192bee1e0953295eb00a40644ac3807252e242bc8d510ad0fae0f0912500aa10c432a91152f7a37fc1f5498382a215d24bec1951a8d22e6041978c912318347be47e3883e158a3e0c60d1e151d1e0728088808317dc39a80408dfb260c57d8cc90bba336235dcf9d2072183481b449d8caa5152158c4470e6212ea146c05300aa0d4a021c055049a022200fd0d3093a43c400f87a910261b44146804319bd) (ReplayFast.packedGroup 6 0x2fb416d8ead03363e6c1948f8c9d5b3ab41948eb885b73ce41948f2e85a73f64169426d84da0e8416d49ef861a4b1a33cc38d13010dee216842707a9026e38496d7016e4b4cbd6844b0ffa059c0bc809b05f63ed4a2c90fb305a0ce2169d13913de0dec38496d7016e4b4cbd682d320961c24b6b844b0ffa026a169c37b22724b4c38496d7016e27bcbd6844b0ffa026c17d8fb51f620b4c1d9409bab661cac38484932992026c13a8a292566253c88786790d32442c3be95eaa273137c1bd50c7871e0e445c8437b86f63eda82bc70128712ef619d943f0f2e431c2d3409b8dda026c937437b86f6063407687fd0e562d848b2875907792d8639584510e16382a1bdc37b1f6e283eb4287ea86f73edcc3d837b09d63964272812115750dee1bd9685076e61ecbb58b61072a05547dd85cd09465de45074b61a10259c45f7905686f70edc1d2987b09d6396427284512d0a059c3fe8b611f7613ac25185cd25aa5de41bd4b6195422aee70483bc86f75dac0918083197e0edc0aa976b29c20dec1de907f28f60b2c58a9139101a3f9c9f986092695283e55d8a0f16c12aee4c68abb26fe47145f04abb92d620ec9308ba086f72d441bd8bbc93d72d441cd89eb07222aea5a8c39b16a14d96209950299a31e749b24b51873a2d425dec82126fe1efc668437b92da25ac47490c1177a1db41bd8b9d0f4230e25decbbd17d6305c0f68c3897d70c341bd4bbd977a07b45f5437ba27a5f741bd54e198122cac5f192811a09252e3db894b0fb55126a5c82c89f5b38cc71486091b4527be4f78faca43f5474a16510386265a743e3921ea10b048c72c5081990e154c65e507fa9c241727dbcfb728913eeea7290809f6b09ac8814fafa18220ec63942d38e5611443fe84df0e12124cb6b82d325653eb67d690850c06181483f4fad9f6a3eec3008fae93df3eb44f744ef89ea13bc044544583c6093c98e508b84ca00d2842d0850c1a422a840cfbd211a180c8494389ad721f1cb6283889f6f51147dc86071f6527be84089ef1f6d468e3fe91a2a9cb5394a754fad8bf617fc2fe8faca10318243059080a9ff03b48b254eb9f7e182484754e58bf617fc7dc54e1a0b618247d1518d8e164632a63d6e72ef5521639584df290a25da84dc7b721352d361cd8b4ca2d31cac8b454c59cf60ab477854c3992216b462554bb8db61b4cbb7875ca97304641eb80b925814a062ec839b2896430c9bf4f59993e3014afe8ca1097e2d7278bd28b1b5204249404e939e2e3a4c0cd8f58a96f057c66b54b5886e10cc3b054b39d1e0ab479954a78e561302730c0db01aa3982a50c14f2df9527621b84330ec94d4e2179352a937046420e84111c2124d61cb8934a9231e845dc5487840a0222a42d5ab097551fe8eb959ea8f3014402b84b8a84b08b401a480da0f65094802480b991a0eac5ad46c5901a1b1440554718f4a2ebaa36d157238951663849704803b2fc45c88add180e302400e8b46a8830e5c03d54398df22c0a5a6c39d16992d865f88b9118be30224c8c96113222d82a1bc39900f530de1cd8c34970f30dc1cb8b86a86b16bc6475433ae9e3682414c051105146ae37984be858f1bcc8d542bb85760b1c376542b8f5215f2750c1af1d414b269648f1f9e3e06a40d68e8e9e3f3a640d98f1ea5933b147a281a71ef534f620582b0998b43142e5497d92fa3314964819f1a79502e6c481931add3f1612082471a8e0d0c7e250d7ae9a435a9b7d6e9281638ca7e1d36f1f854fa67de93e91dad509e7838edf03523b729b7d36f30b9506e8368f5303663b5aa09c0292ca1504686e8356a81733f4164400381b2000a32ec0b30cb93a7e3cb83549d0b3a1474f4c65862631924bec15512f9243e2d7890ea44b1bdc91252f3a5e65bda7e4c2431f9117d622785f488931124ba948178d62205a397c2490e5d12562278494a5ff1c7c97f54098e5a5f52a03c6f52d513f863888fe093a703544e948f58ba623d2686c7a51a19500638d942aa08f005482350fd8f9e43f276acda51b12066471f4ebf9dae3ef40ca8f829d173afc7458ed4a7ff30243428c30a7ef3e44799819b1d613a2e0cf81a31d154fc6a0e82e727ad4fbe1648e32a7d3068c84953d796ba2d9c2d78b5aa78b1eac35887e4945b28b451f52db9e224b6c81e4e479b4a35bc0cd8d3e86a30d44723510ba216079c08853c39e224f747aa53bb81720b2296dc32d1fe1348606c8d2098d342249f790248d2b108434a490392061932632d2db255911f66328c6885a70f5c08c82d3059e11f29d6d15522bf457c69c53a58da21b6416b53a3a9164ab41aa4f51a1ba58e276aced51f76066c7a8538f82da17da5fec39107162ff2794c2b11e513bde1278f5c9dd73bfc77b83291dd54e36229958a902f081c40b5357807248d2917d4270e913e0637886f716053d7619c82149e53111c9fa922f09213c6e7948f810332067c78d4f299eba3ca40d58fba98df31bc7b08f2d03563efa637d357032606647aa4c6998de31a29c5c17923e14e1601883eca6ef01dca60536f8346067c747536b81a6037c75b536983a6152a7e1cf2d1f7e06d47554f35966e2a1a75ac0d701b2407a740c23f04723f0a364d65d27be1b220e8c1d11d6a3a0479a53678276050477c53579e3e067c7c25353886612429a5c2851ca925364a68fa2a687))) (q (ReplayFast.packedGroup 6 0x166e6c091732081026e5e8826b0136007cbb595a30b9a02d42cd8c9d0b9a17dca7a8ca1193657f464b82df0f2e5df44a5c68f14a122d61cd97628b3709ac04d859b0bed1d36347871d2efa25bc47b97368b3716742e680b50b36007c64e976b2b461fe43a6459b803e166a3a6d3e518d60c4c3778ca11936325c3a68a512ef9166ebb582df980a32841cd8c9d180a328464d8b012ec62eba05ac01f193a5dacad192cf27ce1e6c6028ca1193631f4afe8c972c8a2ebc3fb871d2efa1a3c186896f12da14544a5892b19321934a0a832927822d7204dc5f705be026c05a8fd904d606340c594f52a3a1e2c2cd911d074a1d3ea6491f08b37062ca8e83c31ee23e7c0c98f3c816b0b7c7ec87fd0b9a53d42cd80b485bf0b7c0aa8fd90b9a09ac22e42df8b3e05543a78fd90ffa026c2e6826b307622d405c92b90322130c2548a45094e547417097bd1fc22a345bd965717822e8c5a586f905bd22d62ce8fd90ffa026c2e6826b307622d4afc82bb193e2ca43e38c9d19422d2c66848b584d617345718fd902aa22d2571c26b1fb2332a3a7c74f1fb209ac571474f96c21ff404d85cd04d6167cb0a874f193a2d746508c9f2bfa2f4e1ce8cd096531be45944bd19fb217da3a7c72b141e590a23bd3bb0319026e04d85f729ea1e2c3cb818b2a3a0d5c0c683a52992443a224c43520e502d6a7a850d0a1e1e2c3cb818b2a3a06341358b612df602d4058803504ca45cc23b8357074a53d4286878b0f2e1e0c89696730e9e11225e7d76915192b8e5e78c3715c52f3e1d28c371eb1026e9c7809b0b9a2dde1358b76979b120cc004b7782aa1172571cae30765026ec1d809b03222f3c090937104d60ef4ae38ca112920c041ca8a8d2bf24de41478297193a326c9ae8c9696970e741cd8b4a85bf0b7c5bb4b7b998e30ac5e88cf316f627be3df89ee978330b41c68bd2974730941c68bcc972f1f1cacd409b813617da571c2fb1eb12b461c691aa900b2f445e085b11745026e9c781550b9a09ac04d845d993e3014580838f11690f0e22e83c307222b8a22ecbd1172e0e3c56843c396420e2c615409b8786026c2cf87fd02f24e3c0aa85cd04d602e45e78c270e321ce439888b5193e301465095fd1886326c5ae8c99100a0e6c12e971108c211749a4911724d6325a613c29b15192f3e135938f02aa17345e788b5993e301445a8ca0979f09ac75c489f8f5644b223bcca1193e2634b228c9b2bfa332c44f409b8b3e1ff49c7815504d62f3cad9809b04ae11da5e7c72b179e05e40aa8e5900fe309c88b8338986f327c602838f1601309e6028b0104b611da5e7d61505363d645468cca96ef309c5e795dd16ed0f0e1e185f688ef57f46028c9f175e332c1eac7a5061a11da1e1c0ed02f24e3c04b81550b9a09ac3fe859f0b3a129c2518c3729320f0c1ea8ea719b2078c7444eb9a71e332a753c4a30b3e167413585cd271e30dca4c83d5094e1ff40bc809702aa0a6c744d3431b03327c6028ca1116a332e64f8c05071a2eba61bc155141e137c650904b1d7243b4b228c05175e27bc5ae4c35ab2606ea5f5c32915952ef6bde8ef697370a5477b4393850a0e4a5c3c24727d92ba65748ed096ff42347a9851b20f51e467af81a91e551e1e3c3879106ad2d363ac830129fd2ba6766860d1d4d2b96084839f2e59197ea8e8e8a84d709ac32f480d873244f232fc5f71f751696216849a85bf1c7416f97ba89173604bdd426b84d63eda224d51d29920d6422486af0d3610345938a210cbd11262288a9309761cc4593948f03c22ef4889435b87362ba216dcc3707362b941c88b9a85a71f1c4ce4093969a2e1a048c093012223ea15dc015289d09ae16985a504d64354287818d0166143401a848b016e062c22596fb0ffa0ef41db82bb157a22e4406812284d73e347dd835b03220ef407981670b4a0b4c25384db05b62034224844b0ffa1c3c7f086ed024609ac45c480d862e048419d824f0111112626d80330322059c1f681232e6a22e490781e885b71694251859d06b60644a8e83bd089611647ec82d30ffa3ec41e1844909060b6c1db87eb05763e2412995b926f204c410882771d124efc166880d1f723eac7558f8f1caa1054066823f1551203630496f485b7112c25387fd0dda128c2e681912a3a0b840b584c32bda495c1db83950576332c83f82752be65ef4546880d16fe420416d909096ff2dfc797896f11ee1b0c3a486f3091d20366568cb5101a4fec304927c8cff1df4ac7435b877a05ac2d28fd905a61ff4a4c8179078600cc9818fbb091602e4a4c84c3094e128c1ad826b03c6079cadc865b0cfe173405c82e102aa495c1db839520fe2fbc5bf8f2f12de23dc5f58f810e912fae5f78f2f12d6430458390c717d22fac61a4ead8f0a0d62522c167232a5cd405c8a4504ca10b40c8829d09c25e8409094868b4b114475685a50952443e0c5951d23e13ab6169924b02ce3ab47dd84a9025e25227dac2e716d10f0e22890411f6216741e14ead85a63ab41d28fb4a21759c465f50ab828a42aa825c0ed25a93ed65f683bc9f371e2c1ac4f8d89523eea79cc7a30f4a2ec2756ceb91d593cbe5bf88229d731144afc8a8d202e08042ce84a31f620decc0b4ead85a6492c0b38123032241cc7dd84510ffa1674253837b1f620994376829907792fb655e93fc85b7) (q (ReplayFast.packedGroup 6 0x52742bd51058a96026a86ad11d151a0d4c3e8960694d319a45344bcf979e1c1400a8bcf151a44741a987d12475430e21195e2a12f3654b128b0299f701cc0388cfaa1231f4c15d8539223912be257872b095256ac3b1507f8ea26242277c30509dd3a4e09b81411e59365e6cb8e92a0e71c14af34d458ffa4412616cc2d1a893c8e76e819b1cf53a7607783089d2746842fb4e839d263a0c74e81a71e453a0e0ca81931d0541661a99489046122464488f7ea0a71d443ab95baa09f417482d860720a9411601983e89f9b3f3481f4907920e41aa820c6bd010210ac514502f8c7e1ff42289386a05b1f4c1ac500b853a5e541514ff5847633b24bcd0f112f13f8611f82471fe53f4e01c803d1e113f361968ff29f935dec6a58be69f8b2db46158e549f6b1c9415a4b13962639ca7d0c7c505ba15227c6c6d923e9090612382411f993de633a8b269ee71e5c2a4499d8fa6267277ec145027a3bf25e8c0351dda622a0ffd68f006a07fcabb4159865205622b0c7d70ac126865e8867513413bd6219955a8eab18fc3aa4ee98ada15ac04446a58d4a4c6266fccdf1dd20ca477a4f5984ca3bb27a1c41f2251210638b88409e7f109cadb4d419a82184a795d0e523893c9e3458b949e371fcc392825922f53c563db879d1b612b4e2098ad29e033ed45864ed1886e332a766c70523a93b0e70483b49d731eac357928e9d5b1eac3578ff5085e1fa2481c6f112053a9e019840c9d0f1a0c7434e8982aa44da271c4e324a93a1e3e897792a42101ca124e05ab721faa2bbc3950aed0a2e37b82e704b20a2a67cc68f1c09123e2478cf888031cc420086a52d7536063508d809d0b1e743ec4e4b8f6e5c0a31dc015262618ec1de85711c9138b63d18c069c4b1e343f34d4d8f4a353222bc68f26b1115622b845514f200d228cd05b1e82146482f4e078e4e1f4435095cb084e56226fad22b24521c045814d9f8d1645826c0c4012ef133c63e187ab28a5334e0a78cd285eb1cb417a9640901b430c40646dfa3ae25946a740c38092030a36bc72b28f21b5c99487668daf1b5c36f875c99b3005419e8cd78f1a1f92665c7830f161f925e0d39530111e467e48bc11fa608f480540b58f2202d47d24cc185be3d6c0db8f148a530234156852898c30a34a084c5d811a5d4261bc03925b22d3a616c23904863fe2615cb6d019a3aaa613c1e314dd309612180d119812f46215950900852f061228fc4974704641eb8e8696f700e401b8e4a96ef090c122902e96c32d342d98b55990a154c65d4b4d84d630fa5a5cc0d0aa63002594d435196d2c865f885b3181d2bce5d58553176d0c9e1938af2912322447b04b139caa1834738489d98ba098ca4a452984862272193c529064d2bce2948fb895cb09447ae46ad81ae090c42746ab8d5a1aac0444a45948a3e12571c4a10eb21d4cad54a9f9f0a417c73b90251e2241f484b89d7006e035c09f804f082a09147034a45a04a39dc788905f148a40f2427c283109e275a270c0f909c129165a7938313ad029e13780a68f2302d43c849479d863de40d38f428b37166c52e4907a0ce181c83648058f8e0aea3f1c7c71d5a1f9a3a6c4310085197e189833c8b3716cc50644e18656534a23bc477032e454a23bcf7903423a5a05ac0b5257e3c740d28f1888bb03cc3ad89c486fb1b643708760864f3efc3008fb285bf06ac0d88f2684d7154c62541d18ea62d3205ac19703263d0a04dc0b501362adc0e887810da6204437e85f71bea38b4a248c05283a0e3c64f41d1813602d437e85f71c5a367c3048e24816b33f404dc26b148a026c8c0826b03a2007c64e809b21c21edc3f98fd92ed6568c0aa8c89193631f4afe8c9709fe5df431a879f0e9a1a3c483896d06fa4ebc5288913128e0c9c5d7409b813609ac0e880b5003e3274bb595a31912328464d8c7d192e0b7c4ab981d1885026e04d9041005658bc13581d1016a007c64e976b2b460b7c9f283190dde301465096451936325c1cd871d129620920e8c45d03a23f6437e41d188ba460404d909308ba3f6423b81d102f20b2404d92fb2a3a05a43ff844709c212449fa94052211138627080c91f85074622e81d107420eda0e8c7e304d6026c22e8fd908ee547432f816902ca048ca0e807d117203240e88e8527e2166c67847e384d6026c22e8fd908ee05e4a8e865f27c2055469688050fc62a7c1c88fa11e7e067482283a12c222d5254fccc718c2335c3df84ff087e164447f897126aa46fc5aa47e396422c4c2d88af28cbf4b3422e447788ba3f6404d826b0cbe11dc82c8fa11e021f8c8298c7d153e2b941db4a9f9e7e3a1428d84a5209d1f8e0a180dd083e046c0e4951b10e647dc3f1835f2059197e54f845c88ef11747ec847704d6507464f859b87222eba23bc19108ba3f649dd445d8136117423b96c70df911de04d84771f4211747b9818b2a3a064c79f447788ba062c04d859b013611740c6847704d65b1c0c5941d180a0e3c679951d296e25f41cd94c9074a3de223bc45d013611dc0c5859baa3a3c6a23bc09b08ba5b1c23b445d88ba1bf42cd8b768cbb04843598e088b37117404d8da925162b8c2cd80b90e2e40440c8865d020600d22cdc2c914fe5cb408198630cbd11760aa826b08ba026c1358155148a166a22eca4508b92b8e0aa826b1b02291665085e118f9) (ReplayFast.packedGroup 6 0x1e5419f80192a52356c70d8d64848316a42e5421f82260c0c36d86d3043e11f400c863d0c7e5a1435b421f8db61b4c3b18019298e38ec70f86051b45044e372821f022606040c1966f25da356c57841138dca087c089818502f6356c68b93bd14fe1362089c6e52cde316410f8d5b0ec2356c321863f076e24bc320966f1a963164251949b1a6a006436d817d0912044c48e84a917ce23acb3480292a0a366ca568be10c4a380a10fc6e500321b6c3ca86d3043e0604b37833d1a960ec4120875d17ce3902120c79500321e2431e863f0d6e318c1aa421f8da61e044098ab70dca0c0c08c83d7091e087c0c2817b261209049de9209024229fc72485cb1cae006408c83d70bde12cc2a58438848304641eb83030dca2adc10f930902f606142478019048233142a54241a5da445c3ca833b101237dc12083509013358c1e1421f891e59bc62c880882271e4c3ca8113043e2cd248ecdf71b4237a46db8d551b0a01746a4823f186d123e00c86db0f2a18f431f95290d6e52aca51873b2c86318c215891d241234d40c2833b0786123a48ec7952cde0cf46b248d79c82006408c83d70f2a18f431f8d95067e352c5ec448f9b260174247480980321b6c36989d28ec3515c57846e5854206041de44d98952395a150c4d900321b6c36983bd054252d4aad46ad827a30da150c6e50da6060c15180190c7a18fc35b82a10f2a18f4321833d0425189602e8b35023200f41eb863d0c7e0d2c7709503292e59e45ea44d98db61b4c23e86d30f02204c18180190db61e5431e863f0d6e1d8ca31833d04a2352c26c84df00322ebc2e5975d15e638a226cc0190c7e18f435b86db0da65a143b1447d8ebe2b62181c303083b10746ad86d3132a2b6220ec6d3242e2b62181c4d917461b6c1818019023218f4369863f083a54a43ae8e411c3e349ca6a846908f913660c283030da61b6c00c87950c7a190c20e91f92a520cfc4e9441d860618941de430383a6247420e8302891f385c08c83d71bba371426c441d8c6261846834351a22e04641eb863d1bba37144048a1908390c0e48e8ab702f6235c2e385f9003218f454883031a22364c6b88dd71b1e1ab46c843039b361b9436982a31be6385c0e4887117320c0c1a897231a8e36340268d151b7a275c6ba43519b361b4c36d87610dca0a8c6f98e17003204641eb863d0c7e190c3c0948d04260d44a198a131b1a123c5f38aef071a25fa509ce17003218f46ae94331b1a535454c491d91ae24745098bd78db61b4c5eb4a138bf2006436d863d0c7e1adcb21920914252f5e3ae8ad980322724bbd4a9180321b6c31e86d30c7e1d8c35b4a139a86385c00c81190c7a18fcbb786b708561cec6318d35142636646888d8b0005284e08c83d700ba13646d78a911bbd274e3ae8fc89393006431e863f2961235e2e2818502fa17e431e863f0c8624748fc88d7276a0edc4978d311391235e31e864323f203ac70b80190db618fc058964305e637f435b914f15b2350c57a8d311b46046401e805d240111f623e8c6689b3235c6c581c910ea234426c8db291af046401e80692402235c26c8d98923b006436d863d0da618fc3b186b72c0a52b465a464ba65a4cbc8ff85b314250066a7380188a2f5bcc02b8053145e28fc2cd8e188117145c517401981160064b448151123a03c421980890c521b4cc24811907ae1e243c087f10fca57ec128917f02fe370a045c019123a1e243c0968902a21fc400c81810c861e5419e863d0306515c1098d4b156e5a240a8854f123a189c2d584c30f121b4c31f878110261f94afd8d87245a0ed404583951bf20f0c2ec8c5317ae2fa43258bde923b24744e98cfd02320f5c98386d32279274eb4480190f121e043f284370da61e044098183174618942e5975d130524760e98018901304646d686491bed19063208247047636fa320cde90472372220ec1191bee346c6bc841d13a50c0e08c8df11a3624746bc4019877a1e243c087e51ab60064b44805125e500661de87890f021f946ad9689086e56346e78303003204641eb930726dd0c0e3ca833d0676053c1814019877a1e243c087e51ab6563436988132d1204641eb86e30c82520424b80191012052c059817d1cf919061de93bd1b9e1e243c087e51ab61b4c40996890c7e190c3208dd90ada053c2e598691f62355a6ecc3bd0f121e043f29689086e3824ac64dcf877a1e243c087e52d1210dcac685711c1136e63118cc49a2f4bb4578c1190c7a37e47208d2715e236e2577c7950c7a0cec68b948d15de373c3a094329b0f188c31e863f258654ba6a4c13b028235226abcd35139304646d18e1f1b72355c6c38deb047e272499a4dc38faa1e243c987950f0237646ab8deb1a96459a150c6e50da60a8408c83d70c7a425a6b2cd4b175d34d669a96cb1b85358ea748193291a358c3068d64a22f4bb408c863d222d44f6c2493ee9c4738bc3048e2695df046431e8d1b1b5a2bbc6fb4df380ba366406f8d8e9b1b046401e884324022e646cc8d712ac234426c5cd8b046a36326e2cd93028637ca6aece231ab9366e6e2917d1b3534d602780491a69385e08c84190836385a6a1d4cd1a8544e6128952ea22f362c6c98d1115e236826e2c145028636426aecd9b027235726d9cdc5046a36ca16cc73905b1444e039806d09f5443ebb88c9ca213)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e9c1de865d1e951b966088bbb190e1e9437247e798062d6ca208bac8dc761b437146e5871a49da371c5c70b761b8c64986e30b76323c37286e30b7616ac97587e713265e444ac90a112c223dc379871d23a62f542e6863109861d0c3418bdf072a06c40d281b7103e3d84c328f2c97bf5e444ac90a1247e34746614bd5aefa5eec1cd8c1e8fcf300c9bc90ed175a01d45ad46e58dc616ec64a40b18162031c9c646e38b8a171c2d593470dca1f9c62687e7087e303c0af85df0dc51f9e3f38c4917e2057c16347e78dfe10fc2ef83031816057c1cd90f719a20e3465a937917a91b962e38cbf268e16ec2e285f90b56313c6088cb914be1bfc0af87e70dca32f492f913712b21de49d090e7190e18f499d8cb317b346445b447e798221f1c9bc8bbb0fce1e941c687ab101e28ec4ac983b21ce5cec5b44bd79f4e0ef43f581211f112f565da830317712f3670283bc97834a347e14bbd8f46329a5d1d51d12f9006600c8d4496f300648484b37803241fa59ac01920a52bc600c8d9695df0064a9b4ae380322b8a19ac0190669201600c880495d700645e641d18032074256cc01929092ade00c91a2954b00648c642bb80320aea54ec01917792a6e00c8f1695330064a9c4a9780323cd215ec01905790a6e00c829a952b00646e94a9180322f92543c019166d0fae00c83ea94d700648b24105803204124f2c01913c929a600c97bc8e6f006439b4a1980323492509c01921b1155e00c8556942300648cc49d3803256ea4e4c0192381270e00c961492ff00648c7494f803256ca48ec019152d043e00c810e91cb0064a8848d78032561a440c01928f5150600c8540909f0064a0c447f803211fa3efc0190fbd202600c93d88f33006454347958032449a3c9c01922b11e2600c90fe8ddb0064376478180321e623b1c25d24c51d86c2092248ebf0f041fd42b585ce0ad2372c79d197912ee3b49790895f006439586d90dd612bc25d46e3a6a2163236dc019253a54e2369c8812d81190e0af891e8c835d0c8c241f38e16099c0f9463d8f3a5e444af88e912c223dc379928911ca500486696a5009a08dc266863c8c7f1c745bc8d4e8c7b05147a142c78bbe0b1a312d15f238916a685091d28a2f2634bc844d9848a4a0a16fc0b505be330495f8f18891f06946604477891e11dc0d881a503723a4223bc48f08ee3d7c0d68ea8891f123c26c8ea11eb513660cc81a31d29123e23b8fa48913090c8b1447d8f0a38921eac38d07a910e62ea9258883b2f0425c43698f2e435a16fc19905bd0d460548c2a811704dc045433f8f163a7a191c79d29210c0e2d8915723521da421f87712e1e1622150c5c721dd07963e381e4848300e46e041f38ffe0c8a08cc28d1ea1044e3808bf4811708e41b4405d847e3f7a00cc019022601cc03781f30afa022c36987811022044c19f808b03e6017408c83d70a2e28b496081752385044e04596e90482044c0458cfd03e604641eb8ff70591090618182a104810c0e0458cfd022607cc02e811907ae5b92150c08b2dd2044c0458cfd03e6017408c83d70f2a18f432182c928924b044dd8a111a962ebc5dc85af1759087e06b884e83e7074c02ec08b003204641eb863d0c7e190c10f805d00e2015402b8cfb03e636747018da115122a5467b820f29be2aac2d994b9143907ce02e835100ba006467d80531ad601440cd8d3a80bb087c045801902320f5c31e86d30c8601741509307086652e4a5f830325ee07cc98e8da1219633dc7078bb08607022c150811907ae52e402e93070866116410f80190da6190c18192f70d064c748658d4b1fee2f9a181c01902324bdc2be81f3029635546b5819f143638dca528e1083e70064575405d8116087c00c863f0c7a01747d6910e80bb0c0c045821f023200f431e86d30c7e38bc6d08e2700ba388c20d8143192e28f467e8c8929ba327c16494490b6250740f99129138617742898e11129e38da0f9c63d0c8608cc0f9820f1b6d0c0e045801902320f5c31e863f0d6e3fdc150c08b26de087e18182a1043e1b6c02b86e300a2187426043518046008400c863d203629543438a42867f5bcc00c8cfb00ae0154029808b0c7e38bc6e38e0d1c3229a2150c33f06060a8456c86d30db61d7c2198e090f121e5431f864302961b0219fc0190c7e18f435b86d3054254a490b430397ae0a8400c952915210a86045841d0c6509064e48e40822738cc045c1130116006403780730afa044c10fd6f3003233ec02b805500a618fc7148d6d1b963f3c709408b8226015c02980190f121e4c10f92df273e022a10fc019022633ec02b805300e618f430b861929765bcc10f8a2f29da47bca6a8a9c843f5bcc00c8cfb00ae014c31e863f14d62a6c5528d2f29d9044e36987811026044c10f81810dca0c0c00c82412dba356c00c82a08483087c0c28240854352b41a88c9c84831e543c0879302261e2410f817b0b520c0c5d185ca843f1b4c3c0881305420cfc23e833f0542087c08983030f121e4c3ca87811ab62e8c0bb8240867f060c10fc33f0226087c21c847dacde345a21cc0190db61b8c6ad969129550d4671d8da30c0638a219fc7950f021e4c089878902fa16a4181833f091253742e5433f8606044c10f83510c7a190c8fc833f0db61b4c3ae43518c7a190c8fc833f0c7a190c8fc88d6867f) (ReplayFast.packedGroup 6 0x3f6464485df193e0d845ae858b0592465cb088b008b17177c1b08b5d073a01ec602858b12b24c14291d2cd1601118626f8709089651d44f48ad923ba17bc88d436180f646fc6024227b05a09440bf829c80f70d8464d807b175e57f42918ca10736089cbdd896f12d624ac41d872f0d0622ec58095f9151a325c0f586350d1e1a1464e8c99003e4fac64f8b5d0f464b14bf5864f0b5610ec1eb84612c56310a45dc72f0d06148c650839b00f62ebc113836119361c740898c9f003e56c464e8c430f6e1a2c3478c99192e4facad1960316ba16ac8578c888e5f148c650839b00f62ebc113836119365eec4b7892b0e3a22ec5808113193e007c3978c9c917757f4afc8a8d192e07acb1a864d193e1e7c5ee42278bc2177c1134859a6b617da397c07b175e197c2918ca106c2326c1cd923f12de23dc4b687b7062657f49d692a905c2325cafc95a3160248945ae818128c9148e291807b175e173e3fd83a7066e2de42bbd51d0cbd148e3e6807b175e0e9c35c97650e5e2a321b0c36109eb5c846504361947e01ec5d7836109db00543f79379137e2a843598e091cfd0d861b0807b175e57f464e879d0f6e2a8454681eb09da2d741cc8b3b2e062c044b7896b2bf20c04102892b1076325cb1a864f258a18d4341910f2fd65c043938e0708c22164ae584f5188513b603d8baf06c2197c18983a5182a2c041cd81130e4258ec64c4361993e01ecbf4422798fa2864644407ba5ea328418687f7073601ec63e87bf044e326c38e836122aa343464c896d193e007c64e87a118b5089e97a8ca100f631f43df839b061a0c9411384ed193d089e97a8ca100f631f42f087bf0a46326411388bb1601148e2bb97831911089ebce85ab06024bd43838ca1064a57f4393923d044e59045ae89792f06495c261872504ba02a464490bd188501ee97a8ca1064a57f403d8c9906c2326c39385230b9e327c383923d044e2d74392825d11762c04180979d2c8225e492b85ab0b82130c0548c4319124a6c85e48bba5ea1c1c91e8b5d19420e2c4c045cf8a464bd4650839b061a0c94276d471071a13b2291c07b19320d8464d92f519421edc4b38c9c86c34bd4650839b2bfa1c741b087b7193a007c64f89cb02262d74a0a8b0086c34bd4650871d07360c348aa8d0d12d6327c860944b1602505438a8b5d30b64cec644407b8a264bd4650839b2bfa28e451e87210f7a01ec64d91551a1a25bc4b68c9f124623dc474801f193a1e8434596ad219a5a94c0187d9046e037c1b08f4280f715dc644852316ba4bd4650839b2bfa4324bc185ab00f6327a291c57719124bd4650839b0b9e2c04a2591d712ca43242d593050a45173e3fe8451138515de97a8ca10f7a1c84186815f1176177c1c6838b258e327c5808b5d0ff20e9417a4523af06327a135cc3f0b8e310c2e08c410b9e312c3dd826b0b5643c4622945d0a46254a21cc01f189610e447a89290d1e310c2e3980d03a65f9cbce86d917422bb49b08bf10aee5d8a494cc432fca312221ccc3f003e24a462585f9103231242a59783087124a662585530baa1efc8d480c112e23114b0195a3188216ac29148f59886171cad18c44887317dc21c48ed8746010455d48298bb20e6c1c68d830d7e25644b590b88fcf16bc47a475d982a197a372c6350d1e24a2291c8ff107a23b4a5485230c211b5e186933a8adb1a3ca26456b8ad615b476146438e0248a230cc0150f8a4c2c3f2856d231115be134908a88ef139c00e83bd22ea15942b48e08803b0074b90985f016b185c371401d86ce00743718617016a545495e90ed091102d61b3801d0dc615bc31186170b8a4af405a84770c3225f223bd4c90192504c0c340b5874a4c4423b80b5276a54740c34619a57a4294b268af5097115be30b8a7f0cbe59340bd8c6e803b139c2b78631003a360432189950c31190ebdc8aa11c1118662b78631003a190c3939643272e415c2e685bb06ce16ac30c875c8c870bec8d383a5045e4e9230cc56f0c620d9c3f3456f86ce36ac95e86170ade5454244456f8c46185c2e2856f18de052cb26857900521864a4e456f829e15ba30cc3012cd2061a2b8c3b7091a0ef22b7c579086e1b5a244cbc118dd0d9e30c86e30ade15c45a4861730be159c31185f90b5617142dd934706ce32546278c870912177437244898f8e15c42b785670c2e005418997b924da20a40bd8ba286cf1f54321871d221a3efc844903d01ba05040e48873115a0d9c1b587a5048e1222321c093191e302c640864316c52d2617c946495770e8c98d49998f46329230cc6190d3e1fac30c869f1332188c3f549998ade15c43b3448fa77248c4b4e42df8f0a0d5205ac0b5091e0b7a30cc6190ae215bc55d465d84ce4a140be97488c335c84685801d8c32173437185bb0b8a16ac00e865d132a1f9e2e685c50b560edcc3d839517be2f5437f8cd1181a36ec584465d932632546468c4113321c8437f92b4803b17346d5865d23be4d1cc3d8f3920ae00745f087e71476203c1cd895902be162a4cac39f0ffe4d8436c84af1f1a45e44ca8305060e378a3aec75d16922dcc1cd8cd096e72f2ca208b7296932d245e98c228ebb307c6738bc7286e2dba355c7050d561d7232ecbd70cba3e625f0d0c715ba0e3456542f585ea270c25091e497bf2fc46dd8aec97ab30446dd8b0c8cbb)) (q (ReplayFast.packedGroup 6 0x408c4b3901e8cd716dc7b588f51f2e17740bf8e65011e00dc0c09023084e35dc071814d1e6e403409b81ab204a014402584a90966407c75a901d12a611acae680ad204221444238673046619d22eec8f51f2e109c2db8d771e6e3dac0d49015201a03f477985dd1cca532480982d1065630b4a0645dd9de623d47cb84270b6e3cdc7b5900d01fa404c19581cb281a3bcc47a8f97084e16dc6bb8f371ed606a480a900d2026333c430885301c601441198c2d10fe091c02d808905a2409c13b94f30d3a2b922dbc8f51f2e27a447a8f97084e3cdc3359025036a3adc4df8ef301ee06dc80a900d28fa0b447fc8137185a0aa40ba8e65022e216c432886710f2239cb4a82230a26147c2eb85dd0cc240742da911b094a16da335c8ed204223d47cb81cf039605d473284271e6e05cc77981330cd6408c3e088bb203a045c43088531192259480f8eb5082655f457d8d7d1d6e406411980512a79259647a8f97084e3cdc0b98ef302661f0408b886110a6265403d88ed2042072c0ba8e650cd6408c25484331d6e260c2be957917664cac2d9975d192523b647a8f97084e3cdc0b98ef302661f0445d901d022e216c43393e28f8323d43e08f96917723d47cb866b0f8222ea335c8f50cd522ee47a8f971386408c47a8f9709663adc0b98ef311ea3e5c2138f370266277c251901e90c7053ca8e8101291a447c29582ba8ceb022421b9026885710ac7bc86751d4d1f062138f3701fa03dc4f98f6a8ebf4f1c467442791da407c07887c11de605243af8175131605dc7328eb720460334431840f086610b421390212032407409f92e490c7404c029808904663b8c806475f8f823bcc3af813d20191d7e431900c8abf157c343875e90c73dac476901f12ca218c45888bb086610d481095d5204d22ee0a4805311da407c07880891ed6259443188b10f823bcc45d902100ba57547e58251204d22ee0a4805311da407c078808904663dac4b2886311621f0477989950afa1f5445d836c92cb1f047798b4f202523b63e08ef3201a404c4b28f6b169e218c45888ec92cb05d473287c11de6262c0bb8eb72046404cabe8851115a4034476c13d06560ed44768362913b0a7497092e311391f068068ddb02e604040a48995076a519c88f817f152a06041a58e652042408c7fc8c2d009a1f0475b896514663ad42549025147317ec03d4965883e10544b2901e8f8305148118f6b019a23c480f8a330f8206bc8124a33828a00dcae8950291e3033401b91ed2af90d7e439835f11e128061238cec932b074c4ca49f382e63bca4f4c1772045277e9e5957c938705d473249bf835605cc7b5499591ea3e5a4b3ceb52a892596252901c92a7104c93c48f583860ef2476c34b185922ee19590128f831054251901c8d531fac8998c9c8b8b1f04786459f83863a6c30696f4847708e411d903e8acf096417392fe85e325bc4b688f711d21d0c17887d8851b159c14687ea89e304ac7d044938dfe3ce440743a3997e41a4658428d8bd21acc14686b5039a159cbfa428d8ace17a41d140b7816e46b435485c5146502de3e391ad0d5213c43848573051a02dc0298027004601542e292752f621f84b2e835909260c6c18981050b3d02de14691ad0d6a13c405b85c514010a364bb87c7235a1acc35a88bb1c3a0ec414648bba35a1acc35a87e1039a014c02a87e28f1310dcc1680888e5f1734c384723871a0e3c55c46b9979a18ca2facf91200e06640d18f670ae23ac22e7c4ad14d1167eb96859f0315162e193807a8a7b12b459b4537a40a1f92291c9f3153113d627a8acf07220e3457044f598422c6c1c58bc8850f1c0432192af050d11ee00a847b26c113ce1db83bd072a48621d1c053230d0d869bc8f2122725a7215ac07b0ace32f20b6c4c1216212da03dc267194201ec60292e900f630142918361193e0ad40b68bae86c3099c650836116ba01ec60287230e3e326464d87c930f10ad603d8c0504ce32841d191210dc2173c35c416d80f6301415a816d02d2059403d8c0504ce32841d18321147e00d41c8836116ba57f485f896111ee13d464d82e70e9213cc26185f511d913d613384f489e732741b08b5d2bfa28fc17390cd22c23a1c64c42b580f6301413392dd1941099e1b08b5d073a1c9403d8c05147e0ad4875801f1912327494d87b7104a25bc1338b0109e6325c1c295a32b6216ac8578c4289e70d845ae82591256007c64e807b180a28fc8758c892bfa18d49108c430b926074bb58baf08ae326a133c2b5003e327403d8c0506c22d741ce82670e2a13cc64b935d250e326a279c4f307090ad603d8c050a4614dc64d836116ba0e743928a3f00f6301429e85ab1fb232242ef882312de23dc44b888f193e0c0cafe825905ce584491282b50e922ebc05f96bd062a23845cc957922860a2229ec5371936327c03d8c0523025cf40aa82c7191114de64f807b180a162c2d585372e7a172a29bc07b180a0d845ae839d10321ffcafe8a3f1f8e1c2464485df19a2327422384df235a27a456c94750d0617dc29e852d0a7e14dc5ed8c988b1701ec60290a3147e01ec6028fd91912177c40c858b175e005418a872f12d645c43c48c43059247823c4ca3f00f630147ec83610ffe277c2fb8789088e137c9f094c930111cbe1b08b5d073a28fc72584ed1939162e51f807b180a) (q (ReplayFast.packedGroup 6 0x13ecbad8ba900a601542e681b50f1a40b20dac05100a60ac440c8a411e3e0094261854f13e206d4629807a898f4604012806d00e6121c0e984fb2eb6119c5168051011605dc0ba805500a639d482e9005283631741d885b6890f01cc2f4806f09ae15f426a85e908ce009403684a7093e131c1a880212eb6008c0b887930ffe014402980710f1a49cc18483b906fe1bb42438a2d277d135e1a88021098e5d6c01189fd02e1135601284df098f17a41a885ef08ce192c986805100a64efa1a8c05106a112be00f8a5c88cf009492b8a25237a444a1f4d0e510390e862ea85d114cd0d76398835c87031cac889435d80ae015498a42d98b56009426e8a5d05b226a451742d98b622832158d2f514c908d602b805316fd011e09b8674804b00940238a4e836b2a2c558805100a62abc41491f113c6060432f4047a5ea014402980470cb208d40da8fc2846b4bd40128047046a1964028808b00ae015402981770302060c78f92c91efa0ec40698c2d0e6a109c695874105b2131c20984cf142e24cc1588a8885b301440458053252e393c0d38e50846b196402b805500a2014c11a835d02ee4b241d882d886bb01440298fc3129247c41d088b2846b1964a3c823500ae01b402889c714521964029817725923df41d88a2b084e465417389a4846b014402981b5929247c41cf88b2808f014c02881d31f861794028805303a62524038806f00e647c4036839f1751009e037806d0046171c8ce92572f3a4212012c6bd004a009c41680470be6008c010817100a2014c96440478e5220b43fd8057095e0e02013c05700a26024375936100a2015cc048a79004e28141ce89aa804f014402b980914f22842012c6bd004a1f344fb402594ca1af439d8057004e0144029807301163d148339065082600947838a2108b2119c1f49062804b009419286bd20ce015c832841300a2022c06980552002014c7a2835d0e7601bc036804700e201cc01c81b502663384837886111a23fd48db81a709ae13548388237046a3dec2d98d2308b21bfc213906d308633443a8859514463b3453940258d7a419c02b90650826014404580d300aa40040298f4506ba1cec023802500e226d49cb96c31e0e00e409988e309aa2b4c4708237046a2e642138fe32af2083414a8e6c91c7015c83280531e8a104c028808b01a606d4837873b1466238c0d384d71ef616cc691906d0b2a29dc62f89d49467014c7a2885f27b9288606984d511c22e640d395791ef605e473649b5936a3f8c02a9001046a015c83280510116014c7a28a212d863c1a233c46708d241b40c28e6c9443104c0698d7c86bb1af452e805500a646f43be878506b928461cd8397138d1af602b80510d7a173425c46bd8d7a0e9c53246bd94220e548dd805100ae602422886bd1441288e53d8a2322ae471441087b5154d288652a937f14ba28348ab8a368d7b014402b841d0e56288402a807100e643c435e96170d0128468dd80571bca0144c048451003e29745068a3722ae471452349fd80a62e5a4f9c05500a25d7a459c023004222ca3c6c05700a61e347b949e980ae015439895f293cb27f42be49c394aa154c51749bfa30617da4cac4510b4205dcbfe481f8a0e1ff43e28b6a8ad30634bdb81908a175bfc82f44e39f860d2c40f40c7a6b6460c12687cf0e625acc9c48543018e142c2b484e292eb03b405d416da23605b24b3c01506321e024b2c0b925dd1b7e38b86ed04d23d621b9c25b071e1b7c1b9495384c62722136d1a71422128413643af8ba223f44b78d530b110ea63fd83a904c627941d745a98b522562315c6e30c5523d61a78a952a3923b60a080db229922ee7ce8f6f033240f23aac243048e1d1213fc659174905660a2827f02b1118627e97088813148c881426f862a0cea115c57308c217da063d1910ea902ce3e991cf045e4264399822b04de102487e90dd025a4dd2053c0c70166029a436c32f2cc521a632a83cf0669211632283df87be045a3e0c17b1dad022e0458eba86a3014c8f8408b80a63a3c04588bb06a21f0473d435180a63a3c1a8817f02f23aac0c98e9886a3391401b808b00ae3b24013886906a221b420b84111db63b1c9ef95531d5e1914422486d917601540298eb104723a3c09b83492a0521a645d808b00a63a3c09b81731d3203f4094886d1162441c43448e78762109a45dc8bb1cf60cac76048bb864a5b0a434c1a9084e0ec4762451f8faa0daa045c0531d1e015c764851b1da6144c9cf851f01160c940298055004e1f543e383592d861e1473d87e5065a21a475793df1d8d022e28f80531d1e015c764851b1da6144c767939f00ae3b24209805300aa0d4c7478eb1047204dc1a487d50f8e022c1ac88af062625d445d91b690d33b3c029805506a63a3c02b8ec91d6208e409b8349007a21a404588af2ade22ee4c4936b07623aaa434c03d00ae3b24767841300a63a3c02a83591d6208e409b8021004e0d2476083291d5e44ac632924726d60a54722451f80ae3b240298e8f0a363b4c039806f0a26147cb4b8ed8908b0154758823500a63a3c09b88451cf65b0c19294d103f5211619687c190d25a5233ac2391ad119ae20f8145108917764f08186884f23d47cb84271e6e16dc7b58d770356409425485dd10a221ac33545dd8b6e3dac47a8f970bba05fc732808f0302) (ReplayFast.packedGroup 6 0x4d848c0839f08f62a8413886db21a925ce6498aff11a232444c991bf0ffe25cc1c88bad002a46041cf847b15421b6c5e749738c86256485091bf16b65c846ea8c9492cf4b3457f495d8baa07b49cd91c490170e7c23d865f2a3a522219bc577066d01164008bad008a3254405896b107642fc57f894990024b344a3cc0311c64bd464a491faece510c372491780f631ec0f6863b8d061a2c9f58c8c86c3452c6498b5b06c22cecbda8afe86c30e6464786f32e522cec5d68aff2bf25ee464581d305c250c4648863b06c1202e03d88e30bb24d3c60191c51015238e649807b073620a42ec8bad11c6360c0ae8959191642e44b590c118e62bfc1c082c926e63102471cc9300f620a45d6838f15fe238c4b7896b125620ec6498a8d2bf245cc53f81eb19161e8c37c92c50c9e16ac16483d70172014cb1448e3871e2bfc2ec889f238a2d6ca0a8c8c82bb360c0ae40c78bd2031a205c7a10f6e46d2063c40b018d23867308f9501ae394a468c8d1172e4d1c0a48927073e4b340e791bf076a2af47c548d1a68e2e5c1cf831b07065be42b586eb0fd522ce0a586bc913f1c94c4e488785c26012010c02112cd1b7e01086de81670084059478980421e2229bc0210a6d11ee010847a89db00842764477804211da2b5c0210ad5186601086188adf00842b746ab80421aaa00ec02100390d9e010836683e700840f944ef804213ba416c02117491fc6010910483ff00840ff46a580421a923c9c0211dd11e360108bd08c77008431d409b8042026a3b3c02115350da601083688e6b008498141cd80420732394c0211cfd075e01081d68dd7008490246bd8042369a33ac0211bc11966010955680130084004464b80421fc2303c0212311176e0108a1282df00840b745b780421d9a2cdc0212291159e01090ea89f7008488844f7804243ea26fc0212e55135e01090dc89ab008482344c180423402257c02109ed121e010901687430084adf43818042404218cc02106310d760109512854f0084153435180423f6217cc0211f8d0b660108fb0856300847cc426780423e2211ac02122dd06d60108f0283670084776408b80420be2044c0211cc501ce0108e4880e300844fa406d80422c9202bc0211c1501560108e0880a700846ff40518042257201ac0210069009e0108088804b18243038ea280471bdc2b34021804a015c0138071004600842738aae804301c4010805703a60ac402a805100a601cc4f982d5199227ec17981550736266c48b91d712e601b2039c3a5004101b615881b30f7e01b441040718042014402a802509860ac403681b30f7e01cc379806f05c201c2039c2b103661efc03680250986022c03782e100e5022e01080270dea267c97c8a2680e7008402a805100e30e9416a406f8e3a48ba011d1bf00430ac40368057004a1374038802100460c0c5064023804600840388057004a137427381b3056226e450f839d0b62247a011c15500ae074c1a8402180e201cc379802509860ac438e806d03661efc8d4896f11ee1d2402b80212d4626cc17392cd131d008603980710562009426186f300da06cc3df91a912de23dcc01868300ae074c011802100a2014c037817123e101be02b81d3036a01bc2dd85e5248a1e0c3f795e880e7015c01284e7149d01c652e802780ae074c013406d8562177c15885e10b9a015c0e981b500a2014c53385bb17e63a2cc0682d880af06d4158805704ce0e841ae805100a606d402b82b1103217dc11a839b00e20dbc037807300da2ea44a3897d0762099c045801f0faa0154487815f14da3a5c2ed8f651e3a3da47b6830f110d0d7602b8a36846b27c44fe808a80af01ec1588451036617543df808b003e06d401284c300ae014402993ab06ba0e042cd84c1046a16548f88f1f03864e44410435d804a137c0da93ab0562121c0d985d501160d742618a47149e4714379896f11ee328cc018a430d06227a243c4af0115119e3788ca2836706d4517408b836a28bc1588467036a1efc2e6807b138601bc01296d909860144029808b1e9e066c0d998750c29119e0da807b138601bc01296d90562176484741b580de015c0298073036a151426a89e509aa121c2338a8f00ae014c0da85450a9e0ac401284c31506174426b835d155628b479544d789aa015c02981b5274e151226ac053036a014426a448780a606d4028848709ab074c7e1448780ae014c0da854500de01cc4f2848704cf099c15844879002015c02981b50a8a153c1588025098601b402a805100e6176424384fb088e460c26090e90e3213543de8a2d07d1135615885d9004a130c6568a77136e16bc1ce8c52890f0ac42ec880100ae014c0da85450a9e00942618055230646ec325860f219e0ac401284c30cb106d61588819004a130c02a85cd090e070c0e98467036a135426b854f0bde26fc8dd864b0b6e184c48490a10cb3471453b93b11439135e2f780550562206424381d300ae014c50a878d09ae13540da84670386173401284c32376192c2db8613121242848e2934f136e1f4c1d289968b6f29c450b946d1511135624381d308ce2a3c0da81c30b9a009426184d512e220f430985ef2376192a26bd31f137d135615891c513d22aaa263c615219e30a20dac02500da121c0e9807309f65d6c23384c7145a121c0e9846700e201bc039802500da)))) (q (q (ReplayFast.packedGroup 6 0x2fc417a8c450d0e03fcab68b5315da0e94a0442f5807e580462440ff989200fca398ba1051a2fc41868089188e1c8400f8c4b0f721e8431b8a0714161a1c17a85d912ba45144998945258e086c07f83c702b6057c00b42f5925200fa146c03f189251cc5d08385073e4b349b08c4515da3b948e3403f807e5f0c0f9416f8fb62fc201fcc4d062a313c01f8b5303e6312439584e72c862bb459d839f17e100fe01f9345189d00fe626803f18961e740448c470f72312439083a5237e2fc41cd881b1c0205ba01fc64303e60a3401f8c4e851b07cc624828d187e075c6268089188e0e6c2f0906912d643046d58b53269a13b45d041f383e6234403d8c4d17e20bd40228c49121e075217acbf103e601ec6268c4905ea2e844148c4f0be6469217acc4909da07ce03d8c4d05ea0c5462781f317e220a448786d883e701ec0448c47189a312c17a8315189e17648e2896b10761e743dc8c4906ee011416490b3262e05540f98aec86ef1e74624850706ee25fc5764377a17e4c5c2928ba0862b5c8462442f580f6312c6248c3f03aa175c3ce8089188e1ee4390895d28de4714343804512d6311441d82f517e24b3457693170b560d4217ac79d1052206c5d095f915d907368d98c4482df0bd45764089989202240b7831500f65ecc9ad86a3039a031c2739174862b0c54627816f174212fc5a983772e1a311225fd23d0e0e313441483ab17e10dde18a8c4f0bb20ddc6258ba1269e25bc49584bf0bb20e7439285f90f6e313468686f919a22fc4287c5ab06a20b2225fc16f2f662e849ad86830d464d645768301077a25e41aec1cb06b90c56916816f82de0756b908c4e82df0ddc6258439189a30fc3dd8ba102de01ec0ea8aed042b4b34a0a8bf10cf22d4a0eac7a10e020e4485f8def12be1c944748b532d6a07b20b7cba10e4e139cb21939702de2bb462290bf12c224ac9ac86831b0216da0b7c1d50262020c04285f906ee312c5d08727140e282cb21939715da311410a83f1217e07dc4b08fe51fd23e3c495841901ba4d6434995668113312404494731899022625f808917e20c546278a19008a427c487838f00f6197c576812102dd0c560448bf1002a12fc3e78a09188a17ac189807b10021cdc2ab84fd008a0b240af984f0ba65142044c015097e1f3c5048c4506ee312c0449879189d02263e78015062a155c02280890df21edc2ef9121072a2084b6d8a50897f30fc2f38c4f0bc20ddc62584bf0ffa1eec3938c6b1016143c2868bf1073620844b590c1107631cc5768a8d060215bcba484d50535179e25f83770f92179c03d854b169a1cbc88c44bf987e01141bb8c4b0f3a1c9c25f8c4f28de1ecc03d85ab09ce074cb218633077a59643e88ab4897f20041bb87c9249201ec2a582c90b962d348464377897e313c911839506ee31346f2954d0cae311434f883f17e221fc5d086f9141650a4aee899116a6524c576487f8f861a7c6bf483f897e483462747dba59a2bb236ccba10cbb286402244bf897e190e4688bf0897f0ddc62687270d3e23ac576838f1bca553432b8c450df212fc90d8b528c775c243bc863a88c32fc42308bf11742007c625830d0f5e580c02291bd2b46174462485ab2efa25ac8b890c10c770e6c97e4461ac061c349f285ab0ff2011421c87d308c24a821f4c5ad04e710fc2648c6c84131ac410495de808b09cc6498361192a0fa41d3863b21f201148ad848e8c7709cc6498361192a5c8464783e9074e09c46018c91132618ec57f838f0c86257c47495413016152c48b9043072e2d6a31dc273192625241f4c36130da32521b0c27304e2300c1b088e284e709cc1388c03003e568cbb58c911916323c34797e7175a5e7436c8afe84e709c4601827300f6197400f8c9125ea32542ec839b26fe09c460192f5192a09cc03d85d90cba20fc64791bd0f5e322c31a801f192218ec57f8301084e1e6c3db87f90b5628c451a896f12da25c4474883d0b92310437d8895074a2d6c39297eb08761cac552916911d6130c3418c2707d2184c3ed887f0ab2156ca57489586020ed241fc65d003e4bd464a8c9104e601ec2d58271180617641cd8fd712de23dc2e48c41289a61cc341868b30164d6c646467b8de220fa31dc65d003e4bd464a8c9104e601ec33d8c8f0e3a22544b788f70b923104a2698050c760b9c5ad489584e25db4601483f8d1e1e7c38e87b706262a3452881eb2efa33e430089028db309dc192838b03ee20fa33dc2770cba007c64892f5192a1edc1388c03237a51cc3d78bad19160c341c581f727823f745ad9455112919761398271128d09ce1388c030b8e4bd41b08c9484e309c4139865b8b8e4a92139c27104e60e14645801f192243848df8b5b0cb61974647839d28611976138801f1922438403d865b0f6e09cc1c28c8b25d22eb48df8b5b084e0c14180821515fe17641ce967b04b207dc84d896f1fe2085c49589bf2e8a323232dc27104e60e1464590e1003e32443db8bad237e2d6c170865b191e46f4bb587070f0a172432e8c4115fe59ec0fb896f12565f6c39592388cb746fc5ad82e712cd09ce9558271a59a324c8df8b5b15fe09644688c91132625cc647871f05ce263c5d683912bca45841438d9f19161a0c0f58c8d26c2460489f87d10db209cc13881650cf6196c1e58034931f46fc36dc0150ffe) (q (ReplayFast.packedGroup 6 0x30ba1d4c5af0d890e66550802686ef0e9c9114373901a227a1b7c2651e49020624a840507e25bac0408a28862b09a422986ec85eb5f64966801a8163163421f801680af174c03d401b80ae006c17a80b10e2a011460885c1003e0754b018cbd19560c544a98b68862b1a3c37887f70e3e097418a801709921d0c49d90c911d2246464343158de202e496984c3123d0bd600d80571776304417a80170b925e7217ac01f197a02c438a81d5061a1fd421f84c90b5a0bd4655831516d21c7c1f4836e862b16b4264843f0dea0bcc99b80a908e6236c8c997ee85eb1bd434782f516d20bcc4aa933703d602a4413428dacea063200dd79d003609b403d80b10e2a17242e08045002e1fd421f828d062a2edc186881321e21df465390f316ca1c7c12e8f7706df22dc99d43158162006c136807b0b8201142e48017051a1c5403d85c9002e1704022891521e21ddc409877d21e601ec2e480170b82011448a84c90dea10fc3fa922d16b20bd638f825d0dc90a3660689150d9d09ce1cd8fd680af007c02b8c0d00ae2edcbcf826d008a02c403d85d1061a0e6c0af8fd726a225acbf790c1002e4cec97c8b6484db1c54c06405781621c543ea87b704da31c42e087af04e660340ea826f12de23dc02b8017051a5d6cbf14057a89a1a0c02b8cee851b170440c80b12f0a4b4cbad85cd09861fc40e1959884e702c4347826d0e2a0754137896f125623dca1d944d07ae5cd400b426f8bb25df2136c715008a09b40ea879f01621a3c378871d070e17444b789a7125623dc1eb864d289a07ac00b85c9113509b602280b10e3a1c540ea838712de25ac13688f704de4304a268c071762005c18697f284db01144b7826f04da301a137c0b10e3a1c549e795a3002e16ac13981d484db25ac86080b10faa2ec4677830d282a5fc2058c7150162075210ac7850efa5a1c36041b38366044a0b7c1490ece1772058c0b106024d8cbb5821504ca5184537816f12610856180816f26d9073647584352c8505be0c183bc82271f4c15d40b181625e7c0224057a05e1cc4228977904ca015c20382d8816302c49668c0a81635e742e480170e2a27b4bf78cb912020ea48eb97d916c61b5c5da408981ce2a5a00ec01d0c65005e00b92f5189d005e00b8b530112312c05892fb17e20e9401f839b247e25bc491865f0166085c11796ad188d02cebb283530fa65472058c01716a602c48df8bf081632e840448c4b0f6e005c5a9803f0e3a0dbc686839b189a5d8c57682630e2a4d74c068c4508c201ea044c01f189a0224059807b0a1e2fc40588829174102c600f8c4d011202cc53f850f17e20b2403d85ab007e1bcc00b8b530e3a17641cd811310462bb44b782f3287a13544958c45090e1e8c0b787970a1a167419d8201016200d20b7c03f2c46169c0f5820105b21934327868507ae4adc62340b3803e313400b8b53007e1c7405992fb17e20e6c08991e915d902ce5d0803f003e3134379801716a61c7446883a517e234341cd87bd0f7e073462380b3187d022601f801f189a1bcc00b8b530e3a02245d0807912c2256447b90a123a630fc46883a501662fc462387bd1a190226044801f189a00fc9908c3f02de16a4bc8416f802e2d4c97d8bf1003e313401f876d0f463114a1e8aed07360dca044c01f189a022462387bd042a1e943d18ba102de311210ac07b189a61fc01f416f803e313400b8b53007e1c7497d943d17e22bb407fc39b0225022603d801f189a005c5a9803f01121a6c62287a31132464461f4089802e4fac5a9401781121a0c0b78c4b002e57d46224017807e03fc62686f3002e2e844e58bf12bca1f6a00bc01702de312c3e180890d0635fa0b7c03f01fe3134044868305521a3c622816f23662bb459d86db17e105be01f80ff189a1bcc38e8ba1073a102c4e5816e81ff022401f801f18961a3c622870d01fe0e1423081d5b01a01ea07fc089007e007c625868f188a1c3499f408981120c4c07f8bf104ba0e6401f873b151a07ac0ea8c4d003e312c91f896f12da23dc9128aed2bf23114b0592a883ab00fc38e87f30de6044c57695f9188a18d4b1a9843122616ac8509177104610ec2e68583090e011207fc08905521b6a044c39d174200fc0448bf101fe312c00f8ad1189903fe01f8ba1073a02245f880ff15da005c39d87b7247e1e844ec8981042a25bc1948c4d12561c54c06807b08c23114b05864c839b00fc49c89370d7e4284626923f003e312a07fc7612895022601f92cd15da1bdc1738969275a085c3db89271895005e01f8c470f7a005c62686f301122fc407f92cd15da0b9c1ce93ac81ff02245f88017189a03fc5d081cd07221f6a0e6c017189a03fc5d087a5188e00fc37987bd0e3a0e7427c40ff988e00fc3458c4b01122fc4154826f2462249a044c03f002e31343798c470e3a0e644e5811317422bb404486830d0a0732044c03f002e313462387bd07325c0c4b7892b0e3a044c57686f313962e84afc8a8d2c6e311200bcc470f7a00fc38e87f30e76281c505801f18961a2c1ce967b228a24cc4b7896d12d6086c47b90c1244a2bb49668bf104ba005c5d095f906263114b05894a802f1e8418692630a2a250c9a0815702b60f1c00b403f98920754624803f0e0e02241ce839b16a609b45f84089807e007c6258c4928e62e840448c47051a) (ReplayFast.packedGroup 6 0x2184006974a82c7393c722819b1ca903ee1288234818f59ac180987b0dd6518202bc6450afe07d40638c111776191451d805701f64be45b440fb871a0c341cb837527663282063cbbb259a015c2bf8023197e2c340638cb901f61a1465983ab2bca2da207dccbf161a0e440fb87a70c8a03ea063c57f004632fc586839103ee1e9c32280c70d0603eeb1a88bf12be37d2063c57f004632fc1c881f70ffe1e9ca2c894f05c2095c143405780ae031c34180fb19721cac47540fb81f630445dd80c7002e1bec34187a70d0a32cc0b18959232615fc0118cbf249e340a0b1c57f004632fc2d8880682c31104221883081f7313c07d895917761914138822281f7031c07d8649177607bc323803b00ae09dc3229193189e10fc53181df044616c41c682711a9a49344b0816102c6140413c41df94c62eec063805701f6313c873864903de191c01d830d04ee1e9c32286350fea097c0ef877b0a02140c2c38581044610fc186838d04e20de44b0826104f3237441a846f08ea214406c80aa83bf298c21f91930afe1dc40fa85b104e2163c4b0816102c623742378475084203640ef94c084bf298c5dd80c700ae03ec627843f232619240f7864700760c3413b87a70c8a18d43fa857f09fe07d43bd85b104e214742c78961079205840b188dd106a11bc23a885101b253020efc851118220d41e4866707f903ee627829f2326077c12f82610d9a1b1c5dd830d0f4e19145318a5f044616c41c6827112c2257c49588a50c9e0ccc19883d9027a09e407d80f90b1d09e641b94ca844715fc0fa41df977619142bf801703be256413c41df83be005c37d843f14be298c281850117760c3406387a70c8a18d43fa857f21ce45dc0fa85b1071a34dc407837912be058c4528d1f0666091c09e811710b621e4418884b0cca0abc11141df97760c343d386350fea0a7c0ef877a853f2eec322857f12b2313c13cc1f504e316c41c6849283bf313c3da80c70c8a18d43fa857f087e1bec8bb866303be07d61368cbe83bf1bec3fa8635087e45dc38c8bbb23260c3406386830f4e19142d8838d0926163c3e5896112be05840b1892b114a193c199833114c632cc1ec813d022e19f442d821703be20c202bc64514762eec322857f189e43840fa83f10b962c340fb8cbf07223f6c109940f02aa015c6a641f5961a43845dd8cbf07222eec0fb8c4f03a617e406386450b621f2c6898a6307b607d41b38cbd0d1e11dc65c41f59fb63e7c907900f11da40aa063cc4f04e21bc45dd87a70c8a15fc1368cbf0b62031c65981f5190e1c6c52f873b2f22258447b8b950e86328431e84c30bd2074c15a862a83eb07d465f40c78afe19141368cbf018e321c0fac7a724b9031e2bf864504da32fc52f8a630f4e09e40fa8ca10b625e444ac9193249a13f42f480c683eb16c46b3843f0f4e132446f979130864ec4973926507b625840fa890b1272237430986c3280e35840a191cc84f3015c2bf864504da32fc2d88d67161a1bc43d385cd04f2304406384fd0f2e3a2494242798b6210fc1c6880f12b2464c2e6815f0b1e13f4063c0c728bd09c65dd8cb9002e09c465f85b11ace2c3413c838d18221a44b0f42798b62359c58683010e161bec3d3880f12c2256449590e72c6a07acb0f829f1822095c186933084e319142bf826d80460bd451d41cd86024a8cae088eb039a1bac35a8729141d00960128ecb0c163a920b4c5f90e3a10fc1f883e9075d059692880168047196c011408192ae1a3c37886350e3a5df406089a7275e25bc20d8145125623dc910855d0c9a1d0c69c875511e6133413c898729dd008e17a801f21c2020403d80230de218d4138871d0fe6059400b83f1099210fc1d788fb11ba23dc2399805289a09ec3478b0882cb438400f807b0ba21bc438e95b10e2649442e4878524e605941c3868f134e25bc1eb88f723721d0a0b2c07b0de21c743f98b09176e2d940fb8c2904b20b9c4b78f771256223c47b8441088642ec1448b850e91008e138808102ca438400f807b0e3a0bd40b480172b6249441c2877d0f0a329c939838716be25bc17a838516060b9c870801f194e1edc7c0839d227e008ca6d93ac82d3007c870807b0e3a0fc4264843f075e31b447b8ca71606601444682e702aa466c5af4165a1c209c4040871d003e17e48ec826d233a329c7c08b030f6e10ec2ef881d12de075469981d30b8e1b443be878521be0bc4939839519de008c5af408181024a540ea4081a1c209c417a801f0bf21744230801707e2121c8de90f10f0a49cc0408ca716ca2c2431a960d0e4a096491088fd12de49343b89354810346f43c2927321e243841388017087e17e41f882f50f6e020455f8b030e4a59ec31a960d111a25bc0aa935f2441020687091bd0f0a49cc87894732ed6005c13885d10bf20bd497484bf072a0c841c190b5042605940b4817d006a020473b905f050a3fc2040c0810bed12fe87087b7087e17e41f885d121461eb2243ccb5160e1edc8df8703087e17442828b63103a3c6c4b5877522e25f3a230d0e104e217442fc82f5003e4ba4ad885c924a20e14bb5877d0f0a329465a8b07176a49cc3db81f70a0a20744b7892b26b25d143418cad0e624d6c265854b26f617dc7f5443b8f421e7c5d8440baee60e6ca3f410fae5a043c0c543f18b5a01ea1e3c6870d16))) (q (ReplayFast.packedGroup 6 0x1060e980408187074c06141b1885e59745b5857c81870104299800f20be030c0ba8f75037212e4a6483a5036241220dcc00f008214ac82f80c330be05240ba81832246150c7ba905d0b0a018c78280f9230214cc8288dfb08662774119903100ba50347ee824f049209441da8fff20c22bbc334942b18123354672882919c5030e0318f05008214cc828804f1cd600dc061905d03723dd41209055086627741199031027a01747ee824f04a2109c83080d7082e44ac3ea8ef4848306e47ba8e6b011e010429990510a2609048268b1f10ae5522120c149008214cc8288e6b00c63c14209804f2dfa1f5406c803720620abc91a41b9818603ee0bb905c818739ac03185ab031e018c78280410a6641442958149001e417c6fd898b1d8206e4824834b15de0ec48188fff084e30b409e82ad0186103c20b90610fc215f2031cdfb10c50106020946680b3094490e4041adf23dd4007905f021a01040718af5268a265437e4041835e3b02007c063029253e481880fb1eea003c30f85312da65414782813d2abe4144027951920aa090402c8e6b030653dc020987c848340c411c8243048e08fc1578fff202641847ee8375209901661208e8d2099003e007805907ba39aa02cc00f07a6016482843d389663b04069c0d3057501661e9904d00c640c407d800f030605fc7ba8f0501f2416c82e8059202605140a483df1cde191482a8b9b04ce3f74b8d914087a7018c81880fb001e060c0bf8f751e0a03e482d80592026574c43288d9019605246fd83d320aa413c06994cf1d824184218930087a7188424281d118e90166782805900c2309406f83d881d312a482a400fa0b6018c0078e6b02fe03ec7ba8f0501f240c40a280e920a2013c20a8849048608fc15790131fba41344228b9a81d303ec7ba80f900c603a48188145029212cc1e98349109208cc1238de320c1003e818905b028a03ec7ba80630292003c828853f07a65614a8e80f51e0a128c82a836708d241341f082af10910cc622c95c284331034a8e400fa062416c0a28415006e013c10c91b710c203ec7ba806302924f24782951d0302144c007421981f63dd4047903100c605241218247055e404c830821904ce4152007d05d20b6105402780a9006e40c40a28d5f2252003c9be8851209e4134b8d94c101e2110411a825100ed03ee818806302925be4a8f81730a2614fc82d8efd1e0a414401c804f082a05d4735898b02ee3b0482e80cd066203c423793572362003cb8d921d01f64132237c233048e009c21a90608663417482d9055209e11ac269421993ce4132085c4a9209d018e7d1810b0432416c304905d0bf2018c198859508bb26b4221c3a70bed0cc67d1810b043248dc7ba819507ad086608585f91f460f6c6fd814b2a3e3dd410c96d309663c14a8294f920a200bc014804f2062065c02e90491fba0d2c5778ab314de30b4830841726ae1f54c3e4219aa3e08647ba410b82164144259810b20a2110c82d83d31f46018c1ed83492a3a0cc2221c10b20a2547c7ba8fa3032a0d7e2598ec082173e8c6fd804f06be052ca8f8f752da63c1401c9031032a065ca8294f91d824124017802902160d3c3c08ab3084e23b44178417243a29bc830421984323b021afc0632a3a416c20a8fa3009e0f6c198cf050662416a157d031047e0aba198cfa30072050c90090311f46050c0e4835f0235018e7d183db0a2614c429f905b20a2050c027841508863c1401c846f1cd60cc40319128855f0abc7ee4331a0b610540278fa3028617e491b860920ba11cc254845d1d8211642409579209a2144463833088e748dc254820c88bb40c4782803920b61174830971b048e4df2237c53120b614fc8288fa307b611bc91b860909524174760817d032a3dd2237d05b082a3e8c0a18513240511867ee83352919110e29c8dfb081b044ca4643d3883e0aee2519054841b3b047d19031084e37ec05481a1209206544a6850b1eea0424a82905b08863ffc294827700ee0d3c23090512b0a14fc04181471eba083404284ad0cbe10340888b150ce21944376420d80660f4c15d820c88c30ab41218141082a030a221cfa303420d2c82442bf857e24bc918802f151a5942220c1cb04cd0fae25482998356417a148d3b51bf60a4414c88e487d312a482f42afa06237ec11c8243048e3ffc80982af20c10f86027834904af12cc82840fd826e012c11f803b03d605cc0bf8f751cd603f41ee804710863ffc5cc825726ed0f7606c80cd07b10f6e06e80cf07b341541ebc4a91d810f2682f83ab82e60e1e0d58f74870b05dc7ba4383852e19444dd437587060dd481843839362093c6fd81010206041ca2382c1057e4b221bac00920b6051420d80f5005200c40f0824f1e0a1cd4a458211052a1914735837520aa0e0c22c846d08ba189c82e4383a7f20f821bace6b03c20844322948b04ee232a1b3cd2127910ccec12833a86630f0420883dc865b2e6449242f18e76492a036c24f00d90ad6219862913050abe9ef803107d50a7eabd857484f30254559427188622a3443482510caa1f1caac426188664f6a12fc5850089095e125806c83c710bc0049531093a094401981e30cb24ce4a714041a9ea0102111c44b0ffa4b4cb9a856f15d507d64538941244907be4b0896f097646a20efc04b047e0cb45618ce11106) (q (ReplayFast.packedGroup 6 0x13c02f905f00b241540bb905d0bfa01ea02fc05920aa003c7a080091e0a03dc099805f00d2023ca3e81751d8239ac4ef80fa811f01a402f805920aa003c7a080091e0a03dc09980391f462534ae384270966045c828886105222622034c00f1e823dd403481931f4501b6a64818680d33dd402f805920aa003c7a080091e0a03dc099804b034e06a4760904929920ec473584b3084e40c406c905104862b1a02fc05920aa003c7a080091e0a03dc099804b00d201b47ba81a703523b0482483b105a2109c8188c2d01be212408b8ffb081e017c430406d80d205d4735817720ba003c7a080091e0a03dc099811710c2232402c905501b2054402589df1d82038c259905108262bec424904d046610bc013406980b24154007894d001e3d040048f051f46037415480f70266012c08b886110ba067445088712092072416282d1084e3ffc11b9835099e0bba02fc325001e3d040048f05026600e40259031243a01b421380df048646dcab78421209a078c830405980b201a47ba4059818605dc06180fd209a05d473580db011e017c22c8483086603c40a880270466003c7a080091e0a04cc01c81051d825bc406695790a5a2144828885f27da338402c9060820b003c7a08dfb095251f4255905f150e06dc82440fd8186023c0048f05001e3d040ba8e6b02ee41742368a1b20a214b425296f080bf017c82e40db8866036c3d4946924a256dc06140db886615f40a880c39f46003c7a0894d033e0fa2047c08f056a12a4007894c811f417c0078f41056a013e0cf8fa28013013c106800920aa01a60078f410356069c1eb905e8013013c00480e31d8209047ba800f034e3d02004c06904823dd42618009009e0604061861f02fe1dcc735904d092232bc04780d90832552461f8b99009e05fc7358037029a003c7a0804b024e06a4421904904660ec40138427086e2dda061c00f04c101a602781810986413c027802183a601ea004c04f02e6003c7a08f7505323dd4004904d0042416c20d800f1e8204e4289804f00d217e42ae80db11de39ac5cc81a480d33dd4010810b00f50086004904d004210a482883c108664154207804f02e63dd4289817f1cd6023ca0b95488043013c0b98f750012413401e8513001e3d04025818120ba05fc735846d0356417c06183dd206203f4aa181371fba2144423806d0486109a004c04f001e3d0403481731eea002430f8298801337ec0278069085e060482e8173029a003c7a094a1053e4cac1e4817f0a4e008401883cd2ca2169c00a83350fca002414e8077283900860bf842f03025974b3e86c90f564f14af58105074211340104069801e01a4130d05f009e0eac7a0424182e6013a106c1731ee9042e027800f1e82069c7608181021501a60078f41009e05cc7ba8069041a069c1eb420d809e06048274069809e05cc7ba80db1cd6003c7a0905b0a26069c0d48ec12092013c0dc8037001e3d0409c804b0aba0ec446c84a91d6a0abc03441b9883e03a20d2c08f0c42186c82a954720b906660ba8f7481b705fc02740c38836104482d852d20a1013e7d1804f1eea003c0c98f40809f030c82d804f001e3d047d1804b02f6417430481791cd600dc0ce894d209212a42469055084e107c0d240c39f46003c7a080c303324134217804f01b6185c0a78dfb02f224142b481b9100a15e20dcc04f0206003c29785e3123a618c4a641999f46003c7a08199009e036c30e90550c2e106401e8fa30bf2003c7a0804b031a06744a69049091a109c0d2c8ed2061036e03d814f1f46036c82e860b20aa10cc14f804f0afa0694735856909520054325820c834b003c7a08fa3033305e406140db9f46003c7a0817b0187064c7ba404f801e3d047d18041833e417a007c00f0082013c06180db0c6201ea06dc0c30082003c0dc807b009f013c0208fa3001e417c30285ff0c06415482e905b02960982061c04f00823e8c007905f033254547ba406381ba036c82a404f801e417c0208fa3009e416c3018240809f14ac031814b00823e8c007905f055a09043029055086615f481887d50a6a030c2999051009e06943f09061082e091c93841a580823e8c007905f1bf62bbc0d29048855b01047d1814120610906031807a818737ec01c803b08c23c12031c51300823e8c00785f90186415431880dd0a664144027841300c63c1401c813b055a559c034845911aa0902156c041001e030c31885650296417c11996ff0e8e109c148c24320610906ab9953f209a0efcb3e40638186003c02080630c61030e020800f018606e631684e70dc5030e020800f20be37ec311886301860424b7f84a12e3245748df986281b7036c06a80cf202639ac76084dd0521030e0c58041808205cc7ba80c320b606e482a841f001e417c300818102fe4174735846b2ad10106061905b1e0a04fc0dc9055083e003c82f86010082144c2ae88ef173209047ba8175131605dc7358ec12afa4172120d05b1e0a144c82a841f20be1804a7d41b98186416c0dc814903023c1409f818316f639ac1208f7501e20104289903108de01747ee82ad13ba103c21a83f920c10ab6818905b0492093c1288fff084e4184b8d804d01ae108c90841b98482010400781b884bf129482841b99eea417c0dc905c8483074c061905b001e417c0bb8a3920b906e60aa912304bd) (ReplayFast.packedGroup 6 0xb0454681e1029203bc12781d314fe06041338de304fd008602d8021011203bc0e981490012023c06183b105c22fbc2ec809313d60e6c17b82fb05b601a40178101021a57bc07d812d00de17dc3418de3259642644628625181101be0868bef0bb204b49f585f718124b2c3de88c500de13245c78bfd15b501a60a480ef05c2447c9d181e9024603eca829585213230248e2896f124623dc03486830d161fac5db8c3907222b9a034c93f1a72085c3778f8100d2137a049d48d1ef640cc783813301f20caca06948b0472400202dc14900e60bcc0e9808f0762016c53f8a8d0626197c8b9911f28ce0a54147829706aa06040938a1924620b2471a81b480b70524039830105e600840448009011e030c1d882e100b6024c2d580c3291a05b2049cc111776024c819832b291a3c1a049c10501b5016e13b805b034a036c0498105168e30f438f86f300f2258447b98050e922ffc261871701724b4cb768c2307ce015c61941a581c6016e819906d1ef606040c18f071cda2d3c195972f10c2214c02d419f8f2661520b6c2f30762063c14a80e3026502260e981490012023c06183b102e605dc32f808905e601cc0b68199a0da042c074416d82125be40b6975d251505b60bb8175024e5d7416441278e2e014c2d292b882173c3c195903a820b0e5c1c68b8c81d3038c06dc803173d02260a481730cbe05d44c5929d2df20554004808f018604941d88bef01d20d5418e95ef01b627ac06c8f07011240047f18e6d2c7e076c44140db8012074c1e183b10386022c07e810501b602245f0835a820b5784201868081fb58fc1cd8b910722303a074c009011e030c07781d3029205cc32f83c317de17640bb8175131604240aa81250762070c17082171f16522c20780d905f607a411782c301fa58fc16d839b0dee03a207ec3c317de176406d808905b60d6c1cd86f301d330243de866f00de0fcc261827e81b7176456a8ac9238a0e6c61a40d99ba20d244f58f07206602247f1963f1d8a04f411f8ab9017e540a061c14901de0ec41909181237e42dc18d96f9253a0d541258f8b2e4e5ecc118408f81b2030c00f90f107620bd404781770b82008c06d82fb241e04cc51d80e387360e745a340dba1e203bc0a482f5003e036c1298de30d6e426418440db83a60ec400f80d900f6023c2e0802302ee030c87882f5241e036c42c80e881b70ec406c80c321e203bc0e982f5241e007c03d808f02ee04cc2e08023030616ac92b800903860b8407180fd04965c9c16080db0b9a4ac42cd810481b703ecc3e8105196a036c7c0810a820b04147b781ad1d750416082837118120f1c789805d1fe5038e0e983b1003e036403d808f0b82030c87882f5241e4294093816d2266038a0b6c53f0bed049e1d880d9018643c40e982f5241e007c03d808f02ee170401185cd01d103f606190f105ea483c09985c10b56495c17080fd30fa03a207ec0fd196a4ac47c0812682673c1c8198fe300ba3dea093c0fd196a036c085c71d073635042648bfa81fb273407e8ef91faa3dbc933832f072503f607e81059f0e1f5c7bf40fd86e230241e38fe700ba3c4a074c0e901f73e14788903d00ba3fc2074c2f50bb228ea071cbb725624b6a047c2f5018643c486f88152ed60024034824b2e4e08bc0478a3a81b72edc61d838b1665023e90780db011e0e6c60640db8d6e036c6778f13207e3f347f08ffa81b732b406d8f131f9a2ed206dd81f078e0e2c59140d9829204040c097e70245030e8f980c281a70b0496440c3a1e25f6419c408f9dee0ce45db808999be3bea034c77d05bd018e35787ea80bf02e414e92130fba10b4039405989560222021c437008501060f38f78801f003c7a0805f00123e8c1ed80408013016482d800f1e82002428c851b20a20d7c02c905b001e3d04004851b20a21464069805e8013017c0078f4100123b0406681a7033239aa004c05f00c2016482d800f1e82002478280f700c605d40bb8e6b20ba036482a9101095217ec82f406380be018402c905b00123c140078f411eea06ac82f8063030612a482794fa80c7017c73580d901d1017e02c805f00d2413c91b80631d82003c7a081a7070901a6007805920b63d0403490510a360024782808f01ee04cc0258849055e41343af8b1e80d3018c0078068811f018c02c905b001e1054828806989465bc2031c05f00b2416c031905f0c024154034841504bd01a602c905b00be018c82f860120aa12842fd905d0c063e8c00785190bf23d0425284ab20a2151403483fd07ee2c7c33083bf209a12040b6949f07d61c140828f7480d3003c7a080091e0a03dc099875e80c7016482d81b900be01642549055246e413c0bb8f75030639ac03180091e0a003c7a082af1af9018e0078f4100123c14099904d08d20d9a02fc05f001e3d040048f0501ee04cc08b885b10ce5a5202fc05920b6003c7a080091e0a03dc02585190a36414402f95170575017e0078f4100123c1407b8133022e219446c805920b6146c82885190a2637ec03385630faa40c4b8d82430472404c7ff84ad0856268415c8b3680b3013c02c8fa300c617e40078f4100123c140998039009625340c9819d1eea412424684270522480402c8fa3001e3d040619055033e417c4a6841304ad01660e9804f80be417c0078f41070e017c82f800f1e82))))) (q (q (q (ReplayFast.packedGroup 6 0x73417a801f0b8e06e60dc8b08839b01bc00f8c0c837f01bc00f8c0d003e0bd458485c10373429c00741b783622c0a0dac1e1049248c4bb0820e83630e2c00741ab8e0642b20d4c251004d06960908026833f0ccc257419d829e026a0ccc6070ec905be0cd8eae82db0b5407082d682bb098c15186d51139054ea358fd1065e40aa0a4c17b013504ce7a98fbd277e0674246906c825b1c2424b41279a5a2e0c5968c7880ab053c02a8437060a1af4183916d0839043e3718632821b037c06b8e70804b0094574410ba392476c998410784b60e3c2e9815f21ea1f9c1bc88ff0eda258c68c4105923625ac860830b11fe18ea07dc4c321a103be05e81be81d317dc84940518b26014206cc39b180d031e01080fb01d20e54077844509da031c06c8b3c81fb069cc4740e9804203a4a4e83bb0ad6075c4c140ef888a031c03d80ef0d060084c4640fb83ae0ef2077c0fb0ae60084c3d86eb01dd03ee22280c72bee234407e81d701b203ec5a340fd80420ef207dcb752ada2b02074c0210fd61bac1de40c781b2234400f80c701fa1a7c79080fb020a2d9a063d5f709da015c1ca80e900421c2c89a9721003e2d0c5a28b3f16821e8c8cf80c7167103a602b839500421c2c89a95f7003e041c5be80e9018e2d5a083c8d1020b04145a340fd91a22d1c27680fb2bee5c8400f87d501fa04161c6800e81fb2d1c5be89bd13822e045c68ac50e421ef42ec8b5124a6209207dc8d1168e57dcb90801f16862ae45a28b3f071e0572074c01f01d213b45a140e9803e5c845c68b810df615cc01080e90d0603bea3097c5154903a63d385d920d225bc495864d03d6073206dc72b0f31036646895f70f8e13b42b980212e42007c1de81c303ae1bac29b876528c21facbe280c31996130c2a780d9154a2fbc1e185d9098d03661de949d13061d9406c817712ee36e206cd49d077a260c3b2805705525d7406c84a52e3212a4a64818f11ea153206cd49d0e520ef44c197c528c21d9402b80db02ea05fc06c834306b2546429994a681b303644bb82c881b7072c9b680db01d22a1447a817329e20b2475e8f3d034e3dc2074c18f251636a410981b104aa53c41a582c9201e3bfc8158e691e7a3f6c09e828103bd036e06d80d11cbd036e75980d71c8503667ed8eff205601747b8402186ee0082069c0f72315030e3c28cd681770e5402b40b78172049a059c2710cbd02662e4826a8127111c5754041896a0102047c78f0dbd022621d921480af015c1da4069828a158202dc0d1252d014e26081fe8083039415e4033a67a061a010c573060a0bec18387c70042067c3c987830f0a1fac30384f1127a04ac020853d0a8d008603480570f8e0c14183808900661fbc3c283590042298415f916d2b110086004830105f61f1c02b830700b6022403480330fde1e141ac8305072a0084afb801f00a615c40498569011e4c34271409380d20024183830105f60c1402b8395004257dc96a808f845661da029c06905f600243a7818680670224004830706020bec18287c700ae0e5403480212bee23442b9801f0c0e1d6c3f0814f006644ec087822b28ee0f3c8ee40338eae1f1c2b9803306b20c740478b3715e2014a047c27501322cd40c34053863a0c7c02985cb0b320da2019c69f0ae60d1459387df006600bc0f385110b2e2cda044c009060e0c0417d830500ae0e54034802101361facc2a87e32b3a181c3ab8153164e53cc0bd81e700e32bc44be402180b657dc468801f00e21ae42dd84e70fd61f8cace801d05621a0c10b8021154617343f6882512de248c3368c0916562f8c96b8cf480d323443e38573060a0bec18083070012148c03480b700e21ae42dd87eb0ea2181c3ab8a6b02dd01a602b834b244e1f1c2b98523060e0c0417d800900d2026c3f58bcd0ea21d5c3598799097a17dc115859514d61772034c7c70ae6148c183830100b65234afb920f00125454b2685dd031600a405d822b0b7e1bf407d405babee1f1c2b980150c32102202bc009076d008667f805719d1002697a808f0112008443d80ef0396009c1d8805b06a619fc00481d300d205d40bb881501260bcc160822929162fbc1e1941b016613d4a0e85af2b2258fa059c16705b2115428689f906f6241c07e839b15b9024e01083b10cfe21ec07781cb004e0224047806902ee20540ba840f00b60d4c004947d0126522c06c8bee81270ec4004802110f6016c07781cb004e0224047806902ee0664a3e867f102a05d41a981d3012607841a19231052e1a7486d928f07c60b6416440938cfe205402d84651a12017c164816b02ce024c4ce82d30a9601ec8858b6101c641aa049c3530fa208b41ab8c610f2e0dec1ff882c80d3016c1a98787001203bc96482c1299253cc0648731031e3604229809f0b563a7462b8a9d00d203a4099408f8112072c1d8802110f60d4c3c3867f02e6048c08380d3288d02261d8802106a6197c88e8a8d02e61f44069923080df159c0114069821605dca13832b065e3f5202dc321237e4162010c14901de0ec402d802114fe2a3432f9467049e02cc013806906125ecc9184069829203bc0108a8d049e009c20781d314fe519c50c83b10cbe02cc0c0817f064a016c04782c1069201a4a8682c91cea40ec71a90951dae00dc1238863019a46c484640698762008432f80b30586) (ReplayFast.packedGroup 6 0xc169a982a121250bde17b94f685f7168c17bc54b1da2260a17ac6fd0bee29d481e8f851eaa41dc8498e77048604dc06b828308da275c5548851081e22b428f857a833306648844077853a32bc03b8af680cf019c19588390ab2046a019c14f0d79006e00d803283e7006c0f942ef80364c3a16fc01b07450b6e00d84f485b3006c5aa42d780362c8216ac01b16510b4e00d8b608593006c5a842c38036442a160c01b07850afe00d8322857b006c9ff42bb80364f5a093c01b024d0ae600d930c8563006c59842af803649a2156c01b17dd0a8e00d96188543006c164429f8036507214cc01b24150a4e00d916a8523006c8fd427f80362a0213ac01b14f909c600d8a5a84df006c5b8426d80362d0a135c01b1871098600d8c1684bf006c5ce42578036308212ac01b19c5092e00d8cbe8483006c5b3422d803633ca115c01b1a0908a600d8b88844f006c6664215803630f2109c01b19d1083e00d8bc8841b006c56b420b8036172a100c01b163507fe00d8b0e83d3006c66e41e7803630c20f1c01b1975077e00d8ca883af006c65b41d1803632c20ddc01b190906de00d8bb88363006c585419d8036303a096c01b14ad03c606b920680e344bc0c340518cbe0144396870b2e421b8457880710602547497094c902f225f2038c17f00125d22028c2050cbe01440a6964301e223aa028c75d0602197cb9080c700e25d2497186e903620df4059812d00a206743a5809a80a3006c13486e90402082c102817b0b96014463590408363081427584e5073101c63ae865f0aee5c84385829302f25324038419d829a06720a9c1531dd5062e31686bd0c5d042e00d85d90bc2331a07dc18102e6169a06cc71d01f61d0a060d48b28aa248204cc3d1006902264b7897111ee20f4c01860f0d065b32040c1cb044e03c203ec1550375008e2909182803f0964447845f0515006e00d85c705ea47648ce801f0112042c03e80c10afe17e40c580990046074cbf2800f0c5e17340df808101b1062e2e3807d2522171c8ce810b03a6170c21c85650ad2062c03f80eb0e51062e2e185c705ea074472c40c185ea01f40db91d90132074c8ce85c70c6618bc2a785cd0046042cbf280c11606306c5e188b519b503060608c1d178a06c458b407d8b8e5e740db802303ae1884bf397e50b8634cc0c5928b20960644a46967f010601f40ef418b9a66170cbf285c72f3a075c31097e703160634a46897501da00ac150808303bf0ef410a830883af171cbf382f50b86074c3168569209603b40c581d1829e0a820e6c29523d505a638b80b9031a063c0e58009039e017cb4992e3093610b40138205040e53f2078c43501e2009a0b2c14f00e501be14a824f08f247ac0e888810eb21214a22403d8a56044a005c00b2799006e03781df02ca2e440b281e7181605a492887af02ca077c00d807b021600f42e881e282d3059400b81e700f600f40eb8c0a82cb042c03d803d03be079c84f801b0216174404c801f037e35444b781cd02d21ebc0b241cd92561c7404481cd1f021a3c6b993af17d619320f3d76b0b5601ec085803d0ba2077c04c87b70036495c00b81d513da2b745a380e3215d00f6085803d2f060d8201ec04503be006c04c810b00f600f40f381e925022c1a0f4d60303be006c03d810b013209bc4b788f701b21a3ca2685bd002d036606c8b0283cf580c0ef801b021601ec2ec8c0b03c7026408587b7235225bc4958c070132115c56e403dac06077c00d8b9103be0264085807b0bb20e6c0f18f8117621c749bf896f11ee03044e8941f134e15643aa84d1007a273c8d841e3976a077e03d810b01321fe4ad881df03c6079c08984fd008a35444b591712f9e005a0f3c10b013219ec0ef95b108720d8448a816918fd078e0ef95b128e6042c03d8c0b008a27b400b41df8b825f9a06ccc0701b25fb20ebc10b013210fc1f88169075e301c47b856c83ab0e9402b410b85ea075c97a90e1021628ea0dbc5e50b71042e17a92f5161a43840db92f50e1a0754b0195a30b56075c6088bbb008a096c186838b087e042a0ebd47325ea32e48ce947325ea06dc8708099003e0bd403d81df03ce15fc0eb84c9196610fc3fa86f518222c34655825b0dca1c640f141e783be06dc00f919d00f6026417a9473002a4bd465580450f3e1a3c2e088110da2078c6598b95127623a40f690c9190d078e92d8a8c83bf06dc8ce807b01324bd4b0181df008a245464341dfa1c24bd4b0180451822026487081b725ea467403d84c92c060bd40eb8cb32b4616ac21f8b0d02be42a45ec41d78dea18dc345871b172a3044586804512721fdc12d83ac839b2c0c1c58bb0837f302c5da838b160d06de87081bf039a495c28482f521e22e9c0db8bf6839b005c0df92510f5e32aa0dfc645037e4bd400b95b104d906fe2e0979b0b825f9c17a864517f106e650c85768133007c04c8bb7039a06c400f82f51611026600f82f50372026458441b9837e011204cc1cd267e1b4400f9473196a077c0dc81bf24ae075c64e94c321e20bd40af85d3016223fc4b881e301321f4c28483b7151a0e942658c77072a3cba0f1c1cd02be495c00f81d7193a174c0df94c3016223fca398cb521e210fc00f8ca710ee142438e8cbc83bf06e400f81cd05ea06040078b090716197c5db41b9803e073417a81b883af)) (q (ReplayFast.packedGroup 6 0x2a34054834b1d02027a066c48d04f25ce204fcee3291a3bba042c1f1176d01b61588bb680bb3cc40cd81931d5e12347b14007828200ec1948363115621f40fc9399000e540c06780d5009f3ac413c8e5c800709dc054800f0012000c246805d00da3cb47c7813700760ca411f83631156217443e81fd273219147c8804f199e0432027c48d00123aac1a4804f019a05e472a404f860202a40049503081e01cc0a78fb9009e10545498faa80db0174001848d060209dc054800f074e00240a0806d02062a340bc81232ca234242328b6d02f6021404f81c910e221cc5cc88ad02020ca411f836282033abcb4d8e5a813f17e47dd8fb701364ff425187d3011e1522036c05d0006123413b80a9001e00240a0806d065208fc1b188ab10fa07e4008940d021901b60b78f3080bb09dc054800f00122a341a5948d1d0200b40a0805d1dc63bba02ec32906c622ac42e887d020100b67c78f911dce2be4369939880072a3418082ff05e609dc054800f001201748f894c9019200b4014809f29060a9438883ef00da048cb28818d010a04c437193fd02363e3c72a8fa91f6608fc001411b935e046c194823f06c60bac4558b132d9e224208dcf3103263d8a02ed48d069601740a087b11d020d8c455885d10fa04047778b4f1ec504060fc939900225364778405d9dce3d8402e8f8e815302a473380091f3a06640a682791d7606547b7951f207200247ce8135033202a4733800f091a025c0848ebb02fa033c81d8609039221c4461839f02e205e42bf8ef90b6a046c22c832f1b6a3f52054c0091f3a00dc05480d502a206640a6810100120e9c7ce8199026a0d2c0cf8ffc82033e74a8f8101030d05367ce903d1176068c0a6419f809a17e47ce86bb20721824301903b207a12a42518ebb206a065420a8f6f0b2a17dc289812b04ce40fc11d86692ac904061a38ded028e040447a90390c0640f44f088d682a300240a881999e763e741668193091a3dba0a8c00f00123e7406a8135039221c45cc8151050a3f5413b80a91bda0e7c0d0819900f637b40808147068e003c0048f9d01aa05441428fd5049e02a40d4818d00e21774371819f11ae4a620d4d51d1bda051c0bd818b0a7208620ccc65f058257bc0cc81868343052c47a865f058257bc0388199832216ec94541359bda050c9b3813511ea40e20a8d4c101563dbc046814d891a3aea08bc24f039904367918ee681c304fc08b885b119a0f7c20d855e815f08a475540958ade4ce2027cf9d1f7242ac7e0404381ae02ba002c057074e05340e793690352010c1cf81d300120544027800503064b0c15a82a70332332ca7a80950542068405c81be800b074c0278009084e4da43ea8043029a0ad44c1840f086e10bc7e98005206e40fc7b78e67048a1d0410f4005884e043412180e1065604f41b688ab115e21748db800529b103862138edf1e16087c726404383a6010c2a540c39cba393472791af1ccd010e0e980432df21f1c061835880ef07fc56f838d1599010e0e78151008605dc0e98175074e4da403b89830bee0bda03bc14d0cbe5be40bb81d302a205d400487ef018e1eac07092c3130607943c8840f085e4d4c21380771cf24ccc78580d71af9030e2a580c3130506a60a8878919b106862fb86fd18d1065e16c807a82930e7c02b413b82e60522074c1cb039e009a070c433219215d2031c7eb18aa018c0d440c388fa10dc06140958dfa03a200dc5711f6e0c9c2ca80951ce63ee484185f906923b4c2cf81a120d61aec00d90790a7e110a00dcfb9027603742fc841300360d2c801401b822a00e411c88430662006a04acfb702fa3ee409d81150072420c1938891032e06548358ed3012a53240708ab309660b44430842720f2400c11b898881c338ac7dc88911f6e17e4786818710da53240708fed059e11fc177829b276908a6769860d1d9d044611c82ea806314fcac28031022101460288a8c83eb176478a40758d7e25ac1c693a923a242e200fcb0900ea007c0fa41f187220e2c135401f997a007c64185e103c62cecb088bb7131e303200fc1e3073a2cec0f88bb70722007a0f8c47b1819007e3f982590e3e0b9c37b90bf0f4a57944b084f9050e223c44b88f70ede1ef40f8828b1f6a48943a4801f065907d611481f5168e1b6c5db8391001d07d603a8b8b068a08a203ac3a70bda32743e680750452276c5db8391149225648c990e7228e2d1c3f3971516dd01d63e683a70ff601d40fa8015223a197c3ca8147182507d65db838b07220d4a03ac2590e3e0b9c1d385ed193a1bdc03a866106ae2edc0fa81f703e2078c5248961111e225c47b828b244a1d24c0286830d2a5a044928217173255e4159432daaf20cb434a41f5874e01d41ab8bb703ea229c341888b111e5a044498961042e244485f839706a50d5e3e6911d28061fec5bc8015109e31ac1ab81eb15190d5e0fa86832dc25c549c0407580ea451c6064353a28e09aa03ac353176e01d40f143538f9a0e9cbb2923115190d1638e80fe86670e6c9534323871e003a190c5d927250c768b8883b07510b5603d82bb05ce0b5218dc5d10b5e36c2182d7ad09ed05360e9814c85f73e147aa81a71db105360a6805685ef1bf418242f5858601ea0a6c3a70299041e2d78106829b05cc0c0817f2a3a00243b9814d05ee0bec00782f5084d) (q (ReplayFast.packedGroup 6 0x4c0158fab082a357c1fd82390cc248c47c840339b4a4a4c015c4b10b9d008621b81648033012c123867321863ecc0198fb8800f0024796800100060a5472780d5006e35bc14b82ff05e609dc0548e93001e122402083491d1e02340558851173222b443881c9000e078479982390031001e00780a90012000400182971ade0bfc1798489008247c414a8e4f04ee3cb406a8e8f011a02ac428885f005600840038035089e29a2015c0f50206536476e4007801202a47498f2d0002000c14a8e4f01aa09dc14b8d6f05fe0bcc24480411d1e02340558b9910e2072442888ad069200dc003800e804300240548e931e5a000400182951c9e035413b82971ade0bfc179848900823a3c04680ab173221c40e48851115a47c41a48037001e00ac4e98007800e0066423840f00e60d8c1b5832b0ab23b740a78f4e800f091c11c8f57224a3cca001c001049e0e940018d6f009e02a400180191e6608e402680091e5a001c72780d5006e35bc1d28e9300023a3c7e191f10042210c9008b990bf255e422c805500b901863eb869680bb11642fc91f11f863cb474d860b05723d4a02acbed0eb21d4c24f89d311020dfc937402180060e94000800900aa3d34adc8f570042108c7a7402180aa3d3412780330042197c58a40559ade108420c8f571e8e02cc24e402181e63f0c6b7824f061200847a6849f1101013e07283090192036c01590728033000488a83a524621b2ca458325073e002432f834d00063cb40038e4f01aa00dc0548e930032091c1b182eb115e17e45008f49009e0d247e190ab19a63d3a027c0e50966122200cd1151eae015434c8aac80070e9400080a90012000c00c8247009e48c488a834d073e064c02a848d155a1a647c34055a91600540f090d31f8647c47238383224a0b2c548404f8152006411c800927ee02a400c8239074a091c8048001049e002407283092b92013a00cc00901523a4c000805d241e0c941b188b12bce00ac77b800300960e94003824f0336018418480c900aa00647e281631da61d6401b866b1d35018600480cb01ca03cc17591f100ca3a6a02ec00300960e94003800901523a4c000824f001e017445c8abd06121d1c06580f301a6066c0b191f11d36043401b80610392019630587c080c33a4c43988750ce655bc86986551d8d01763828018809f373406d93f68033000c02583a5000e00240548e93001e034c0278fc500320bac0cd8163021a00dc02a95031da602bc21195b921a5006618383a50002093c1d38009064a57bc58a948b255a0e7c816848923e20434578928b00aa05ec31987530031013e183848d0326362406d4003874a001c00480a91d2600041278da5009e0394184800300ba1c1406d405d81ca002490791152bce0c947c8802b03b249fc1b140038472000c88a8f90809f002472a80371b4a00040548fc5009e017412382391f823e440f0948b069a3de4892865f101220b202ec0091caa00dc7e2804f1f663aac046804b000202a400780d31dce01747e08061082610647d58fa907964f7a030c0371086540c5cc83252a9212747d4405d80123ecc72a8eab011a3f1401b800101521a0c21086732256540c428927d064a55e4aa480552bde11647d48abd2089013e0258001049e02a4007800901e656e41848fc1048e034c77380551f7249f4211912a8043103c20f84210832009c7a790d31e8e053c32a8ae4800f0e9413c8001022e001c054800f0042013c0be809702f20174adc802d2afe1dfcbab405d801233ac9cb92310266043474d93f70c160cac088404f801247c2016d5b900dd0086004920f1dee579c02a802b1b6a49d40c2812100f613bc7db400780123cb41d282792716000408b80a9001e00247738b9b01ee462c001c24704723f047c8869924610006054800f0012001c7c7832900023b9c11f8ffa8003002400380a90006018403280011caa2a340bc8279291a47c2000cf8f047e003c19480012979000e54680a90012001c7c7823f001e0ca401d8003074e0e941cf82ad00420a1472a827906923aac0169503017e09b43918b46805b04f4749948d1dcd00861cf800f074a3e3c11f8329072a08344bd8ab9159209740168f9100424e640ee868310fa1ef48c288ab12da0d8c1b288e9028a3a12016c725074a08fc00783290076085c1a584f31d26225ca81896f01964d3c2e6848880433f047c7823f001e0ca47c8802d2732077443e866911563eac1b183651d2649f4299951c800f02a402e823f001e0ca40a08003074e00241d2839f151a0d8c15688ab10ba0084065806101ba035406780070912013c8f881631d1e05e4670810c809f12342549150800f050411f832906c622a443c839505c20d2c003827d009e076c52682211f6a44c432040218152050411f800f06520d8c455887d115221e445783a500760e5400482eb0bb2000404f834b02020d248db840f023603ac92181db03f6088432286610d12490412991e700424eda075c0eb073e042404b817d25aa05c422581312a3e545429585a0826317e41d380092192026a08dce451cee39740ca81db03f63944110951f0d1224cc20a8e7282030d1c072848d04f22bd42ee81871cee34a40a388d6813f02a404f848d04f2393c0c98e50813f00248f8816302f23fec086400190fa2e641948285000202aa02ec05d001e) (ReplayFast.packedGroup 6 0x28c04e40cb862648ca064d0c50bde05ac3c6405184c64e940b693368037098c00d402d80a200b2063c73b05a90306060802c817f24b401640b5836a00b2059c0c7005902be355802c81571cec22440a98e763cfa052c8eb0059028655b802c813f1cecadb40998e764c9a046c73b18e9021639d8b2e80eb1cec4e240738cea00b2038c4fb005901bebb0802c80db590c01640698e765262033c97700590196351802c80c31a84016405d8e5600b202cc72700590156382802c809f1d94016404d880a1522023c313205900fe1cd8104807310fc392882312d645c42c487750ee206aa016c00f007261b40eb8047071e0e34016815f00f62ed458385d3009a00fc97395f91949013601685d303ae16bc1c092f9194a2d8cbfb984e808f00e48a38c0a807332e401681d70072302c020c90f007b004c03d4039805a177c0eb898f259a46fc5da8b072c222d8a019c70f04060c12016c02d008a075c2838a19176a5cf4605803928ee00fc37f8033074e0e9465c89cb16c500e60eb85e30be201ec4148cb880675cf46058a19176a141ca3b803f2e26075c37f838d061a1e9401987d3105500ce1998cb8805b0114009807b03ae00b45da986b197220a4b9e8c0a805b32044c7833718160c4c2eb81d719720e6c3df8821151a25bc4b581eb125620ec7d78b07264a266465292610df2193cc3781f280570e6c03a4029800e0ef2012c2dd01f63e9a010c30d06e500661d282f30032057200dc16d02b900660ba83b880275ee400097c28023003c005c07b27e6065c1c78b4a800f000402b4003810a01b2000c00700062acc13c848d00020d2c12780a9001e002400580111b4a37346c48ed51a5238ac0a0804d0472006c254803701aa3564710951d0c1a107c289912880230024000824f0006001c246827915660b141a3800b069e02840728011002a15dc19e83350a8204aca7c801300b22b8caed4013a13a043c2c540118012000c0668006801700a407288b3029622f4a82964d0dba00f403840078002000c1a5824f0152003c0048349000e002c00888b3068e23d419e80130212547c9e884b88027000c000824f11660064af78013005e541425c40198002002414a8186802302a4004801100060d2c7c88239001e0d24003800b00323efc0d78f6100423b8c77340219f7205141a4951d028e05e4289817b1f8a39547de8fbb006e23c40348fb304ce3f0200dc32b2e5d006600180a900120d2c7c88239001e3b8c00c8ee68023002400780a9000600041a58349000e002c1d380cf032a068c0108039022a0cac0088ee3215608e492185f5201204241cf8347069e00940b8972d00362cd405a40258b2a16740c88aef0ca62e6a00dd28b0bee29bc29c87808023033c7bf80a90002000c1a590030472423c007832b022a00e40a0824f0012197ca06950305d60d8c008840f003622a425180f310f241e4013822102560fd45d54021800e068c0548009001e000c1a58349001600940108f0d0032423a012c009001e02a4001834b0692001c00582391de200642fa4021800e068c0ca80cf01520024007800306960d2400580211dbe3c441cf8003021202a40a08001049e197c01281c90c1217147878595251605c4af7821104d202942538c56804b21cc43a88ad29de0dacaea8f090faa3c4c24e830127a9008600381a3032a02a40a08009001e000c000834b0692002c127814700423e140bc817b1cee4fa47dd818b11e21aa413390888043000c00cc14729f20862005c7ff0ffa36946e68141019e06540d182391b1238fc08481712a3e025c7158d291dc600dc6ac951d02f614fc71a8e150c125cc2003c3a5001200047558d3f000e0064054800306963ac411c81410692093c007800b11ea22cc0098e7b1d9e3b2401c832b26c9002e0048eab1a7e006411c81410692093c7698ee31cf6051c0108e45006e009407995b90612009c0058edb0e76103c764866900c100967698eab06923b3c057841f240100860048d3f005a0614012863300f500667e2802d19d5004e29993d10aee00bcaf740078152002475581410692000c000824f001e09dc17f82951f8a39141a58eb10472001c76488bd1da6002c73d832b00ce2b0a005cd3f2a3a14ec10c400781520004001834b1d6208e414a8e4500123f1418082771d56050400780071cf60cac9e988ab06922b0c1b6841708221f5476d93d51d8d001e00082951c8a00dc0048fc504ee02a475581411a7e0d2400188f5028e0d2c7698eb1082a08e401092011db6099c05740038002093c054800f00123a4c001827705e60bfc14a8297051e001c02584890026066c00c804100163f148f8816321a600dc123802b03c248c4069810d020600cc76484172256540c3eb83252ca23b4a019c677014a0262015c247006e012c74993f701a604340108ec900563b4c21195ae8057053c8b64021806e2e1ca8088512d15006669f848d2815002e00380130336002400182ff05e61224000828f052e0a5413b80a91d26003c0208fc523e2058c00c93f70472034c086802100563b4c7648239006e012c20a851b008e211c005401983c20d344d89125073e2a42009c00900060bfc1798489000e000414b829504ee02a4749824f001e369472a8041006e3f14755808d01562144460885f10d6333c77380191f8200847dc80330252)))) (q (q (ReplayFast.packedGroup 6 0xc846807b032e2d2c0d9802b073618fc57980b70015000e010845d06a200dc2e681470012109c0e1802f00f6003c005800300a2010c0ea801e80a307540e440438f6e5df4acc896d09861d0447487d901d62a3453f80328007003c03d800300ee06b415f8114806f00840288037000a0194021809a80cb1174228807b002e132484382f1095256540328175148100de028807b002e132401085130bde00dc84380ed00d202ac25184a9013241d484a907b211a01cc9df8ebf0212025c0a4817080e705d40bf8f831e1e03e4070405180f6005c26486f50042173401481c3039e002421380510a265d7401b81ab210e38c473a8613094612a403a808d01ae243483d8ed7212a41d4122873d08c62c7c47d88d3055609eca2d40518052002421381cf00f6005c2648021000a117422895970086421c73a908d1ea612a404f807502723b5c2079095048a016a021c021038601ec00b85cd035d00de2e685ef002e01ec2d985ad024e530cbbe896f11ee5134793868326b60952010c07b00a201cc73b8021212600dc00b84c908da422483b8085011a10b403f81cf0e523eea01bc03700e6008484980511cee116401481cb001205cc007842700860a0c428885f01064dc49e14083805e5d7414f4037804201cc71f805100f65b1c01b808300ae31bc7dd88f50311020e849802f0012109c8498e77053e0a0c0074037a12639dc03d8017099211b48449077031a073c046402180a201cc73b803700f616ac0418005211e025422c80870366065c7c2871d0de607d40f78c8311ee046c2a8855530061d24529824500410256041807300a2021c03d8017099242241788005211e02540e78009030202a403a8a9e812b3e147df805718de06540978ed9074a039c57a4083810e01ec02880730106082c05080950052072c00495f118d1028622c8e77211e021c7c2809521120c9c06d81811e2102567c284590a2638fc2409077110a41f425280cf05f6000429d82191489021e0bb8028810716ac2df801702221bd402880731cee00dc71e8e3900f6001484781b3032e1c740f781f511ee0244641944d300a47f42a88555048a294c14180f080e700a403d85d70bb201ccbae814e80e7040403d4051805201ec02885d3030605d4b63804480a300a4004817502fe109c0078f851e22138481e402181ae0d0200cc125003200bc00b85ab00a20e94009807b054203740e682d70482176401090c9034e53d40dd87970f161efc4a8821706b1014609280190b5601440e9818d199247a4a644051803200bc00b80730b5601ec15080dd039a0b5c2ec839b00a2090486294f50376020c19f87bf01f901462d5807b005e07342ec801701ba0a84179941500a207440dc821712de248c49f90c50d06098ca7a89c901421e0c3c5871119de00143f4401980e600640aa80208107045c12081b7033a27bc0dd4021805e01cc01080130541008600b85ab0026432403d80dd039a042c16b8241004206da017c0730b5609dc22c80b925f24b340178087010608cc17e805f232a081c1248269012a048c0c8818f21c605c486496f9001e109c061804301ae214442a885f11460bb4a6293dd2965025638b80b925c64e1424d402f817216ac04a802f023a047c0c881030319047e38b80b9039e002401392e307ce126a08ec1cb023900be04a802f017201cc2d588410422002402f811d823a064204ac0070e2e02e403985ab25c602541f2884080e7004c03985ab054202de05c871706de06d4090811f00be02dc1028027039e00a20dac717017259940c881cb039e0024013969325c61692039c0130cbe076403d85ab023e4324228854b036a04ec0e1817f01f65b1c28680090b9a088c0398017035f06bc16984c92c8a56620ecc4510b56432400281d7804a051a069d2f501a5073697a82f483934bd478041bfa5ea116a09dd2f5027506e697a82de836b4bd43f841b3a5ea420204dd2f5013506be97a82c2824f4bd409341ada5ea0ab20d5d2f5052106a697a8c1883474bd45df41a1a5ea30ea0cfd2f51845066e97a8a0283334bd44ff4193a5ea08520c5d2f51665061697a8b1c82f74bd45884179a5ea268a0b7d2f5186505b697a8bba82cb4bd46554163a5ea2c320a8d2f51821053e97a8c86829b4bd4659414ba5ea2da20a3d2f5000a026a066c7c70199051650c81b9027a440a066c3a5019905061018317067504f63e3865f023e2a84002812f19e2032a064c7fd0f8e1eac283881f1a1e2bbc18f80c8826f16cc94f92f0826b0b0416d85af053e06741c581b680ef06ec03b8391071e2e4a002c005005103ae15180eb03bd04ce97a82ad001d042e009810a8263487c9a4412b8f56619a07ac0bd01e904a623381e88237130c8478327030606040bb8e771e22036c7c24117a5ea092a058c2a1016104563db85d50aa661644b6897111d220f43ec8057005200040e184270e821852088d75d0051043e200935b0ae9043673982811fd90416374826904ca06ca080c5d3008903de15d82e7053d034e14c80d281eb111c2128f2881e74c8c0274065a77e4dc475f406180ca018401340eb8f3a2ef2072c98d100d03762d9807a81b704fc1b340cba85a0e9406540d58f3a1e8412f40d3845a174c10940cfa0de06b476c40cd902e1c4475682f307660d7499b40a384c6028204ec35509ae) (q (ReplayFast.packedGroup 6 0x4b2c0b3813b02d649b400684c3094e122c3778f810dda1eac0298b152d6d00360aa8025038605d407a81bc801700f405d8fd712de23dca2680170b7e0be40018009000a248c2ec801d0e3a002c24587450362489417480250396073c352801f044e0034130401f800600f405d8009000a3f5c4b788f7289a005c2df85d9001600940e581cf0d4a11440e1871d0e8a06c4912897110de007c12081d10e7224cc06c851b01dd00962fc809a803f000c0e581cf004a0b7403192cb02ea0432005c009000a00f42fc80031f023ae435880e9013500260a480030f8a00f405d8fd712d643044b788970bb2007438e80270016111cbad80090d8e1bc437b802b03d2080410787ab1d72205c97c80b9005e498c074826f02aa061ca46801f05c21cfc8ca92e118a61ba4134808f0a9e01342ed401fa73a02f48f8400980165d6c01e80bb1fae25bc47b801d0e3a00c426180330e8a0b8400f8009040202e438b91952dda04148054009803e1c7401e80bb1fae25bc47b80330e8a00c4261800b2eb6116401385131246176400e800304ee002491282e904de003412a869b1a7a10043538339018a0692006c25b126624fcb8883c52a7e233c469884d1112003410e401f8e3a00f405d8fd712de23dc019874505c200c4261800b2eb6111c013896b2182248c2ec801d00064d6c12a8933127e0fcc10b801f04020024912801504de619c39c84b70a62011a00fc9330c6e116428992f9017200bc8ca826f25c21ba4bf5808f078a044ca9f801f119e056c4264033807a00c426784d10986002cbad802701763f5c4b8883d12d643044b788970bb2007438e80030d061d049ad82550c6e1a1434681e902565adc2a7803304024be4017927b04de007cc118610806707ac13f827508b2223c2ec87f304b600241448a7f006602442d580ad0c2221440e2884680630074005975b007a02ec7eb8971107a25bc47b85d90bf21c74001874909160b84341935b04aa119c0f4812b0a9e185430781c3005e519407b402b8dee1bc436380030f8a0054015820124f607a2015d4212846155a005c003007a02ec7eb896f11ee005ca268683099217642fc801d00160a84629854f26b604ac09482548017005c01e80bb1fae25bc47b944d0e3a601412282e10992144c4b8886f11ba176400187d52eba431486485ef02aa16ac0be800b08e2314c19088e10846050c9be4027807a02ec7eb896f11ee007438e800304ae5d6c00b944d300a0b84bae8c510766032415e40238736067200ec149003a0674009807b007e008c2d6801680470e6c0af85df061621bc0058fd712d6430484f803f005e16ac4b793510bf2052400e857f0e3a04b409a829f151a29fc37b84e90ef21db418783110b22058445480230916292c261803303bd008e550865f002a0c9400187c70faa1a0c8968005021e0744065868d10c614c41b28de6803b177c18180170006009c9a7896b1076008c0a48041003a01ec2d7984f00f2301c09e8b90803b001400e40238bbe0c0c00b8023009201ea011c003008205243e285df004e4d3c4b5883b22e225bc47b8897073a0aa418180170de61c742d782c700f25e443b58e2d0e1e3ae45c882090cbe2a84044927b028203a456e802305ce48944888c090196123c1188a590d0619a400086e700623e4a013c5df0606005c00180270f7a47144b5802b02924be41d280410086012403d831b1c5a1c3c75c803704122a84074808b077101262f492ba8087177c1818017000a010c03d801d83a6137400e4043800601042ef831b063a38b409e8be0806f177c1818017004e47144b5883b00564be40a491710006478c5f083a900f500ae0208149168d009e2ef8303002e000c0a487c7008230245a383a5045e42643998407023202740534021805e005a005c04b00920702004c20f0816095a001c013000616ac01085cd00f60524015800b00121bcc072898d12b24284013871d11f207d41398899183e17bc64140278b561bcc0728963107a25648c985cd004e005c26491e10c1e00dc02240278b5616fc022858d0d9a05441ea816c8013000c0a480210b9a01ec02185ab022e002400b9029004d00262d5819d007e002200fc03f04de1d8c107400b800600ac0a485ab0042173403d800b003e005c37a805701ca009c028897080af16ac2e6807b12c6014641e86130087070c01440378bde06ca015c65f030200a2013c11704e65df4135401f8b5601ec01481c30302184c32f801f0b7e16ac48589091076428428b8fd7008a057c0c9401f801e0dc400f400b8292000c03d84c90016005a00fc5ab033a01ec28b895921422f840a892f901c63f5a005c5ab00f600a402b8181072a197c004815f033a145c4ac90a11fae0542004c5bf0089000e0a48021000617bc01b800b00120a7c0ea802900ae031c4734009801e00a40018513006e116403d81cb039e0024213801f210e03cc26784d12be2423401382351bc641d4442907a804f09441268fef200a056481d401f8012109c0e781cb1c6a000c01b802109b6128c25494d7004e41ec1a48ed7211a08cc0688415003e3e0c520853904323c3c356903a803f0024213817502e639d4787813f00b5002e22380b90e2e1264017816912ca136c2538e351b52024c18a83ed0ade0a3408e954f040e017a001c03700421734002845d06a2) (ReplayFast.packedGroup 5 0x140db8001000e2a3432f802d062615dc01481d501f602d47cd4005800202cc000807b022e1764003800b064a5cf405d800512de25b44b5892b11d24304a25826b01aa0034604974503ce015405f868303da0444130400d8002512c13b832500b21f4403780c103ce07dc9ac8ff10d0601ac027400b800606c408b807b259a002c16485d9000a25c441e800100e201ec02e806d098600a408881c30c260b4c30a400b8002028a004cc1f16322cec5b74005822e4714410934f26fe08ac3df82ae800702cc000c001000a045a000c003002601ec2d78001001200142e98149037e052cb998150800700240a4804500160514001400b800a0024099400182920024002813300160004006801300f60524004800502c60544083865c80170e9400193b90cbe000c1d981cb039e003400a817f02e6002c3a69867044a1e4a005c985092a002a006c1310005002e53f8319006a078419d40098016002401e400b800a000c0068013151a2a840f5800b30861a0c34296c5021e0532006c00d029200140b68151126a052a006c00500060bcc06683a528ca006c0ae834302fe060c0a9816c80170014001927b02c900262d98020800b002c38e803d003a0034002801f000617e422585bf0012006441480ff03ae2b2a00cc0090e3a00f400e800d000a000c2fc801923a625ac41d801f089616fc17c8add217e075c5c8401f8176007a00cc2f9180200641cd801e8033300407f8afc801b005c05d8025007a132400485b30e3a00640068009007a24e449b883b214249843b49154804b00f42648009003a1bcc0018395000a17647eb848b12d61a0c41d92610f3644b200ec01d008a00941ca803d1fae25ac41d800900062864bad80c9002e3ce493040258016002401e975b002e16cc38e85d903de5d7447b800d910e0eea005c01d0089002600e80450012001401e80bb1fae25c441e85d90e3a002c00f8017099200342fc86150c1e070c2d5809a803f17e42df802f25a6026c261801983860c82006c00b0012001401e80bb1fae25c4437883d12de23dc2ec80030992513434196b9285e5c74228800d0386184c2d5801900fa169a006c00b00060024002803d01763f5c4b788f7289a1a0cb5c971d285e1c74c02824505c2108c26486f504e209dc3fe896b2182225c46e85d90bf21f5404d83bb0b5611c419081c5038e1364421921105521f1c0448b6b036e00341a59521057a0a4c3b1825d2fd6055c0ad8195087a20cc15b821b03a100361c4829d299205f4741400b8006002400292d10006002401e85f9000a11443fe80bb1fae25c4437896f11ee1764a2680170b7e002cb5c942f28ee))) (q (ReplayFast.packedGroup 3 0x5d740d1400d830a5d740bd400980520524002807b00120c8c0054009800a0c8c00081d504ee00a40a481cf0396070c002800700ce005c37f807b0b6601740018b47001a02ec614803919a225c4004883d2eba0044308400d8002109c17182e50b6606840cd819925e204dc4af896309861314474883d009e02bc308868300c205bc2ad8c091ace540c31c400b8ba6175c2ec819f2eba06a2002c0010166052408b8023001a002c00280d3022e01ec18581e311fe06740db815f250200fc058802f036100360028044801700140228001022e263c03d800503aa0b240698007061623fc0ce815f00ce02c2002c11108a2) (q (ReplayFast.packedGroup 2 0x131402780af0d06018458198431af600ec11e895912c6428441e86110022062c0bc855b239500468e28b04801f16cc09b861315ce062c4858909073620ec85092610ed22082006c0010386001c052806d09860204309895b01c9002e0008149000e01742e985d70bb2002c007838d001a029403680450102) (ReplayFast.packedGroup 1 0xa40e980010006001c002807b00ba019c00b85b30dfe00a40e181cb039e052421380090016003400784c301be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37237 : (runProg 6 (evenMask 217) (s37237,get4 s37237 0) p37237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h78 h91 h92 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3158,(R (R Z7604 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z895,Z4418,Z895,Z895⟩,⟨(R u103 Z1797 103),(R (R Z5542 u42 42) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2459,(R (R Z6600 u64 64) u128 128),Z2459,Z2459⟩⟩,⟨⟨(R u68 Z170 68),Z3493,Z7834,(R u68 Z170 68)⟩,⟨Z1088,Z4643,Z1088,Z1088⟩,⟨Z1961,(R (R Z5757 u42 42) u106 106),Z1961,Z1961⟩,⟨Z2665,Z6905,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),Z3741,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1223 96),(R (R Z5150 u42 42) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2100 57),Z5864,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2762 53),(R Z7134 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z691 78),Z4142,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1495 u94 94),Z5305,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2296,Z6274,Z2296,Z2296⟩,⟨(R u121 Z2932 121),Z7392,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),(R (R Z7681 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z941 u27 27),Z4502,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1837 4),Z5564,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2489,(R (R Z6672 u64 64) u128 128),Z2489,Z2489⟩⟩,⟨⟨(R u65 Z214 65),Z3548,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,Z4688,Z1125,Z1125⟩,⟨(R u103 Z2007 103),(R (R Z5773 u42 42) u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2698,Z6937,Z2698,Z2698⟩⟩,⟨⟨(R u78 Z478 78),Z3787,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1279 121),Z5176,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6010,Z2210,Z2210⟩,⟨(R u53 Z2817 53),Z7190,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z713 15),Z4186,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1581 96),(R (R Z5353 u42 42) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2342,Z6342,Z2342,Z2342⟩,⟨(R u57 Z2950 57),(R Z7450 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3341,(R Z7733 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4566 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1888 53),(R (R Z5664 u42 42) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u15 Z295 15),Z3620,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1161,Z5066,Z1161,Z1161⟩,⟨(R u103 Z2029 103),Z5789,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2718,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z563 4),Z3832,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),Z5203,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨Z2878,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z731 15),Z4247,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u1 Z1663 1),Z5390,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2384 78),Z6418,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 Z3026 121),(R (R Z7488 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3417,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R (R Z4586 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1929,Z5691,Z1929,Z1929⟩,⟨Z2613,Z6826,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z361 68),Z3690,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,Z5107,Z1182,Z1182⟩,⟨(R u103 Z2060 103),Z5829,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2745 117),Z7068,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,⟨Z1410,(R (R Z5272 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2267,Z6206,Z2267,Z2267⟩,⟨Z2908,(R (R Z7306 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z840 65),Z4298,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),Z5409,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u15 Z2420 15),(R Z6506 u92 92),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3092,Z7537,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3180 u64 64),(R (R Z7632 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z905,(R (R Z4474 u42 42) u106 106),Z905,Z905⟩,⟨Z1805,(R (R Z5546 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2467,Z6630,Z2467,Z2467⟩⟩,⟨⟨(R u68 Z174 68),Z3505,(R (R Z7841 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1099,Z4656,Z1099,Z1099⟩,⟨Z1965,(R (R Z5761 u42 42) u106 106),Z1965,Z1965⟩,⟨Z2669,Z6910,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z424 65),Z3758,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1231,(R (R Z5154 u42 42) u106 106),Z1231,Z1231⟩,⟨(R u121 Z2123 121),Z5869,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2782 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4152 u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1499,Z5310,Z1499,Z1499⟩,⟨Z2316,(R (R Z6292 u64 64) u128 128),Z2316,Z2316⟩,⟨(R u121 Z2936 121),(R Z7400 u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3259 u128 128),(R (R Z7688 u92 92) u94 94),(R u65 Z28 65)⟩,⟨(R u91 Z954 91),Z4510,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1853 68),Z5569,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2498,(R (R Z6686 u64 64) u128 128),Z2498,Z2498⟩⟩,⟨⟨Z228,Z3581,Z228,Z228⟩,⟨Z1129,Z4702,Z1129,Z1129⟩,⟨(R u103 Z2012 103),(R (R Z5777 u42 42) u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2703,Z6943,Z2703,Z2703⟩⟩,⟨⟨(R Z517 u27 27),Z3801,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1299,Z5183,Z1299,Z1299⟩,⟨Z2217,(R (R Z6028 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u117 Z2834 117),Z7198,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z717 15),Z4198,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1588 96),Z5361,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2347,Z6354,Z2347,Z2347⟩,⟨(R u121 Z2973 121),(R (R Z7467 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3355,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4573 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R (R Z5668 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2576,Z6736,Z2576,Z2576⟩⟩,⟨⟨(R Z328 u79 79),Z3637,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1165,Z5074,Z1165,Z1165⟩,⟨Z2044,Z5801,Z2044,Z2044⟩,⟨(R u53 Z2728 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3854,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1381 91),Z5227,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2239,(R Z6126 u92 92),Z2239,Z2239⟩,⟨(R Z2883 u64 64),(R (R Z7277 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4258,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1680,Z5395,Z1680,Z1680⟩,⟨(R u78 Z2394 78),Z6442,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 Z3036 121),Z7510,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3424,Z7789,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z4604,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z5695,Z1937,Z1937⟩,⟨Z2623,(R Z6844 u94 94),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z371 68),Z3706,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1195,Z5113,Z1195,Z1195⟩,⟨(R u103 Z2065 103),Z5837,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2750 117),Z7086,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3881,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1418 u27 27),(R (R Z5276 u42 42) u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2275,Z6222,Z2275,Z2275⟩,⟨(R u57 Z2914 57),Z7340,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z859,Z4310,Z859,Z859⟩,⟨(R Z1760 u106 106),Z5413,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u103 Z2432 103),(R Z6526 u92 92),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3102 u92 92),(R (R Z7556 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3205 u128 128),(R Z7650 u94 94),(R u1 Z15 1)⟩,⟨Z914,Z4482,Z914,Z914⟩,⟨(R u4 Z1822 4),(R (R Z5550 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2477 u64 64),Z6646,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z3534,(R (R Z7848 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1105,Z4672,Z1105,Z1105⟩,⟨Z1970,(R (R Z5765 u42 42) u106 106),Z1970,Z1970⟩,⟨Z2680,Z6917,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z431 65),Z3763,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),Z5164,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),Z5970,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2786 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4162,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1518,(R (R Z5330 u42 42) u106 106),Z1518,Z1518⟩,⟨Z2321,(R Z6306 u92 92),Z2321,Z2321⟩,⟨(R u121 Z2941 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u65 Z32 65)⟩,⟨Z966,(R (R Z4557 u42 42) u106 106),Z966,Z966⟩,⟨(R u68 Z1860 68),Z5575,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2505 u128 128),(R (R Z6697 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u78 Z262 78),Z3586,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1151,Z4720,Z1151,Z1151⟩,⟨(R u103 Z2020 103),(R (R Z5781 u42 42) u106 106),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2707,(R (R Z6970 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨Z546,Z3808,Z546,Z546⟩,⟨Z1310,Z5190,Z1310,Z1310⟩,⟨Z2222,Z6050,Z2222,Z2222⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7214 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4216 u42 42) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1640 96),(R (R Z5376 u42 42) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2356,Z6374,Z2356,Z2356⟩,⟨(R u121 Z2979 121),Z7476,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3375,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4578 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5676,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2599,(R (R Z6778 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨(R u4 Z340 4),Z3645,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,Z5081,Z1172,Z1172⟩,⟨Z2050,Z5814,Z2050,Z2050⟩,⟨(R u117 Z2737 117),Z7027,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3861,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1387 91),Z5233,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2247,Z6150,Z2247,Z2247⟩,⟨Z2892,Z7287,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4276 u42 42) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1698 65),Z5401,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2404,(R Z6454 u94 94),Z2404,Z2404⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7518 u92 92),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3470,(R (R Z7796 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z4624,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1946,Z5700,Z1946,Z1946⟩,⟨Z2645,(R (R Z6873 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z378 68),Z3727,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1208 u32 32),Z5130,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2070,Z5848,Z2070,Z2070⟩,⟨(R u53 Z2754 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z651 u79 79),Z3885,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1450,Z5290,Z1450,Z1450⟩,⟨Z2287,Z6234,Z2287,Z2287⟩,⟨(R u57 Z2921 57),(R Z7358 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z875,(R (R Z4384 u42 42) u106 106),Z875,Z875⟩,⟨(R Z1764 u106 106),(R (R Z5522 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2439,(R Z6546 u94 94),Z2439,Z2439⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7565 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,(R (R Z7666 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z924,Z4491,Z924,Z924⟩,⟨(R u4 Z1831 4),Z5558,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2482,Z6658,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z207 65),Z3543,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,Z4679,Z1118,Z1118⟩,⟨Z1974,(R (R Z5769 u42 42) u106 106),Z1974,Z1974⟩,⟨Z2693,(R (R Z6931 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R Z464 u42 42),Z3780,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1271 121),Z5169,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z5986 u92 92),Z2196,Z2196⟩,⟨Z2806,Z7179,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z709 15),Z4174,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1568,Z5334,Z1568,Z1568⟩,⟨Z2330,Z6326,Z2330,Z2330⟩,⟨(R u121 Z2945 121),(R (R Z7434 u92 92) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3327,(R (R (R Z7726 u64 64) u92 92) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4561 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,Z5584,Z1865,Z1865⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6705 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z274 78),Z3595,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1156,Z5057,Z1156,Z1156⟩,⟨(R u103 Z2025 103),(R (R Z5785 u42 42) u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2714,(R Z6987 u92 92),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z555 4),Z3827,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5196,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2228,Z6082,Z2228,Z2228⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7243 u92 92),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z725 15),Z4240,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5380 u42 42) u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2377,(R (R Z6398 u64 64) u128 128),Z2377,Z2377⟩,⟨(R u57 Z3001 57),(R (R Z7482 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3382,(R Z7760 u94 94),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R (R Z4582 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,Z5686,Z1924,Z1924⟩,⟨Z2608,Z6800,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z347 4),Z3663,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,Z5087,Z1178,Z1178⟩,⟨Z2056,Z5822,Z2056,Z2056⟩,⟨(R u117 Z2741 117),(R (R Z7035 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z612 15),Z3873,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z5268 u42 42) u106 106),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2259,(R (R Z6168 u64 64) u128 128),Z2259,Z2259⟩,⟨Z2901,(R Z7296 u92 92),Z2901,Z2901⟩⟩,⟨⟨Z811,Z4290,Z811,Z811⟩,⟨Z1718,Z5405,Z1718,Z1718⟩,⟨(R u15 Z2411 15),(R (R Z6490 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3073 u64 64),(R Z7523 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3483,(R (R Z7826 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1077,Z4636,Z1077,Z1077⟩,⟨Z1954,Z5707,Z1954,Z1954⟩,⟨Z2659,(R (R Z6883 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z3733,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1216 96),Z5136,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2076,Z5858,Z2076,Z2076⟩,⟨(R u53 Z2758 53),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4126,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1472,Z5295,Z1472,Z1472⟩,⟨(R Z2292 u106 106),(R Z6254 u94 94),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2928 57),Z7367,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z885,Z4402,Z885,Z885⟩,⟨(R Z1788 u39 39),Z5528,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2454,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2454,Z2454⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3175,(R (R Z7626 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z899,Z4419,Z899,Z899⟩,⟨Z1799,(R (R Z5543 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2461,Z6602,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z171 68),Z3495,(R (R Z7836 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1090,Z4644,Z1090,Z1090⟩,⟨Z1962,(R (R Z5758 u42 42) u106 106),Z1962,Z1962⟩,⟨Z2666,(R Z6906 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),Z3743,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R (R Z5151 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u57 Z2102 57),Z5865,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2763 53),(R Z7135 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z693 78),Z4144,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1496 u94 94),Z5306,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2297,Z6282,Z2297,Z2297⟩,⟨(R u121 Z2933 121),(R (R Z7394 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),(R (R Z7684 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z942 u27 27),Z4504,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1838 4),Z5565,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2491,Z6674,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z218 65),Z3550,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1126 u94 94),Z4690,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2008 103),(R (R Z5774 u42 42) u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2699,Z6940,Z2699,Z2699⟩⟩,⟨⟨(R Z490 u106 106),Z3789,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1280 121),Z5179,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6018,Z2212,Z2212⟩,⟨(R u53 Z2819 53),(R Z7191 u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z714 15),Z4187,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1583 96),Z5355,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2344,(R (R Z6346 u64 64) u128 128),Z2344,Z2344⟩,⟨(R u57 Z2951 57),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3351,(R Z7736 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4568 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1891 53),(R (R Z5665 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6721 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z304 u39 39),Z3621,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1162,Z5069,Z1162,Z1162⟩,⟨Z2030,Z5793,Z2030,Z2030⟩,⟨(R u53 Z2721 53),Z7006,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3833,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5206,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2236,Z6110,Z2236,Z2236⟩,⟨(R Z2880 u64 64),Z7262,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z758,Z4248,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5391,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2388,Z6422,Z2388,Z2388⟩,⟨(R u121 Z3027 121),(R (R Z7500 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3418,(R (R Z7775 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R (R Z4587 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,Z5692,Z1931,Z1931⟩,⟨Z2618,Z6827,Z2618,Z2618⟩⟩,⟨⟨(R u68 Z365 68),Z3691,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1183,Z5108,Z1183,Z1183⟩,⟨(R u103 Z2061 103),Z5830,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2747 117),(R Z7071 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z619,Z3878,Z619,Z619⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5273 u42 42) u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2268 u42 42),Z6210,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z2909 u128 128),(R (R Z7319 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4300,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,Z5410,Z1741,Z1741⟩,⟨Z2428,(R Z6510 u92 92),Z2428,Z2428⟩,⟨(R Z3099 u128 128),(R (R Z7538 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3181 u64 64),(R Z7641 u92 92),(R u1 Z12 1)⟩,⟨Z908,(R (R Z4475 u42 42) u106 106),Z908,Z908⟩,⟨(R u103 Z1808 103),(R (R Z5547 u42 42) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2469,Z6634,Z2469,Z2469⟩⟩,⟨⟨Z175,Z3527,Z7843,Z175⟩,⟨Z1100,Z4660,Z1100,Z1100⟩,⟨Z1966,(R (R Z5762 u42 42) u106 106),Z1966,Z1966⟩,⟨Z2671,Z6913,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z3759,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5155 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2783 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4154,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1505,Z5311,Z1505,Z1505⟩,⟨Z2318,Z6294,Z2318,Z2318⟩,⟨(R u121 Z2937 121),(R Z7401 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3260 u128 128),(R (R Z7693 u92 92) u94 94),(R u65 Z29 65)⟩,⟨Z956,Z4512,Z956,Z956⟩,⟨(R u68 Z1854 68),Z5570,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2502,(R (R Z6688 u64 64) u128 128),Z2502,Z2502⟩⟩,⟨⟨(R Z249 u14 14),Z3582,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1132,Z4704,Z1132,Z1132⟩,⟨(R u103 Z2013 103),(R (R Z5778 u42 42) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2704,(R (R Z6945 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u91 Z529 91),Z3803,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1300,Z5185,Z1300,Z1300⟩,⟨Z2219,Z6034,Z2219,Z2219⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7199,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u15 Z718 15),Z4200,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u91 Z1590 91),(R (R Z5373 u42 42) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2348,(R Z6358 u92 92),Z2348,Z2348⟩,⟨(R u121 Z2974 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3357,(R Z7746 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4574 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R (R Z5669 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2581,(R Z6738 u94 94),Z2581,Z2581⟩⟩,⟨⟨Z334,Z3641,Z334,Z334⟩,⟨Z1166,(R (R Z5078 u42 42) u106 106),Z1166,Z1166⟩,⟨Z2045,Z5802,Z2045,Z2045⟩,⟨(R u53 Z2729 53),Z7022,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3858,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1384 91),Z5228,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2240,(R Z6130 u94 94),Z2240,Z2240⟩,⟨(R Z2884 u64 64),Z7279,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4266,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1689 65),Z5396,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2395 u106 106),(R (R Z6446 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z7511 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3425,(R (R Z7790 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),Z4608,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1939,Z5697,Z1939,Z1939⟩,⟨Z2634,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z372 68),Z3719,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1198,Z5114,Z1198,Z1198⟩,⟨(R u103 Z2066 103),Z5838,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2751 117),Z7091,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3882,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5283,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2276,Z6226,Z2276,Z2276⟩,⟨(R u57 Z2917 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z864,Z4374,Z864,Z864⟩,⟨Z1761,Z5415,Z1761,Z1761⟩,⟨Z2433,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2433,Z2433⟩,⟨(R (R Z3103 u92 92) u128 128),Z7558,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3206 u94 94) u128 128),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u1 Z16 1)⟩,⟨Z915,Z4484,Z915,Z915⟩,⟨(R u4 Z1825 4),Z5555,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2478 u64 64),(R (R Z6650 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u1 Z182 1),Z3536,(R (R Z7850 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨Z1971,(R (R Z5766 u42 42) u106 106),Z1971,Z1971⟩,⟨Z2681,(R Z6921 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z436,Z3775,Z436,Z436⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5165,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R u117 Z2787 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z706 15),Z4166,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5331,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2322,(R Z6310 u94 94),Z2322,Z2322⟩,⟨(R u121 Z2942 121),Z7427,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,(R (R (R Z7704 u64 64) u92 92) u128 128),(R u65 Z33 65)⟩,⟨Z970,(R (R Z4558 u42 42) u106 106),Z970,Z970⟩,⟨(R u68 Z1862 68),Z5576,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2506 u128 128),(R (R Z6698 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u78 Z263 78),Z3589,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1152,Z4722,Z1152,Z1152⟩,⟨(R u103 Z2021 103),(R (R Z5782 u42 42) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2709,(R Z6972 u94 94),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z548 4),Z3809,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1313,Z5191,Z1313,Z1313⟩,⟨Z2224,Z6054,Z2224,Z2224⟩,⟨(R u117 Z2845 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z722 15),Z4224,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z5377 u42 42) u106 106),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2362,Z6378,Z2362,Z2362⟩,⟨(R u121 Z2981 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3376,(R Z7756 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4579 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5681,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2601,Z6790,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z341 4),Z3649,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1175,Z5082,Z1175,Z1175⟩,⟨(R Z2052 u39 39),Z5817,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2738 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z595 u92 92),Z3863,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R u91 Z1388 91) u92 92),(R (R Z5248 u42 42) u106 106),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2248,Z6158,Z2248,Z2248⟩,⟨Z2895,(R (R Z7289 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4282,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1700 65),Z5402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2405 15),Z6470,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7520 u92 92),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3471,(R (R Z7807 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),Z4626,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,Z5701,Z1948,Z1948⟩,⟨Z2646,(R (R Z6877 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z379 68),Z3729,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1210 96),Z5131,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2071,Z5852,Z2071,Z2071⟩,⟨(R u53 Z2755 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3886,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1469,Z5291,Z1469,Z1469⟩,⟨(R Z2289 u106 106),Z6238,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2922 57),(R Z7359 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z877,Z4394,Z877,Z877⟩,⟨Z1765,Z5524,Z1765,Z1765⟩,⟨(R u103 Z2441 103),(R Z6550 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7566 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,Z7669,(R u65 Z21 65)⟩,⟨Z930,Z4494,Z930,Z930⟩,⟨(R u4 Z1833 4),Z5560,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2484,Z6662,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z208 65),Z3545,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1121,Z4680,Z1121,Z1121⟩,⟨Z1975,(R (R Z5770 u42 42) u106 106),Z1975,Z1975⟩,⟨Z2694,Z6934,Z2694,Z2694⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3782,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5170,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,(R Z5990 u94 94),Z2198,Z2198⟩,⟨(R u53 Z2807 53),Z7184,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z710 15),Z4176,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1569 15),Z5336,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2332,Z6330,Z2332,Z2332⟩,⟨Z2946,(R Z7439 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3331,(R (R (R Z7729 u64 64) u92 92) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4562 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z5585,Z1871,Z1871⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6706 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z277,Z3596,Z277,Z277⟩,⟨Z1157,Z5059,Z1157,Z1157⟩,⟨(R u103 Z2026 103),(R (R Z5786 u42 42) u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2715,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z557 4),Z3828,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5198 u42 42) u106 106),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨Z2859,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z728 15),Z4243,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5381 u42 42) u106 106),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u78 Z2378 78),(R (R Z6400 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3002 57),Z7483,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3412,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),(R (R Z4583 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1925,Z5687,Z1925,Z1925⟩,⟨Z2609,(R (R Z6805 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z351 4),Z3671,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,Z5103,Z1179,Z1179⟩,⟨(R u103 Z2057 103),Z5824,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2742 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z613 15),Z3874,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R Z5269 u42 42) u106 106),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2261,Z6170,Z2261,Z2261⟩,⟨Z2904,Z7298,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z814 1),Z4291,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z5406,Z1724,Z1724⟩,⟨Z2413,(R (R Z6492 u64 64) u128 128),Z2413,Z2413⟩,⟨(R Z3074 u64 64),(R Z7527 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3488,(R (R Z7829 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1079,Z4640,Z1079,Z1079⟩,⟨Z1955,(R (R Z5753 u42 42) u106 106),Z1955,Z1955⟩,⟨Z2660,(R (R Z6900 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z396 1),Z3735,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1217 96),Z5137,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2082,Z5860,Z2082,Z2082⟩,⟨(R u53 Z2759 53),(R Z7128 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z685 78),Z4127,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1473,Z5296,Z1473,Z1473⟩,⟨Z2293,Z6258,Z2293,Z2293⟩,⟨(R u57 Z2929 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z888,Z4408,Z888,Z888⟩,⟨Z1789,Z5529,Z1789,Z1789⟩,⟨Z2455,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2455,Z2455⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7586 u92 92),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3177,(R (R Z7629 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z901,Z4420,Z901,Z901⟩,⟨(R u103 Z1802 103),(R (R Z5544 u42 42) u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2463,(R (R Z6626 u64 64) u128 128),Z2463,Z2463⟩⟩,⟨⟨(R u68 Z172 68),Z3498,Z7837,(R u68 Z172 68)⟩,⟨Z1093,Z4650,Z1093,Z1093⟩,⟨Z1963,(R (R Z5759 u42 42) u106 106),Z1963,Z1963⟩,⟨Z2667,(R Z6907 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),Z3749,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1226 96),(R (R Z5152 u42 42) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2105 u42 42),Z5866,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u117 Z2780 117),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4150 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1497 u94 94),Z5308,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2299,Z6286,Z2299,Z2299⟩,⟨(R u121 Z2934 121),(R (R Z7396 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3237,(R (R Z7686 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u91 Z948 91),Z4506,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1848 68),Z5566,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2493,Z6678,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z219 65),Z3566,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1127 u94 94),Z4696,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2010 103),(R (R Z5775 u42 42) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2700,Z6941,Z2700,Z2700⟩⟩,⟨⟨Z493,Z3794,Z493,Z493⟩,⟨Z1288,Z5181,Z1288,Z1288⟩,⟨Z2214,Z6022,Z2214,Z2214⟩,⟨(R u53 Z2821 53),(R Z7192 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z715 15),Z4188,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5356,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2345,(R (R Z6348 u64 64) u128 128),Z2345,Z2345⟩,⟨(R u57 Z2953 57),Z7458,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3352,(R Z7738 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4570 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1893 u39 39),(R (R Z5666 u42 42) u106 106),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2560,(R (R Z6730 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u103 Z317 103),Z3633,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1163,Z5071,Z1163,Z1163⟩,⟨Z2041,Z5795,Z2041,Z2041⟩,⟨(R u53 Z2724 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3835,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1378 91),Z5207,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨(R Z2881 u64 64),(R (R Z7264 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z4250,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u1 Z1672 1),Z5393,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u78 Z2389 78),Z6426,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 Z3028 121),(R Z7501 u92 92),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3420,(R (R Z7781 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R Z4588 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1933,Z5693,Z1933,Z1933⟩,⟨Z2620,(R (R Z6828 u64 64) u128 128),Z2620,Z2620⟩⟩,⟨⟨(R u68 Z366 68),Z3692,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1185,Z5111,Z1185,Z1185⟩,⟨(R u103 Z2062 103),Z5831,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2748 117),(R Z7072 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3879,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z5274 u42 42) u106 106),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2273,Z6214,Z2273,Z2273⟩,⟨(R Z2910 u128 128),Z7329,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4302,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z5411,Z1744,Z1744⟩,⟨(R u103 Z2429 103),(R Z6514 u92 92),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7545 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3182 u64 64),(R (R (R Z7642 u64 64) u92 92) u128 128),(R u1 Z13 1)⟩,⟨Z911,(R (R Z4476 u42 42) u106 106),Z911,Z911⟩,⟨Z1815,(R (R Z5548 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2472,Z6638,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z176 1),Z3530,(R (R Z7845 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1101,Z4666,Z1101,Z1101⟩,⟨Z1968,(R (R Z5763 u42 42) u106 106),Z1968,Z1968⟩,⟨Z2673,Z6914,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z428 65),Z3761,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5156 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z5962,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2784 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4158,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1507,Z5312,Z1507,Z1507⟩,⟨Z2319,Z6298,Z2319,Z2319⟩,⟨(R u121 Z2938 121),Z7406,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3261 u128 128),(R (R Z7694 u92 92) u94 94),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R (R Z4554 u42 42) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),Z5571,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2503 u128 128),Z6690,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3583,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1135,Z4714,Z1135,Z1135⟩,⟨(R u103 Z2014 103),(R (R Z5779 u42 42) u106 106),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2705,Z6954,Z2705,Z2705⟩⟩,⟨⟨(R u91 Z535 91),Z3805,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1302,Z5186,Z1302,Z1302⟩,⟨Z2220,Z6038,Z2220,Z2220⟩,⟨(R u117 Z2836 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z719 15),Z4206,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u91 Z1592 91),(R (R Z5374 u42 42) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2350,(R Z6362 u94 94),Z2350,Z2350⟩,⟨(R u121 Z2976 121),Z7474,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3359,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4575 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R (R Z5670 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2582,(R (R Z6747 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z335 4),Z3642,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1167,Z5079,Z1167,Z1167⟩,⟨Z2046,Z5809,Z2046,Z2046⟩,⟨(R u53 Z2735 53),Z7023,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3859,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1385 91),Z5231,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2241,Z6142,Z2241,Z2241⟩,⟨(R Z2885 u64 64),(R (R Z7282 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4274 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),Z5397,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,(R (R Z6448 u64 64) u128 128),Z2401,Z2401⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7512 u92 92) u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3428,(R (R Z7793 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),Z4616,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1942,Z5698,Z1942,Z1942⟩,⟨Z2635,(R (R Z6855 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z373 68),Z3722,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R (R Z5128 u42 42) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2067,Z5839,Z2067,Z2067⟩,⟨(R u117 Z2752 117),Z7093,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3883,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1420 u32 32),Z5285,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,(R (R Z6230 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 Z2918 57),(R Z7350 u92 92),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z871,Z4376,Z871,Z871⟩,⟨(R Z1762 u106 106),Z5416,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u103 Z2435 103),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7560 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3207 u94 94) u128 128),(R (R Z7659 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z916,Z4486,Z916,Z916⟩,⟨(R u4 Z1827 4),Z5556,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2479 u64 64),(R (R Z6652 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3538,(R (R Z7851 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨Z1972,(R (R Z5767 u42 42) u106 106),Z1972,Z1972⟩,⟨Z2690,Z6923,Z2690,Z2690⟩⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,⟨(R u121 Z1268 121),Z5167,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,Z5978,Z2191,Z2191⟩,⟨(R u117 Z2788 117),Z7173,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z707 15),Z4168,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1553,Z5332,Z1553,Z1553⟩,⟨Z2325,Z6318,Z2325,Z2325⟩,⟨(R u121 Z2943 121),Z7431,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,(R (R (R Z7717 u64 64) u92 92) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z4559 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z5582,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6700 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3591,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1153,Z4727,Z1153,Z1153⟩,⟨(R u103 Z2023 103),(R (R Z5783 u42 42) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2710,Z6979,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z551 4),Z3823,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1322,Z5192,Z1322,Z1322⟩,⟨Z2225,Z6074,Z2225,Z2225⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7235,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z723 15),Z4230,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R Z5378 u42 42) u106 106),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6382,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z2999,Z7479,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3378,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1018 u92 92),(R (R Z4580 u42 42) u106 106),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u117 Z1914 117),Z5682,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2602,(R (R Z6792 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u4 Z345 4),Z3651,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,Z5083,Z1176,Z1176⟩,⟨(R Z2053 u39 39),Z5818,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2739 117),Z7031,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨(R (R u91 Z1389 91) u92 92),Z5251,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2249,Z6162,Z2249,Z2249⟩,⟨Z2897,(R (R Z7291 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u96 Z803 96),Z4284,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1706,Z5403,Z1706,Z1706⟩,⟨Z2407,Z6482,Z2407,Z2407⟩,⟨Z3052,(R (R (R Z7521 u64 64) u92 92) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3472,(R (R Z7814 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1070,Z4628,Z1070,Z1070⟩,⟨Z1949,Z5704,Z1949,Z1949⟩,⟨Z2649,(R (R Z6880 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z387,Z3730,Z387,Z387⟩,⟨Z1212,Z5133,Z1212,Z1212⟩,⟨Z2072,Z5855,Z2072,Z2072⟩,⟨(R u53 Z2756 53),(R Z7119 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3910,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1470,Z5292,Z1470,Z1470⟩,⟨(R Z2290 u106 106),Z6242,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2926 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z879,Z4398,Z879,Z879⟩,⟨Z1773,Z5525,Z1773,Z1773⟩,⟨(R u103 Z2444 103),(R Z6558 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7567 u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),(R (R Z7672 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z938 u27 27),Z4496,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1834 4),Z5562,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2485,Z6666,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z212 65),Z3546,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1123 u94 94),Z4684,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1976,(R (R Z5771 u42 42) u106 106),Z1976,Z1976⟩,⟨Z2695,(R Z6935 u92 92),Z2695,Z2695⟩⟩,⟨⟨(R u78 Z467 78),Z3783,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5171,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2206,Z6002,Z2206,Z2206⟩,⟨(R u53 Z2808 53),Z7185,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z711 15),Z4182,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1573 15),Z5338,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2334,Z6334,Z2334,Z2334⟩,⟨(R u57 Z2947 57),(R (R (R Z7443 u64 64) u92 92) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3337,(R (R (R Z7731 u64 64) u92 92) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4563 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1877 53),Z5586,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6707 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z281,Z3603,Z281,Z281⟩,⟨Z1158,Z5061,Z1158,Z1158⟩,⟨(R u103 Z2027 103),(R (R Z5787 u42 42) u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2716,(R Z6997 u94 94),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z560 4),Z3829,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5201,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2232,(R (R Z6098 u64 64) u128 128),Z2232,Z2232⟩,⟨Z2866,(R Z7253 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u15 Z729 15),Z4245,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z5388,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2382,Z6402,Z2382,Z2382⟩,⟨(R u57 Z3010 57),(R (R Z7485 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3413,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R (R Z4584 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1926,Z5688,Z1926,Z1926⟩,⟨Z2610,(R (R Z6817 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z352 4),Z3675,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,(R (R Z5105 u42 42) u106 106),Z1180,Z1180⟩,⟨(R u103 Z2058 103),Z5826,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2743 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z614 15),Z3875,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u91 Z1393 91),(R (R Z5270 u42 42) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2264 u42 42),Z6174,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z2906 u128 128),Z7303,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u42 42),Z5407,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u15 Z2414 15),(R (R Z6494 u92 92) u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3075 u64 64),(R (R (R Z7530 u64 64) u94 94) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3489,(R (R Z7831 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1081,Z4641,Z1081,Z1081⟩,⟨Z1957,(R (R Z5754 u42 42) u106 106),Z1957,Z1957⟩,⟨Z2661,Z6901,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z398 1),Z3738,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1219 96),(R (R Z5148 u42 42) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨(R u53 Z2760 53),(R Z7132 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z687 78),Z4134,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1485,Z5301,Z1485,Z1485⟩,⟨(R Z2294 u106 106),Z6266,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2930 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z890,Z4414,Z890,Z890⟩,⟨(R Z1790 u39 39),Z5530,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2456,Z6578,Z2456,Z2456⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3179 u64 64),(R (R Z7631 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z903,(R (R Z4473 u42 42) u106 106),Z903,Z903⟩,⟨(R u103 Z1803 103),(R (R Z5545 u42 42) u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2465,(R (R Z6628 u64 64) u128 128),Z2465,Z2465⟩⟩,⟨⟨(R u68 Z173 68),Z3503,(R (R Z7839 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1098,Z4652,Z1098,Z1098⟩,⟨Z1964,(R (R Z5760 u42 42) u106 106),Z1964,Z1964⟩,⟨Z2668,Z6908,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z3756,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1228 96),(R (R Z5153 u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2121 121),Z5867,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2781 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4151 u42 42) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1498 u94 94),Z5309,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2308,(R (R Z6290 u64 64) u128 128),Z2308,Z2308⟩,⟨(R u121 Z2935 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3258 u128 128),(R (R Z7687 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u91 Z952 91),Z4508,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1851 68),Z5568,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2495,Z6682,Z2495,Z2495⟩⟩,⟨⟨Z225,Z3568,Z225,Z225⟩,⟨(R Z1128 u94 94),Z4700,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2011 103),(R (R Z5776 u42 42) u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2701,Z6942,Z2701,Z2701⟩⟩,⟨⟨(R u15 Z500 15),Z3799,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1290,Z5182,Z1290,Z1290⟩,⟨Z2216,(R (R Z6026 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u117 Z2833 117),Z7193,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z716 15),Z4190,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5357,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2346,Z6350,Z2346,Z2346⟩,⟨(R u57 Z2955 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨Z88,Z3353,(R Z7739 u94 94),Z88⟩,⟨(R u4 Z990 4),(R (R Z4572 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5667 u42 42) u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2573,Z6734,Z2573,Z2573⟩⟩,⟨⟨(R u103 Z323 103),Z3635,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1164,Z5072,Z1164,Z1164⟩,⟨Z2042,Z5800,Z2042,Z2042⟩,⟨(R u53 Z2725 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3837,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1379 91),(R (R Z5225 u42 42) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨Z2882,(R (R Z7271 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z767 15),Z4252,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u1 Z1674 1),Z5394,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u78 Z2390 78),Z6434,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7503,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3422,(R (R Z7786 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),Z4592,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1935,Z5694,Z1935,Z1935⟩,⟨Z2621,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2621,Z2621⟩⟩,⟨⟨(R u68 Z367 68),Z3696,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1186,Z5112,Z1186,Z1186⟩,⟨(R u103 Z2064 103),Z5836,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2749 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3880,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5275 u42 42) u106 106),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2274,Z6218,Z2274,Z2274⟩,⟨(R Z2911 u128 128),(R (R Z7331 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4306,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5412,Z1750,Z1750⟩,⟨Z2430,(R Z6524 u92 92),Z2430,Z2430⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7551 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3183,(R Z7648 u94 94),(R u1 Z14 1)⟩,⟨Z913,Z4478,Z913,Z913⟩,⟨Z1818,(R (R Z5549 u42 42) u106 106),Z1818,Z1818⟩,⟨(R Z2475 u64 64),Z6642,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3531,(R (R Z7847 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1103,Z4668,Z1103,Z1103⟩,⟨Z1969,(R (R Z5764 u42 42) u106 106),Z1969,Z1969⟩,⟨Z2677,(R (R Z6916 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z430 65),Z3762,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),Z5163,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z5966,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2785 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4160,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1509,Z5328,Z1509,Z1509⟩,⟨Z2320,Z6302,Z2320,Z2320⟩,⟨(R u121 Z2940 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3263,(R (R Z7695 u92 92) u94 94),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R (R Z4556 u42 42) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1859 68),Z5573,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2504 u128 128),Z6694,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z254 u14 14),Z3585,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1147,Z4716,Z1147,Z1147⟩,⟨(R u103 Z2018 103),(R (R Z5780 u42 42) u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2706,(R (R Z6958 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R Z541 u79 79),Z3806,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1305,Z5189,Z1305,Z1305⟩,⟨Z2221,Z6042,Z2221,Z2221⟩,⟨(R u117 Z2843 117),Z7210,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4214 u42 42) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u91 Z1597 91),(R (R Z5375 u42 42) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2351,Z6370,Z2351,Z2351⟩,⟨(R u121 Z2977 121),Z7475,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3373,(R Z7751 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4576 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5671 u42 42) u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2585,(R (R Z6763 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z339 4),Z3644,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,Z5080,Z1169,Z1169⟩,⟨Z2047,Z5812,Z2047,Z2047⟩,⟨(R u53 Z2736 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3860,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1386 91),Z5232,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z2891,(R (R Z7286 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4275 u42 42) u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1694 65),Z5399,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,(R Z6450 u92 92),Z2402,Z2402⟩,⟨(R u121 Z3039 121),(R Z7513 u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3465,(R (R Z7795 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),Z4622,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1945,Z5699,Z1945,Z1945⟩,⟨Z2639,(R (R Z6862 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z377 68),Z3726,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),Z5129,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2068,Z5843,Z2068,Z2068⟩,⟨Z2753,(R (R Z7094 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z645,Z3884,Z645,Z645⟩,⟨Z1447,Z5289,Z1447,Z1447⟩,⟨Z2285,(R (R Z6232 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u57 Z2920 57),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z873,(R (R Z4382 u42 42) u106 106),Z873,Z873⟩,⟨(R Z1763 u106 106),Z5417,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u103 Z2438 103),(R Z6538 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3105,(R (R Z7563 u64 64) u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3208 u94 94) u128 128),Z7661,(R u1 Z18 1)⟩,⟨Z917,Z4488,Z917,Z917⟩,⟨(R u4 Z1828 4),Z5557,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2481,Z6654,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z206 65),Z3540,(R (R Z7852 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1115,Z4678,Z1115,Z1115⟩,⟨Z1973,(R (R Z5768 u42 42) u106 106),Z1973,Z1973⟩,⟨Z2691,Z6929,Z2691,Z2691⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3778,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),Z5168,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z5982,Z2194,Z2194⟩,⟨(R u117 Z2789 117),(R Z7177 u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z708 15),Z4170,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1567 15),Z5333,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2326,Z6322,Z2326,Z2326⟩,⟨(R u121 Z2944 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3323,(R (R (R Z7722 u64 64) u92 92) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4560 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z5583,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6702,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),Z3594,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1155,Z4730,Z1155,Z1155⟩,⟨(R u103 Z2024 103),(R (R Z5784 u42 42) u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2713,(R (R Z6981 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z554 4),Z3826,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1334,Z5194,Z1334,Z1334⟩,⟨Z2226,Z6078,Z2226,Z2226⟩,⟨(R u117 Z2847 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z724 15),Z4236,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R Z5379 u42 42) u106 106),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2376,Z6394,Z2376,Z2376⟩,⟨(R u57 Z3000 57),Z7480,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3380,(R Z7759 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z4581 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z5683,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2607,Z6797,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z346 4),Z3661,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,Z5086,Z1177,Z1177⟩,⟨(R Z2055 u39 39),Z5821,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2740 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z611 15),Z3868,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R u91 Z1390 91) u92 92),Z5256,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2252,(R (R Z6166 u64 64) u128 128),Z2252,Z2252⟩,⟨Z2898,(R (R Z7292 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u96 Z804 96),Z4286,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1712,Z5404,Z1712,Z1712⟩,⟨(R u15 Z2408 15),Z6486,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3072,(R Z7522 u94 94),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3477,(R (R Z7816 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1076,Z4632,Z1076,Z1076⟩,⟨Z1950,Z5706,Z1950,Z1950⟩,⟨Z2658,(R (R Z6882 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),Z3732,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),Z5134,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2073,Z5856,Z2073,Z2073⟩,⟨(R u53 Z2757 53),(R Z7124 u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4122,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1471,Z5294,Z1471,Z1471⟩,⟨(R Z2291 u106 106),Z6246,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2927 57),Z7365,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z882,Z4400,Z882,Z882⟩,⟨(R Z1787 u39 39),Z5526,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2450 u79 79),(R Z6562 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7576,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3233 u64 64),(R (R Z7677 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z940,Z4500,Z940,Z940⟩,⟨(R u4 Z1836 4),Z5563,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2487,(R (R Z6670 u64 64) u128 128),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z213 65),Z3547,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1124 u94 94),Z4686,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2005 103),(R (R Z5772 u42 42) u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2697,(R Z6936 u94 94),Z2697,Z2697⟩⟩,⟨⟨(R u78 Z472 78),Z3784,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5175,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,Z6006,Z2207,Z2207⟩,⟨(R u53 Z2810 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z712 15),Z4184,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5339,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2336,Z6338,Z2336,Z2336⟩,⟨(R u57 Z2948 57),(R Z7449 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3339,(R (R (R Z7732 u64 64) u92 92) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4564 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R (R Z5663 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6708 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u15 Z289 15),Z3613,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1160,(R (R Z5063 u42 42) u106 106),Z1160,Z1160⟩,⟨(R u103 Z2028 103),(R (R Z5788 u42 42) u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2717,(R Z6998 u94 94),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z561 4),Z3830,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1338 u92 92),Z5202,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2233,(R (R Z6100 u64 64) u128 128),Z2233,Z2233⟩,⟨Z2875,(R Z7254 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z730 15),Z4246,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,Z5389,Z1659,Z1659⟩,⟨(R u78 Z2383 78),(R Z6406 u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 Z3011 57),(R (R Z7487 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3415,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R (R Z4585 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1928,Z5689,Z1928,Z1928⟩,⟨Z2611,(R Z6819 u94 94),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z353 4),Z3677,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,Z5106,Z1181,Z1181⟩,⟨(R u103 Z2059 103),Z5827,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2744 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3876,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1409,(R (R Z5271 u42 42) u106 106),Z1409,Z1409⟩,⟨(R Z2266 u42 42),Z6186,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z2907 u128 128),Z7304,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z833,Z4294,Z833,Z833⟩,⟨(R Z1736 u42 42),Z5408,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u15 Z2417 15),(R Z6502 u92 92),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3086,Z7535,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3491,Z7833,(R u68 Z169 68)⟩,⟨Z1087,Z4642,Z1087,Z1087⟩,⟨Z1959,(R (R Z5755 u42 42) u106 106),Z1959,Z1959⟩,⟨Z2662,Z6902,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z405 1),Z3739,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1222 96),(R (R Z5149 u42 42) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z5862,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2761 53),(R Z7133 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z689 78),Z4135,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1487,Z5303,Z1487,Z1487⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨(R u121 Z2931 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z894,Z4417,Z894,Z894⟩,⟨Z1794,Z5531,Z1794,Z1794⟩,⟨Z2458,Z6590,Z2458,Z2458⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37237 ok37237)
