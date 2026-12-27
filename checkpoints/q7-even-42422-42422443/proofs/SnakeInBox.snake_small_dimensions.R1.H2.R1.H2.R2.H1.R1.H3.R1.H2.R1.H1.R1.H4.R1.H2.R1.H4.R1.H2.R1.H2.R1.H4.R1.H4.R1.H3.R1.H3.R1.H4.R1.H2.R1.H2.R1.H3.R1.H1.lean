import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s34570 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178765) (lf 7305757421183091310630) (lf 90117)) (node (lf 52231030431759) (lf 927847081589604359) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221977645) (lf 119859250413626) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510330671253) (lf 8191075026037589147668) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1646725) (lf 3424567) (lf 7231979464182001549372) (lf 1646725)) (node (lf 125906229436579) (lf 6641602572536254922782) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362543153) (lf 138552693194836) (lf 4362543153) (lf 4362543153)) (node (lf 6376054815) (lf 8560009908611962896406) (lf 6376054815) (lf 6376054815))) (node (node (lf 5436219409) (lf 3440993) (lf 5436219409) (lf 5436219409)) (node (lf 103915460059301) (lf 102266124582956) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973286981) (lf 7674521151578461880332) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 6936714446720102334490) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 50029859659795) (lf 918828887084204039) (lf 50029859659795) (lf 50029859659795)) (node (lf 64325524332597) (lf 7527109350565335220276) (lf 64325524332597) (lf 64325524332597)) (node (lf 52232238784527) (lf 7674539167076483022862) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584210993) (lf 8117423164328507850784) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1204359) (lf 3162391) (lf 8560262118987189125158) (lf 1204359)) (node (lf 105014032031895) (lf 13691297868) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115557138605) (lf 8855392024062220468288) (lf 106115557138605) (lf 106115557138605)) (node (lf 12691760790363645214744) (lf 1044916484390125588) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13624254603) (lf 3244349) (lf 8191327249606954909756) (lf 13624254603)) (node (lf 96218610196643) (lf 837756396002263070) (lf 96218610196643) (lf 96218610196643)) (node (lf 97322144410151951708749891) (lf 131956697071716) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6376103969) (lf 855766396733620246) (lf 6376103969) (lf 6376103969))) (node (node (lf 10403111059) (lf 3178857) (lf 10403111059) (lf 10403111059)) (node (lf 26941189316623) (lf 8855419034664868462636) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 6936723446222775697420) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 8117423161029972967450) (lf 909355) (lf 909355))) (node (node (lf 120409073901723) (lf 837765197128482862) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 113261777895476) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609439662223) (lf 8191093037137563779086) (lf 122609439662223) (lf 122609439662223)) (node (lf 811091) (lf 8560280130087163756576) (lf 811091) (lf 811091)))) (node (node (node (lf 1220741) (lf 3178789) (lf 990896377800671280) (lf 1220741)) (node (lf 2214846489) (lf 14227767303) (lf 2214846489) (lf 2214846489)) (node (lf 35738356211743) (lf 113263388508236) (lf 35738356211743) (lf 35738356211743)) (node (lf 122060556427466) (lf 8191237155624174780436) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 13758505101) (lf 3342663) (lf 8117459212916736180292) (lf 13758505101)) (node (lf 7046897705) (lf 113260301500446) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115943860034904068) (lf 846767996055027750) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 663585) (lf 8191201127926667378710) (lf 663585) (lf 663585))) (node (node (lf 1237015) (lf 3506547) (lf 1237015) (lf 1237015)) (node (lf 1071952929991475342) (lf 7527109347266800336942) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 42336231399437) (lf 7969876222341210996748) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7231862355198526914592) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832377997) (lf 918833288956182580) (lf 14832377997) (lf 14832377997)) (node (lf 106115288703145) (lf 864793387331960886) (lf 106115288703145) (lf 106115288703145)) (node (lf 114912858317001) (lf 8117414147233648443406) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007707) (lf 6936804524210208047140) (lf 1007707) (lf 1007707)))) (node (node (node (lf 204805) (lf 3408175) (lf 8117414170323392626744) (lf 204805)) (node (lf 11476967587) (lf 1080989262411497479) (lf 11476967587) (lf 11476967587)) (node (lf 35738356260921) (lf 8855419053356566134862) (lf 35738356260921) (lf 35738356260921)) (node (lf 121510733455565) (lf 7674539171474529533974) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 113811198828687) (lf 3408215) (lf 8191345279398627213400) (lf 113811198828687)) (node (lf 12550774955) (lf 6862999537914772619308) (lf 12550774955) (lf 12550774955)) (node (lf 98530627489893313900199942) (lf 639588116121894924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 8191327228716233981974) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5972893717) (lf 774706000279355399) (lf 5972893717) (lf 5972893717)) (node (lf 91882494582086001678942224) (lf 11677646894) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510062301381) (lf 6789077437138304417806) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484269) (lf 999887084515098656) (lf 16980484269) (lf 16980484269))) (node (node (lf 52229017165851) (lf 442375) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124557991190806554) (lf 835638) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107586627) (lf 5903633724897170210836) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 8191327236412815376420) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3326221) (lf 8560136018197622521894) (lf 548871)) (node (lf 86441664369572064459407374) (lf 12885426181) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11658630518499585720364) (lf 131953878499386) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 118761551593620) (lf 7969732111551181389844) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 1384601) (lf 3178809) (lf 8560145037491505184828) (lf 1384601)) (node (lf 125906229502117) (lf 8855211861385427648542) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421881) (lf 15301640278) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909873183) (lf 6936714444521079078934) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 10805715085) (lf 3375461) (lf 10805715085) (lf 10805715085)) (node (lf 130304812884133) (lf 8043699245025388494892) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047159881) (lf 6051225687487578062860) (lf 7047159881) (lf 7047159881)) (node (lf 13282128667113555558440) (lf 8191102050933888303130) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 50031738707979) (lf 981879282806915079) (lf 50031738707979) (lf 50031738707979)) (node (lf 93091568025198314593337380) (lf 7822284277342989189172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 720654008926339086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7583965233) (lf 8191237162221244547104) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1335435) (lf 3326231) (lf 855785088431358000) (lf 1335435)) (node (lf 122608365592731) (lf 1135020364855738446) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472877) (lf 1080969471202082880) (lf 139101174472877) (lf 139101174472877)) (node (lf 1794139) (lf 8117396136133673811988) (lf 1794139) (lf 1794139))) (node (node (lf 11476885643) (lf 3473729) (lf 8560289152679581302844) (lf 11476885643)) (node (lf 95668787273862) (lf 7527109338470707314718) (lf 95668787273862) (lf 95668787273862)) (node (lf 111063963566275) (lf 138554572243056) (lf 111063963566275) (lf 111063963566275)) (node (lf 778321) (lf 999881586956959766) (lf 778321) (lf 778321))) (node (node (lf 10182836929063844724740) (lf 3359083) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34637770711055) (lf 125355869110316) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893214411) (lf 846753699786522636) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 7674737332057157451802) (lf 614443) (lf 614443))) (node (node (lf 12684894363) (lf 95666437799982) (lf 12684894363) (lf 12684894363)) (node (lf 11437260579666835947542) (lf 981883680853770292) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 8781587041621250719886) (lf 7969741115451901263886) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566565) (lf 6936723459416915230756) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 188423) (lf 3309861) (lf 999907975236206640) (lf 188423)) (node (lf 10805829785) (lf 1089622) (lf 10805829785) (lf 10805829785)) (node (lf 34638576082975) (lf 13690912844) (lf 34638576082975) (lf 34638576082975)) (node (lf 122060489179290) (lf 8191291198819703324692) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 25840603766799) (lf 3490125) (lf 8191327254005001420868) (lf 25840603766799)) (node (lf 12416524453) (lf 1080950779504410654) (lf 12416524453) (lf 12416524453)) (node (lf 125908377182403) (lf 103360737280048) (lf 125908377182403) (lf 125908377182403)) (node (lf 811075) (lf 8117423158830949711894) (lf 811075) (lf 811075))) (node (node (lf 711652314142883974) (lf 3187075) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 26941189365801) (lf 9297996778346138517550) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132727140365) (lf 8191291194421656813580) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693613) (lf 6789149504627947126816) (lf 7315693613) (lf 7315693613))) (node (node (lf 14832607381) (lf 1135006071070359604) (lf 14832607381) (lf 14832607381)) (node (lf 12416622745) (lf 981890277923356726) (lf 12416622745) (lf 12416622745)) (node (lf 132505178595473) (lf 7969876223440722624526) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566525) (lf 7010609514903689986084) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 335897) (lf 3178801) (lf 8117423177522647384120) (lf 335897)) (node (lf 29140078338083) (lf 138547391594598) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356228129) (lf 131955220676686) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832853197) (lf 8559982887014198624278) (lf 14832853197) (lf 14832853197))) (node (node (lf 7600842271574581174406) (lf 3539287) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11745452171) (lf 8855247897879028072492) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768159698950) (lf 5534689831825006821388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127558718357668) (lf 720660605996105754) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 10268893333) (lf 1134993975837704199) (lf 10268893333) (lf 10268893333)) (node (lf 3959857203) (lf 125356003328046) (lf 3959857203) (lf 3959857203)) (node (lf 121510062301325) (lf 7305586271203111387150) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 7231952427191074488352) (lf 7584211047) (lf 7584211047))) (node (node (lf 34636831121423) (lf 918836587491065914) (lf 34636831121423) (lf 34636831121423)) (node (lf 104466222637226) (lf 105565599039546) (lf 104466222637226) (lf 104466222637226)) (node (lf 51133264076869) (lf 6789077440436839301140) (lf 51133264076869) (lf 51133264076869)) (node (lf 3293443) (lf 846767993437683750) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548883) (lf 3260687) (lf 8117423167627042734118) (lf 548883)) (node (lf 122606352326811) (lf 954875280114745420) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953559227) (lf 8043699256020504772672) (lf 12953559227) (lf 12953559227)) (node (lf 48934106488855) (lf 6936723450620822208532) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1138699) (lf 3309881) (lf 7674737350748855124028) (lf 1138699)) (node (lf 8412526040113556504708) (lf 6862972508620426952734) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118368) (lf 9298185953719744233562) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 122610177917086) (lf 6789149499130388987926) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (node (lf 1062952877763674276) (lf 8855364991469339918380) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012103) (lf 7231844329804901122060) (lf 15638012103) (lf 15638012103)) (node (lf 15638241481) (lf 6936804518712649908250) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671579275) (lf 1135001673023848492) (lf 10671579275) (lf 10671579275)) (node (lf 846777897163456660) (lf 8855301945472603127860) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 114912858300559) (lf 7231844330904412749838) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507124990184) (lf 7969930276531855818784) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1597603) (lf 3408159) (lf 855787287454646320) (lf 1597603)) (node (lf 122608365592719) (lf 13825531982) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091061) (lf 9298140903429819285568) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 7674692292762348781588) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 42334217674763) (lf 3195205) (lf 8191246185913173721150) (lf 42334217674763)) (node (lf 3288670247) (lf 7822284265248361283614) (lf 3288670247) (lf 3288670247)) (node (lf 46734412161093) (lf 846759199962005526) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 8117396137233185439766) (lf 761945) (lf 761945))) (node (node (lf 12147925139) (lf 3506539) (lf 12147925139) (lf 12147925139)) (node (lf 91277957943849737030778894) (lf 131952938975276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893198019) (lf 6936804511016068513804) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 8117540254620284813338) (lf 1941675) (lf 1941675))) (node (node (lf 14832328853) (lf 1135002772669693998) (lf 14832328853) (lf 14832328853)) (node (lf 31339772813353) (lf 9298140896832749518900) (lf 31339772813353) (lf 31339772813353)) (node (lf 1712209) (lf 936826793187737614) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 8191102056431446442020) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1237127) (lf 3227943) (lf 1044953867785797680) (lf 1237127)) (node (lf 106113677910161) (lf 1135026961791287386) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691307167) (lf 13691043916) (lf 106115691307167) (lf 106115691307167)) (node (lf 8389369947) (lf 8560289130689348747284) (lf 8389369947) (lf 8389369947))) (node (node (lf 81604190059559036492267526) (lf 3457359) (lf 8191327255104513048646) (lf 81604190059559036492267526)) (node (lf 1400875) (lf 125354929586206) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 891816086956720188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930430971941) (lf 8117450180428713984022) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 86871553228934) (lf 3416479) (lf 86871553228934) (lf 86871553228934)) (node (lf 35737416622097) (lf 9298077843139431333934) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344237589254090412032012) (lf 5534689832924518449166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177957) (lf 8117315077937450762272) (lf 16175177957) (lf 16175177957))) (node (node (lf 990895282853200020) (lf 12080701492) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1531963) (lf 13690830902) (lf 1531963) (lf 1531963)) (node (lf 941365585509941392) (lf 8191246159524894654478) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980476092) (lf 8117423166527531106340) (lf 16980476092) (lf 16980476092)))) (node (node (node (lf 1106053) (lf 3309873) (lf 8191237175415384080440) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 1106022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592289) (lf 8855419056655101018196) (lf 4362592289) (lf 4362592289)) (node (lf 16980353237) (lf 6789122477532624715798) (lf 16980353237) (lf 16980353237))) (node (node (lf 2214731791) (lf 3359067) (lf 2214731791) (lf 2214731791)) (node (lf 26941055131661) (lf 864785690750533676) (lf 26941055131661) (lf 26941055131661)) (node (lf 113263121064070) (lf 7231790286609372577804) (lf 113263121064070) (lf 113263121064070)) (node (lf 57731273252903) (lf 7231844337501482516506) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805780629) (lf 10603446279) (lf 10805780629) (lf 10805780629)) (node (lf 3691405347) (lf 138550143057966) (lf 3691405347) (lf 3691405347)) (node (lf 8117504253868195217548) (lf 8191029986742780477454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 7674692299359418548256) (lf 7449927727) (lf 7449927727))) (node (node (lf 34636696870935) (lf 1026922976333217797) (lf 34636696870935) (lf 34636696870935)) (node (lf 104466155389082) (lf 112162668904506) (lf 104466155389082) (lf 104466155389082)) (node (lf 102762974726248130400632900) (lf 8191029990041315360788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3547567) (lf 1044926379994775590) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 8191246172719034187814) (lf 1204357)) (node (lf 105014166282383) (lf 1080976068271767559) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 8855365002464456196160) (lf 139100906021045) (lf 139100906021045)) (node (lf 12617996333166656897046) (lf 846758097833033748) (lf 12617996333166656897046) (lf 12617996333166656897046))) (node (node (lf 1812062219) (lf 3473723) (lf 8117504244514963456060) (lf 1812062219)) (node (lf 88858040197222780681601030) (lf 6862999530218191224862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624272032) (lf 131956025983066) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610177917086) (lf 8117315072439892623382) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (node (lf 1062952877763625100) (lf 116559775957036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564335817) (lf 6125057699778824273932) (lf 14564335817) (lf 14564335817)) (node (lf 1080992018976014504) (lf 8191201130125690634266) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14698111123) (lf 11543085063) (lf 14698111123) (lf 14698111123)) (node (lf 103366241058964) (lf 8855355988668131672116) (lf 103366241058964) (lf 103366241058964)) (node (lf 131406606508239) (lf 8191075022739054264334) (lf 131406606508239) (lf 131406606508239)) (node (lf 132506990739664) (lf 8117540257918819696672) (lf 132506990739664) (lf 132506990739664)))) (node (node (node (lf 172037) (lf 3211553) (lf 990895278289027120) (lf 172037)) (node (lf 8191210140627843104910) (lf 1135023663256404052) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356244535) (lf 1135012667535966272) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584816600607743361050) (lf 8560136008302017871892) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 8191327250706466537534) (lf 81000834017446539126980612)) (node (lf 3825541157) (lf 105563719991326) (lf 3825541157) (lf 3825541157)) (node (lf 97926090784102505085681668) (lf 747685507328426016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761889) (lf 7305757412386998288406) (lf 761889) (lf 761889))) (node (node (lf 14295441557) (lf 3359091) (lf 14295441557) (lf 14295441557)) (node (lf 131403384938639) (lf 98967723868206) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698504331) (lf 7231970430594467725324) (lf 14698504331) (lf 14698504331)) (node (lf 130857723052202) (lf 6125057710773940551712) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10805747853) (lf 98964972421172) (lf 10805747853) (lf 10805747853)) (node (lf 35737953542169) (lf 1080962874132447284) (lf 35737953542169) (lf 35737953542169)) (node (lf 7583965263) (lf 8117396132835138928654) (lf 7583965263) (lf 7583965263)) (node (lf 1777849) (lf 855774093315014692) (lf 1777849) (lf 1777849)))) (node (node (node (lf 139271) (lf 3375405) (lf 7010609525898806263864) (lf 139271)) (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (node (lf 864796144299262110) (lf 116562057658446) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241820749) (lf 6789095455934860443670) (lf 6241820749) (lf 6241820749))) (node (node (lf 113810124972175) (lf 3424597) (lf 8191327260602071187536) (lf 113810124972175)) (node (lf 3959775267) (lf 131951999451166) (lf 3959775267) (lf 3959775267)) (node (lf 1630279) (lf 999902478013808700) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 8117504223624242528278) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3825410071) (lf 3539325) (lf 3825410071) (lf 3825410071)) (node (lf 62126769446957) (lf 8043735274921919152174) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082885) (lf 5682272792713718054926) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 855771894291759136) (lf 16980484325) (lf 16980484325))) (node (node (lf 1302559) (lf 8926314550) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 704566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1080978823225868432) (lf 8191345238716696985614) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1024113) (lf 8117450188125295378468) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1646727) (lf 3473717) (lf 8191327247407931654200) (lf 1646727)) (node (lf 95119098552483) (lf 16912449541) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221944865) (lf 1135023662652244052) (lf 35738221944865) (lf 35738221944865)) (node (lf 6376087639) (lf 7674566193072293806102) (lf 6376087639) (lf 6376087639))) (node (node (lf 3288473613) (lf 3490139) (lf 3288473613) (lf 3288473613)) (node (lf 33538393350157) (lf 7527109346167288709164) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416071) (lf 6789077436038792790028) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 8191075029336124031002) (lf 1908841) (lf 1908841))) (node (node (lf 14563942553) (lf 94566925910060) (lf 14563942553) (lf 14563942553)) (node (lf 33538661834773) (lf 981883680853508148) (lf 33538661834773) (lf 33538661834773)) (node (lf 8707854109071898083468) (lf 693632411162066958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040714415) (lf 8560136014899087638560) (lf 16040714415) (lf 16040714415))) (node (node (lf 52231030431771) (lf 12482723845) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723839311931) (lf 981886979388653626) (lf 68723839311931) (lf 68723839311931)) (node (lf 102762974726248130400518164) (lf 720657307461222420) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227913) (lf 8191183122324250886182) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 7969840207837843128358) (lf 90119)) (node (lf 86440483642843358226989070) (lf 105558888153095) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723839311925) (lf 9298185936127558189114) (lf 68723839311925) (lf 68723839311925)) (node (lf 120960776315076) (lf 738671705970737172) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 1253521) (lf 3473719) (lf 7305766440476973973564) (lf 1253521)) (node (lf 99517413531813) (lf 774706000950558750) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362543137) (lf 1080983764853276758) (lf 4362543137) (lf 4362543137)) (node (lf 6375989279) (lf 6125057705276382412822) (lf 6375989279) (lf 6375989279))) (node (node (lf 9731956877) (lf 3473761) (lf 9731956877) (lf 9731956877)) (node (lf 95119232770189) (lf 8855301941074556616748) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028805) (lf 8117243009348296425484) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 8191093043734633545754) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 50029859659787) (lf 954857687928700972) (lf 50029859659787) (lf 50029859659787)) (node (lf 31339638464533) (lf 8855274923874838855732) (lf 31339638464533) (lf 31339638464533)) (node (lf 43435743043599) (lf 8117261024846317568014) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161873) (lf 8191210140623480274976) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1335431) (lf 3211543) (lf 8191345251910836518950) (lf 1335431)) (node (lf 122606218076311) (lf 13690830855) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953559221) (lf 9298113881832055013440) (lf 12953559221) (lf 12953559221)) (node (lf 14564368585) (lf 6936804515414115024916) (lf 14564368585) (lf 14564368585))) (node (node (lf 10403045515) (lf 3309885) (lf 8560262131081817030716) (lf 10403045515)) (node (lf 783718705347707014) (lf 1134993975837900830) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13356277955) (lf 138553766936676) (lf 13356277955) (lf 13356277955)) (node (lf 6376071249) (lf 936831191234248726) (lf 6376071249) (lf 6376071249))) (node (node (lf 84672462880915) (lf 3228009) (lf 84672462880915) (lf 84672462880915)) (node (lf 61026184060967) (lf 9298140892434703007788) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107537483) (lf 7010510422517748121612) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 8191210137324945391642) (lf 811083) (lf 811083))) (node (node (lf 8043618172539877081226) (lf 864786794892754990) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638307581975) (lf 8412670159695316156468) (lf 34638307581975) (lf 34638307581975)) (node (lf 131405532684431) (lf 6936723447322287325198) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 8560289137286418513952) (lf 811059) (lf 811059)))) (node (node (node (lf 1351813) (lf 3195173) (lf 999903577189630000) (lf 1351813)) (node (lf 2214846481) (lf 14228185172) (lf 2214846481) (lf 2214846481)) (node (lf 35738356146207) (lf 8043735291414593568844) (lf 35738356146207) (lf 35738356146207)) (node (lf 122060556427418) (lf 7969885233938512265236) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 13758734477) (lf 3375437) (lf 8191246189211708604484) (lf 13758734477)) (node (lf 11342766245) (lf 8855392005370522796062) (lf 11342766245) (lf 11342766245)) (node (lf 125907571876035) (lf 891803993939427366) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986931216839938277408) (lf 8560136009401529499670) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 47832447049751) (lf 3539315) (lf 47832447049751) (lf 47832447049751)) (node (lf 1071961176664260750) (lf 7822257252446690033710) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132458688525) (lf 8117450174931155845132) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194605) (lf 8117306070738196004896) (lf 7584194605) (lf 7584194605))) (node (node (lf 14832607393) (lf 927840488210939956) (lf 14832607393) (lf 14832607393)) (node (lf 106115288703129) (lf 1135009369000722486) (lf 106115288703129) (lf 106115288703129)) (node (lf 132505178595533) (lf 8191201123528620867598) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007675) (lf 7305739405685070168100) (lf 1007675) (lf 1007675)))) (node (node (node (lf 204817) (lf 3440943) (lf 8191201146618365050936) (lf 204817)) (node (lf 11476983971) (lf 1135032459349426276) (lf 11476983971) (lf 11476983971)) (node (lf 35738356260913) (lf 119860592590926) (lf 35738356260913) (lf 35738356260913)) (node (lf 139103053766869) (lf 7969687076654419230742) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 6420178585566483398790) (lf 3424599) (lf 8560280160873489334360) (lf 6420178585566483398790)) (node (lf 11611234443) (lf 7084360466799689891884) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 6936615359831718608908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757943210180) (lf 8191345243114743496726) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 3825475609) (lf 837756396002066439) (lf 3825475609) (lf 3825475609)) (node (lf 91882494649641645491159056) (lf 9298140893534214635566) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 130306155323589) (lf 6936651389728249266190) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1044923081459892256) (lf 15906480301) (lf 15906480301))) (node (node (lf 18144022421519) (lf 1105974) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559979) (lf 16107044918) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107586579) (lf 6051207677487115059220) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 8191345250811324891172) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 7305766428382346068006) (lf 155659)) (node (lf 88521357615255) (lf 12885991488) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900736126696767532) (lf 138550948364346) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 120960574849172) (lf 8117306064141126238228) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 1646745) (lf 3211577) (lf 8117450201319434911804) (lf 1646745)) (node (lf 6641602578041397330052) (lf 9297933719155262193694) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421857) (lf 835670) (lf 106115691421857) (lf 106115691421857)) (node (lf 52232641437727) (lf 7010501420816051503126) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 14026940557) (lf 3391845) (lf 14026940557) (lf 14026940557)) (node (lf 130303739076749) (lf 8855355984270085161004) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512069) (lf 6789095450437302304780) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960348811304) (lf 936833390257504282) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10404224882845061103626) (lf 1026915279751708679) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93091568025198314593337364) (lf 864790090273521716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 6789122473134578204686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192074449) (lf 7969885240535582031904) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597579) (lf 3162395) (lf 990893079265738800) (lf 1597579)) (node (lf 105014031999119) (lf 13825064965) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980123837) (lf 1135012667535835200) (lf 16980123837) (lf 16980123837)) (node (lf 52233044189267) (lf 8191183112428646236180) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 13624369291) (lf 3547567) (lf 8117450202418946539582) (lf 13624369291)) (node (lf 95668720124038) (lf 9297996769550045495326) (lf 95668720124038) (lf 95668720124038)) (node (lf 1613893) (lf 846753702403866636) (lf 1613893) (lf 1613893)) (node (lf 6376005665) (lf 1044917583901753366) (lf 6376005665) (lf 6376005665))) (node (node (lf 10182981044251920580612) (lf 3391851) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 61027123585063) (lf 1080958476085936172) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980291) (lf 855760899175481356) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 8191246166121964421146) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14832378011) (lf 981880385204600878) (lf 14832378011) (lf 14832378011)) (node (lf 11437260579116744491030) (lf 1080962874132316212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8781650092566125297806) (lf 8117315068041846112270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566549) (lf 7010510435711887654948) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 319495) (lf 3326245) (lf 990906273405468720) (lf 319495)) (node (lf 10805829777) (lf 1106006) (lf 10805829777) (lf 10805829777)) (node (lf 34638307647519) (lf 9298140910026889052236) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 8560226080294565445652) (lf 1810525) (lf 1810525))) (node (node (lf 43432789811215) (lf 3359055) (lf 8191345268403510935620) (lf 43432789811215)) (node (lf 15637749925) (lf 10603905054) (lf 15637749925) (lf 15637749925)) (node (lf 117111747322053) (lf 846777891659677752) (lf 117111747322053) (lf 117111747322053)) (node (lf 811043) (lf 8191210135125922136086) (lf 811043) (lf 811043))) (node (node (lf 711652314142883974) (lf 3219847) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416622125) (lf 102266258800686) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132458639373) (lf 8191327223218675843084) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 7010510433512864399392) (lf 8389501005) (lf 8389501005))) (node (node (lf 14832607373) (lf 12080021509) (lf 14832607373) (lf 14832607373)) (node (lf 12953526441) (lf 105559961894966) (lf 12953526441) (lf 12953526441)) (node (lf 132505178579145) (lf 8117450176030667472910) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389369917) (lf 7231970443788607258660) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 598041) (lf 3211569) (lf 8191210153817619808312) (lf 598041)) (node (lf 55528894275619) (lf 138547525812326) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592313) (lf 138552290541646) (lf 4362592313) (lf 4362592313)) (node (lf 16980353243) (lf 6051252714582900473878) (lf 16980353243) (lf 16980353243))) (node (node (lf 7600842271574514024582) (lf 3178841) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12550758563) (lf 9297969755648862617644) (lf 12550758563) (lf 12550758563)) (node (lf 927851487757353094) (lf 5903624713299868942348) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129757741613220) (lf 6789122479731647971354) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10805780631) (lf 1134993976576671774) (lf 10805780631) (lf 10805780631)) (node (lf 3557187619) (lf 1135002771931316270) (lf 3557187619) (lf 3557187619)) (node (lf 130306155323533) (lf 7674521152677973508110) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 8117396142730743578656) (lf 7584211023) (lf 7584211023))) (node (node (lf 52229017165839) (lf 954865381221548037) (lf 52229017165839) (lf 52229017165839)) (node (lf 104466222637210) (lf 8043699252721969889338) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133264076821) (lf 6936651393026784149524) (lf 51133264076821) (lf 51133264076821)) (node (lf 3416479) (lf 972868784883105830) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 3293455) (lf 8191210143922015158310) (lf 548899)) (node (lf 88521357582479) (lf 981896877879017548) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472891) (lf 8855355995265201438784) (lf 139101174472891) (lf 139101174472891)) (node (lf 47834326425623) (lf 8117315071340380995604) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1006739467) (lf 3359035) (lf 7969885255928744820796) (lf 1006739467)) (node (lf 8412526040113757855876) (lf 9297942726354516951070) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115624304824) (lf 125358956118106) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967062686) (lf 6936723451720333836310) (lf 14967062686) (lf 14967062686))) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (node (lf 1062944631225090188) (lf 113261241024556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027399365) (lf 7674566187574735667212) (lf 14027399365) (lf 14027399365)) (node (lf 15638241449) (lf 8117396139432208695322) (lf 15638241449) (lf 15638241449))) (node (node (lf 12550660251) (lf 1135001673158066220) (lf 12550660251) (lf 12550660251)) (node (lf 103366442524836) (lf 9298023803242437673012) (lf 103366442524836) (lf 103366442524836)) (node (lf 122609573945543) (lf 7674566188674247294990) (lf 122609573945543) (lf 122609573945543)) (node (lf 1085498367919587536) (lf 8117504229121800667168) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 882808885621522480) (lf 7158066364012550996100)) (node (lf 7010483411371519295630) (lf 981901276059746388) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091053) (lf 119859653066816) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961290) (lf 7969840197942238478356) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 42334217707533) (lf 3227973) (lf 7969930293024530235454) (lf 42334217707533)) (node (lf 3825541159) (lf 864777995645616158) (lf 3825541159) (lf 3825541159)) (node (lf 55530505183301) (lf 846759201572618262) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241853473) (lf 8191183113528157863958) (lf 6241853473) (lf 6241853473))) (node (node (lf 14295408787) (lf 3539307) (lf 14295408787) (lf 14295408787)) (node (lf 96218744414351) (lf 138550008840236) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698537163) (lf 8117396131735627300876) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 8191327230915257237530) (lf 1958091) (lf 1958091))) (node (node (lf 12684845197) (lf 11678031918) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813337) (lf 119858847760436) (lf 31339772813337) (lf 31339772813337)) (node (lf 5436465229) (lf 990869989521489934) (lf 5436465229) (lf 5436465229)) (node (lf 7852433461) (lf 8560036937906308562980) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1368199) (lf 3260711) (lf 999920069864292400) (lf 1368199)) (node (lf 12953329817) (lf 1135026961187028999) (lf 12953329817) (lf 12953329817)) (node (lf 105015911243935) (lf 131955086458956) (lf 105015911243935) (lf 105015911243935)) (node (lf 51133398294605) (lf 5903651740395191353366) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 81605370651179753903570950) (lf 3490127) (lf 8191345269503022563398) (lf 81605370651179753903570950)) (node (lf 3154485291) (lf 1080950779504541726) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 936852083230507068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 8191237156723686408214) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 112161863598126) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114947084) (lf 5682263785514463297550) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980517101) (lf 8191102054232423186464) (lf 16980517101) (lf 16980517101))) (node (node (lf 990895282853200012) (lf 102263507337270) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 34638710399003) (lf 13825065014) (lf 34638710399003) (lf 34638710399003)) (node (lf 8855378520966094717072) (lf 8117504219226196017166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980345020) (lf 8191210142822503530532) (lf 16980345020) (lf 16980345020)))) (node (node (node (lf 1187975) (lf 3326257) (lf 8191246182614638837816) (lf 1187975)) (node (lf 88255274378863047984037892) (lf 16107044869) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 9298140914424935563348) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980353229) (lf 6936696430122569564182) (lf 16980353229) (lf 16980353229))) (node (node (lf 3288473615) (lf 3391835) (lf 3288473615) (lf 3288473615)) (node (lf 33538124898341) (lf 1135001672419295276) (lf 33538124898341) (lf 33538124898341)) (node (lf 113263053914246) (lf 8191020978444014092300) (lf 113263053914246) (lf 113263053914246)) (node (lf 13208364209916567371846) (lf 7674566195271317061658) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 12416393365) (lf 10604306462) (lf 12416393365) (lf 12416393365)) (node (lf 3691405331) (lf 864790088797044788) (lf 3691405331) (lf 3691405331)) (node (lf 8707800064226900869260) (lf 8559964868217642598414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 7969840204539308245024) (lf 7449731119) (lf 7449731119))) (node (node (lf 52228882915351) (lf 1026922978548154426) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548349) (lf 113262180548666) (lf 1548349) (lf 1548349)) (node (lf 102762089264516544363790356) (lf 5903651739295679725588) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3383707) (lf 6936804525309719674918) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 7969930279830390702118) (lf 1335429)) (node (lf 122606352326799) (lf 1135019265209892940) (lf 122606352326799) (lf 122606352326799)) (node (lf 12685107373) (lf 113262583201856) (lf 12685107373) (lf 12685107373)) (node (lf 12617996332616565440534) (lf 936830091722620948) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 9597722763) (lf 3506491) (lf 8191291220809935880252) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 8855247890182446678046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115490054304) (lf 138553095848026) (lf 106115490054304) (lf 106115490054304)) (node (lf 6376104025) (lf 8191102048734865047574) (lf 6376104025) (lf 6376104025))) (node (node (lf 5570224147) (lf 3457383) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 1080958476085805100) (lf 1433647) (lf 1433647)) (node (lf 15638077641) (lf 6936714439023520940044) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 7305766421785276301338) (lf 893027) (lf 893027))) (node (node (lf 12550627467) (lf 11543830572) (lf 12550627467) (lf 12550627467)) (node (lf 31339772796967) (lf 9298077846437966217268) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609573945487) (lf 8560009904213916385294) (lf 122609573945487) (lf 122609573945487)) (node (lf 958563) (lf 8191327234213792120864) (lf 958563) (lf 958563)))) (node (node (node (lf 303109) (lf 3244321) (lf 999902477677985840) (lf 303109)) (node (lf 8191210140627843072142) (lf 1135023663390621780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356244527) (lf 12885737536) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825607806998102042) (lf 8117423157731438084116) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9887797121270329483268) (lf 3211591) (lf 8191345265104976052286) (lf 9887797121270329483268)) (node (lf 7046766629) (lf 8043699237328807100446) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 846764697520144416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 729169) (lf 7674692293861860409366) (lf 729169) (lf 729169))) (node (node (lf 117110136316053) (lf 3391859) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458745999) (lf 864786790262161454) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043708269824413548682) (lf 8117414146134136815628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 738678303040503840) (lf 1941613) (lf 1941613))) (node (node (lf 12684894357) (lf 837768495663366196) (lf 12684894357) (lf 12684894357)) (node (lf 94298575369917379513745432) (lf 12080431156) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5436448841) (lf 8191183109130111352846) (lf 5436448841) (lf 5436448841)) (node (lf 15638143161) (lf 990882084149395492) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 204807) (lf 3440941) (lf 7231970454783723536440) (lf 204807)) (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (node (lf 105565935485086) (lf 1080977167783477326) (lf 105565935485086) (lf 105565935485086)) (node (lf 8389369941) (lf 6936669408524805292054) (lf 8389369941) (lf 8389369941))) (node (node (lf 113811198713999) (lf 3473749) (lf 8560262142076933308496) (lf 113811198713999)) (node (lf 3959775243) (lf 138549069316126) (lf 3959775243) (lf 3959775243)) (node (lf 47834058006599) (lf 1044938474623098940) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307766132933) (lf 8191291199919214952470) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5972893719) (lf 3383707) (lf 5972893719) (lf 5972893719)) (node (lf 62125695672337) (lf 9298113871936450363438) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510062301387) (lf 5903633721598635327502) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 936836688792387616) (lf 15906676941) (lf 15906676941))) (node (node (lf 18144022454295) (lf 138547391594550) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550665754) (lf 1135026961187029046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5839167571) (lf 8560280120191559106574) (lf 5839167571) (lf 5839167571)) (node (lf 8389533761) (lf 7969930278730879074340) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1187973) (lf 3522869) (lf 8191345261806441168952) (lf 1187973)) (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362575921) (lf 14227914836) (lf 4362575921) (lf 4362575921)) (node (lf 6376087631) (lf 7969714098252183502870) (lf 6376087631) (lf 6376087631))) (node (node (lf 5435957261) (lf 3539291) (lf 5435957261) (lf 5435957261)) (node (lf 33538124849165) (lf 837764094462738476) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286983) (lf 6936651388628737638412) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 8560009910810986151962) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14564139161) (lf 837764097616855084) (lf 14564139161) (lf 14564139161)) (node (lf 29140480991253) (lf 1135006070465806388) (lf 29140480991253) (lf 29140480991253)) (node (lf 1695823) (lf 6789095451536813932558) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7231979448788838760480) (lf 1974385) (lf 1974385))) (node (node (lf 34636696838159) (lf 12483338298) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064504365) (lf 12482953274) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510599237829) (lf 6789122476433113088020) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 8560118003799113007142) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 8117414160427787976742) (lf 155655)) (node (lf 86441664369572614550798358) (lf 1135012667535654919) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311917) (lf 125356808634426) (lf 68723839311917) (lf 68723839311917)) (node (lf 990910679573102740) (lf 6936714443421567451156) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 1384593) (lf 3506487) (lf 8117423179721670639676) (lf 1384593)) (node (lf 125905692598437) (lf 6862963501421172195358) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362477601) (lf 14630469718) (lf 4362477601) (lf 4362477601)) (node (lf 52232909938767) (lf 738672805482364950) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10805715087) (lf 3490145) (lf 10805715087) (lf 10805715087)) (node (lf 103915460059277) (lf 9298023798844391161900) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973352521) (lf 8191029985643268849676) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 7969741122048971030554) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 50031738740763) (lf 94566926172204) (lf 50031738740763) (lf 50031738740763)) (node (lf 64325255864341) (lf 9297996781644673400884) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232104501263) (lf 8191048001141289992206) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584161841) (lf 7674728328156437577760) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1597575) (lf 3227927) (lf 8560280133385698639910) (lf 1597575)) (node (lf 105014032031887) (lf 13691314252) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 116561118134336) (lf 139101174472885) (lf 139101174472885)) (node (lf 14564368537) (lf 7231952420594004721684) (lf 14564368537) (lf 14564368537))) (node (node (lf 11476787339) (lf 3350935) (lf 8191345264005464424508) (lf 11476787339)) (node (lf 783718705347707014) (lf 10603642910) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13624713411) (lf 16107044966) (lf 13624713411) (lf 13624713411)) (node (lf 778329) (lf 972859988790083606) (lf 778329) (lf 778329))) (node (node (lf 1220629) (lf 3309929) (lf 1220629) (lf 1220629)) (node (lf 34637904994319) (lf 119858310889516) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107553867) (lf 8117315066942334484492) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 7969876230037792391194) (lf 811051) (lf 811051))) (node (node (lf 10805797013) (lf 918829990421299246) (lf 10805797013) (lf 10805797013)) (node (lf 93694038668630720082395158) (lf 8855392017465150701620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8781650092566125297862) (lf 7010510423617259749390) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 747687701318516772) (lf 679987) (lf 679987)))) (node (node (node (lf 1613957) (lf 3227941) (lf 990899676335603760) (lf 1613957)) (node (lf 4362346527) (lf 138547391594582) (lf 4362346527) (lf 4362346527)) (node (lf 34638576148527) (lf 9298113888429124780108) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253801626) (lf 8191246162823429537812) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 7527046280383705464964) (lf 3440973) (lf 8191291225207982391364) (lf 7527046280383705464964)) (node (lf 12416524455) (lf 9298113863140357341214) (lf 12416524455) (lf 12416524455)) (node (lf 117111747289283) (lf 972868787232243750) (lf 117111747289283) (lf 117111747289283)) (node (lf 827491) (lf 7674701301061115166742) (lf 827491) (lf 827491))) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1071961176664227982) (lf 8043618181331607306286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132727140421) (lf 8191237151226128269324) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 8191093047033168429088) (lf 8389501029) (lf 8389501029))) (node (node (lf 12684796045) (lf 1026919680013271092) (lf 12684796045) (lf 12684796045)) (node (lf 12953526453) (lf 12482723894) (lf 12953526453) (lf 12953526453)) (node (lf 114912858316945) (lf 8117423154432903200782) (lf 114912858316945) (lf 114912858316945)) (node (lf 2072701) (lf 8117396144929766834212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 335889) (lf 3457327) (lf 8560136028093227171896) (lf 335889)) (node (lf 93469629776035) (lf 15301910628) (lf 93469629776035) (lf 93469629776035)) (node (lf 4362592317) (lf 125358150811726) (lf 4362592317) (lf 4362592317)) (node (lf 14832853205) (lf 8117261029244364079126) (lf 14832853205) (lf 14832853205))) (node (node (lf 7600770206283894702214) (lf 3473751) (lf 8560289170271767347292) (lf 7600770206283894702214)) (node (lf 11745452195) (lf 7527082324569524437036) (lf 11745452195) (lf 11745452195)) (node (lf 98531217821732469624815622) (lf 8117206980551277395980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 129757943210148) (lf 8560280124589605617686) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 5972959257) (lf 864777994168942599) (lf 5972959257) (lf 5972959257)) (node (lf 91882494649641645356941328) (lf 119858445107246) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 114912724033677) (lf 7010438366023221690382) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007367613317292) (lf 6936804522011184791584) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 34636831121431) (lf 864793387331960839) (lf 34636831121431) (lf 34636831121431)) (node (lf 105016045559963) (lf 16912449590) (lf 105016045559963) (lf 105016045559963)) (node (lf 1744981) (lf 6124994653782087483412) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 8560280132286187012132) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286731) (lf 3211535) (lf 7674701309857208188966) (lf 286731)) (node (lf 88521357615247) (lf 12885426183) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 7600977398250670227520) (lf 106115557187765) (lf 106115557187765)) (node (lf 52232775721031) (lf 8191093040436098662420) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1646761) (lf 3227961) (lf 8191237177614407335996) (lf 1646761)) (node (lf 8412490009117514285188) (lf 94568603549726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691389089) (lf 16107044950) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245034143) (lf 8117306065240637866006) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 14027071633) (lf 3424613) (lf 14027071633) (lf 14027071633)) (node (lf 130304812884109) (lf 9298077842039919706156) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399367) (lf 8191048000041778364428) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960214593576) (lf 999883785980215322) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10404368998033136959498) (lf 94566926303276) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93091568025196665124454420) (lf 8043645206227906461748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912858300615) (lf 6936696425724523053070) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 8117459193125526880288) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1335443) (lf 3244315) (lf 999900278654697520) (lf 1335443)) (node (lf 122606218043535) (lf 13825515598) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 12885606464) (lf 12685058221) (lf 12685058221)) (node (lf 52233044189211) (lf 7231970434992514236436) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 7453250302387237781643) (lf 3359043) (lf 8191237178713918963774) (lf 7453250302387237781643)) (node (lf 1384489) (lf 102265185058846) (lf 1384489) (lf 1384489)) (node (lf 55530505150531) (lf 846754801915494414) (lf 55530505150531) (lf 55530505150531)) (node (lf 778273) (lf 6936804516513626652694) (lf 778273) (lf 778273))) (node (node (lf 10182981059645284720644) (lf 3441003) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 91277957943850287122169894) (lf 11543560236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698520779) (lf 936825693676109836) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 8191291202118238208026) (lf 1958125) (lf 1958125))) (node (node (lf 10403094669) (lf 1026916381478387758) (lf 10403094669) (lf 10403094669)) (node (lf 1515577) (lf 12080300084) (lf 1515577) (lf 1515577)) (node (lf 8781650092566125265038) (lf 8191102044336818536462) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566517) (lf 7969741127546529169444) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 581639) (lf 3162407) (lf 999913472794427440) (lf 581639)) (node (lf 12953329823) (lf 1026940570734198874) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405487) (lf 119860458373196) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241869909) (lf 8191327227616722354196) (lf 6241869909) (lf 6241869909))) (node (node (lf 43433863553039) (lf 3408207) (lf 8117504250012521594950) (lf 43433863553039)) (node (lf 15637881001) (lf 9298140884738121613342) (lf 15637881001) (lf 15637881001)) (node (lf 125907840344261) (lf 855787289937690684) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 7674728322658879438870) (lf 1876069) (lf 1876069))) (node (node (lf 83573018345606) (lf 3375485) (lf 83573018345606) (lf 83573018345606)) (node (lf 26941189365777) (lf 105564793733166) (lf 26941189365777) (lf 26941189365777)) (node (lf 59929625468941) (lf 8191345237617185357836) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389500973) (lf 7674593220167616217120) (lf 8389500973) (lf 8389500973))) (node (node (lf 846764701211852940) (lf 12080685108) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12953526425) (lf 1135012667535654966) (lf 12953526425) (lf 12953526425)) (node (lf 132505178579089) (lf 8191237152325639897102) (lf 132505178579089) (lf 132505178579089)) (node (lf 114852565098911132447113276) (lf 8117414159328276348964) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 598057) (lf 3244337) (lf 7969876246530466807864) (lf 598057)) (node (lf 55528894308389) (lf 835589) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 1135023662652112980) (lf 35738356162593) (lf 35738356162593)) (node (lf 139103053717709) (lf 6125039690877872898070) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 1187857) (lf 3211609) (lf 1187857) (lf 1187857)) (node (lf 12550758539) (lf 98967589650476) (lf 12550758539) (lf 12550758539)) (node (lf 927851487757353094) (lf 6051198665889813790732) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029942616135) (lf 6936696432321592819738) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12416393367) (lf 10603446277) (lf 12416393367) (lf 12416393367)) (node (lf 3557187603) (lf 11677777966) (lf 3557187603) (lf 3557187603)) (node (lf 130306960629901) (lf 7969669057857863204878) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 8191183119025716002848) (lf 7584210991) (lf 7584210991))) (node (node (lf 52231030448159) (lf 954865384510095418) (lf 52231030448159) (lf 52231030448159)) (node (lf 855787295844155546) (lf 8412634134196832010298) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 48933972254741) (lf 7969669061156398088212) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 990883183661023270) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 8117450189224807006246) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 981896878013235276) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399665325) (lf 9298077853035035983936) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232641372183) (lf 8191102047635353419796) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1812045835) (lf 3391803) (lf 8191246184813662093372) (lf 1812045835)) (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 869299194305118368) (lf 14630568026) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 122610177917086) (lf 7010510428015306260502) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (node (lf 1062952877763674252) (lf 8043735273822407524396) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564270277) (lf 8117288045344570212364) (lf 14564270277) (lf 14564270277)) (node (lf 16175145161) (lf 8191183115727181119514) (lf 16175145161) (lf 16175145161))) (node (node (lf 14698143899) (lf 11543085061) (lf 14698143899) (lf 14698143899)) (node (lf 103366442524820) (lf 105565196386356) (lf 103366442524820) (lf 103366442524820)) (node (lf 131405666967751) (lf 7969714093854136991758) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507124990160) (lf 8191291205416773091360) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 1089541) (lf 3490079) (lf 936852081955274800) (lf 1089541)) (node (lf 8191075032088930599054) (lf 1026937272199315540) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697964) (lf 9298185939426093072448) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 104576584825608357357961242) (lf 8117414150532183326740) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 8191291221909447508030) (lf 9887652990688889487364)) (node (lf 7046766631) (lf 8855301933377975222302) (lf 7046766631) (lf 7046766631)) (node (lf 55531042054213) (lf 999881587292880918) (lf 55531042054213) (lf 55531042054213)) (node (lf 761937) (lf 7010609507207108591638) (lf 761937) (lf 761937))) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015105904783) (lf 810743594062610478) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893197963) (lf 8191183108030599725068) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 8191345245313766752282) (lf 1958059) (lf 1958059))) (node (node (lf 14832328845) (lf 11677319175) (lf 14832328845) (lf 14832328845)) (node (lf 35737953558569) (lf 9298185932829023305780) (lf 35737953558569) (lf 35737953558569)) (node (lf 62127843434573) (lf 999877188910448654) (lf 62127843434573) (lf 62127843434573)) (node (lf 1908953) (lf 828752495148138532) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1630343) (lf 3309863) (lf 1044956066809086000) (lf 1630343)) (node (lf 12953329809) (lf 1135026961925505114) (lf 12953329809) (lf 12953329809)) (node (lf 105565935583406) (lf 138552156323916) (lf 105565935583406) (lf 105565935583406)) (node (lf 68725718605909) (lf 6051225692985136201750) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 81605370723245044590043142) (lf 3375445) (lf 8560289158177139441734) (lf 81605370723245044590043142)) (node (lf 3959791659) (lf 10604036126) (lf 3959791659) (lf 3959791659)) (node (lf 8412670170696942895236) (lf 972880880249536572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280644) (lf 8117459187627968741398) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1677910037) (lf 3473789) (lf 1677910037) (lf 1677910037)) (node (lf 35737416605737) (lf 9298086850338686091310) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827939107644646129676) (lf 5903624714399380570126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 828750296124882976) (lf 16175177933) (lf 16175177933))) (node (node (lf 990895282450497676) (lf 112159112134710) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 33539064422427) (lf 14227767350) (lf 33539064422427) (lf 33539064422427)) (node (lf 1080978823360118928) (lf 8117540248023215046670) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 139104060407996) (lf 7674728330355460833316) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1253511) (lf 3375413) (lf 8191291218610912624696) (lf 1253511)) (node (lf 88255274414891845003001860) (lf 16107217008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222010401) (lf 119860995244116) (lf 35738222010401) (lf 35738222010401)) (node (lf 1135028616763703500) (lf 7010483406417541988374) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 5435957263) (lf 3440987) (lf 5435957263) (lf 5435957263)) (node (lf 33538393350181) (lf 11543167020) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 5682272791614206427148) (lf 1646665) (lf 1646665)) (node (lf 13208364209916567371814) (lf 7969714100451206758426) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 14563877013) (lf 783720902088310828) (lf 14563877013) (lf 14563877013)) (node (lf 1482805) (lf 918833285130797108) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 5903651735997144842254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194319) (lf 8117414157129253093408) (lf 16175194319) (lf 16175194319))) (node (node (lf 34636696870927) (lf 1135009369000722439) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738222026805) (lf 8043735281518988918842) (lf 35738222026805) (lf 35738222026805)) (node (lf 102762974726248130400632852) (lf 8191048004439824875540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3178761) (lf 7231952430489609371686) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 8191291208715307974694) (lf 1597573)) (node (lf 122608365609119) (lf 1135019265344110668) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021037) (lf 954868679890862144) (lf 139100906021037) (lf 139100906021037)) (node (lf 1777753) (lf 972858889278455828) (lf 1777753) (lf 1777753))) (node (node (lf 10403029131) (lf 3522875) (lf 8560226102284798001212) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 9297969747952281223198) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 1135032458745266276) (lf 1597507) (lf 1597507)) (node (lf 6376104017) (lf 828744798566744086) (lf 6376104017) (lf 6376104017))) (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (node (lf 26941189349391) (lf 1135001672419557420) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638143177) (lf 7010501415318493364236) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 7674701303260138422298) (lf 893003) (lf 893003))) (node (node (lf 14698111115) (lf 810743599364210734) (lf 14698111115) (lf 14698111115)) (node (lf 34638441930791) (lf 112162266251316) (lf 34638441930791) (lf 34638441930791)) (node (lf 131405666967695) (lf 6936714440123032567822) (lf 131405666967695) (lf 131405666967695)) (node (lf 958547) (lf 8560262115688654241824) (lf 958547) (lf 958547)))) (node (node (node (lf 565253) (lf 3277089) (lf 1044938474622779440) (lf 565253)) (node (lf 8191210140077751713934) (lf 14227767301) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244511) (lf 131954281152576) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610379350171) (lf 8191210134026410508308) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 11610988683) (lf 3227975) (lf 8560280146579838173246) (lf 11610988683)) (node (lf 3825606697) (lf 9298077834343338311710) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115941660810297348) (lf 846766896543399972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 5973352481) (lf 7969840199041750106134) (lf 5973352481) (lf 5973352481))) (node (node (lf 14295670933) (lf 3424627) (lf 14295670933) (lf 14295670933)) (node (lf 855780147877691534) (lf 1026916379263418414) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 8191201122429109239820) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 6789140497428692369440) (lf 7584194661) (lf 7584194661))) (node (node (lf 14832378005) (lf 864790093427638324) (lf 14832378005) (lf 14832378005)) (node (lf 11511056563710617518104) (lf 131953475846196) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7583965261) (lf 7010609502809062080526) (lf 7583965261) (lf 7583965261)) (node (lf 15571026104) (lf 999889283538354212) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 335879) (lf 3457325) (lf 7305757431078695960632) (lf 335879)) (node (lf 87650737709102135901454371) (lf 125353251881060) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015844126878) (lf 1135020364117229646) (lf 105015844126878) (lf 105015844126878)) (node (lf 8389369933) (lf 7010456384819777716246) (lf 8389369933) (lf 8389369933))) (node (node (lf 113810124955787) (lf 3490133) (lf 8191345275000580702288) (lf 113810124955787)) (node (lf 11745468587) (lf 783720896786710572) (lf 11745468587) (lf 11745468587)) (node (lf 56630687899719) (lf 5534662810227242549260) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 8560226081394077073430) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2214797333) (lf 8925921287) (lf 2214797333) (lf 2214797333)) (node (lf 91880723694654925561987088) (lf 116559910174766) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912724082829) (lf 6051207674188580175886) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 972865486348222496) (lf 15906676909) (lf 15906676909))) (node (node (lf 18144022454287) (lf 138547525812278) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550600218) (lf 14630469686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6107603027) (lf 8560289127390813863950) (lf 6107603027) (lf 6107603027)) (node (lf 1024065) (lf 8191291207615796346916) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1253509) (lf 3359031) (lf 8560280143281303289912) (lf 1253509)) (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575905) (lf 9298239993616737894484) (lf 4362575905) (lf 4362575905)) (node (lf 6376087583) (lf 8117288050842128351254) (lf 6376087583) (lf 6376087583))) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 8855274919476792344620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 7010438364923710062604) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 6125057707475405668378) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7969822190145161576596) (lf 837764092583575559) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286629) (lf 12080037940) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232238784583) (lf 7010456380421731205134) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129856913489) (lf 7674701306558673305632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52228882882575) (lf 12482723847) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860085) (lf 8855419042361449857082) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510599237781) (lf 6936696429023057936404) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293449) (lf 7010609516003201613862) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286727) (lf 3260685) (lf 8191201136722760400934) (lf 286727)) (node (lf 86441664369572614550798350) (lf 1135012668274344000) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570810925) (lf 12483084346) (lf 68723570810925) (lf 68723570810925)) (node (lf 120960776315028) (lf 7231862348601457147924) (lf 120960776315028) (lf 120960776315028))) (node (node (lf 1646737) (lf 3522871) (lf 8191210156016643063868) (lf 1646737)) (node (lf 125906229469349) (lf 7084324430306089467934) (lf 125906229469349) (lf 125906229469349)) (node (lf 96716463925156082222497824) (lf 1135032458745249878) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 52232909938719) (lf 6789140491931134230550) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 14026940559) (lf 3514795) (lf 14026940559) (lf 14026940559)) (node (lf 103915460010125) (lf 105564659515436) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047094345) (lf 5903651734897633214476) (lf 7047094345) (lf 7047094345)) (node (lf 108807456308923179341512744) (lf 8117315074638915878938) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 50031738707987) (lf 981879285692973100) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465414) (lf 6125039686479826386958) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 8117450185926272122912) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1204363) (lf 3277079) (lf 846777889042399280) (lf 1204363)) (node (lf 122606218076303) (lf 1026933973664432206) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559213) (lf 1026926274868330560) (lf 12953559213) (lf 12953559213)) (node (lf 119311240331416) (lf 7969822183543728963604) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 13624270987) (lf 3375425) (lf 8560280145480326545468) (lf 13624270987)) (node (lf 92370185240710) (lf 7084387480700872769566) (lf 92370185240710) (lf 92370185240710)) (node (lf 13624729795) (lf 16912449638) (lf 13624729795) (lf 13624729795)) (node (lf 6376071201) (lf 990874387568001046) (lf 6376071201) (lf 6376071201))) (node (node (lf 46732801155093) (lf 3342697) (lf 46732801155093) (lf 46732801155093)) (node (lf 61027123601455) (lf 9298185928430976794668) (lf 61027123601455) (lf 61027123601455)) (node (lf 6107521035) (lf 8191102043237306908684) (lf 6107521035) (lf 6107521035)) (node (lf 1007691) (lf 8191237158922709663770) (lf 1007691) (lf 1007691))) (node (node (lf 10805797005) (lf 954858787440328750) (lf 10805797005) (lf 10805797005)) (node (lf 11437260579666835947558) (lf 116560312827956) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8191291231262545068174) (lf 7674593210272011567118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13651140117477859147826) (lf 6789149506826970382372) (lf 13651140117477859147826) (lf 13651140117477859147826)))) (node (node (node (lf 122887) (lf 3260709) (lf 999906875724562480) (lf 122887)) (node (lf 10625612834976808763408) (lf 138547525812310) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 34638576148511) (lf 116561923440716) (lf 34638576148511) (lf 34638576148511)) (node (lf 120960977551514) (lf 7969930269934786052116) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 1171471) (lf 3457357) (lf 8117540277710028996676) (lf 1171471)) (node (lf 15637749927) (lf 116558836432926) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 999890383385903142) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 7969849206241004863510) (lf 843875) (lf 843875))) (node (node (lf 84023517438318590189256710) (lf 3449251) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959233624260750) (lf 8412553062806469427246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 8117459182130410602508) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 747685502295261216) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832279693) (lf 98964972814388) (lf 14832279693) (lf 14832279693)) (node (lf 12416622761) (lf 105558888153142) (lf 12416622761) (lf 12416622761)) (node (lf 132505178595529) (lf 8191210130727875624974) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566557) (lf 8560118002699601379364) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 598033) (lf 3522863) (lf 7674701319752812838968) (lf 598033)) (node (lf 1351717) (lf 15301927012) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 13825261646) (lf 35738356228145) (lf 35738356228145)) (node (lf 139103053766861) (lf 8191048005539336503318) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 7600842263877932630150) (lf 3490135) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550791339) (lf 810742496698466348) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821735768226848774) (lf 8190993956846249820172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062977070777794724) (lf 8560289131788860375062) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 5973155865) (lf 981871586225405959) (lf 5973155865) (lf 5973155865)) (node (lf 3691421747) (lf 9298185929530488422446) (lf 3691421747) (lf 3691421747)) (node (lf 130306960662733) (lf 7231799294908138962958) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 7010591498306157215776) (lf 1957999) (lf 1957999))) (node (node (lf 52229017165847) (lf 918836583665713157) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015911211163) (lf 9298023806540972556346) (lf 105015911211163) (lf 105015911211163)) (node (lf 51132995624981) (lf 675621311187435540) (lf 51132995624981) (lf 51132995624981)) (node (lf 3260675) (lf 828753594659766310) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3244303) (lf 7969849215037097885734) (lf 286739)) (node (lf 105014166282395) (lf 12886007872) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187757) (lf 7822338327135587500096) (lf 106115557187757) (lf 106115557187757)) (node (lf 52232775720983) (lf 6789149498030877360148) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 7379454317793767374980) (lf 3277113) (lf 8560172059089269456956) (lf 7379454317793767374980)) (node (lf 8412526037914533249156) (lf 783713200205316126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 16912449622) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967062734) (lf 8191093041535610290198) (lf 14967062734) (lf 14967062734))) (node (node (lf 936836693155233932) (lf 3457381) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 846771849111306380) (lf 112161729380396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564270279) (lf 720652909414711308) (lf 14564270279) (lf 14564270279)) (node (lf 16175145189) (lf 1044919782925008922) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671579283) (lf 1080958476085460999) (lf 10671579283) (lf 10671579283)) (node (lf 101716973625493) (lf 8412580087702768582708) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609573945547) (lf 7010483402019495477262) (lf 122609573945547) (lf 122609573945547)) (node (lf 1085498367919587536) (lf 8191246169420499304480) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1597587) (lf 3277083) (lf 1044936275599491120) (lf 1597587)) (node (lf 122608365592727) (lf 13825064967) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100905971885) (lf 981890278728876096) (lf 139100905971885) (lf 139100905971885)) (node (lf 51133398278171) (lf 7305757411287486660628) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 1155085) (lf 3178821) (lf 8117459209618201296958) (lf 1155085)) (node (lf 2751782949) (lf 7527136360068471586846) (lf 2751782949) (lf 2751782949)) (node (lf 55531042021443) (lf 846758100450377748) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241853521) (lf 7674674279463350894614) (lf 6241853521) (lf 6241853521))) (node (node (lf 10268876947) (lf 3457387) (lf 10268876947) (lf 10268876947)) (node (lf 91277957943850287122169870) (lf 9298239971626505338924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 999876089398820876) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 8560226083593100328986) (lf 1941707) (lf 1941707))) (node (node (lf 12684845205) (lf 95666437931054) (lf 12684845205) (lf 12684845205)) (node (lf 35737953558581) (lf 8855419039062914973748) (lf 35737953558581) (lf 35737953558581)) (node (lf 8781650092016033906830) (lf 846754799298150414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852564565) (lf 8117315080136474017828) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1171591) (lf 3211559) (lf 999917870841004080) (lf 1171591)) (node (lf 106113677910169) (lf 119855693742170) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691405471) (lf 125358016593996) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869901) (lf 8191345242015231868948) (lf 6241869901) (lf 6241869901))) (node (node (lf 43433863667727) (lf 3440975) (lf 8117540278809540624454) (lf 43433863667727)) (node (lf 1044936279962468516) (lf 119857371365406) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125908377247941) (lf 882808887701962812) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930430971973) (lf 7969876227838769135638) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 86871620378758) (lf 3391869) (lf 86871620378758) (lf 86871620378758)) (node (lf 62125695688749) (lf 8043699246124900122670) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947140) (lf 8560280119092047478796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 7969741125347505913888) (lf 7315497005) (lf 7315497005))) (node (node (lf 990879889287708812) (lf 12080021511) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 864792845361676440) (lf 12885426230) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1080978823360118984) (lf 8117459183229922230286) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980476124) (lf 8191201135623248773156) (lf 16980476124) (lf 16980476124)))) (node (node (node (lf 79791760605869320014184452) (lf 3260721) (lf 8117450199120411656248) (lf 79791760605869320014184452)) (node (lf 55528894341157) (lf 1089638) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592305) (lf 14227783764) (lf 4362592305) (lf 4362592305)) (node (lf 14832804045) (lf 720658406972850198) (lf 14832804045) (lf 14832804045))) (node (node (lf 1140973581) (lf 3293529) (lf 1140973581) (lf 1140973581)) (node (lf 1417261) (lf 837764092583657516) (lf 1417261) (lf 1417261)) (node (lf 109964519030918) (lf 6936642381429482881036) (lf 109964519030918) (lf 109964519030918)) (node (lf 61029942616103) (lf 7010483408616565243930) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14563877015) (lf 10604290078) (lf 14563877015) (lf 14563877015)) (node (lf 3959873587) (lf 131953073193006) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898132676) (lf 8117243010447808053262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 7010609512704666730528) (lf 7449927759) (lf 7449927759))) (node (node (lf 17044242358287) (lf 981886979388424199) (lf 17044242358287) (lf 17044242358287)) (node (lf 103366643761306) (lf 9298077849736501100602) (lf 103366643761306) (lf 103366643761306)) (node (lf 51132995510293) (lf 8117243013746342936596) (lf 51132995510293) (lf 51132995510293)) (node (lf 3514795) (lf 999890383049981990) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 8191237165519779430438) (lf 1138821)) (node (lf 122606352326807) (lf 1026932874152804428) (lf 122606352326807) (lf 122606352326807)) (node (lf 12685107381) (lf 112163071557696) (lf 12685107381) (lf 12685107381)) (node (lf 12617996333166656897094) (lf 828743699055116308) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 2885787659) (lf 3440955) (lf 7969930291925018607676) (lf 2885787659)) (node (lf 56628540203047) (lf 810734797969588254) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115624304800) (lf 9298239996915272777818) (lf 106115624304800) (lf 106115624304800)) (node (lf 14966964382) (lf 7305658333195195957270) (lf 14966964382) (lf 14966964382))) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (node (lf 8707709974640019669132) (lf 9298113870836938735660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012101) (lf 8191075021639542636556) (lf 15638012101) (lf 15638012101)) (node (lf 16175145129) (lf 7010609509406131847194) (lf 16175145129) (lf 16175145129))) (node (node (lf 12550627475) (lf 11543814188) (lf 12550627475) (lf 12550627475)) (node (lf 101167217803412) (lf 8043699249423435006004) (lf 101167217803412) (lf 101167217803412)) (node (lf 114912858267791) (lf 8117288046444081840142) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507124957392) (lf 8560226086891635212320) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 106501) (lf 3178785) (lf 972880879511109680) (lf 106501)) (node (lf 8191210140627843104918) (lf 116557158858836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 125357211287616) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 8191201126827155750932) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 9887797105876965343236) (lf 3342661) (lf 8117540274411494113342) (lf 9887797105876965343236)) (node (lf 3288670245) (lf 9298023791147809767454) (lf 3288670245) (lf 3288670245)) (node (lf 55531042086981) (lf 846761398985261082) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241787937) (lf 7231970436092025864214) (lf 6241787937) (lf 6241787937))) (node (node (lf 12147957909) (lf 3482023) (lf 12147957909) (lf 12147957909)) (node (lf 105015105872015) (lf 8855247898978539700270) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698504387) (lf 7010609501709550452748) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 8560289133987883630618) (lf 1663147) (lf 1663147))) (node (node (lf 14832607387) (lf 11678048302) (lf 14832607387) (lf 14832607387)) (node (lf 35737953558553) (lf 125356405981236) (lf 35737953558553) (lf 35737953558553)) (node (lf 5436465225) (lf 7674674275065304383502) (lf 5436465225) (lf 5436465225)) (node (lf 1908921) (lf 846766893926055972) (lf 1908921) (lf 1908921)))) (node (node (node (lf 57349) (lf 3326247) (lf 1044957166320730160) (lf 57349)) (node (lf 864779649745617040) (lf 14630821978) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105565935583390) (lf 9298113889528636407886) (lf 105565935583390) (lf 105565935583390)) (node (lf 68725718605901) (lf 693636809208578070) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 96217938927759) (lf 3391829) (lf 8117540284307098763344) (lf 96217938927759)) (node (lf 3959808043) (lf 9298239963929923944478) (lf 3959808043) (lf 3959808043)) (node (lf 8412670172896167501956) (lf 990895278759051324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304280612) (lf 8191246163922941165590) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214797335) (lf 3506557) (lf 2214797335) (lf 2214797335)) (node (lf 62125695672361) (lf 113261375242286) (lf 62125695672361) (lf 62125695672361)) (node (lf 100344827939109294114897932) (lf 8191020979543525720078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177901) (lf 846764694902800416) (lf 16175177901) (lf 16175177901))) (node (node (lf 990895282853150860) (lf 125353251864630) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 34638576115739) (lf 138546787303478) (lf 34638576115739) (lf 34638576115739)) (node (lf 1080978823360086160) (lf 8191327224318187470862) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 139104060407996) (lf 7969876235535350530084) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1384583) (lf 3424565) (lf 8117540271112959230008) (lf 1384583)) (node (lf 88255274414894044227608580) (lf 16107233392) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362575929) (lf 125358553464916) (lf 4362575929) (lf 4362575929)) (node (lf 1826911) (lf 7231844335302459260950) (lf 1826911) (lf 1826911))) (node (node (lf 2214731789) (lf 3473755) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 7084387488397454164012) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 5903633720499123699724) (lf 4899528773) (lf 4899528773)) (node (lf 13208364209366475784230) (lf 8117288053041151606810) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 12416458905) (lf 810742499852582956) (lf 12416458905) (lf 12416458905)) (node (lf 33538661834789) (lf 98961818304564) (lf 33538661834789) (lf 33538661834789)) (node (lf 8707854107422429315212) (lf 6051225688587089690638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 8191201133424225517600) (lf 16175194287) (lf 16175194287))) (node (node (lf 52228882915343) (lf 1135009369739460666) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 116560715481146) (lf 35738222026797) (lf 35738222026797)) (node (lf 102762974726246480931749908) (lf 6051252713483388846100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211529) (lf 8117396146029278461990) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 8191327237512327004198) (lf 1138823)) (node (lf 87421577519247) (lf 13690830853) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091067) (lf 8043735284817523802176) (lf 16980091067) (lf 16980091067)) (node (lf 5973401685) (lf 999880487445331988) (lf 5973401685) (lf 5973401685))) (node (node (lf 11476770955) (lf 3195197) (lf 8117540273311982485564) (lf 11476770955)) (node (lf 88859811120685952419553286) (lf 98966650126366) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4765294659) (lf 15301656676) (lf 4765294659) (lf 4765294659)) (node (lf 778333) (lf 846759197344661526) (lf 778333) (lf 778333))) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (node (lf 34637904994343) (lf 11543429164) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 8191093036038052151308) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 7969849208440028119066) (lf 892971) (lf 892971))) (node (node (lf 14698373275) (lf 95666437537838) (lf 14698373275) (lf 14698373275)) (node (lf 34638441930775) (lf 8855364995867386429492) (lf 34638441930775) (lf 34638441930775)) (node (lf 113813078204559) (lf 8117306060842591354894) (lf 113813078204559) (lf 113813078204559)) (node (lf 958515) (lf 8191345248612301635616) (lf 958515) (lf 958515)))) (node (node (node (lf 1155205) (lf 3359011) (lf 882809985133166640) (lf 1155205)) (node (lf 1318945) (lf 14228168788) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 138551351017536) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 8117450179329202356244) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 11611021453) (lf 3293511) (lf 8560289153779092930622) (lf 11611021453)) (node (lf 7046832169) (lf 112160789856286) (lf 7046832169) (lf 7046832169)) (node (lf 97926681115943859833552900) (lf 846766898154012708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 729121) (lf 8117414151631694954518) (lf 729121) (lf 729121))) (node (node (lf 7822230218758660702340) (lf 3473779) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071961176664260774) (lf 11677384750) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132458688581) (lf 8191210129628363997196) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389533805) (lf 6936714450018637217824) (lf 8389533805) (lf 8389533805))) (node (node (lf 12684894349) (lf 864790088797028359) (lf 12684894349) (lf 12684894349)) (node (lf 11511056563710483300376) (lf 138550545711156) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5436448785) (lf 7969840194643703595022) (lf 5436448785) (lf 5436448785)) (node (lf 1024123) (lf 1044925280483147812) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598023) (lf 3522861) (lf 7674692312553558081592) (lf 598023)) (node (lf 11208532131) (lf 125353386098788) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 13825130574) (lf 1581121) (lf 1581121)) (node (lf 68725718556749) (lf 7231817313704694988822) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 113811198697611) (lf 3539285) (lf 8560289163674697580624) (lf 113811198697611)) (node (lf 11611234467) (lf 95669054717996) (lf 11611234467) (lf 11611234467)) (node (lf 56630687948871) (lf 5903597691702104670220) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 8117540252421261557782) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3825410069) (lf 102263641554949) (lf 3825410069) (lf 3825410069)) (node (lf 91882494649641645491191848) (lf 1135002771931185198) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121509793849485) (lf 675618012652552206) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484301) (lf 990879885126139936) (lf 16980484301) (lf 16980484301))) (node (node (lf 34636831121435) (lf 1089590) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178115550791936065562) (lf 15301640246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107619411) (lf 5682272796012252938260) (lf 6107619411) (lf 6107619411)) (node (lf 925761) (lf 8117540260117842952228) (lf 925761) (lf 925761)))) (node (node (node (lf 1384581) (lf 3408183) (lf 8560289150480558047288) (lf 1384581)) (node (lf 125905692565667) (lf 16912539772) (lf 125905692565667) (lf 125905692565667)) (node (lf 35737953509409) (lf 131955623329876) (lf 35737953509409) (lf 35737953509409)) (node (lf 6376054863) (lf 8191075027137100775446) (lf 6376054863) (lf 6376054863))) (node (node (lf 5436088337) (lf 3408225) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238057828838834188) (lf 9297996777246626889772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416069) (lf 7231799293808627335180) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 738675004505620506) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1269787) (lf 918828890909671468) (lf 1269787) (lf 1269787)) (node (lf 33538930286613) (lf 7084387492795500675124) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523106831) (lf 7231817309306648477710) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913457) (lf 7969849211738563002400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 52231030431767) (lf 12483354682) (lf 52231030431767) (lf 52231030431767)) (node (lf 68723570860077) (lf 9298140900131284402234) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311307415701) (lf 7969714097152671875092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 7231970444888118886438) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p34570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2732927c07100fe006c1518997008626cc4e68a6514de09bc92752518f521d1436287bf121221d44a686d9071a17bc3e6524f852e10447d4524d85c20c4a925c6c512121b5c924c6f90f2148d691a8a0aa48f3f0474483a11f51491643c885d926e2172921c52521e549061378996a47f1dd43c8523d8082010c1cc523b9056062a7faca6f087e0d9c1d786c50ee20a5c7fa83a70df2221c37a88ab123d43f616b90fca4731f745055089a4724222468c93711a148e63699080a2db1d1436287ad0f7e00fc02289fb22da26cc16b836907b2147c449895b1212253436a87cd0c9614fc91bc577144148d63ee8a7aa2db27ec4d982d706d20f643b8916ca45b09bc91652338f860b5c22283d8a46301040219208a45f01040218417073148b63a486c50f6210041b383af0dae48ae1c4890f921e24dc43c522985ce105c1f4522785aa0fdc8b55225807e010c16e8312a44719bc3055221921a251c42d521f884e0c6290ec7350f29486e4328898a23f447c3d3521987060e1c243521788360c5a90ac95b11260f62909c03f00861e4439a83129feb010c0228fa71ff61b4c7fa52118cca182a907d1610a9d48363bb8790923324644a388cea4171c3c3715209878a0e5a903c937121d1fe64a287f900dd4816486894712a5480e0b6808ea26f23ac410c949104124ee4a8893b0f4d2bde5bf8af707fa2b8a5bfc3ff080e2dfa40bc94b102d200e401913706c9480657683fd160147fe03780b523c21fda8fec36301a247ee43888fd102547e60898146a3ef19e433d8c5ea3eb321433f8c62988b47d4326864f188947d6625865918e547ce0b78148a3e30d8c1de888d10d9453e8a78802a3df13bc2d751ed97ca10e461f51eb96e210ec61f51e986d20dbc5bd4881928e22028f3c7b1127b251c49e87a69017252440551e5a37622628f1c44517c947864a5880292ef0ffc1fe8976a3bf043404751dd817e0c528edc7dd186d476687f887e908b251442251d794ca299c04751d5820e023a8e9c2d507fe0f728e8c7770685473e33887d6a39b0adc13851cb85be00ca8e4c4a30c05471e0c9841b21f147163e0836f030a441c31a889d913a22ac47d51c38ce21f3a471c94711c547063b585b50e5624ac2c348d3920e234a8dfc8ab113946f644191bb926e246a8b6c72b22da22628dcc7c306de111c1ec51b78baa25328b5c7c3087245aa8dac5df0cf218ca8d9c7c3030a19f431b48cb92b6232a8b8c6c722e146c60a183aaa35f137c37951ad8ea61f428d5c5c30b5146a6294856ea34f145c04751a58a5a198432351a3a33a0fba8d0c83710572524415519f907a1fee3fd806ea33b1cdc323488d928a2232495c92b12a22332448c8fd1121466e2ef86188fe71fcc42c51998eaa1e3a8cbc7770f2924be497872aa32b1d5c8c9c53322f546463bb833ea31f033c673494f8bd642e23f5c7eb129d4636173844d07d9462e1738738a313133c2b751858ec646128c3c2e108364616061831491e3256c47851838ce21f4a8c0c41f22871d7c3eac6730fa924163ba91428fdf1fbc482515780de455c1df517f824205428bec61f0c3145ee3ba8738a2f314d429880328def1b1c37b5175858e0b0c8ba49298fe624a439548618e560cb4495895110c123e63f788f891e72544479452f8a5e14ac01948c7926e231a8bbc5dd0ca618ca8bac72f0dc922563ac86e48fdb1d748a145838d8e225444c87eb0fda218448b892f0662160c37b486788220fa22c1c5830e551fc63f8886690c7218c8b9c947123143de87b872aa2e3137c37b48e5923624dc472516f8e5623dc8b6c937125d45ae1b783d8a2d30b5c1b783e0a2cf176c30b51658cc61f3a8b1c6330aa64586478895b1185457e3c4878320ad4576478895b1299219649b8864829703ac07480270106052a8adc11d027d45661de806f22af223c3fdc9350ff5455625184eca2a7010c161825f051d454640b914f929620e28a6c0f7048d3e5e00180050315141628485051f2d452e0208173011d45262889134a28f097c146514585860c428a1c2e10e7145060bd851d22793ce615882b71e7144fe01f830b0ad6031289ac053226944f602982c5011d44ee16e8763227314b439c5137929621aa89ac2a7006213ba899cb01089a2c1a898c0550a22023a897c7850f123e5a896c1b9037e0e62421c94b10853c46029912c9a630b0c029825f054d342e6858f11034e34c2685c1bf0352342a896c2a70036023a45cc949117144ae1f08209225322544a88830a24f1efc449889b0fe61fbc4a688f90c6a18dc3ce871d0f99081e22480cf040d44963ac87d0a2470f2c1e6808ea24344843e6894d0fe6224c49c83d90e4a1e9a890c71b0e3e1e9c1ec911f927a251c44b511d8106189a498c8c90e561fbc498511b8ef216ba2eac95b1125173e2e780870ba944662d985210aa543ee36287b10e9243ea88bc413089e1f4439883e8a22b23c42ee84b70fe623542f851138ec210cc3e851118a5a191a887c13d03a144363eb910b8e5e191a884c3c50729441e0c283e0a20b05fc0a18204a207094c141808ea203133c37550ff92a2225287ec36907b143ee13786d8a1f30b841f650f792a224aa87ac36f07bd43ce3e085dd0caa18ca878c3c521df04f41ca50ed8cb217c2875c4a709e543a63318640a1cf19fc29084df0b0d) (ReplayFast.packedGroup 6 0xb4c48645a78e66169a873c4a309dd248e291892296ff03cc8fe495b8a4247024a8c7c122c5252e3e1912a92931efc8904947809e492229ac01f0a69251622391c492871f0c88349418ede439a49fc40516fd24e63e190fc926f01248fc49358eae0c62499c7c323a524be3e091b4925b00ec8e6414b80a2052a493c44522d1248e3e0917687bb1f0c1ee46d58d8a1b52094c03902511bce36386f284e700ec1394275807609d2138c03b04e112fe01e84be897700f425d44b9807a12e225ec03d097902e601b80b8816b00dc05a40b7806e02da05dc0370175051e0248146828b01240a240d1808e0342069c04701a5035602380d48537012c14d429d80960a7214cc04b053104b601c812c898300f42604277807609da14fc04b053d04ae01c812a922b1f0c87a44e3809a138a272c04d09c9138602684e089d3013427444e7809a139a37ac6c70de9235e4a888d69217254448547ff92b61ffa250c95b094109764ad825c920f256c48a487d92b621f200ac9350029214e49a8852908f24d44234807926a201a437c93510dd204649a88108fcb25143f248bd928a248a459c945116521464a28850904b25144124819928a2062455c9451179221e455888690f722ac43d485f9156217a473c90711cd237648388dc9193241c4644835920e20d2486c937125d21de4a3887691b3251c46c48b7928e2432452c8a5116d249645289269183229446048fd91fa2492451c8fd114521c647e887090ab23f442a484991fa21223f1c94b0fc522c64a588b0913f252c44f47e192921f82426c94910991e9e4a187a6915b25043d3483f927e1e9a3ffc9390f4d1cae499872a8ffb24b439544a1915a128212ec83f04b901be3ff806e8fef1ff403747f58fee01ba3f3c7f500dd00563f380148fd31fa400a47e58fca00523f1c7e30029495625b87470f5e1554057831704ce1b621ecc7c307b10f863e183e087b71f0c1ed43df8f860f7a3e6c7bf0f9918de3e086368c771f0431d46338f8218ca31ac7c10c6918e63e086388daf1b1436b46d98d8a1b62253c055094d13b602a84eca4a71d5c31751f380a247ca4e2c5c3138925763aa895ca30f1d8c8c3524d85ba47428adc04122b5455602a9154a2ff01448bf51478586451a8a4c2c7229144fe085913e854b014c15242a780a60a9a155c053055513be02a84ee89e7015427944eb80aa13aa278c05509e143ae02a90ea8553014c154428d80860a32073c04f01cd03ae02780ea829b01440a6415180a205420a7c051029d03a602780e881c7013c07140e5809e0392062c03f018904fe020813e829301440a4428b80860a2a149c04305250a3e021828e8523010c14844d3808a134a268c04509a1135602284d489af011426b5213809e484a8f7c7bf23dd3eae3df8faa9377010c4dd520b8ea2482a912c757244924ae495872aa497104422e47e18fc20052924c0e3014a48de0538738a46b3fa481383a11d3d48b69168f6509023d5a916c483090a409a90fc02f004e14ea7e1c1d703a202740624fa7875e48b41378fc30de23e9a909c1070b22484a90ac2dd020e042c1a08d31062513b62c684a7894e13b2909c0a701c948260278053068147be3e087c317fd45b63a4826f05f93eae3e08c9a9e231b143638c9c9de314842d9858894df12042428f6c94bb43947f186d32195289e7c386d31e8514d6015853523dd274e29a80dd0159271e2878515095127163ba85290b55270e7a28e0107063db24ddc07700460a3a4dccd911cee07bc778499d9dee39f40f78d9692bb1dd42e187948c5f1dd42e48794869b1dd438a85c70f1d00d6021804114f648d401a88670c5e0fcc1a68893878a0e42317d2350082010c9049235006a29ec022920b12ba299403d807f00fa48340408f110eee219c37c899d067e0b4439b89fb0f521b143a687bf13be27341b3826f0dae492c486895b128e224c49c895321ea1e9c3e6817f0c5e192c3238a56933b1ea43a687770f7e10dc4fd89cd05aa09bc1b492152495257601a9225132d219e173844d10cd00d691a80410086482401a4583888a277a151c97912ea11144bd40718d8e1dc44ae4035939a01149058a6514f648d49268035243e01c400d807f13be0a8c4d9858304de010c7d5891b852e29ba2c1c44513f500d653d9235249a0d343df8045241610dc01a89b9133a27144dd89c70d8a1d1416b836f07b20a5c3b888990b0624dc48d89c2937329ec91a924d069a00d421b87bf008a482c4dc874d13a626b44f98a5d05a643f436382970ee222642c18937144e246e48d877524921bd24e9ca7b246a49341a6803513721d341b387ad086e1efc020804504de274c4d082d507b2224c4ad894d24a21f344d3864b0c15274e53d9235249a0d344dc826f0d8a1d343d684370f7e00fc02282d313f643f4449895b121221644a6924b0db20bfc3e687330c96152c91b49b9886e49348b6495d852e1bd21a6c03f00860fcc18c89771376101c4bd4035a49a484c4dc874d086e117c3df8045241600d43d689d313ae25744cf82d706d243f4362826f1126256c484885910ea1b5c36c82fd07120e3415f8503069a493e0af91588fe71fcc449521f807e010c90f8996a42700fc021921f12f145b6022920b14ca265c90986f922da29ba926d231008600fc92680452416277c9278997080e)) (q (ReplayFast.packedGroup 6 0x4f6e38b8035011d4f662e785d9020e16ba2bcc38304e115c62948779275515b62bc872f0ae1157e2b6855f0e714f5e17583eea7ab04a49e9c3bb1123224440e53a989ee127c09593a909714f46378829aa79f1d7437253cd8de20a6c27388c110ad4f2e36d856309a54f269c587f4a78f1cc439b8574a78b146c2ec93c38f1a1e2c39c53c1871e04fa9cfc5170eaa4e7a2d6c8c11051169e2d385aca77f01340248ed6a77b1fdc4388360a77710ec21f8bc4901312e44528808a773042c2eb400f828a003c14c53b7a75204aa9dac6652767065432153b18a2213c2933c52d24cd4ebe39687330ae94eb63378606a7571d8c99953a9914a207a9d3c72f0e6e0c429d2c55d0ad61ce29d1c59701cd4e868dd883ea73f1b6c269539d82064dba9cdc11302554e6616182a4a72f165c27853958252002c05a5393822a04aa9c8c59309d54e3e49b938d90464e2e40b812aa713212440e53878742096c14e537d81264df29c2d1e110194e0e39c83030dc94e06094935f028d4dfe04185d0a6fb034c9be880c905b04640c68147104a20b29bed1e1016d4dee04d810301c94de6299868d0c914dde09e839526eb0e64164828ca6e70d9c1d78388a6e3078c0ab93690232203c4128146a34f01148d34b8597262c141fd8be695d72e141fb8aea95ff10041fa8afea6df026c062536d88aa038422b536ba23e24e29b4c09901a5381e01c803d0076381a9aac33708b54d0e0bb8256a2531fdc47e870ca1cf177c2ed8c7495ef142c8734ae184b609c249fcaf7127e0fe42018ae087bb112416b820722520f7246bc8d7268619ac9a248d7a68618f42088be3231a19a4332866b0c9632a463f8c5316de1eac3a5844b26d22ef41b38c8d26aa176c30f814311c223a446b87eb110e17d43e6837f07514da69a1866b1952199463f87ab08222f8c3258c8d26aa176c30f88e111ae17d40929108a58f0fbc96383ea86d7176c3ff426986d609a41c65345a68a30f29b3c2a706814d962ed85f4a6c705ac0a75361820a03a29afc81710454d760f78d8ea6b710643e893598e620fba9a5c44126954d5e1b393049197232c46153118f564c429aacc7f22fa323293bc7ab24ed4d4e3a3932aa6a3201c40d534f86d20fd41ed534d8a46155289bd1370c414d2e0a1934a883b1d8420e87d0a6970ebc1b383a8a64f110c16992f8a5070b9c9939282a6930b8420d83e8a68f050c1d453458fba32a29a1c1d90d254d0635d854e88531d8421487d0a67f09bc3d886d6a67b0ff449c533b884a1f4299cc44905ae250a99bc71f0f994cd616e8342a6670b7439c5331830a0f7a997c26f07112c2e3a58b0aa65b177431a532b896e1b62994c28907314b2620b92c9082e0faa993c1b707e14c960a1824504094c8e29191b2a6430a5c8d847a7910e1e9a98fc86d111a0efa98ec8e30c314c6e20890f0a6331c8c31953078f5a1d34983531791ae238298ac3f1036e0fa297ec44d25f94c4e1b387ad26094c463a587cca5db0dbc976530f8e9649e2986c2890dc94c2e14b832c96171d345855309852e01c48ded1bd074d4c1e20387cca60b1b1c49e5303888e302287ac77321e94c0609e8608a50f4a1c93452ff85da0fb2943d2870c314bf617392bea5f70b541ff91b8a5f3033c3b9832ea5ef030c3b192f585ba0c52763c1db03be3b1a450c8a1103204a28cfd19f048d4bce1b791b0a5e3033c3b98ef0a5df4a9c30c517d8286176c8be52ed86ce2e0a975c7370629466e0a1919aa5d3149406787730b114b9e1b783daa5cb449c1ed52e382de053a970c87b0f4d1a462948690a5bf0b1415452dd827a181a96dc0830bb14b6620d928ea5af3b840f18dd686130c2439c52d582d60522969c2d506d20f7a968c76108661f5a967c7790e714b361f28456a59714b43348646a5930fbc963c2e708b54b16208817f23194b0e05280eaa5830b841f452bf881a0fa295ec44d25054aee3b180c30ae94ae63d9893ca56f481c36a52b588224632959c13d0c4d4ac60cf91a2a55f067c20891a2a55b23744ab52ab8e8e187c3d785db0cb24aa625b85f10a9e231c46d52a791ce22b2952c2c705494a8e0b983cea5431d643e7529f928e16a294ec75b099a1b8a94dc42b253319ac3e9529791f222b294ac4b722c54a4e05180e2a52305b40a4528f85c20fba946c41707dd234e20f87d28c3714942ef8917123a23cc46988e70c76162c0f7861aa5170d0c1a282e5054d4a2630b928791c623d2942c2b50ff14a0e17383e8a50349e431b527f86d20f6a93ec0a301d53e767a786f11f3949ee3fb887106c544863a39120a2c7194c8b18922a4f345743e652778e9a1f32330c661099e180a876c4b70c3e176c3d790eca4eb1d6437152738fc62032938c8210fcd46263ad9188a4df1d7c3e7526d81460392935c759238549a63278523125d499e3308640a4cb177c32791c0a4c710ac3e952618daa497e2f8925d91ba244292dc66b0f9d49662159124a4af1d6c26786e2a4931d7c33387ce928316cc4a051fd820e03a28dac525236a43ca8fcc8d111ed19b63af866d0f9d474e3af91cd8ce61f3a8e2c5df0cae47062918632a36b23dc4688588a2b30af48ac51778bba45a62928632a2c717c446c88f4a25704840a443658fee21c41b25121896e1b52883c7450f9943f616b83e0919f233c4718616a1eb) (ReplayFast.packedGroup 6 0x186a4adc74112b525462918950aa1f03bca8751638bba458a94ac7af2529477e02891dea90b057ca42549981ea5262a43c15b290d02e607a80b8a8df0abca3754518eae5142a97c15d02554df6077937ca7a30ad49e84579857215e246bc67711ad4bc634192f089431b24250425d8d96097236fc2cb0dbd4f2e28d93caa9f71444a7d54f98a2653e23eac4310fa915ae081856aaa5b0b1c153548b8a66522a570c2af15c14f060b993c0a35f1dbc8d753918a1a4e42585c73f161554ae21392f6926f055449b49278f86249aa8bc1032a2d5186081946089db143427651558a1645528a3c043228d54a60f181e71b75549e297819707dd472e061852d0c8e15dc39c8199033a131c8e552e98d124ba2a92c24b0492023aa91c52d0cd21912a90c89d07bd547e21591acaa3b134c01580c4aa3724ec43f83a6aa331434a85551781364dec3bc80e2aa2b087c9365513856a1b4ca88c25b04e5089e083859b044e49b2a7bc7750f261cbc2d546df8dbe0a3a0b3c1670ff1535601e88b30ff2002425c4ec38e6a1cdc2d74eb7a9ee3adc2818ec30a025352a87c54b26f95436228833caa17164c2785509804a1352a83c72d0e6a0c42a82c02509a5540e437883caa0305e408691a6a9ef53dc75c84fd1d8613eca6ac7b51d7902ae08594d4815302ac0548738a9ff04342ec54fd8ab2158c39c54fb8b2a13aaa7cc5630dc2134aa7bc4a309ea13ba9ccc25f273151ee251947aa9eb041c2e854f38eea14a4a78c7550e7153be3a585230cae153a8efc16b23bd53b61b783ab23b20f62a75c5210a9d53a65658ac10d0a2b3a345c68b18be1a24642468b8d161a1c63143458856460a19ec3450e6a0cf2197c76d065d539e3ac87d6a9cb103488454e384fe0992a70c10524d9253e4a78e3ca71b044c9c654df841e087432244e189fe127c2be84e0a73705549cd54dd811a0224a6dc5e50c4d53668f094b2a9af1d4437254d58aca0312a69c09329a534a60778d28a2031d6c88054d381de02daa68c75b0dc9533e1818738a99b140c3fd54cb84b60a62a64c50f011d526604c9498a98f168410d937aa98b1dec2e7548fa6f6484ca4754c38b36041c072489191220efaa60c383077d4dbe2b084d0863314749b7430f861e1cc418c54bf8126019c8f08817016e12c4095536f82f24dba9c5c28b28760a3a476c621271623b2a5ec12922a2091aa5dc4a30a161342a5cc5650ba152de0bc94b58a2a189aa59c095016d52c6166808ea8e71994323538d82aa4e34a3954af858a0f3a105c20b225552b604980ef01a552ae38787510f214e5628784ea89c31854270496f859644c2010c11d0299007e4b9896f011d006600c8021011d005e00b801f011d20268f0939480230044005854b101202daa54c54b016d529e02481db233d529628c810d0ba1528e25284d2a94314649c8545d83ce5172a4ec10b0aca527401584a5018a0c0c9e240a182ba4e4a04fc09f01421ce2a4fc51902de189aa4ec6df09a550ce1619432a93720ec12354998afe034aa4bc1ef26d15256044814ea79300e49e45493844a4a4a05cc0930a8e02e29b7c03f0212023a2b5c56b26dd52462c8948f8b3a1ce2a46c4f7093e138425c88b111754ebe2d385290b4a4ebc3bc9468988b0fd421d893898875234622865b0cba310aa46c6511889522e3468640a913167c2d18738a75304542f793a8a90f18440a3455d8216157405080c4a90b04541c18128a907020c04585d70eaa1742a38c2b328e1520609091f2a23b021c88e547f8052038a9c7c155022607cc9c7547d8bae17443aa8576a8f7144c2b0860109a151e604c80d092171b5c4858916a6e303c49b8547786fe057c094547582aa51ce0898144a8e30e741dd546f870e2b82a36c81b025551ae08194698136038aa33c043007e0c5aa32c0950169518e10d8346a72b205c9ca54618136039aa2fc5d510e92dfe025832116fd51760ab8146a8b703f41b2545981b216aaa2bc7290c715156165828ea4c31d1c25b92608fef23f43fb54538a26134aa28c2cd0f21513e289810b0aca1762a26c2a7067d512e8a9833ea893042c2e854478e2a1e3aa22c7b10da60e22a21c8fb237e0f6aa20c19d033200caa1fc72d0e620d0aa1ed153286650ee3ae86e2a87305bc0a65437805e0532a1ac2c5054d456e0b4915aa867097c145543185d60fa2a17c6eb05961b8aa16cfc91f520e8c744542b821a125aa14cd3d1f9e0bdc81d54278eaa17340848574a84b067c33491a2a8470414949542187de1cdc324541f82863b8aa0ed123011e1c5c3de541b896e4feaa0cc52d0c81505e1648292a82b00b41474811902220ba9ffc75308321f42987d1c50cae4c3a3ccc26f27fd1e5e3cc872d0f2d46be36391aea8270d9c3ff5411828639faa07c16d029d50360418148a8171d7418a54098a42161aa03c2bf01f202d4a018360a80b03e41ae80b528074784435540186b20bf29ffd37306ce4b829fed20711ed4fee36a854f27f3232448853f785960a4a9fac51709ad4fce28b84d2a7e323442c353ef85aa0f629f6c4cf24154fae296853709a54fa61e287bca7cf05e49f2c10d04ad4f8e0988394a7c31d6c2b785770dc6042c3898711011d4f7e33292dca7bb133c305530d8eba4c3258bc071052e247c44383aa962b4f7458a8651162d4f76326865b1645))) (q (q (ReplayFast.packedGroup 6 0x470aac5d58b113146663ba9198acc71d4c906494f929e42eab30c2dd0681597e39787330f21597608f9570acb71b1c9d08070ab5b1b1425b95aca8170b84a0556598a661902b2bc2d72205595628f87fc90c70dbc3e081850e4a218ca2b43c3a30a1cd41e156538eae1e42aa5c755084e0f0caa58790aca3146ca245103a2060f628dbc3ff25f6440e8db87cc87871d5c3c895610a36109c06185cd078624d4881849aac2b1ccc1a051cbac2a472aaa5c66901864614aa589350dbf0b7c36f564f90ee0e22afdc6692bf55936363877122dd0f0e1e183c1011e17343ca564b80a2013c11954518592541ca285649852e225c44083a6a633254c4a6893d11e24c6299bc24d092d46662e191988fd743fc3f5933707b1479649391e500e1591e19e82c72515591628d85d0ac871dd43ca5457a8ae0f82b20c41f03260fb2ac5c7c305aa1484ac5563f858e0aa24a1c7290e46447c4a14725888e0dbc0c28724ac7b48848b6563b86d20e32b1cc3ad093158de137933f121e0e32a2fc36905aa09bc1ef945f07194a6620f92988faf10c43eb56358cd64a82b19c737068558c63a99626ac5f031c1a3562d8baa2422b15c66b2c5310c43e9562788621f42b12c7730a4224a2b11c26f24a124ce1ff893324ed588647b95cb8a4a572ab0fc427092d58763ae9152ac371cd418a54198cd25062b0cc7510dc50c4e3ab8312ac2f1d5c18a56158e6a4612af4c4112bd1584e334954aac231754998560f820a0392b06c65f1291582e8a98340ac13067c96c442f8ec210bc3e853f5a7ea135c2898792ac0f1cdc29b853928ce00ca499d1b71265581632081b70c914c2e169834b2615580e2ea93eeaaaf05a4aab532786964c9a430c6c70ee20a5c430560181c20cf2affc2970ded44ee3bb913aabfb08ec11b80a301cd462e3bb918aaa731ddca9c55fb8186074a3eac75f0fa957e620b9424abef0654a914b498eaa170c5a4489d913a4cb2afacdc51d92078c7c045738b8614a42b955f38b8614a495d55f18a26135aaf7c12502fe0742af1c4b72bc549c69388146abdb05e412b55e78c9a579a999c761266557ae28a84d6926324c4a7546eb808a010c37555e983260faaaf3c67b22ed4a562ee9294abcb14b42ba55e392a623642f855e18d8e1dbc292890cabbf1ddc22d55dd8326116aaedc65f0caa3132aecc7ab0f7e575e2ed93048c8b14cc32255d5ab6a40aaae9c655265955ae32a956aaba30b9c22983ecab9f148448655cd83de3762ae5c7731219209e14c8853104d572632a95c4ab8f023415255c58d1245daae1c5230aa556d6ada90408dcf1d7437355c188ce11fc7c055bf822a04a2adec039007a17daaddc89d269d497692e86d8ab7302bc0e655b78f860dbc88f92268efb12dc3d786c50a46194c3a09207118e2434890877d0a9d09f613e8392ab6b11a47af55b3a37646baad8c0c3278e4612ad7d3f9269956b62f895ab91ba22b2ad4c6c70ede24329a6c6532699559601884c72ac9569e39483deab4b1de42998738ab4713542b655a18ef21692a90d52120ed567e25585f690c7225c31c872312791bd619688630de9567608f813e8e4b1f0c47a88fb127a46fc39283e0ab371454268557b8eba09fc18850778ca655ea30dc4df0c3646ba836c0bd03a538968368e2520ed366e7d18d9b03fa3a02aa3c2df2a8d5666021803f061d565e0d1811f03ad2d26294857495272d24555843b1525565601781a2ab272aac1fb8a8a969310f42218b48ab231cbc3c951398eaa44e2abbc6532aed563e7af8db303c63a9aac6cf611dd207cc737558b8e9e243218bc27d062d39de0d6838f061d36466c881fd1ced363673d81fd1b2914ee6c68e7303fa3dda252c4a50a7541b683b85eb0bde41b2a94cd971cfa07f47cf4d63aa523b040f58d62aa53079c0f18dc29c4f54a4ac54e259c4a17a4713558b9eda39c40fe8d8aaa5354a475981eb1ac156267758f6d03e639c2ac3cde11c0207f46aa55859a2e337c0fe8cf6882b10549605583a0a6413c2f49046ab03177434485250c7555fe0f58d5eaafb0b9c1f6551b8d8e0a5ca8d55778f5e12dcabb957b8bba55ea6d8c0cf1b61495690388c724a955ee2918638aaf31ffc4845577a7fa1b62abac72d0e6615ba6e0cdc11eea078c75f5569aaca55a4268556d894a13421a9d56d06a62cc2ab9cbe5087e2dc2ab8c175027d55be37d8ca6a53f1cd439b929eaadb0d641a58b6ea0ef41dc71485ed20dd55ae2ee863886a70d4c56f5569aaca023428b828b0dc9559e2b68575008a14baab2c6eb285e0a2aab1c2e708a60fc2ab0c7570f29557e16b836f2abb0a5c1d3832d10ca220aaadcbd5088e2b1aaacc1a12841555e08e8148aaab503caa9c14f02d20e52aa8c36f030a177c88f92e68daf1d143d486d6aa9f5534a208642aa9b14dc320554b8a5a030caa4c7630aed551e13e8264aa8b064c96c55438eae0b841885541a7ae4b64146540187ea1cf4a0087f327dd54fe200834b2a7b0b4c8b6540184de0b54a00553b8eee0b743ab833f22a60c42a9cc2dd0eae1ce2482c7570a662412940c5230cae4a02a9bc1950c91242e39e86fb121654d637d8070a7df0da41fd93eea94f055ca5353db8e2a4f6aa4ec519293952fe0ae94beaa6708c434b48ed82c223b2a98c50d09e14f560af93d4a79b13f49e6461b8d12) (ReplayFast.packedGroup 6 0x1086210849aaf2b196c32e8c46af271f7450757918c9e326aab7d56f19455e3e1a78b70af1b09bc599578b8ca21974626578985965dcabc3c36907fa0e22bbac9fb132e27341fb83592ee95e161378b06af071f6461f578183560fbabbfcb4d069e2c1abbec67918655dee33c8c92aef309bc5985777842a095abbac3690f620b54137916d248a0e22bb9c51d0e315dc61bf83831f995dbe28c85d6aedb1f7c583576baed61b0435f90d6aed73e6435d8f92aed330943ed8c7eaecf1cc439a8790aecb03dcbb1c15d048d475628c91d49e873d0c7af82f71a295d863ef8ca0aebf1f7c654575d8fb629d2badc7df16615d664a08919235d5d5e38a8717011d5d5686e8dd90afe434a8d5c77500aa013c29491aaaea75b9cb7d51cd8eaa4732ba8c7750e5e163c3c750f78a1e14642d2491d9f461bc47c748e78e9a43da30bc5df122e247447988e72da61ac430b496f808625ba939c50f287200bc2754ad7a4e6034a55acab50fba2b5aba7c3a10539532602a94c8a84b1044a1256b98cb25ae2ba6c7af0cb256b24a5c36f129547c615e91f0ac5f0a54b1747f3988a1fcca9f432d8ee20cb23d0c8f10f4245a2979c44725e54bfe071929325fd4ae60ee8dc6929348542e847a386d21eb4881479b828653b238ec5dd2571155e3d0879b0f4625222a8c5570e3a1542ae1c74b0cae570aba5c0bf061d5d264aa9747a40e4cfa90dc7470f52195c3e6432d888a48cc14b921b065959de1b4933d07fa1eb4b3b5745a7320a941628392ae870b2c146574185d60fc2745c2f71d155cfe6de8f6f03c63ad2263c4c70aed2186169834b10c15cf6264860aa2e31dbc8b8573ba6324c1ab9cc1932569471e22791c6ae6f4f5c9bb5735832a191ab56c19325194dd69f1813126e9516e29496aca28b451415452f9856e0d7443688450ff2001c138463b830a4cc43d286348b6f177c0c2863a840f112434185b7048a081a2dbc449030a149410385b7113223dcb9a45b78482033c3b9852508920b5c3e186c510ca2344b92972b25f20cc4974873d056216dca2d4207830a1494103883111e643fcb9ac63b0f4a43f2ae4c7bf2b915cce1ff8b06ae571b14b9557318eae4bd2a70c20d29c15cbe3ba85a4ae5b0bfc07c82fcae571d2487a449188a212429b2c61f26c9245616a8914ac4b589446157298cfa4d02b93c6892e4543de16990f6abdf574caf785f4926312dc498572585ae572ab91d2430caa49e2b90c0870116095ab8fc6592e2f176cb8b571d832a4b2ab8dc5dd096e194c2fb57198eae541c3ca5089a1123f22b8bc61f0be15c56423888eae271cf432684b70a46248c2de920e865f0b4c1a7832eac43176c30f92eeab935884ae452ef8f860dbc0a192ee9297050c4a557118d0e4712b87c65f224248143e655b3ab6623dab86c115297b0574a5e570b896e44843c194eeae131ddc89c57078a661922b82c1a509355c0e20683eaa47748ec40a57018eaa462a8dac0cf23695bfe3878796adfb16cc29092aaa683248c47b88c70a4612dc3a3934125291fde3fb870aa39f248c9fe9352a1d3199432190e9035e1cbc8e756fb884e4612b7cc4272a755bde30181bd0c1147763ab91dcadeb4d449cd56f3804e0522b78c1390c0952c628d94b0addf16cc33f857b0a7a179430f865921c24374b76d11d21e55bae0ca9378add306548d256e78e6a52aa9ecc51327b15b9617295a4adc705e4047850f0a32169a412c5a50b520384349400f904a214400756e181260342b6fc471090a410ab6ec7530f9d5b6e35f90b8ab5f448425b95ae8f3310043cc56d98a52170c2b756d78f8249a42ef9296905f0054417818aac9f04f41cc55dda60e101c137964f12a54d269a495dd25b15b5620b90eea59f0b9c96756d38bbe1a148b456d18956049430556cf8d0a4c3ab66d15102595b2e2189182ad93044c9e456c78a462432b62c3fd07f22e52b61c8c729dd4cae3d7932aaacb1d6cab253538f5e4d4aaf4c44f2bd115ce3aa8572a2431ebc890533f8e924cfab55c3c12d555b06213849aad630934b585329885a04f49944491849a1242b5fc5230c9e154a915c749267e09bc91556bd8eaa1e42b5dc15d27915ae63a3969eac930dbcb249232ad6f4c143fe56b5888e2a52b59c2ad05355ac62288496a1e714642e8471b8bba195498c87cd0e361c7449e88f521e55abe16a8aeca6771d7c99d56ad8b861692b55c2cb072146de3a691b6ad5310ac8a156a787f62ccab52c26305555a8e479892e87c3111c1f056a18cb63052375c7590dd5552e8c287352a950f0e21183c2ad3f12dca7551cbab3219a48e5569d81c2446a498c521126153ae2d994eaad37196462a5699888a2ce2b4bc89707bd5a563f88330ad2723c4af34863888e218a919c36f24655a468a18b9ca703044c9c0568f85ae0f62afdc1952bf55a3625184d2a8c70874a31568b8eae483206cc0d9021d5a263ba85a8ad0f03dc8cf56858e822c32a01d40306b95a0e3ab8310a81316cca044b098ca219745845503aa06091ab40c6650c8559fe0258049075559f6126819503a1573e3a595ceacf7134c30556798e6615dab3bd64f112d59d63e182d50e862432b39c5150c1559c60a18b1cacdf0b7418856678ef2599a99ac0e108a21de499a566d85ba4642b35c779067d59a63bb8340accf03841a056658ea6)) (q (ReplayFast.packedGroup 6 0x193c4ef807d008601fc50583cf0fba0ebc53d86eb0ce21b7453292411f894896253923114161f74b658a7a884b109444951e78d8a479a7efc5df254e466a7ebc2f91f793f56331860a8c7746cc394863a9ecb1d2c9404f4183ee07bc73f4f3d9b3207cc6ad4e099e7a0e1c7b24a759dde4d7473a4a2d8d0250424c7c18511a7510c31a44a7945a1bac53284a7139a28fc7048a570dba265c1378f41131e3f5446989fa931f0f443758a65139a0bbc1378f4114ea3f549318a0b131e11aca004fd594ea1bac532807b0086011404086731442176425b85bd1fa93d063758a65008601143a987cf0fa219cc0e18a21096e473c3568f409c1328b425389cd0dd6299433592d1132e09bc51f807d0082010c02280811492189c30f8e091fae17bc7ef4a2d947e129c4e68a7b244a52145328a2d14ae09bc3a68407147e1ecc03e80410086020432d87cd12aa481c87d932b144219a470585ed0c4e3f7a516d22504de1d3420387b3007e011432a87cd12aa253490388f126562884af38a2d0ae648f2a42c045241648f63ec8a74a44b489453a8997245e1f6c505522f884e5662253d231247a282c4ef8a3f14f61eac3ed84a714ea299491280350e8a10143aa8a210cbe1f344a685d5244e48bc4fd4a27944e3e8291ec041008610c41cc4419883248f24a2c64d128951a626f9166a8cf1d34bdc53bf812603bcbea96e0894f0114375920b094d49863d7926094c31d1c1379576931f299453a97751415262e99f83fb2c7924ce32f8932930312dc87d46dd88660b743b09466894f5d7453d434780a6013c39b8733068d015e02593bf1d36129c02b8d0528d21b743aa875b228e5fec7478ee71d520bdc4c7898b2b8e1b4c76d85631da51b7625393bf0dba1d44bfb8a611db6012c74d9469094e1b743a891471d1e015c4c08d0494c3012c74d9469094e1b743a891471d1e015c68293bf0a1a1e34b468ea91dce3b4c17b86d313151b760238d71277e1b7476d8a19820e5fca36ec0571a0a4efc36e8ee72b8e2864bff94848dbb2984a3480571a0a129c36d86dd1da63a3c4c0c54713020bdc754548594c251a402b8d05094e4efc4c78a190a8e15247698ee30946134437085fb1d1e3b8417d86bd1d82070c73f4a61a8d2015c682804b1d364efc8a397fb1d1e3b9cae38a6114321b4cbff968d1da551a602b8d05094e012c74d93bf0ec61d5c3ae97fb1dce51a428697ff1db6571c50c5469894e1d743ab8763008e35c49df968d1da651a476d8107290951a69df804b1d36129c3ab875d2ff63b9c3b180571a0a571c2a38a1880af015c25380471ae2012c74d93bf28c2165c76d94690ec60c2c3ab875d1d1e5fec77395c72ff22982bfdc2c70a221c62a34d7fb1d824efc0238d7100ae51842cb8edb020651a425387310e5a4e742af8ee30d6e39fc10c820d1d96399c1f683d31d525ff44be57fba77e011c6b8805728c2165cbfd57ff8a1a142c76d85471da55ff625380471ae2012c74d82ef05ea0be47478d05228e1d6c9ce4057808e35c40258e9b066e3b2c754831b00ae0014001805900b6017c02e8d311d1e5ff417797ff1d820c3c231835d25f221a41c3882b1be206b40dc8e671cfe077c1e9818aafff5ff4253830d1a0a0bbc0238d7100963a6c19b8ecb1d520c6c001805d085a109ca02846d08ce39fc7598177295d5ff60258e9b1a623a3c0238d711d52129c4cc82f705ea3414760856b2ff7072c0df8edb1dc61adc73f57f98da65fde76990eb8a165a32253c0471ae2012c74d93bf21d6021cbfb83330672036c2538738afef43ac042804b05523a6abfac2f71d1d571e3c38ea8a1d74efc0258e9b21d6011c6b895c72d4a5222ae3c0e7005600a4ae384eaa1d7011c6b8804b1d364efc199833929121ce487593beafe71434a42c5970ba54e262bc938929095fc60fa9478afdf2d3421e8b4aa8371d1ca0d4827904e0512bf6d35129655fae27e87faafd3002c9e454d9a9b21fd2bf3c1152791453e8a780baa34f0b348d357e584621692051c09b01460752bf1c2ab059d5f86166914aafbf165c8aa57dd85620be41909404a70305549c053d582260e849ea57db842a4a42b64c1552d9120b631686151059059e27d8166afb30ffc3e657d78bb617da105c16b04155f569c280b49897312c5f78185157900860b48020af8f05641d097c7077a214e429888eafa70bdcbe8c09501f202d2be7c83b111a53060af82b929814fee3a393faaf9b152405d57cb8426095abe4c21f25255f1e15983a105312c9e3d887ad164d5f160b1950381fa540c1ae57c3809e014c1a357c1888210e455657bf8fb22f92bdec73f0e8a3282bddc09528094b960c2867d0ca24b92bdcc2d522055e165ca9785186d5ede07880d12f6b202c41b8246ad4f480460596a7177d5ece24d97b18926093422e57af849a126aaafc771088a557abd6c7d916e15dfe045808d079d0d4e1a9977f18795e0e4f18a71052e26da9a2d3452ebe5e0ab87c7af2e1d5eaebb48c80aef33284bbc8bbcad335a645c357a997ca2df41fe8bc4af4f08a41f757a598f60a5c5ea57a384324d0abd0cbe9088a2f3abafc7dd2ebd5e7e42f82feac5b4cfcb1693eea403480420383ff170d5c3e3a2970eaf3b09bc4e85225a44a265abcdcb3318160fdc61f5799810a022412b577782d65ddabcbc1c90c05) (q (ReplayFast.packedGroup 6 0x16a44b9877514ee26ac027805512e626443e749ab8fb229fa2d4c04f00aa25cc2d385a90a661a4a4c8c72d0e5e16a24b9c9731462264451285b3135629fcb6e8a770f9e014c027872d0e621d841a0899b136e0d3c6d849ab9462264451285b312e6013c32e8dd30fb2033c53b89b713531ddc8cb8731241126464c886972831269e6e581e31da1269668a8f930a8e3e1a4d1c19f0c8d1f5e3ac87d6934333fc2a48ecc933f07a40f28d708d5f1abc7ca49918d2a01d4039899f04ae296c518867b1322193c3288a252d5229fa4cfc69514b628c433d8991132f1ae435a8f94932301540279754931b248c9fe9120930f0484a069292930b2aa432e8aaa93070be4be8497f8036448c9a1497ba42603a407285d70ba202943bb94f092f3006ca584977806e53624bac1db028d246e24f84f709791fce164838f282a4f023c0c03701de1f9a379c59701c91bae2ff817529691b7637989190b0d199e01c803719d5160e19283212021129e6d98dab063e3712193c74305a60d3c17e401198ee09bc3d887490d8a0dd41778a410f860da416a83fb00224cfc4c59637245658b425389091226057c15e8c250baa217c1ef972d05fe04549c993c9103613d44378807296614f425984d70b0610ac6408977064e1e041b145839f964fdc84740118b0600422f9d37317a900461fd82d506d231dc13787b10e92290464085f9260e17ccbc3838d0cce0b040af83df1132481c42e90fb2e5a0bfc28180108be71d2452085f9260e192c37c83fb05aa09bc43c920710ba43ec17e82ff09561e14057854b18fe311c2f9879712ba172c39985cd28f9199e3a48c8114820fec16a836904de1ec451e9787071a0b040af81150256206c3338899240e217487d972d2999199e1d693ef086e11ac612955b049a12622fcc3fb05aa0da413787b10e9225544a9894d240e217443b85d521f60bf4b969787071a0f7c28182bd02be5f9a2f9c3fb05aa09bc3a4887910ee481c42e895321f60bfc983854b2d7a311a2c1c6f907f60b541b487c318ee2f546378c7b0df631fcb318b5d24661114bd287711132225ca7691bb23ce184c37b44a78f620fec16a898b2456119cb164425820e4e8a20cc0f301f23392040c15b028d01fe2fc879d0be501f6187831504c20a3a03dc7510e1e1b92022c01b00a2480a021d439005e13ba020c7ab0caa49e4ab5403fa5d247e4ac0401b803648c450587dd083229ea01ac7ad07fa595a00dc01b0832489200ec34f2a79006e00d803f137a10643ee89c880370114905803f094e01f403d801b003a01fc04082a5079e13bc01a89df23ae3fd4505403580fe129c00d82a5008a482c20c8043135a268c4cf89af1f4e00d43ab8974807f273401f8041008a106401a875524160fcc2089211084a285c4ed8a63143629145288367245d109625387550e76011490587ad084a160c4d689a1134a26a44d586c506d25b5a2c1c41923de0b4c2c189d713b21b744ea458385a6160c4f48a13088a19443d1458385a610648f786670a7e1dc46038583149d199e4f98a4d0b07111432b87a2884b1d5c4bc898d12fe26144c3836705471b1cb6b4041883200d43ab89cd007e129c2088425132225d44bc82a3130625ec1b38040884b129c20c80350eae1d54022920b0b0628e44f689a7146e28d450887bf084a1b722c1c419094e26cc53d89df13f60d9c2c18040802300449e4403f939a106401f8043126a199c53d8407132d199e20c80350eaa0114905803f008624d4253866713b6267c4bc89d713aa27643df82d30dbb1dc429f4667807e010c49a899700fe0114905807d00f602048eb807f094e006c152804304de3ea448d89b2865b0b5c196442f8f624cba212c4a705ae0b544ba4419883228fc21296cb1399109620c8a3f084a0d145054425883228fc36e8a570cda2884524926911f646fc47b885d0dd6299425389b3188a54fc4fd841d132d10663758a65094e26cc02185e5254e295c3338a2114d2196420c89cd085e282c21289fb083a265c137834b0cd63eea217d2a72536295a212c6eb14ca17949538a570cce29a420c89cd094e26cc50587f3132e1d8492d4419894e26cc022842f084a10644cb8a0b08aa4eec1a5903ea54f4a9c8e98a20a54f193429186eb14ca4a9c4978a48a54f12dc3d788f511b25c7c524516f852e45c2534ca21096e28fa50bc6c714d12706292916f2bcd224e21991ac8e57109c49a453f880e1d2c362826f12ee43ec29f930712aa2174449890c8a7f14fc2a5979f0e5525de203874b1212244c45b892910be254c17f8543260d224e2a082fe80830b5c3d587c5008a482c01a873b0eaa1d5c020968f2206175432f897f1382588c50b40418082010c1f9889312ed27063e280350eaa48c44e0497f8eaa1d5c4bf528186ce479a931c6550f561d2c93c8922a48312dc32f9238a47b104c95e5239a60e481487d521180820114908522f8f625b5a7eac411092d1096020804308491d7e02496c88ccf1d7c01f80450a5a199c2bb46dd808201147ea44a7894e010402292110db9489691e8a7a8dbb129c52b89df0dba2884912866d14f5489691c84a700864404532866d14f61ea43288a490cf2177c3e0952b2462265c4e683672e751b762538a571492193c93488f912ae48944e686dd245e265c983834514f51b762539225139a) (ReplayFast.packedGroup 6 0x5ad459f4a8f886e124c24b83cb079a0f141268255035607040a783ed05522a3c5a08b4b2d6a2cd456e826f16792d065488bc508962ab2548c44508922a92547ca91086e3edc7808e891f5250b40f8831f151d2a465488b4107a62d145a18c06968b0f4c7418d191f4a07c417c8a8496870c7c14b8e8503e22a825a0ceff063e0c9477e8d7728fe0a92548ca9107a63bfc77e8d091caa0e8c17c8adc95232d045a38b45168629a4548552585260a44a8583cb28625ecaa85d433067d4966a928c512a3e314ca8592590df658b292cd259189d54962098bf0aa1710a458754f18d5a1a947bf54e3869a18bc76652258df24892a6cc1150226397262fc6830d02317a8fbcac10cfe2b2a5bfc2bd01262dfa8fad1f723e953362fd95eaa997399c0f18d84a9930234044862680ff12dc48888dd00fd52d65e28367170d2bbe1b38aeea9630cd49098738a90b2bd42228adea8b33b3424c4251849e09448ef4617852e137c30b9170a6b70da41fa83d8a67719acb6e523d81060f3a88bc6fb267d104e209923d222e5a4420991ad222e48f494d8413224a1f4c3e8873128b214f43389440a22f4cec88b834526b551de1468392a8df1dc4aff535b882648f43e99125235a4a6ca20935b03624f02a20cbb3153e2e9c5db8bbd28822e7291ec413224a48f2a2fce3707063f3aa21d09b1c920e1c7ee5423966216f4587523d88261f4439883e9284610a494d923d164a104c22691ad19322d943d8826f17ba242c64a523da8461b1420987d10e76450c21491ad0f8248f457a8be317a209bc291945f089a2cfc169876d125224249a99442a8bf508c21484130fa21cc491e8af504de450c5e883ed02fe28dca21c34517a948f61a2942308261f443988429235a48f458c9443089a0fa2a21c26f18fe1ec45ae890b18f548f691e942308261f44398873b0fa6192c8a18429235a5164a2187b104de507413787b118a62d4c4858c50a8b3113cb20544396622c3c54694418cfa5c4aa11c4130fa21cc48a1929b17be0d9c1a28c770f66324c63b85dd0f82313ca1188f5260a327aa11d077124605fc33e83ed089e2b42a0ec5dd0a4612dc9a991cf24be244435188c90a9d497e25b925f26a55056326867d0c694fe69fc8550a8231bc4385892111722134271801305394b6e04592da9323172406d89910f2950363ec8bbca8031f7460b53fd847208f4124814ca7c3111401a53cd8fba30ca9e0c4232211479e1b491e6a747109c3ab961f0f22094c4bc8492a6eb59cc3034ae385ea11cc1be8ae2a6bb0b7ca71534185920c3a997c11328ed4cae2b284d0a64303bca325319806e03e43fd52d181f652ca4adc6c709be256a956c11903de0632413c80b1241003e158800f101e0344005800d104d4a9e10b9556a53f04643078974a423160406a51ef846e4db411a4e3f8a1a165ca7a43798d8a0e1c1bc95790db127c62e49458813f027c06249eb8f825b1a4f3c52b0951257e12a825323bd1e9650483f30822108c2139211132a272c3a691ef006e00ec01e87ad260e25544a988c710ba21dc3d282ff1a8e27ac394895f13e238fc2aa89e6a42310ac53c4d478f5a4842692cd471a4a1bc46a752978e1e1e3a71fc037007a00e492b84cf0cde1c4c3888d431c7e030409c808ea4f31c3c98645d38a26174a918c2c9079d1e9601d80390f4947be3a291ef19fd48be3d5865524064ab493b522b8f7e177494b9242a44b0eb43de4873924a21ca908c03b00720ff4b1d5209807600f43d886d8a40b4fe487d52038bba56f28fcc38d248a0bfa3d2c8d910ee56f43d2838ca3df481401d803d0f521b622f3c1170bce04aa8ead46f070e211c40d812889d70aa4155808d006213aa2c3c4df0ede1a1429285df119e161a00dc01b23a9477e00d9756a3af006ca9251cb803653228cdc01b2dc545e600d954a8787006c1e151418036553a89ec01b23bd44c600d9526a247006ca20510780365072847c01b27c13f0e00d8fc2a07f006c8bc452f803614ba7fac01b22793f2e00d91409f4f006c8984033803600ca047c01b011d3b3600d91229a2b069468a4db18a8e340a68acd15041e36c408295df08ae116c1f383e5073239de69883409b63083c68a81a926860e5268ac48b034a442267fc7a9220d33ae15492df058e1ef24a5c4471295339634096208e371efc38d471d8f821c72554c44b264114fe3df853e806b0da401a4167809a059a553c2b32f8d1e8e1fe87a291cf1efc4734a878f565c9a53dc02d26e929a6326972894cb1f04b924a638f5a577252bc64d268129463d5972293170b544c54a4f8f5a5e1a526c74d2fb1292608297a2948b1ebcb8d461b8ede186a51fc7472b5d28ee343919a94731114b2449df87f6277a51bc7472aed04a60aa8128946b0454a3b46f3820e1bca021c50f008528ce15794ca944303bcb7040578092015a106c20d2845286e0b981750f79285e207954294271f0caa84a118f5e56b2505c75b239527ee3e0931893e71cc494f49ed8f7e573a4f4c7b12455277e3d8945e93b71cbcb0349d98f82572a4ebc42d1ced1df63e0877c93ab5704ada49cd8a36542a4e4c2b5279904a60898128937b26f4ac98ab6937b26f41fc8405150926f655383ff150d26ce55c8683183526be0ee8d6e935b0c846ed497392e619443268a3a92e728cc32d8a548b53))))) (q (q (q (ReplayFast.packedGroup 6 0x1c626a9cd551aa53c7e15d82b51f59398e73181e51e3d5b360af815d02aa39c2b64c4ff097935566aa81dd03b635426aacde103de3552ac0d5792b0207a40f28d58ad8f0f1424d55058a321762755c60b26ea5414047482d83e620b2696c7831d55343e68780f701fe34b2687cd0f01f63d6a88dd03f223533866708d8901de343ab5cc16f2b8d5ad60f181e71b695abe0b181571bd15a76b3996cb2c81523630a948c9ec7013c081808e9c433d6c3c18f629c3738843c18e1aad23362473781fd1ec1338607b80f119c15a3629e94d2ace704f49e055ff88f648b26f9c2bd2b69377e0ae95fe9aa7354c6f981e31bbd598e174923706814c7e98f835c8ecb1d9404f450b80aa142c0474d819b02078c730565b80a6588a05dc2f70175595e17b8b28ac930f1c04756418ef64d12b1ec5130c1135a60238d6899bf03cc07c8cdeac770c949df563985f2024cab5563783d6078c77356238066097c1cc562183d6078c6f8560783c63412affc16102aa39ea069d7b501a537b60ab81651bd9390e28484fd1c8557760ae96cd2ec9573e02697eaa807500c05d55cb820e5542ae3c121029957066988396ab7b042c2ec4e4b8f12392aaddc16b020a5f2aadac15f112204b29e9c46702be4f4c09655af8eaa5b62ad6d43f24194d7e49b935f273556ae29e85e52975566635a86a91c9d3fee7fd902b056e3f127fdc2b9057a3eea7f8cff12b320afc1588ffaab333fc47f382b5205d3fc615982c1057a3fc2ac9d3a50189228e30894870b5a139a40ed5bf07a62074451840893d30da41fd963913d1560672e8eef03c635f2abcd57903ea077c0f88d5aaaf329d40ee81db1ac9003e190800e9dd33cf477481db03c235c279ed5791dd23cf2abccd751ca607f477c4c1984324d82609cc130b663062abbc2b1057a3a42ab5d6f50169556e0af93c8913b193444e53238c9e4c8a262c4c50065554628985d8a513177c94496d2aa9f05dc0868978aa970b74a9ec75d0e71457632a95d322ba49da00dc04f0035549e181952584c20a2aa5cc10b0a2652e2a8fc107009e05ec4bc545d82265172476c611022623b2a42c1790c4d46ce21e91b3030a56eaa3fc533288319943204f41a7320e4a774c1dd1e8135e66bc8ee903c6395aa16c6c506d21f0ca15d579222d50a6137916d24424d4a412c779104912563bc8494a2cf1b1c30f85db1277137c49d88e122cd4cdea428b00a53705044ce81db03c6360a7c2cf850a96344a92cc78924f5483ebfa8ea8a40b3c546fa83831e05473e1b4836f16f9459634791f5216944565928679163d425e331910b22c93cbe119823701c21a3a577c36915dd3c3e5ba836f1701347e2228bd097eb2fec33c8c00849f093c0be4ba599e634d41c18d1e868b10ac1a24a61820a126244ec67d030a227499847d180a60b1c047449581c24a2a214c3672cb50d1694d8ba5224a324c2148ba5068a425c53084950fa21cc4a8f87b104de460c78783ef17e93c3e13783fb05aa4fbcb168899240e21749a9916d0f0a31c25fac7d30c962fd425b935312222374b8b8bf888532e942148b249aef176cad597d6974b29843e8873107de44946bb8c05174a12541a293ef113623e46bb9097224a49a46444d779aee44942148f2f23063c3a797cba5068a09bc3d890970fa21cec3e9864b28392e962148b0108520d141b4912516521ec436290972dae2c7a1a2cd7717660d146bb87d10e761f4c32591252286547c21491151e5e2e9288acd77224a2edc1a290971aee44942148f0f1dfe5c4a84bc495228649646bb96909fb70a4c9fb83cb0f793f5e3d7911520ed29865308d772286547c5de8b9d08263f5c5308d77224a10a41a2817f176e2a3c5c3907711ee5abc3be4fd794c235dc5d94f0f88262a3a68ccd191ca129860bf9183082612548a192591aee44942148a8f1e1e29841fd82d527de226490383692a4226046494a61980a29846004fa984521a4a7d2d6b9096e4812797cefd18a63284bbc941c9e1f10a48928b291aee1f4439d87d30c96450ca8f8413151e508c5878b25096e41dc291920e9dff2ecc33c8bac9dfb1ebc3d98bb69d0b50a4741ce8305ea0bec6974e839fae347a723c6c10d7e43626bbc3c50fa60e540de849a921f10bc48790fa9a330bec684c6d316512d1e5a387890f0a3cba5a3cf0b0f063c3a5a2c0e1287d25fe3c2904c892b10dc3e887310e5a44943e9842912fe54941e28495166b06f41ca497f886e4cdc4bf4a8f974e2c640088bf692ff25fc3e9929b230644948a1951f08522a3c5a28b350826556c5fb4b4597c6111c2098c08966b2d1459a84292a3e1f4c8a1912523064a6c4bf8a8f2e26104c5f8844717a12d16214951f0fa6450c8929183253625fc5478413180a111c5ef4b358852547c3e99143224a460c94d897f151e104c5ee844718012a3e5678ad1157e10dc59a8ac72e26473c544826f153525fe21b8a8f25361f4439791432a3e19dc4bf85cf28561764286969d16872d0c340867d19092d0e5678679159525fe5a187d1086e2a3c59e87d3166a4a6c8c191252286547c5a2849704aa06f44bf8d090d522d1a684c6770e5e1cb487b91f4968f1a94a2090971fb60e1c7234b45886e4cda5a1c43709252cf6398872d2f852cd61e28495037a0e42547c7d10fa610a48a191250e62460c94d8a8e95bb) (ReplayFast.packedGroup 6 0x1f04af04fd78ca63f5aa5ad1cf296927c63ba89f0a42303d4908529f82ca4a7a4c8c77713215ad6213849092eb055c4ba4781808e1e024cbc69f132d4e1e157938694f7105c53d4ded82ba37b2995c513265554461579510a8b71dd4a2d4987843e261a524c48d14913ede3898fb6a5f300ec97c46dd8ede1b724bbc0f712ed18ee33e863a90c310fc4305179884e45e2898c73722615a4670682f719e53c867648f2103e642eab42c34108b953a63ec8c0a9d173a2c67e4b6383ce07ac6b74b5b8d8242d2345c68b29d1110ebf7844908862fa25accb6316b619445ac488d911a0ef2b3cc04d008e373ab19c2a1067d50f6211915a84c3098c13082cea3f703cc06a91fb06b90aeea1e82baac4b193464d4cf799ee0bdc7354ed79dae3b9c3788e9aabff0aa425352ad81324ab2ac6c39f073a3a625b1c64d0cb62d8a8afd1d30869437e07d97ec92ff457c4bf90deaaff1a4c34b929b8a66191a927d6330c8d48b627784a30c1536ce07880fd1b6515262a490dd1a9a151c865512f9eda11cc7bb50c5ae4e40b4835846d1ed93516bbd8c889a23058c0ab8eb2934b34444d245498a9235142a28d488a9315242a590c49f0b1cb4398833e8f0f3e8c7b087871f2934466888f8481ff44bc07f80fd209944be7b081011f294336a1c8234a083058c0ab8eb0a07b064c0cf86929f8f03c407b8ce29c5338d4714837d1c153ede14293ce9f6b00e49274f0b872a0a4a77bcef72f6607840f38e649def3bdc73e81f31f3d341e6838cf703e6345a77dc267064d3bce0839292970b24fc5c245858b0a4332725c5650ba51b563e387cb1c961b5276ec10d2edd3a8e9ce853501893a062a9831d863a589252ad5ff14a9366e14897e29ae733843c28d731b3539a6a5889469caf39a47404e4b921217541ed4e2182f6189a70dc22524f9374e2b081d699c3374cb484cdf99be338270bc5230081374eb5a957f1d51295652a922c8b0b16146e94e039cae56326dbc5190ad934462a485451a21364e6c98fb69b4f549439c4d819b023a8a370d5250dc21ce23c1c7830f1240f2611c65d0c9e2d8a60fc75d2d992a7621381d69533308c3288c1e8d2314b43484a81953a2a041ff8a988e371eac38d4d939f6a385c1be8e0299bf03f466f4d898ec60c526b5c72d2cf1003e079800e982b0f141c94b519ad636dc1d08da694ab11f423b8f54943b28743278a54961b2c343278b22969f5a1460a4b4796a219445a749af9c422d1c0ed89af1a5b1e2469649af9c423c2c3c289ae9b031e1476e4d7f891657b26bcce1b0f0a392a6afc2bd233d26e64dc8d7f03ba076c6b34acd957a35e45668d5f1b0126be4d78b469af31e2455e4d5f83ba076c3c48d6a959b1e246c94abd9af236240ee81db1abd2aee5668abd0ca22aea6c4cd8903de39ba73cc1052bd9364e73c8d9303de3bca4d7c1db1db9263e2ef898e933b3f1c94d89af1339160e2428b6a894f160c2538efb208140a62388483205138868978e20af673cd40ed8ee2af4b39f40fd8d96af47196c3268c30af3f3df473c81f11de558de29985290ce937762a48cfa9ae758dc6ee8d72af0f05648a7409d813a031231ec63d0ce95dd69ba967aaebb40ec7ab81e71d3d5a8629784c51bf53bee1948fec9d033a047d181f31df53ed67db838706fe3ed2607d75d2d42303abaec6590cba308ababc07900ea189a8a7c3a1001d35a60248d68a05f1454ab64ddd83ce37727e3d29b1cc93efe23690689caf395c0f381db1e190aee7df8fc71f6a0aec817514da29e45322c1c583094d55262949548a2af058c8ab56cd80520a3ab3dd54d24ce59ea975c72f25d5586e396961aad5f5abcb6643098a1e13c2180c30106115cf628a84d2ae774fac305572985ba4b0ab93d72708ce11fc7c15727a08611a47b057258d8a1b1c64f572384c20a42b8fd7c115490066b9e8032802f006400b81a29f6f3edc81383831c31513601480a528995a163278c30972f2e6c3288b96aab7193c5d854cf9d5a41641d18ff29c130c2ca674a8b89fa556a542ca8507fa2a2a6fdc4a9006537de7048df71bf60df46fe4b6baec645440504b5f8e7e1d0cb424b5596aa2d7c5b5858716c55236014971e9a27152ca464cf1807200f401b8cf09a1f343c6894d69809a35a2b66d6cd1bc205646fd5595855a0aa47f84fbf9f8e3efa687c0fd1a1d344e687810101f2344a676c039007600dc6764f3f83ca38f279bc02b2b2939a673481db03c23b9a734ce6903ce3cda606c5b90b7a303215ccf3f05720b047f25581873e0e8c7fb4f49873e0e8c7a44a75ab0229d2b8fc02d03455c6e0428292959b193c32e8acc81a702640694e0f857a0ac47075579aaf2076c0f08eda9cbf50cca1d91529aff35fc0f18e5eae2f07ac6ac45318b56169c29884eeaaf33cb40f38e609d2f012474b4a7594ea55e46ba81fb1ca539b61ce8e6c9caf395c0f08ea8ae27076c0f281e71e455bd675981e11cb15abe0ae96ae9f8f0afc15b82bd287a3f1a7dfd43d1f7d02a60548032a87b0ab4a1e8ff09f7f0ae41608fbeadc70ae41c195b4adc30af4b6cc37f2b693a5e026804b1d2d3cfe7e282bb20f93a1eb6c8e87070e3ab2704ce0906fe0e0c79f56d986fe0e0c7444f5b808e35ba431c5df10c53c2e7ad8f0b03b63a8a9c0c61127013eb621196c69c8f1ab47234d558a2e)) (q (ReplayFast.packedGroup 6 0x17342e58f8c95f32be481e81d103a61abc085929b0ba252e428d920b0f7a1fcc32393a70ab9427e3a697c6a07b06840ca863f0d5e1a5c7cec5c70b923e36766849a981f1174b0f4af995f25ba493386970b861aba57ccf8d034218fc3578c0f0936125c0ca822715f21a5a5c0c6970c7d2be62e385c90eea3f0c09c97e11fea5d9cb424ae58cba2b945c0840715f12b961fe83ff15c93e6617297f29f271cc41a04f8d83423e3432086430d3651fc97581ad297218127c6c4970d5e3e3434b819503a652e43014f8da91614cca9c845c9f174fcca2987929563170c073469b8d362ac2798d0eb27b13c7e73e8f8d0c223e626dfc7c323cd1f4e3ef8c8c83431f4c0d04087810e022c09f8fc2834306849a246afaf465daa31fc6af0c7d22b617297088343068495888ac93670f24b24444387920f1c4de41a188865dac221909f1e3e110c0d088ad136636fc22b4f1f8886427c2218f1f0c7d2ac67988ab10d4e1aac86b4f319f323e7c3518f929e3f110cbb588ad03422e1478f8dbf0d2d3c7e2e185c70b923f0c09b808f1bab1c5c1e387bc8d4344bc7b04443915a4ac4221469b8d361a82221c4430d5d26f62e685cb011d110eb6897a3034222b422189bd1b7f0654607c1d30aba191a4ded6d12f461a5c4de85c30b8e17242c98fc3048a5b4452a97e102e63fd47c54443970a4f7c60785c308861a5a55bc08b26fd2abe15f9128888706549ef92cb181d0fe63598ebd03c636fa0d0c8ad07f2468c48281a10d2e18fc45683f9120a468c0d086970d5d0fe61fc909f07f2110c31fd7ff0d4a1ab47cc4443915a110c299852d0e6618fc1fc976b0eae3e740e94a938d7e3cc46ea8edf21c63c7c07894a6888722b4b9a83f9115a110c4d9845922761ddc16e97312d1655848ca9650936711f42328f8088872abc1fc88ad08861a5c4d944438a6654e422c84430d7e2a4c85b4ab385be00ca558d0dd0d7a4382221c4591f323e042218ab10c3e2aca557caaf115a1adc1fc8ab70c82181c0d692ea956f22b430186b70c0e1a5c31f917b2a720b7c22c92dd035a448c2648121061e4d041474aaf915a0fe455786410a6626ce4d997fe955f1a5c3ba925327b52a4e2218ab88d6f55fc32143f9ada222b435786b7207a1a5c299953908b20fe44c2c6b90d623dfa1fcc443130a2abc1fc8a92955f2abc32e8ab6a7b71d5c303813927b61e429acc593095140f635b86af115a1a340ca81d3017e4d64bd1944901165ff481e88ad032a0744afd81d2affb1ccc32355fbaf461a34a24851b29721d5c52a86e30fe6541cbd1868d2bf55e8e35a86b90d623e42afdc7571f3b512438a87909f171ac47c587cb1f3a329a9acc8ad032a074c05f81d10d5e1a3435b8c0f0c8e04e4399903d8eae477c30194b90f251ade35788ad2be657ec34b46af8d3e5ff2350c6b70d5e3e6a34dc69b0d421a747c846b78d661adc86c48ada68a6004bd188ad300e5dacbff86930d1e1664c01903d03a64d64c0258078cee2d0c0c981d303a2008411a92d92739034e07880d2b00b042c04f580385c20fbc11492c0b0035e8c4ae91f50d1e5ffe87086bf1f3d5e8eb6887cb2f4630fabfec6b10d723e6abd1cc9b2f464d12bdad2d904521052bd1c64f2f4631544ae868f0d6211f47cd49f188022cca456c8ad13e25ed484f57a3af46323abdacc3f08fa11ec7af49f1915a302c4f896d0aa131c54a8449f1915a30fc1fa89f1177e4b7464057a38cf2326ab68c6b10d723dca456c8ad0fba2fa2456c7dd2da222b484fd09f0d7e3dd2456d6d11f560ffc6198c2d2d8a2c1c2ef93450f9249e45e78c3706de1b1445696d711f2305cb6995f318355b4632893cc8a571c5429555d59c7a41ac1c18fd2ab9b36640fd8e7eab27041c879517b8eae45ea8f1cb7123c6302a087c5cd021d3efe9d287949f671ab4bda4eeb98a616cc6344d1f857e0adc1588fb293ab2d4c68f8bf0824327540908f6a984743ecb68838c92f7041c4bd4c119dc6573479a4bff8216564a5a7cb4f0ca219746084beb97d619745ff412193aa3efcaea40a9a91a3cdc09080a8968f308c5a34e598eee591c3c84a99af462a626bdce591af6078c77557fb8a3a14643c957f9aff207940f18dc4aff33b240f48d6eafef516c9ce85ae9e7f3cfc6f845af8eea16ba83fc0fd01ee34ba7f8c2bf057a41fa15cc2b928663fc2bfac51d0a321e5abf9c2a1068136de28a8db6afdf5b7c7c157ed809e01542d357eb88722f8a5adcb5b1f055f9e537902d09063d82bf1c7dd18495f6639787330f295f5e3ee8adaab231dd4ac885a4afab156c3ca452b8eaa1c3c8ef85cd018214aab12c43917b927c632d96248c5f27c4397862eaf9b1d2c01a57cb8e8a2942881d46722065f1e3a28b28ae8f5a4470f45f992aa17e4ba357c3957e490456855098e1e54248ef4c978c9a325a638c65118e115d683e81591dc914ae2958574a70b534c9c28a20ab4716f42dc8c408a5714acad157b98fb231aabdac6a91f2554a622492e496c754a45b18ee303c63762bd9c1f71b1d5e86bd08b4cae2f041ca8255a1893e13dc27254cba07e568279ec8b909c93ba67748f3d2996079cb8b577b90725d926c0c7df157134b66968d8092eb04644ba5727869e2c026b1c7d918a914ee6b1853aad9b03ecbe64f41a5be3d0205dc0f901753ba60bf8ee8abc3) (q (ReplayFast.packedGroup 6 0x4bac39c50a1a1421844760523d810a48f203ec76300f95fe69fb82cb0eb6369abf9d06b08de40b2beec26f0e920bfa8dec367075e46f2be3c7df17795e963368c16926324c4b1653f18a4a5b4c94488f70d764fc2279c30909e55e8e60d84df187527ee2ef867913f54a5e3a89296a53b1c4494e4ebd8c1a185475e578798025e1c5ee562f809e01542d7557388e23d829b5d573187d4726363877113d513ce8e484f2a61710fc3b8930aa1eb0d2c16982fc93d31d3487a458b89be23448dd858b2c5e45c2498c43713d108ee3628930847308ecae38238a3b30dbc97391d9075542563e183690f664daa75cd0952126183c75c579f8fb62fa2bc3d23316c93bee42e8efaab17562c91351bd852e10fc8de9170aed71eb47b257518e1e01ec7bf87bca8b31ebca0d46dd89be1b725a2c0e1168a3962128c71504a25162b8fc77729554e862ed93a0ae07113cb8156d1875e0d9c21f951aad370dbc49e56858eee558298fc2bd263d423e267908ea8bf1ee424c46a1a8be418a23ac4750d4159c61758264acaf41ac76583a1202559266e3906b20863b2c809962381e65e1a194c32506523fbaafdc72f0e661e3aaa5d0b50f12410aa08c2a1067906360c69030a21b40fc6fd46638cc6443296dd7512d11426e57b860a9ce73bb40f98e728dd31ba48978f8288eb11d4831847f2075394e78e8eef03fe394a6ffc0932fb9325e6f68ddf1bfd304e15a9410981b30346094c7198e2196c64b40ad85da02b2826d2db27c93e4601c803719dd3dfe164828a9deb022c04185d698fb3984bcf4c7198e231f273dd57d25fd398e7318ef51efe07c473d4e479c8e3e42724d5fb2ab607c46b84d49a09a3cb484d8d491c9228d483a544baa960b74a2551fb857a5012723ce4723f53e467238f9b0d523e422b9d45b15ee15ca0c6d0891f92595c69b4003800600140c6556d8a2655b2b05d3d705da048c01956079f36077c85c55fb83ea556a9a8c2f91006260a51aca3526a2260a288c5310a2253da298c7750a612a065428a80ab4704349a143c1a8660f026e8c04d008e3742374d12f0dd1556e6e38f2303de3b2aa92cf351dc607c47904ee1a1723b840f88f32a92f5c7c55c53dbac3652ac8f353d98a2e1f429bfcf330d663cd223ac47908ea40b29accdd703ba3cca999d03b1b860c8480352b9a666077c95c53339e4607a46c2512fa25e5c4c73381ed1cb94c0e39887350f2547ee35d86a51f293c760f981f91ce9398673081df03b63b12730cf1d03ca3982897c1df03b63b2a069c1dd01a5443e0778811a55a2044a4b4ec7985a19fc60d4e639d8e398a542ca8507f6101c55550c7ac42355a7d4c2e12c2d339e68b960719cd3a3e6e38ecb03c63e0a572d4a3225d2a4e01082348a2314442d347f3aff25e94afa47658a3656f20d0d1e70935021e0d08345010e3ea401081d0810f021c31f46e99df207c473f40879f52021c349868f0dd208cc2cd86ae8dd31abc043868f0dd206842e0849a8dd306840438fa90d26113c347859915ca074c0858451046215ec0ec81d1093605cc4bc910f2b7a513c04684f52d8e1fcc062802905161ba43b247f383a2126c0b981d3021625e422f82ef1d1e50ec09f87f3005a0a945498d971ebe3d4419091fa95272a4c35f803d218d443e7d481d10342126c0b981d30216021c34785c7220d2b960e981d118865b44887813915ca3a3e085849b12f2594ca27860295cb2b945844bef8b8e17248a54beb9b423a3c0f18f4495cb2b945f583fb2ab62e6a5f5cbeb0c9e2fba96ec157048d2c36289860296132c24586514d81ee45327d4c087034218fc7d48496a3f7347c8fd44c58ec64bac8c2857705c60b7c26251e78eae24d418a934105be0a3a8a7c513294544be87585ae8b8317142e08ecca1af144c2bb4eeb8a5a14cc2e74b838ef2552a043c0870d5d2e06ad18eea95fb2a3457a844716012be65f1930315b12bce57e84071705275eb388af2878354941a04087810e44441e082270c7d0f060ca8b810c7e021c2e285c115f2075c0ca852d03424abc2cc83c10aee275c398849b22965fcc56e43c18b26166404385c50b822be40eb819d032a066429681a1255e158c39c849b15ba05cc8a582e507825a8409f4af98c7e021c57c944f032a068495786970b32275c9d282e515bb117424b408795f2173ca458af90b9e14cc32381a1010e125a4ebc53322824d6489143f995ba2d2a043c9d703422be41fc81992d8e021a83ed7952d3632027c6c10b0139021e96d8087027e56f40eb49d795f2173c4eb859b0c7d275e1fc819d03322be42e78533034241f43bc82dd0682435cb6089d703ae588c7c695bca1af173c3bc81a105ba14cca9e9333255e435c5d197250fb231fc5f18ad9191a33946044ba38f561ea43d68ba2a1af3c446408adb191e302c5f28efd19c90fe657c81a1255e4b6c0cc814927be173ca3f822721ae0fe43e287d918a62b64b53865d1b81438e624814317a10fe686b8af90b9e51fc11393df25b606640a481a1255e0d1456d8c8f2d4e2f940a18dc107f239ca83ec1a1255e11727d0cfa120aa41f48128ddb1dca078c8a750d795f2435c2e7947f0b32089c9ef81a1255e125c2e7853308ba0b74187953d2c15435ea2781ad0c092be60d092af15f140f6173844d23a13e36289850d09512be63578af90342) (ReplayFast.packedGroup 6 0x4e7410c822503990ede08580c4876b4144353905686a3176c14b87710d8e0dbc3e1923314720cb444c8897076a0edc1a891bb127a01c437b87af09ba44a281bd03b206e1a9c7ab49fb8ca227eabe2d7c50725575e3d995d687eb5b141fa8bbeb0834474af6583f810e069430345b58ed614842da858887eb5b1460583f5187d60f633795f2aa93555c0ea52a9818619bc26795489da71f7c5d748d38bba148c9544863830a177c1b7844710c61f244694dcd9f1237340f18ed2acc707e40f98eb4a46f48dcb3180e4b0773b040ed8f76b0731be4b295837881a3052bd9d5612ca6146cb2282552f65385e3a58e16b06b0bec8ea5833a89e1dd4a24532f871e50ca942c04b250922461bf8891265d60c62d68974b05f05b4a57482d812a20b2c16c59b12f560ae28d87d0ab9f0b04ae758298b264552c13c51312f5547604f87512a396096a3592132a724e72c11c2cd1f4d607e0a1981e9db71ad476d5821aaae075ac0fc367162d60760cb92d8b037199495744c58cde1312988c65f262160664ce83e51b81605e22d95df068160563a5981397461f32bdbca251486296c4c68a66a443488487d4ebb9572111c5f4414582320e8c0a241e983d211b419297b69bbb3aec6ee8ebe8deb1dc414b86f4b023603c3608f6d1cfe0e847a9580f9db641d41d0901cb01b394c723580b8d7e407a5a8c0cf16a160265b187cb0a75601e08998038bde04aa4f4c7bf13d16006203842ea48b1004a9f9245085d5aaeb5582cb03720c3abeac6972a455f160e48396af67109cab0849b23ce030ca2457a7883e4492bd0c45b07d95806a199600ae67107c8d65703a07a465c909918aa777194431d53a183265c0a91bd2c3246e03aa814c1d303a251acaab899c9ecf0b541b483fb11393d5636393a1235d1e6e16b82970f352ace1228ef888735e849dd843888d740a4559846b08de3d52559d0291ece12047ac443988725e82171c2e3156551a6b998be8a1ef3d7c1a04eef880e2c1a729c51d2bf643da5a0cc7f181258445de48e591ca51a21fccb4107f11ba63748eef1ca55136a268bf088732cfc21c8b4aad8b5b145f48403170d42b685c90ad0bda38f2b93d6852a72484c92656b78d8e5adab91c41707295c4e213961aac2306143d5836907fa1f34020894d0e525842850c7410e9e2cc275ec70f00f65d443de827b2efe225275cceb91d7a4282b70c14317995b4e8fe833b29615b0e083926cacb75b0c47b55b38f3a1f32ab6c44b179d2aa625594ee8f4f1b1c3d38aa893e727cc1f7554782a2053c013808301c954ce264828caa1714dc32454cb881a0e52a33d5b32da54a3e64786871935103e207928ea5af31dc58c972b16b94ae63d687a9171d431e0a1917f1cfd3c76b2d95469b1b431cac34d6d9e3a36340f581e71ad93c7696b8f9a9ce739cc0f081e71cb5394e3748f1d1ca65c4c72e4f3f9e7e3802777c1ed1ca535d677792b903f207b41008d74a5733bbc95c8ef903ea3662777d46729965ecc77754cb83c207ac6be5467a5723e0aa26cc052e1e2fda812d025051550b61e891e2a5b74b6c2d34e4982fe3922572c9c515c95076bf694caa4bf193492f4f3d88fe3cf278ec1e11e390f861b783e09f671a7c7d95029890a40a28bec68122f93ea62078fa88ab31564ab65259820249621bcc7b106f14e8e9d19560a517513494553d3857a4f4a9a8d7232a15185e33f8616a5131ec4a16522b8f5648aa92fc7af28393cf615e97c49427111c5094c7988e65b82451c4fb11451a16342928891db13ec4764c738f5e497a609c4fd1825315e07c9350970b3cf43f34b6b8bda2daa57fc17b003528762cd9532942b2874328865d14292bae1ff9466927f2e1449f8aff15d52b166398c5718f231b430d8ac4ac870f149a2562385960e4ab0cc07900e61762a1fc77725153966a1f8e589e8714b47a1558dafb25a22ac0c7750b361e529cfc7552faa1ce28c9c7510eaa4e7ca2987969ce3223c43783628fdb586c18792eb0fda0a3a6c5c69323261a5a2c7c7750e72163c3ca4d7b9af656046c581ef1ce156060ee81db1ac1533e2cd91fca8973d9c1d08f4aa4eb143490e510ba2161f3a90ec5692891225644a92750516427601884d0a0b314cc55b46d58e8a1b5281ac7572c854096165961905211b7e3ba8694862b0c3c36f8314983f0c3ca2580e3183e251a3c1c783213a1e1481a4e1d9f0a462a6fcce1d0d7e37e27e7d7a707d13dce2b294ba873f0e7ca678eb507423ff24d5c9ab14ed3daeb938b4a9cfb39f483d4f5f8e6248727a1d7d92c8a597a79dcadf15ea0a5c596439fa99e0e7c1ce8e929e7300f401d8fd89cfb37648298ee32c46408a6f6d5812b1a3ac2513cf43144e2ca2684d0a91f9e42347428d089bc34164c0090309b7b3ff481883211b79373e0af8dce992f37b464b42af9e723d1c1578f3a9b9f05646f54d97860a0c3439c49ad935a40922c2c27b29a115f62be85848b03365c7a88e7d1ed6588c7af457d8afa16046e74ddf820e3dca64bcddf192e056c6f057fd851e502c145502185560aa4014808501cd3dce2cb97fc9c6738cc82882b1204138ce15a82bf1fd537f601c803d1c8105960b28dfd02c23dca0b2c16502ba38ca736ce6d1ce160066de8eb52c463ff2bffc2cb05155ff628685d6afe75fcc235848120851d8617087612c36)))) (q (q (ReplayFast.packedGroup 6 0x41fc7b080f91a2d277639a8731020e251a4edd5cf111d2746264803287b30dbc1ec49bd88fe357a00bc017307d131600b84c485c7005c17149bb802e553a128c01704a126de00b910c9367005c84749b1802e582a4d5c01717dd110e00b84428b83005c2e049a9802e26ca4cdc0171f39021e00b80869327005c4de40a9802e02a2295c0170a5525e600b956692e7005c6fd4019802e00624b5c0172d41257e00b911a921b005ca7148d3802e257a464c0172745224e00b91a68f9f005c4bc466d802e5f8231bc01723bd16a600b91d68b0f005c8cd457d802e45e22a8c01714150f0e00b83c28a5f005c4ed4459802e4502219c0172a010d1e00b91308633005c18c4233802e448a047c017220d01e600b903e80ef005c2974075802e452a019c0170065015600b808e80a7005c766405180a23d24a2540519cda39d2027c1fb1ccd008e0f38d8e803f5b740db91ac802f008c02a8051002e007c30e86b10d4a1afc2199665068e28545078a7114961b1c4f1804f2356289402996d714b6199430385331e3e01ce0d2864680a70dbc1b389ff26362742027ca4b1462154426f876f27e2296a00fc01f002e008c027864f0465013e00b845914b6599453f865d0aa246ac512401f802e01d4039807700f2013c22c9665142a296c5078a710cca292c2a891ab291651fc00f957f0afa01d4039805500a6014403b8edf1d323b543788ee50e1e1eec75581af2e0915f60a189e28aa3008c03980790ba21346b74869724cd1166011843380e601e42ec866d1355013e00b802300e601e402785d90a7a08ca027c04f002e0d1eb328a1514fe283c3d6967313a1013e00b80230b62013c1198a670a7a148cb0c966514fe482c52584ab2cb624ba027c0170046013c119c5b1144a19b44d585c314e228c42c38a4a809f1b1400b802300ea01cc03b80790a7a5864b328a151496283c93496d711ea238c4f18a3b06de007c80689fe804b1d1c4694017802e009411980232c325b7490585b100aa014c0278a4314fe289483e8a7114ce285425b90c11b96405437891212e1e244482288c91bfe1542119c0170046474c52189ab14fe196c2e18a711462290c02a8a4b2eae137c30f90ce819b073c24581d4804b01e401284d123a614f401185632656005c03a807300aa014c027805100ee290c4d58a7f142a196ca8485c3141e29c49068a311a4a26dcbc18e991b56033c06694d3003e4784126883925ba3d4200bc023004a01e49b780230b6201d4039804f00ee01e45218233135629fc50a920b002e283c5388a67201a40f400f89b7068e29a433e8771144a170c8da8a308467008c33591d314b62894b0c920b0ea6224c533962713361d1cbce925e802f27fc521864b004601d4039805300a201dc03c87c50fba26ac507920b14e2299c22c87450466007c1a386290cfa0614b088675002e4cb44e885c311ee0f1451886952bc229947338f151e120b6455343479486008c039804f00a201e452d86690ba228942bd85332c5e12dc31e89b914965d5c0e0861f1d9e3c946e4910f1a8108ce3ee8a0f004601cc027805100f209341198a5b032a19a411a868d0ba108ce3ee8a0f0f8a26ac52180230c5219d42e18a310cf6490c52888f707e62994b5889b68047008c1198346884307649c2434794ee1f7c507423380460d144d54023804608cc210804f00aa28c4b448347136e14cc52d91ab144a1d2c39b851f2fda19dc3ba87bf252e29c422c8a670ee21ea4525930f238a0fcc47b890d05ae0fa44ff40238466015402780232b1a28a2011c055009e59943a9802314624b6cbf696890df219dc2998432846710842be896b0f9e16a411989b1140e29ac3bb9685068e2cf48c5878f132627dc37c9227113246ec8d78a468b5316a431b87cf052e08cc53547cf93ba08ce3a9807500e6013c028807700f246b43e781c3036e08cc53a801e92d715f44dd463780aa014c027900a8b5316a4b7a834513622774225844512d516a6b7a89b7141e10fc4f1457d884215f4bc996f50f7e1f142bd807500e6014403b8079003e26dcbaa824d201a57f452d961f2c9627fc4b986770a4a266c0bf82d70c6e1d34b268a708afb1084b7a8053009e26dc067857d2f0636922bec9b70896278a2b7c1431bb9116636286c714bd108622c979308b255a44d489b714e21efcb7f97d90f2e3d7c53386f90e8a10844cd82d32f6e28942be87550add15f602a804f0cde59742d4857d049a265a2b7c02500f2290c26a856f0cd2296c292964d2bcd5edebac8a4a88431d5c210496b93ee40344b5445988b226ee1a28a7e88435bfc2139617062226ec1e28421049a07042d4445994fe013c02896650ea6474c8d697332dba610c01181b7038619ac3cb87770df2116411a86772f6d610e3a98794aad355a4518583985a64722ab4c04f00aa563250ac7dd14fd10ce8d596652f6d008eb138023004a449495084330ce655a24b9ca152cba25cabaac24d032a592a806c04f00a2093422781930465402e6d2900b0afe4032b7ac053009e0cf2b2ec66f235616a4b74868eab63109cad855e58eb65792ac4c5330c8206acb8345ab889a0834b0d92eb0b5545a633d91688afb15f4baa4d9183a659740eb4d679b2207ac0f38d66a0af5624b7a81e703b63c52828c36f30724c2237bd2690f82148c169964c89bb) (ReplayFast.packedGroup 6 0xe1c1bd87cd0e3a254a01dc18b06aa00943d8862904ba1b440c3894d0076311c8898c552bb60ff43e6403b830e253446a88c306aa0974369802504da1b4401d836903160bbc3d886cd0a46217c1b685dd0ca64d345228b3d0be2153c07d83870a1209ac3fa91e128ca02d404b952084d7444c53e418786aa0974369802504d61b4401d818b05de1b3447888dd0a460a7c52082db06da195c1fe885f2ed647044aa81870312178416c42db853e290401283550316097446e85d50da609ac368803b06d20bbc3d886cd0d8a1f043ff85e10bc618c4315836d0a460da41fe885f07be255416d82d9918e1f942a78555100a03ec05a429f804a23743d8865309410976012836903161ec4314825d0e3e0b5c14f8c4716a6444c62a95db07fa58443e68abf12a621dc1c483ad2d6a0e2c60b429f8efa23c412e82d905b61ca438f802506d21ec4366925f148228f41b6865707fa217c4aa8953240e21dc36c838d071212b40af8015022e045431c4015802a51b212ec0250d9a22ac2ee8c4704ba253443d425d9156177462387470a4628f452085e30bc200941b483550f621b3436287c10baa24a41b6865707fa1e8c3e683df12a6062443b8a4f071a0b040af812b102a21343f0825d0dde0e74195829e915700941b487b10d8a1f043ff877d831600943668909129a1df49a9887b86da217e32b83fd30291df662386350ddb444c62a463586d20ff4928436d8c6a32020c5c355004a1ec436686c50f82062c54785dd06da288c50f8b0f17e21d24137836907f60b54376877d22da5cb415f85f3024e4b841c6477d8bba1df22f9c2d507f609bc3a485dd0ff220142f982ff0efb36fc42d45f38be602da376c6fd18a117ce1fd80950a4e277a209c26f0e921ec48fc82ff0bda48821b6c6cd03162a3c01287b10d1217ca0c5c0250f621b34314836d0316104c208864f0cea17cc13786891902101c7e6829127ae57a40bf8a5f2ed51a26137874724bd17ce3278b190943292c3548a5686db00943668c47161e09bc2508c170826315420386550822104c31486751f9a0a449eb95e906d912862508c552e66139e3ef8c5289432c3c012840104de311c3d88655260e0ee64a9887707174dcc5e8436d82fe297c8ae418b804a1ec40c58b1914e23094640826f080e195c983895310ee17ca0c5c747004a062c42f8b0683171d1c1aa8025120e26544cc891116660db40c5925f0ca612dc3a38523070e291446d88c70a9e5ccca11436d9332265432984b70e8e148c3d886cd20ee28dc7eb88f711ea09b428488c711b215542a78b3d01f61fd48f080b5012e5ccc3be97788317241c01283550e8e497c32984b70e8e148c362818b06da15520c5c99513322444599841f0ca612dc3a385230d8a062c2a7836d918a2364522837b0e39062e04a826d04d605fc25b85dd0e8e148c1e887b10d8a1f0428380fb016a201440088ab0ff220ac1dc8127167a235446f88f110f6248c1c5836d07de1f940c582d109421a1c34489290dda139a488c653096e1d1c29187b108061f3470b895512a6481c46388d926a61554a778b3d04da025428380fb23fd241e3a3802510bf09bc92f435590be0d54012890712124cfc58791131ac5241e42f8025188e17743d886c50f82504c5e848dd988e17743d886c50f820da43ff45b78d0e16da42fc355004a1ec4291885f0ca616f4a0d485f86aa1b3431a86d78fb232021aac0250f620d5463f8c470e8e217c64086570856237461284030f9a255490386d704ce311c32b8c2508061f344a685d512aa231c63f8b19120e2fdc6228b5d05ba0c4c05795c30b625a12483c41b2a85237632b842b16321d5c46e83fd17ee471c50b826717aa1b5c48489072e062d740388c7a91bb195c2158b19084e1d5c3a387b10f9a25544a692070baa1b5c1338a172cde2fdc5ae923317a9217e1aa86cd0c6b29c48898a8e86ab26341aa861f18910d564c68c5317de193401287b10c520d5462a867508562c3c32685dd0d9a1f7460b842710be099c36b8909122218d447888dd047e57ba42fc4272e32541cb2997b311a6266a31ac64d1212244447887ef2bce1b0c62085b1206910aeba4930686ab193462985dd0f621d4c8898b0f0e9209bc99f8a651212244448984b511e21fbc46e885f2bce18cc31a85f518821ca428f8125024e1dd439c83550d8616c47af435582fe444c587826f0e921d4c511823f1a4a02bc4bb81cd07e610ac17e8355182d3496bee83f3039a60143ca4bef8cf231224c6c5dd004a1ec42918653131a4984351941a967b177432984b7148a05842f84025974e2cf45ce86cd1dfa194c94a86a900492cf63528ba714ae2e724c0c2d506d212dc4c09429121e2424233960293bf177416a836913be0f7c44c889b240e23e487d85ef0c7129fe97195570c0d29de20f918314e329c4b998c7e94e30d143ef8c2494d714a49674a698b9226a2533c6370b92036c4c8914921ed246648c89408b171dbcad482d10b1524ee2ed86c712750c5e16f831694cb1ebc92e85f094bf19f45638abf146e2b4252dd59703a5292e52b86a50049291e12284771ed9290e55b93e494631afc6b64a29aca6146cab04a258cd6522a50acc990cf23232507c16b27c9282e0838e68940f105c95842878e260a1c37249ff8926125c0e091e693ef3d7c4dd976693c7)) (q (ReplayFast.packedGroup 6 0x10416c8355082209ac12e84070312010416c835504da4c1c4aa885d240e254c01d9239096a10ac15f922f04de17743668efd004a14f43e083571f9a0d4c0d581bd03823c047028d1b0656049c04a80f9016e201445e87f90e160c9c4da4357880e17743668efd0f820a449eb95e9065605fc56a867d22b90d567b58c0886a710ac24d83ad14c60d9c3c28be285b309b412e826b00820b64203842b260e255442e916d05a62dbc37d8b6c85b30d1412e826b04de0104366803b1dfa32a45b88ca712162f9214fc7c1138109b6326803a84d706245808b31004a46041364041804a474c12e8189007600940208c0b0caa30241358b0108561bec603426b98163024a95979e808300948c382d9053e097401d835304d605fc32a8745080e4c1c02089550a4a481c634911718cd0d4e01d82d90caa1d1414f825d0d9a3bf41a987cd12a621dc1aa826f06ae2f4c9b992b518350d5e12e803b053e0b641aa86cd1dfa1d1432a8353150e4ad413787450f9a254c43b9563154a4dcc55c43558d9a3bf43a2865506a61f344a688f12bce2c4a1a9c3f30806101c8c68b0685b30974654803b004a329c5f283670bba1b3477e86c50f821bec3ff8909267e461c599429f84ba00ec2ee86cd1dfa009436287c10ae20a7c6548b3317ca0d9ca158ca6853f1f04366803b1dfa177412e8025053e1954983895312aa481c195840704de0b645f0887726e630ea195d11705b74d5c5f142d980760b64b9c8ad485b31954983894d11e219f496295d2853f15c4135c7d9166109765de818b8fb22efc1a287df1729062601d8025031609740c48bbd172a5aa439e83d10bba1b3477e86c50f825a9c5df86550f9a254c8e7893c8313062c01d85dd0d9a3bf436287c106d20624bbc826b19521ffc31a426b831209741a28c3c8313062c1e8803b0d9a3bf4012853d03125a9c135826d8fb22cca135c3690bba1b143e087ff05aa09bc39e83691212216443a925124124cfcb96838d14fa1c0c38281270be506261a2818904ba062c583898b0df630ea0c4c03b04ba009432686730e7a0da40c585dd0d9a3bf429e826b11e21754af38345160e28245068353183609bc1fd82d5069e0d5c1ad8f6727de0f7c55c843703120384b008d9f270a03448fc8413101e049c53284b50ff109ae484826b0f0a4cfa135d6a9160d0976012803b03161f7c12e91d3195109761e886cd1dfa1d1432a92010f9a255442e87db177a2cc4bbc836905aa298c575846705f9062e889975f004a444c12e818b04d630fc13691bb222632a4889952b16e22f94a9a8ca684db00ec889864d049a109c012952b177e0da406185dd0d9a3bf444c88db11ee09b40e6812526ca323a136d11302fe50b4a2b426ba81a00ec32a8745004a09740c580c30d9a3bf41b483fd0f9a254c4a688d90baa09ac0bf87d9187a109c12681cd024a4d94646426bab4e010212ed11307a200ec012826b0e7a0974a958b95187e1954b08426b807632a43a28655168109760c291130bba1f645df8b7106d24ce444d88f92829062e889818795b21f6456d403b8d9a0db401d8bf70d9a2a3c5d387b1004a1d140c380c303162b1c12e8427034309340d0425d984a09745ae82d7087619443d1425d984a030c1fe82dd0626099c5ea937310ee254c32887cc83172fdc1fe836903162d74a958c25087a4b920c5c3fd06d254a20c3d7690d9a00ec54780252a562d745fb8ba70e8a2f5432893e080772e9c0128a710076062c56381872bd25eaa0c3cbd50326558c5388c811632101c13787b10d9a1f041b381870df2466462c852525ae21e44aa9373071a4c1c61281250c96093420881d083172e9c01d802503b22f540c58a7119022c640c386f923323164292875506ce1b343e08651260e298c4aa83af25ae5c0c612418b84d631fa0c3c651085500ee8c38025830e311c01d8bf714e232040c583550df2009412e91c7158e09b463f87571f52483405796530f2e2d743ba85b118b2570c46592e884db061c01d8bf704d729c436b425d97aa0d9c5388c810cae1d1c29187b1184a100c1d7921b12aa254c46388770712511413385552f5602bc1708757242d061e14f8025030e194c2ee818b04ba444c653826b04d90a7e2ee81870ca600943d884b706aa062c12e829f0bee106c17091130e8e148c36287c10df60de416c920724aa4d4c3ab837b19521c744a9921a85b31ec436686c512aa20fcc0a836717c90a7e46a88f104db41dc0bf92d884bb062c8898187096e1d1c01d82ef06aa00944fc89fd181624445f4842704ba236c90388c726a64d3413380af2e1624d4604425d830e00942ee86530316444c01d8c0b04d6248c25b87b10d9a17dc2f8826d118a231c45b895504ba4d4a136c653096e1d1c29186a30a9d09ae25b87b10d9a23dc47a88f9240e23644ab93530bee09761c39814830f00ec0c58355004a2fc412e81870da61b3c2ee87b10f8209ac47a8bd106ce4c14628426ba226315412e87b104d6305c20183b90f9909ae12e82e10df2471c55f95c51882314437d8c532cbe45ea12ec6550dd9061e01d8bf10bba062c01287b10d8a1f040c388db11aa2364903895304ba1b648898c550f9a0ddc3ff425d8e8a107462a41878bba1ec43e085f7222631543a281870db222dc4a983790f99061e8898c550e8a17743d885f70d8a) (q (ReplayFast.packedGroup 6 0x160a1c4c6ad19b100062898cc900c2100c65d8389083a0004aab8caf08ce05b46658413057a03f402684fb095e1fec40d861f02a20444a9744af8d921b1c27d8b8488cf555c02a912b0216073220ec039006e32bc655816904c7042c02a40018002336c2848cc9057e100c65d8467082500062018cbb199210740008cc104c633442568467056e34c465e44ad8d8e29b2233c04d03b203f403086c90d8e1fec3f3883d11721394306802119b232bc1178ccd08da5d8a131c4a329f64f2c13140018562000220ec403083a32ea131d52d04c613b439c429b8d961b1c14d43899992100c65d808501120ab4a4a838919b660ac6608001083b13ec209ccd109464e44209429b85360c7c1908ccd045632b21c4c1d9055a03f40308509000233041628ccb08fe0e2445e949a8003076407e8061000232b411684138d4e3362000c04b0d961b1c190829b109a21443f3880f00020342202c0990fc1100e289913d021a4d8c1058cb7055a05ac66486cb0d8e08541098ccd195a03cc19297f1101e214445e829b19820b149ec8ccb0712336a1dcc50106f509d636586c5070609d21c5c6b319750e2636386c505821424384437b8d921b142f684bc86f31af465d43778a32189a1adc0fd19910d5e3608cd2868f0ac4664432b82de1b2436284bd097e5b2427a85030a7a334c66d8157821a18dca7f406b8d563362030c0611976055c658815d00d30084657406180c2082c6588155034a32ba030c0611996057c0ac8357195d018665b8347195e0554658816119aa0454030805b0d961b2403489210fc202641958cac80d31eec66d806b00d21b1c3628708868f018c030805b02a61b2c36481bd0372335c6558095068e0d6c658815b023233543f0880129520db63758cce86b706e46559557023a5f6c0ec8213049a33346569231199232f417b963a868f06e4655809500c2016c03486cb0d920d1c42087e102320d5e0108cb0868f1b2c3628375071e0d1a1aac1b919550d4e0d28cb6868f09d465e432b84264d8a193c9fb18590c4ebe08eba85b338f46fa81f11be109b6aad826984d207dc0f98d6484d335f40fe8e5c807700ec63b41a1a9de4584b8841838bd64e6a0c0c3a129ba4e32020c14322fe3a1c6f4837d1bc500fe0918032804b3bbc5ca401f804a01044ae8041004a473400f803b008219343668efd004a060401f8ba118d64c1c3a287cd16260ff48c38bf2807f009401d80410c9a007c0c085dd0d9a3bf436282690e8a1f341f9803f0306461c06181a107e9060e3e08aed22d20b6447a403f8a4a0bbc983840524022e540c18193007e23da134c03b0c9a17743e08bbf22d223d49408be48313064cab141818bba2534478818122d231aa0c0c5dd129a23c40c185d512a621dc0c081891626461c0618bf304d2099c1358b57188a1cac60d426b85ba0c4a134d18717e61d145278bd327c20ebc5ab952b18350626b49894c830317744a688f10306101c0c04183a2d22e820c0c94d11e2579c3668efd12a6255442e85dd174209bc0c08125030636fc5f941838326558c5ab953f05a6306cbee824d082256e20c0c877071a0d9c5e9401f807619342ee86cd1dfa009429e86290d16007c1358189174228bc5608a2b18d606140c181810e8a2fcc8c38b13080e4c1c137842b247225544a9894d096a12bc42e887711e218cc39497dd22da5cb405b82bf100a1fe43f2812704d10626135803b0082193400f817f0c521a2c2ee86cd1dfa009436287c10a4a45dc47b88f511f221dc4ab818904da1d14528803f064e0b645764327a30e5beca958c0f05e7234cbb342d995ea4d5c596426d91ee23d443b88f912ae06243668efd11b2480c16c8bbe807f0bbc20389e924024ad459c401f808200ec012826d003e00fa103ca9f04de2a3201fc6cd1dfa18a4345932d11ea236490188f912ae21dc47b87550d8a06241798a9f177e2e843a287cd0a4a081cb81803f13d22ce2103c9cf2d4e2e1ca95820716710bce314868b265a23dc47a887711f2255c0c486cd1dfa236490186c505b21d143e6930707fa00fcb538aad17e65beca9582d12b922d2a01fc6290d2a1a2c3aa91872e062a34589927d15be00fc06786c11bb206ac6cc42d98f8231ac292832707e60b648c382f285b32b6c53e82d9181654ac1038b70864f149456d87c1064e0b6460596fb06d20b4444e4327a30e1044179cb332e564af45b841898c521a2c3668efd05e60c9c67f818915b631ac29291b31816461c195937317c90c9e1fa9187064e27c461f4327a60e0d4a179cbbf0fba2e52136c6290d2a1a2c020803b004a1b3479a867305e6461c13683f5064d0bce314868b0d2a3cd4339932d11ee219436682f3064e0fccb5393d705220d1c781970106560d5454f8ba115da2e549938b3886ab09bc1a9c403160d0caebc68bbe864f18a434586951e6a4cb447c89571e3233fc0c481c315662b6a179c6290d164cb447c89570d2a0bcc78c841105b10bce36686c507e65a9c8c693d705560a447848f031e761d2413782f3153e2efc5d095c916710b66b538cff177e302c56d8f67166509b622f80c31a1a5bec21389352e523c6478691531b0a37fc7844189987e5f2c60d404184da0d140208189004a461ca748c0880830104136d34504d7474c012404184d601041a282d904da5e3c654426d8312) (ReplayFast.packedGroup 6 0x14540308085055a1fd40f4850719b501ae03581b9195d01ae0e08cd7000232c40688cb70232334c030803901e21794095881501ea0704035957e828b0004658804900c21b2c08c80390d92005404c8cad0256205445c80910d8e4d7c9c781d919b2583ca6380f78af613a466840f1817203c466a40f58d3a3362078c03d296e333a068c1ab19a61ad466b40b98d76334a050c0f5007a333c0008cb1009201bc2bd857f22aa3342037c6cb0d922b5a034c6c90d8e1844272403d8d921b14050806919aa14041dc84bb195e088c0348cd50d8a1b240508501097a17a466b83b9195e000465886c7036232dc08c81bd1976034c037803d19a101bea4385ad01a100f603780a100d233541dc8caf0d921b1428084bb0a7a12f42f48cd7037a32ec0698001196206c465b8119007a012403086cb1c7e49d46568cab1f8e02643f187e1199220343fa88012fa20d24510406f814201a466a83b9195e1b243628501097614f425e85e919ae06f465d80d3000232c40d88cb702321b1c2bd88a319a238fc2c98cad19b2183c9b8406981421b24362806f19a6146405c8cbb02f201a4a6d84bc80d301bc6698519017232ec0bc810d00aa0ab40348caf0a0613dc0788cdb19a2213c4dd896f1086332c13a8cbc817301bc66980b901a700040a28cb0817300f40008cb10092018436280b9199633243dd80fd19b61e142818aae817301a465780a1000232c436486c50172335c2f784bd12364e342818cd10742336c8a48cc0817302e423f8cc881731b2436280a101a632ac05c853d097613dc668850319b601bc669855b01ee01a465780011962044c0309765297a453441c837507060bbca5f8cbd2ff232b43c58dde817303dc0378cd3000232c40348caf022600f405c84f719a238fc6648cad08fe52fcbbd40d3875a01bc669823f0a3200f403081b50ad2487465b857b06b602e427b8cd11c7e32b452a80d281730004658804900c226f4664406f80d232bc05086c90d8a13fcb6484bb0bde151c66b8cab03821b0465d4069807a02e466d850300d232ec0008cb10092018436386c519920afc07e806f124a1e1438340698d8a1b2405080b919b6140c25d81b91956152c03440b982ea028401e86c90d8a147405c84bb097a14f41088cd319921eec665829b02ae32ea14dc2bd000232c407e847f0cb2529c66b822d836232da108c6c50d92028405c82110975088e66982118a8e151465581c719ad02e60ba86cb0d8a01b427f84f719a6334466480b9197603c4086884f12de210c65e827305ee0d520a2c1db03c6079c65b8cad044e336205cc9cd0711028601e8001196222d445788b1114a21544058839103e028465d80b909ea01b4033850109fe140c27b8cd519a6336c6688cc9028a32bc0f48107021632b465581e3144252b418d83210af613ac66041459042000465880490d961b2408981450fc207640f180910de632b20f4c00119621b2c36381750cda1f44665974f198105160008cb128ea04a4bb183af0f76332a05cc03d114a02e466a800119620124030814501420d6c65d414580de042666482bd057e332c3dd8cda8173028465d88a5103e000465880b9195e044c2f6952e81a31844ad040b9807a22bc45280a1197602e465b80a1197606c43598cd6817320840008cb10092018436586c912ea076c08c929f0c221f8466c8cd1013202546568cab0b424dec1188ccd028a33048a48cc919b603f415f806e814322bc01e80d1017233542f680a1195d02e645a885501e222cc40288a5115e00f40008cb10092018436586c903d2334c10880ed020a04240378cc9195a32ac1a382bd056e02e40498cc1199632f417787e1265e044c657421183d2334c0bc88b510aa03c445788b9007a000465886c90d8e084466884e109c633642bd806b0d2d084645280011962012403091cb055a01bc0808cc883d303442f281118a325212078c00119621b1c28084ff0a0613dc66a8cd319b633440bc810d305626ec4b78cc119964e1c65e40d1914a207c0008cb101a24e6c65740d1915e00f4050c0011962012436586c9037206946558cb7012a04643f0406b800232c402486cb0d92084410d8cb7195a04642024069837a335a000c06900d6082c65b816b0002333c01e86cb0d92045405081d9042632b402380990fc21f8c457880d0772335419585e5290a0ddc2878cd329323342050d36300d70004667803d0d961b2465d806b03b2008465780a119b208b41178223195a333465b804701e2026408a882f0fc21f8c41b880d2ec610eca3c40a18d5a32ea035ccbb2aae32bc0008ccf25c6335428085ed06f6229440f80a122fe32da000c00119a601ac0688cbb0d7a4b8c66a40d1a6c601ae0358cd50002334c0688cd9042e0de2068c00119a601ac3518cd480d75ae465b80d1197600046698111013201aa088c0d119760004669811100d732b4116806a822300046698cc900c21aac0f48cd9045e3332068c1d90002334c66486cb0d92082c10a8217042632dc6668cd9195a0c940238099242250e44068111023a1f8c01c8cae80033324289800119aa100c65d913d04160ab465b92e303b208541098ccd195a0c94079809901a2203c42288510536330416282c3199632f413a80688807000466a92e3199203f40008cd502de144c0ec80212b8e189c6578cb70bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c6c645e382e656722f0c2f5070e2072192c75506491716bc5979118a916b62d68c610cf2316a2d6c67f0cf6320a2cad28f15b516365b2867916c1160e45084088aff09b4b24457980923d6a2aac4a90465120624095828a8f30dc6198c25252a305a283c46f2ae5140692b84cf0eb646242bb851b277113fe16a83ff0cfa061489393bb07be23e43cf8957149913ae29689b30c4a1982274c50d0e2a1e5a272c5c32be1138632f970f15d62ca226dd7c31519131632c969e897f03a43ba8946897b03f44de44af895e03cc69444af9b5e03e467144ad878a108c24d84931a2a0c6c251845d05e70bcc1f744a388460f14bd74467a026410c1908dc6887710ec85a86a5216510ee35d86a92171103620696c688670dbc16b8771052e01c48f28b17123e07bcb4a441d8a421f0c16b92f10ee624aa209c10b0f9d101635c8db28807104424943bb886e124c20883f880ff01fc9a94211818608421dcc7c32d350e2e225879a87130f149ed435587c60d521bdc155300d0de62b2983286ef607453d436da5d6307a1adc30f1a110636187818c86af1f047ef435587ce26c21a9c6e105250d260c7819708b90d1e22e869713462d0c2a4432b86561ae435a8f7086573dd43609098864b1454aba9446853b188c31280548537328c00f8c9a84eb007c568422daf7e2f8a111caa315420ffc54142118ec601dc86b92ba83d31f6465341878896111c5a54183868a061a0abca9f088e2e1a078cded01e1051638887bc821304247608f1903e2421a084d6631e2e07fc72d40fb81860c3a07bc0c3098903d62ce94b113ba5242078d0111bda3b241d0906881a714743e840d1a922518205cc2b304b60df449697150775028609591512ec5027e289936e81031794a5b406f873a51c44298a3280db535ca29406ba1be4e4a034c51b0b8a0152030c49b268900f63ad84cf285e495c294866f0aee46a4085851b00aa1894b78402b806254ca00ac5650a26042cc19951d289d00060358069195e00ac66a80a100da034c65d803d19ae17ac0008cab034e051465b4001805633540348caf007a335c2f5806b00da034c65d810d00de02840008cb1022612b402480610d961b243638183002a20540488093117232b437980f701c900f6035803d199e144c03680d31976158408685d10af600ac66a80a1000232c40348caf022612b402486cb0d921b1c0e08cab0102334427488bb0fc602540d58cb6810301ac2c9809f19b101be0ec806d8d921b2c0008cb100d232bc08984ad009200ac66a80a10102208c3f1803d199e01ac363806d0af6228c66885930b2e3364656809f013232ac65b8f73036a181a036c6c90d9600046588069195e044c25680490fc6205c0158cd5007a333c0358513297232ac0c1809319ae32b42b094f4805701a403580b900de01b4656802b007a333c6e99592817301bc0368cad017233440158cab007a333c0358513000232c403094a529c225ec2b08cb70436335c4168cd880df01ac0368cad020e02e4668802b195600046588069195e044c256803d199e144c02486cb0d921b1c2bd859b19b2185427488bb117e23043f188551052025449b945d196e07640ff8cbb1de633340bc831b066e0154b598cc080db02e4668802b195600046588069195e044c256806b007a333c02486cb0d921b1c07780930fd21f8c42a88bb01e215ec03784e901a2138c069814319b601b465d829d02f204349ec8cc081e31b243658001196201a46578113095a01240158cab01261f8c41187e10172334403080f101ea24dc26d81090f0103d60358001196212b40348caf022600ac65580490d921b2c04987e5100a034c65d968d294903c636486cb000232c40348caf022612b4024802b1956024c3f188bb01de02e4668806b007a333c03780d101a6336c65d84330e2e3b7205cc02b195601ac01e8ccf0946528466c9395013f00046588069195e044c256806b009215ec2cb8cad01de024c0fe806e805700046588069195e044c01e8ccf00d6144c0308565021600ac2f294b92b7a60cc2bd951d017a1d5c09580b9102a336c45c80d119a243ac04f86e481a31b2436384fd09c500ae035803d199e4cac01580b90aca144c26b80ab0eba1564c199382817301ac01e8ccf01560bbc0858069195e0004658949d197a02e4423881b02520e0c665817b0f9d02e60348caf0d961b14a88857919823f2c665406980d200f41b6406980d600f466780011962335405080b91956034466b947b19a213ec03481bd118232ec4148975045902e605c80a100d600f4667800119623dcc0dc81ad19a232ec65b84fb306201a2068c6b301a232ea05cc03d199e180466b838b017232ac068c353014212b401e8ccf00d6144c0008cb100921b2c3648119012a1f8c411808103b207cc0f78cd9305a32b205cc03d199e180466b86b3037232ea04fc10b0aca128c8aa94f90b2a1634704809e814301ac01e8ccf000232c4307861119b260a4668406b80d60d5c65d406b807a333c05c8cd50a2a334c0008cb10092018436586c902f2034465b811900d632ac01b80fb012a1f8c3f0881510020284656810500aa0ab407887f5195e13e4a5993932b563342050c001196204640f780a081e31b2436580011962034465b811900d632ac01b8049012a1f8c4278cd301f600f466780b919aa) (ReplayFast.packedGroup 6 0x453c7c440ab82d202ac030891d13c6026c21280b90eee377a05cc9e301360184055891d084a13b405c856b0f22377a05cd3ab2a722862055c39d13c6026c14a80611ec202ac05c8f6081571dec0558f45227e1e42181c09b227e518421280d10b220c0cbfb439d93c61cb439a80d11ec21ddc05cc0611f461e14652406f8a1a4e5a030c9e3017203fc28d806301da157400a8f8900de3e0c7b080f31b32026c9ce83a30a7a15a4a30842529263e7cbfb8f8f1df24ea4700866d038a49bc030406f817203fc7b080f31b32026c03784250aba5184bfb80ed273a15a428d843724de4d1418fc053093101be07680ff017215747b080f31b3215ac2b8939d0ad23e7c21b80151f12146c0318065063601bc7b184c11ea60c7c172839d0ef6141c2308f451466213c426881710d20d7c17a8f770366071477c8e01022a600a230c70f05190e7607f851b1ec203cc6cc8063017210dc18d806f1ec613047a9831f01da4e7429e80151f12019c6ef8f8f0e32127c36684bb116a21545198f4508c20e744d48f6c8ae3146c9e194910bad130604d833906662ffa1cecf63273a15a47cf8f61086e00547c4846106ea04dc70085ef27a60e746988f5288c350cca9386552cce464477a406f9f060b1c16682cb1ea63db48628f4506fa01ba1d1c09b06760cd45ff437d9e8a3db41be89c3038a3dda18fc3a3073a39fc0b68f6c817302e40b4cd9901e63d8205cc2ef01fe018c4f1846128c251ac2ce85911c12365c7a281691eee3d8416382cd1ea63db423a80b907420e7473f822b1f0505a64f180ff08c251842ce85911b2e3ddc7048f45013610947c7946b03b20bbc28d80ed1ec605cc0b48e7f063e547c3368f9b2702380218fc9e301fe1184a30859d0b2238246cb82ef0a363d8c7a28f7702e60c7c03180651eda11d41df446181fe03b416e84610ae216449e2446193c6030c4f1965101fd0c7e032888b108609c45708259254a3d4a12dcf9f038e38020b9c38706fa38040b98f6c82d33ddc03180ed04565f240b681691f063be47b68df71c02118440e40ab9ea6096c0798d9913c6026c07f80ed1f4613047c480ab05de174c3e8831b063e1094a30946b1f063e3c48e857b0b3a16440ec94930456365c77c8e7f1eee04648ea88a31c021bac7cd45d393c603fc0798d99013602ac17785650a26019c076884f10ae210c46095110d9a514c87594a3093a3e3c48e84e30af65184a9c85d28fa34f44bef8f8e89833e8c7a980f31b32278c03180670da61f4417782f5273a3ddc0e281cb036614f47008f9f1df204542f793b709811f467d186d300ce0194a89884b124a1c32315c1af0c551e7e87086bb21b91e6e96a929109351e069fb87908eff2ca400f8b248efb079c67a4761821a4f0c29996448a83217490386c505aa0fec87d933f22da5f743bf85412ce91cae2ed8c7289431ebc250471f9b76355c1c18da08e3b1404034c06923111c2e7a186488e13188cb9d470780aa19b4b11470580561e5c3da802b1ebe0fbc0cf87050f2a1d543cb93ff0f6e021c87786748e0b00ac2068f5f07de0fa40c995de8e0743743608f9e8de70b2c02a46efadc230aa376d213020e462c25f43b59c660ed435382b51fdd1b5e24b8ab886530ca46d6831f1b6900ae0158473879204dc1ca402b8dae37540154399aefa30b21a3d0a520a611cc83d402b8dda264c8d686d70dde0f1437993e5258e021c0da834707320e3c0cf86750f6e1824bb3802b07d2464caef879087331b5c04383c5258e06c41cc46f38dde1bb44c991ad0dae55643799543073201ec4d591f50e06021cb56813d225a1cc439a8c431d0a2ca44dd93f514b91bce377838f0de618dcbb396ac8de70434085819303991bbe3768993235a1b5c1ca86ef021a103404386f32ab21c0e09e86748de706c496446ef8dae18dc3de46ed8dde015428985c724161a5c7e797b505d61bb4a3b46ef8b921bb41c986971f9e5ed439a82eb29560a32376c7b72ece3f3c34b46d78dae1b863dc83948db30b34b1146d782ea1464959400f8d5a41048118ee320a637642d5800e8da318dc3cb43798a260de2367c7850f12436a365c5db1282137c30f88ce8d931b4c38646ab9932007c650426984d207fc10081f91ab11a8e10081ff1add19ee6c181fd1cc919863968f928cbf42ec0fe8dc48caf50c43f64655867a545c19f4653aee23f141c3906086330b2c18c46398b060b840d383ee8b573b8c81183a120f5160e2c183470b5618d63dc849a8c1b18c485245ab85c20c3ca0585830c1a0d1cb0b97890b55183624683e88b57160c249830f281618348a9834702f218cc12a82e12c2e3624a8291c7303a05241f785ab0d1625fc5f18b81301d18ce0cf94208b070b84b0b876126890d1e17096170ec20d1c1f48583091a4d122c1c5831c8d0d1e2c192c11c8e160c17096171b121d84975940b061e1ef416583ef041e4d1495e85ab034a3554304819f03560d1c3458c43188e312430f90e08b0718cc3de82e11b12585c2c183e907de1234107904c8b07021c170940b07de585c6c4876125d6586c79881b10b0518ce170961728160c3c165851b0e3118c6727837f20f5183630696c68c5706c4043460da9ca069496c45f7857a0acc7f745838c12021c0cf86748227044c2c145f3841660822f8c38f254517aeac396211aa2)) (q (ReplayFast.packedGroup 6 0x1ae464691050c8d0ede3ec8be3088a2ef41fe836f07464b9464c87ad27c2155c1ce8c7f19ca32321d1c7d917c611145de933d113246ec432889707fa1eb453987bf023632920a3c44506de1f7416b8771162e4c248f286f5052e01c40ac82bd077e046448f88890fe2202c410882b0662051c07993690c2e4ab208dc88106d21dc416b829714720cb4982807128de53b4198967f057a0ecc08d80f30c2613f4938439daf7a1d2c0f98c52867319fc8b342fd85de0dd41a282fd22be450a17ec339073a1d6495091c30cd64a8432582d500221f7c64c8c5318fe17741d197eb0bba1ecc3a782d508024d6c44c88971136175442e88d911f2229c17e89230d4a1ab490c85f4874731fc3d987c308de4d6c44b82db19490e76bb0801086fb0654a39433980221f7c60443038fbe00461a2837d1572444c1ba8b07073a30cc0088c25058a3d9c1db40118ce24a841a286712dba30f41be8ab9073a0ca46199113160e00441ba8c3704de0c0c19c8c170c9e16f486e8fe32e36176219cc345186e1ec4362839d1866444c5838a0d06fa2ae48c0914317d20fcc1b482d5266230b444c8a13240e0ce499f4303811a188c18182931fc23d143598fe2873b0044335839d21d258d4bba439d868a30b41a2929917d20da48898b0705aa0fec008866b184a0e740bf83df112e1f0caeb8c3a873b548c3228c17185a5bbc60d437d80220d141be8c330cd657dc5128195182e30b460d96812dde30921bec375068a0df4b6e84090ce20b121bec345084a0df4616834522262c1c61e839d186d0df69358345187a0e8c1a29113084a30ec1be8c250bba1ecc583874305aa0da43e185232d6d10968898345160e2fa494c841f032657448c0973318662f3c53b8b4d182e30f43e083670f661774169876d2142148cb5b8c3a88135b74339835fa2260d14b6e870f241619c475e94c90a2a2252008c35f24d600421bec34506f900461af834500220edebd38be880230d14612801118660da461683450f6630ec36396d7074500463d98345002219dc94c8a2517d230b460d87c306d2187c49d8c3a86bf0d140088375186e0d7c61282c5186628946168c1b2dfa0e8a1afc5e514ee0d1461b83450022444c58386712dba30f45f4835f186630b41cec5df251230ea1afc3fb05aa0da43e186710e921ec43628345144a065413b9473061a5952008d113068a0e745838c370f620d7c5f4836905aa0fec349866b002255fc186817f2d2d00461a28c2d073a0d7c5f48c370f621b148898b07157200446728bce8747474c60b439d8eb2496c1ce834522262c1cbd38be927de226c47c8ab918663d9c99197a518490e76bd383451d762f3a1bec76918750d7e94c8692867309bc3a487b105aa0fec1b48899112e481c42e887721f645b4b96842f071a140c15e8fb4865319f4619430d84de22dc43b8c22860b065484b4303868a5c82103c20715a102ae3e080aa858b007c61b42778ed6306a139d12b2aae073a138ce031c3633820b9c17317c5096e0a18df083ef447c99841f38cca13aa0d6c1bb0386181a0c8c449178105ce34387bf10c61f1c05541698ec6030c21381d303aa094c12a80fb2b624bac2bb851300aa0a0c142812d01ee04fa096c02f02661352094c5f32a9103fe14e860681a3146c08680548173064483640ab86de111c2ef89430b6e177c39240678652119a027ce4904da013c6c2406383e607dc6b740619b7241ec0fe8eb08027004c07f404591160efa009c9e3008a004ca278f888027278c7b080f31b32004c06880bd01da039c2ce85911c123d142128f8f018601140308fa30da6018c48d95051f3617a42f6825a80c7278c06880bd00263d840798d9901da039c2ce85911c123d140308fa30da60bbc0558f5300ca22d40318849058a0df413b406380ca22d442482728027034416e804501563d4c4f180611f4603b40618013061a10b40d98307084e3d847a280f31b320cdc19c948f01c208dc6cb8e4b305e02e4373837d218a2e3a009cf6102d2278c09481ad1c0206d47cf8f7701a2030c16e831b05de01140558f5300c23e8c031806700ca03cc6cc833714324deca4792131f063e3c2bd8b830616118c7a28387002604b42f285ef2be23e22009c815103622e4437884706be09c413b80130df6138a094c12902d303444f180c3008a3d840798d9901c2173a094cef91eee278c068911301860b7402280ab1ea601847d180631ec203cc6cc833726f6523c9098f8321f22e0c185944f08c60f4c7a28f890bc21b4c7008c0317da071c32e8f9e81a305a40558f5313c615ac26096a501a101160558f5313c603b47b080f31b32026c02283b709822ac2022c75713c63d840798d99008a03440309766808b04a47a2804513c6030c3ab82ef1ec203cc6cc80ab1ea601847d1806300ca0ccca9c8311017207140d982771c023be4423881b2b7d04a60228f6101e636644f180c3304a0bbc3bd80ab1ea601940768303060e0c6c19b80e11eee3e0c231835f10da21ac40c889f08120f4c77c9515035a39fc0948e00808b3d840798d9913c60184022968b060501161ba8f6101e636644f180c3304a1d5c0558f5300c203b47a2837d058a0e747fa804502e63ddc18281b301a20cdc11b439d8b8e144ca3086e7066e54ecb7c81b3305e08da139c27304b20a9205cc6cd0da6) (q (ReplayFast.packedGroup 6 0x139a16dc2db0d9a444c8e99125161e107c17e42db893e49a447a83750bbe1f043ef84bb0f660b6c21244bb8fbe1d648e18c7e87ef12ec1fb85e50716127c275840909db007c5db44eb871612ecbe344e3a44e301225dc43107ee187c8e9838b093e19e48d687df224a328494a8c5287ef474c1c583f70ce25b2cb6e97c687ef127c8898c4714e249a447d91bf17ee2c641fb82d522d62f5224fd1d3093e033c27184bb1765138e067963109a912ee0678c4d097613563ef8c988977033c8898b2508020dd464997332cca30044c08a8e893f444c06786cd093e0f4425d8375164a102417e44bb8eb2033cb1384091da5127e3ac80cf0fbe589c892841f08122ff2212c4091949045608a923b02550e2e1c58425068a30942189125084a118433c87d5019e0d1430f854688c3033c1a28c32884b5b2c1c543598e9e60e2182c7b10f3103d607a96d28477141cbf740cf84760c1411d866b032a44443359113084a033c2308c5918821964b6e85cf17020d6482544618cd610942308467adba1f4a230c66b084a033c23096352dba2e04273852125565d82230d62b0cd64a6488992a1151d109611d80cf068a0e2c60d84310cd606543ea94e7182e30b43318c372dfa30921accb1306b231a21dbcb1916262c7c59682778cfe1b2a11dd249076e0d1460b933b187a1d04067827718360e2c6069113253219ac3eb969d160e2fa461b8c250f860b5432c823a876f492433596dd0fbe58ac5de8425048a033c1db962b253211842e7834508ae2f8c7be83af20ce48f49a144638d2e317c7ca4461819e2e02219c17f2fa9109633596dd068a360456c43ddaada2d321dbc34525320c4a1d3d7a318590e7e472917086270c4ca4b8bc5087a2f3a1c5c34500222e52067c66b019d0cc67318a750d76166c63e414788721154a7896db1f05046e73883be819f046c0679629028d0c0e2ed87af0771051e1a28b9482375b743ef80cf2c522ef2067c66b2dba4a6451283030022033c0bf8c0915b210f49a7889711022f8c9a58c8c819f19ac88540c998025894619407f8d024c92038c2532d560342033c07f06360f4406484390fba28345048bcf00ce07643ec82d70f7e48cc44c889710ca46ec61d8771052e28e4196807128de0cc4a7682bd09fa03cc0ac91292b9e1ea4447811b077d01fe3ee80c9187603243ee83d12d8a033c1ff8b0724f230dc36287cb07fa0fcc18d843908aa2f3c03381d9052e051c7a086f920220e2c1d687bd27c60e54be2861d0bfa50e409281bd038e099c6128e9500a2348c03f815922990e2e14b877106de0b5c82883a70e6a1dd44419185183627b460b40c9819e019c06484ad07a252d416b831b07160e7c21b844517c2093436387712c3e126499b83ad07960f341ee8bd1076e264c4a996ff10ee60045ef43dd8cba14fc9838bdf12aa1d444f6890d17a50e7e06784ad00ce03241c587ad07a252d40ec82d70f7e5a3c44c8897237e21948dd887712b2351c1cf811b076e2f443a5865d0f450ede1db86510cb62f74b748bd4876f4c1c67f8af52ea62f7a1cfc3d1019e12b4a5a806701925a3c8df895907160e7c01a930719fe1d2c5968c9f2ea631421cfc65d0ca2196c6288c952dd231ea1c5c06703b21f7416b831b07a22df4b4c89cb177648cc3b88297028e28e4196889929da0afc43291bb02b20cc4a3783bf01e6276a064c3d1095a52d416b831b0f8a0fcc1fe92012f525a64126849b17760eb41c486c70ee20a5c82880c3074e1dd45ce888313da2e82033c0cf06360f4422e839f0192019c1f987cb2402124c1c4849728a20704a3595fe80cf0f441cf94b515221efcb478899112e21948dd8067153e2a944b687ad02362b52033ca9107a20e7ca5a806725ca2f7464a838b1909019e0648a9107a20c6c22e80cf00ce125c249817725be36f49b0810500a6171c368406787a2032418d845d019e019c3aa83b72d7a1e5438a85cd00a6234c24c43b78e6a1d546c5941880cf0324067839f15220f4418d845d076e1d44387807b24165bfca55976704ce34c428987750ba247f408684991b160eb4033967718be2a7a1dbc3d1073e52d4548968f237e256444b80c9076e33fc5db97cd189d0ede325865d0f8e5e546278b9d084e0c3458740c987a20e7c54887d90fba1f1455c83f501920b5c55c8bcf237222644328a9107a20c6c22e8c3b0ee20a5c7fe833129da0aa406381412f325cfa064c2d707a20fd45e791b9113246ec4328b95141a282421a82ef18761dc414b8a3908660cb4a37833107660ec427e80c906c90e7e06784ad073e2a441e8831b08ba1f745e78ab90792053c96f8c3b052e3a540a18c2c873f2a441e8831b08ba033c3ee83b709262f3c55c839f0f960f7461d82972022109459a8f4a884b0a5c35686bf0d82403c971842501e206c41ca4425847e44bc73184251cc10e7e1e8845d09261f741cf8bce884b1464c168a74873f554c1cf83dd9a620e4a1dbc3f3095a2f3c55c8c2d071630ea067c0cf0f8a590c3ec87dd187a0edc21197ae876f590c18d83d108ba108c24943a388ba124a067c7d917c611141b7831b07a22ef41fe933d113223441d181d925ca117464c83b718d21a0c06792f118a65f54334817f24fa0f7435c8dc4876f1f645f18445177a0ff41b783a325ca326499e889b106a14cc1db864b0d3e) (ReplayFast.packedGroup 6 0xaac39882cf285e0a4217dc65109fd088e12681a5037a1adc126845d063606940de81b9091a117c5a186930d56088c8318d351e2a41ec17c809505f65014156829c8d571a4c5a181a5037a06e4375903b1e1a414c8238d2f0f96152c3cc92f70ada044409e87a084471a4c5a1831b2aae1bac15e82231a7a3c64760888d012a0e848fd90071a623a12111c2bd06362d0c34986eb0446343479a8f2701f20be42a5940284471a4c5a1831b2aae22946828d4d0f9620541778e851a62349c1d082230d66061435548158f96555c5a186931a0a1bac17d813d053a229cb9888151051229e11687a107420c3c69382cb1cbd229617c809523f5223669e8f19214a418c81d908d1d8203e42a594b302b2223440248a38a3214746db854912fe314a450c7d900ce302244ac7e516dd22261e2849287ef040c1fb85f484c7042c28c805283fb541c187971928a2594c28d8262804707f4011488385ce4b0a43dc6eb0c5521a6115814890c714740bd805490bf359c6e6485788ae5c0422d48558b8e29a2429ce7330763c62427c029005a3c723b8c7712ab9213625b912890971efc98940118022590a0f4c01103d1165600885948ddf00443774849802253a214dc011053508b6008822c84470044111484780222ad21fac01107e921160089636908700448f5484180224daa416c01123d920a60088a8090430044638481f802255ba40ec01123c5205600889d6901b00445844803802241f2400c011127d1fee0088a988fe30044bdc47ed80222d3a3f4c01116b11f9e0088d628fcb0044bd647e380225efa3f0c011168d171600885c48c7b004431e47df80222d7a3edc01115091f5e0088b968fab004455d47d380222d523e8c0112c811f1e008979a8f8b004459347a180225a9a3ccc01118951e4e0088c428f03004458a477f80223c423bec0111f551db600891e88ed700444b44759802230d23a9c01114f91d0e0088a528e4b00446514719802229e237dc01116091b9e0088a048d9700445e646b380222f0a355c01117b51a7e0088bd68d13004462e4687802227d233ac011190119ce0088c388ce3004456d466d80222f92335c0111555198e0088be68cab00445b84653802230aa30bc0111815184e0088ca68c0b004461f45f5802231aa2f9c01118a917a60088ca88bc3004459945d98022326a2ebc011186110d600884348ba700445bd45cf80222efa2dbc011176116760088b928b37004433a457180222e6a2b5c011164515a60088b1c8abf0044597455d802232422abc01116cd151e0088bb48a7f004464345078022300a275c0111939139e0088c6c83c348f4bbf85d083b7341c0ed81e10ef9076e68281db1a19136e07c91fe866700445638a9f09b62b6a0fcc2bf0fed074621c818c82070044647409b892e00446ba81d90dd2555c0e6946b2afa07440fc93450206545c04d946b06660b942af9191018a34c4b4143338206545c04d946b09ce0ccc2af80c5304a1d5ca96879289cf0044a35966d2aaa24fa0fcc4e709d607b40fc8eec89d73dbc0f08f1689cf421c78c81df1eed104eb98968b08265a12271d0e51826434a077c09301de200c05a414b829649f437444d58ca638a225dca9f080e2a32240d8190fe51066292930712aa25343d089e882531ddc3aa81290f290d0e3da863e82531d543bb82e7227256bc2e693a50686114c50586950d16461c09483e50832073caab8ee9081110661f285cd1afe5ddcad181bb00221814ad7868b0d2a10243de8c110df22a6420c84811c4910660088c750ca22b12094c01105ce1ddc18d83ef005604a425d95a3034a4f94af681530c0a482c3c08e85162a414c83d8e4f0ca60d1c20c931e897700440eb87770812482c24f853b16c61e0409c8e8316290d0e2e595af03120b9c3bb897b0685127e3bb86370f21119e00894692f3511860088681191d0bee0088c4325ee2c5217ac46105f634ac17a8d1c85f70bec17c8fb888c33f2481882f71a6d01ce0de807288630044b5386a115d9109631b96bc883f004456d814317c910261a28ab887ef00445b88be522de329a1c5cc8b16c20a5c5ec435f80221f7464d434580225f5a17ec01126890b6e616861f1849033e5ec867917b90046008911305fa179406782db0ce60d14b18835f0efd0d16889801107150b6e008834522260b6c583438b96620d14bb642fda2260d145838b190ce20b6eb6e975a80230b6c17e801118de19c4233401180220bf416d834507160fdcb4e8b8a87ef0d1460e438b80220d141c58b892c6230821c5c3450ce25b7461442fda3a60bf416d838b07ee033c3a9962708120d7c8d68c93083e2fe41f989811891107e06787532c4e2ea2204c0cf068a00445c643f785fa0b6c0678c8305fa1f7c230438b85fa033c1a28c3305fa5ccc06784d485fb0bf416d8345185a10c48d687d285fb0b6c1a283f7083e0bf42f284ed08122ef217ec41f071617743e085e5019e1ecc34484250d565e9c17e4425ae6610245ef8c05193e489c9ab8896883f0b6c3ef834507ef00445c5438b98920b6e1c583f705b6107c1ba849f2cca007a20fc375083e47342048c4e883f0dd4889841f08122ca220fc49f24d223ec8df841f17be5ccc271441f86ea102216dc3f707160b6cbb0838b083e0fdc24f87c124d223d42ef92810fbe2f8a20fc38b23a6)))) (q (q (ReplayFast.packedGroup 6 0x117c1bf84310bca0a7415696d88863082c0d58179034e095408894850da2147428a8db71a5a2e64167c54509fd01164048044814b15a457d83fd15cd010610581ab049a05e40d3817f007e122c21b825504361ee40698041014a06740cc88db059e0444a4286d11b6e34c418787a1045a060c3c1856e859f0a5422f85e50c460a7491682c3054225ac18787a108620b3c32e8bf1157e2f4487191d88863135481c8e351be64182167c6710cda185c081814323b1029601f824d16861a4c12a81a70916086c3dc88db014a0a7416180ad9d0a0c3c21840a5849a2d0c34981ab02f2069c12a80ac8083093422e803f8916093412a821b0f7205e4a65844d0c6602949cc82ab00524f5c07181a7035600fc4558041015b0444a4286d10a2a228a020c5e5055600a4071845f053a0ab4020902d1c3e5b6481d4041855a4e64742845f015a2bb402086a0815b4e643bd80ad15d9010657a818315da18c402087cb0ad10296126848b089a0954167949301c602941f740ad8e3e03bc5d2403f849a4d8c245821b0d261a5cc0d819f256214cca4281c127ae271c056803e859f0934245863326c61ee410d94cb08be0b3c2fb8693033e237417988c08bef40b470f8ea920763fbc2fb837f27a90b3e126848b0c664d8c22682550f7205e430e87f10d260b3c44a8b3f05e61b440d585b10b561f844ae87d30ca22d92167c48b049a1fc434986390c664d8c3dc821b299609540bc82cf2666237c17986370da2069c0d5965f0222426c2d7868916fa2bd4203866c8d1316ac3e586710bc2050c17c918f0d11237e0c1822d02863234457c7d902051fc61269363089a122c12a87b902f2606c0cf92b129920444a1082f30fe2472c4f942cf849a122c3199363115e1a4c0cf88dd05e60b3c11648af915e3a6a46ec7b90436532cc0d819f256253240e093d72ff918ce33b863316850b3e12693630f72086ca65848b04aa05e446e82cf2992606c5a142cf849a4d8c3dc821b2996122c12a817911ba5324167981b11a61a4c12e8e871be1237602a851d0a325fd4696825d194a3a1c14b8de491b71ee42458394919f1ee4ae048cb98be47da462d5d5240a2e940f8920e91873bfc4878d44887f2c1c21f8af4917f1a4c5a1897e90871f6420f8d2c8f8f184c33686552abe185a2a5c8430c2d15164d0854b0a8a34022f8c10d117d119e23387dd0f8d11f6687822719bd11c616485f088df4d04400446588fa11c4232847d08de3d5a232c46508fb230c462847d2061231624288c39eb211ec7b747f1845a060c46b87e50f122d443f848c19b26097245fc1050a2122ee015840d1ebe4a3495f81a5091a5c8a45cc5db2c1921c639b9614904f108cbfa94852d8d005e33286070d6e06bc00b462b834a18aa409c25304aa0152407c7d90ce11bce3de8fdb028a1bca3ebce551cd607746ae465f8cbe3b22381cee3217607947cf46d3932e1c0a2d3c09f0ac2542c2cd443f887e2b7a2abc6650d6d13ae0cf92c8898719743eb409981320452107c71109861b8a0ddc65b0ca231d2079c19f0b35011e2bd824d0b4e092c0bb8ff50b520b2417e89c50ef60ab44dd965f247e16bc330875121d606ec02390551fda41140798fba8377367c6d58ddb1b9603ce36991db17be155c14b84ea808f093412581d901e6011c2538321135a083c7d78f07202a4da441386c8808f03cc0238f3901aa2d34407881308f611bc45e887106c222e47f28fcd1fb23f440dd85032eee382c3fc81551d1922e617b88b90d92422c0df8d429173429c0df8d4e8d93140c36445a7849609340bb85a7304653dc17e48b7ade6039233dc2f72711018e60880630cf50c0e3628302916b3bec44c48b38bba19f44a248af864235c2078c17f1ec9014602886b901e1195e7508d6519fa3a2c0774307860e073a20ac41b082a4d0432b48ab88360c3a453c0212d72181a382c4170e092296340941e8def1d3c37b488d923245c240ac453281d204603b85768f3311445a2449588a2125213dc71304f61b92359d3cd0bb11aae17e81830cfa326210dc21b04aa0bf410d810d0f6a1e5a20fc41f020515be646856f18a513fe76c8db11da10fb64168616844750042f9421b89fe05c410d86b305f9086e311817109fe04cc09e85e5037206940de81bb2bda088c375821b05fa18dc0a693fd0da2597cbb3947d22f60fb42bd80e10b2e200421c9083210e421475a90811a2634da10dc1710dd6088c27f81bb037a06940dc813d02664a9c3dc87b507d60bf4af6821b0c46482c0ec86d12cbe5d9c72c951928fa45ec4e98439100226dc0c6825f1bc113fe0dd82230f72124a257cb431145088e0dd8222884b445477f84010731088e11195ed037a13fc35581b9041e086410e97770dd610942c394c90e2e482c09e8799095e114c9eb829105561ee416747998e2e1dd4b2944af8dd6482c3ba857b03b2200425787991a8a445477f826f08aa3e641488fcd1d123c046ce862d10211e6669e90a5211a543c6e1442582e206f427f81b90dd610946b590f30da110960b884ff0da21094a5246b382221b42355c20f043a537cb40872f0e665feca4244ff85fa088e3758171091a0934aab81b9037a069411191a3256a2d0c349858305e6228c02a8627027a13fc06982cb1d0a2bd42d585e10ca22c922afcb210ca2157a27fd3d707de) (ReplayFast.packedGroup 6 0x25e3ba85c73019020660086510c2d010612681790102189c02081a90aae2d0c0e1821b0f72095484d957f037e025c2d88055055a179401f92e300ae028c31b860b095602948358e3d208634fc85f94d9216203e454540a5849a2d0c0d481bf0846104421381c307761ddcb8f96bd26a2029405b87d5040e3f8a05bd525118a2032052c15716ee2dd45bc85d303422a5a051c1790102189c0208255007e093497181a90aae2d0c0e1821b0f72426cabf84230822025c02a95052ede028c165810115f2060c11684471091028e091860b01460984761896b01be2772051c56329fa52443bc83bb04da060a04bc03f0f72025c0e18492812f05e412a80810da20154313803f049a086c3dc8097014a2d0c05180b7067a233c0208411024d02de05d82ab0146093410d808102f2189c12a8055012e02945a1803f0f724b8c05b40a3849a086c04081790c4e095402a8097014a2d0c368803f0f72053c06680e30146104421183bb024e0552066c24d007e020412a817900aa053c05d821b0c4e025c0528b430da21ee484d80cd29c24decb0792b503aa009c21181271f0a25e40aa8af9101e1714a924155aa96595c5f1412781a60b0c4bf8af90203575412e40cda83a1de42d293af005e1cdc305833f22ea5cf205dc25502f2020402a803f049a00a405d960f01c60a84172966a81771ee412a824d007e02040bc862700aa1b4404b821b014a00b40a48b43055a117c05d80d30586124c4bf8411037e2be446f8656817709540bc808100aa00fca0887b9049a00b40a4821b0c4e025c0528b43016f093424981a9077615fa056c7310e5a58ca052d67b08b21904397827a812f00fc12687b9012e55fa040c03f0f72020404bc1a90925020601f87b90102124a049cac70cb619c2040c17904aa14643688515049a070c0df957f0d6e12ba020c7b9092600fe006824d007e01045a19707119500fe10d825511b6003401f848b086e09340bc86930aae532408894850da2147428a92cb0d6e070404987830f4250ec187828f005a052446f8d2c8083010410d825511b600fc245845f0f7205e48318e2b205a00e4040805523960a7427a851d0a325fd4839897f1fe241d412e87a1009a31fc08082ef024e0d92040c0410f72003478a902d043638ac2459063007e093412a8179011a53242f292e31d664e6c40d8807130634d40e080970c6e1b4422e860b2d160052020c21b04aa236c006803f0916093422f87b902f2020431380550bca0ab42ab86931686010431b86d126c6117418d87772d165c7cb5e90f31d4607542fd80ad1d0a0d6c57a80a52db2096c41440ad8ef60ab416190250bee09640568aa71c2a31e480340ad9cce341462b8ec08083093400681790102189c2ab8b430d26095402a82ad0436236c01f848b08be1ee412e8097038217ec3378cf12a0a352405682c305960104629936308ba08b42dd80570bee0c6c1d99258812f086c00681790c4e033404b95bd0aca182a04bc7b902f20954313821b2136003406688db04ba09342ab8b430d2601542458097194a525405b82c30632237c76b40b789aa1ad4a2140978436236c12e824d16861a4c24587b9117e0c6446087892885020610d88db001a00fc2458437049a1ee428e85190a2a188cbfa80810d6e19a404987831af20dfc12e4093991a31fc629825d0f6617a460483fd06d222e2040c08d0d262d0c45f80810382166c94e807d0f423c2c1ad40819042183412e4041917e199435b88be801b010410581ab049a069c0bf803f091610dc12a821b08be1ee411f800d00023e440408e9f1d5a3afc7498deb19f632cc75b95771b9e012c07c87f52632456440b888f0736179c1df8385127a20cc44b83db012e002c04993c90406196c335409799f603e40258eb70ff220146598ebf000202dc05a853d1bba15342a182f12a0a1ff43bd832324f502060068041035605e40d3817f0916095410d845f0f72025c04090271c46342c7f980f9056205549cd875f103613d4403862700aa426c82e84f909ee13f482f905b20ca234c165955101763f020aac21b0f72388c2f285ef290a145482d408182f21ee422f821b0916069c0d58041001a025c1058dcf02aa3fa491a8e1905660ef4445881706f64e6c040903282ab086c245820b001a373c0bc87b908be069c0d58041012e095415e8155077a0e847088d21298203e492382270ebe13d431380550596402484d84fd2001089e10d8e110bca17bca4285151ffd05560bc87b908be086c24581a70356010400680971116205c0aa8cef06f64e6c0408d3882ab222c40b91e1111e01242458255043605e498c84f50c4e01542f2939b213638bc27c84f709fa38c47168e3911a60b2caa88e05017714f405d409780923e4480290391c6a34ec83082b30742055407c83bd22b2222c27a8817044d003610d825511b609340bc81a7007e122c04b800c844f189c2f2939a812f237c31b97672c2e1e82006c041041606ac12681a704aa117c3dc800d1d623a4474e8cf90f960ac46ff80f905f219c46b0949306360d74230886b1d66478411396cd1d5d003610d825511b6010410581ab049a069c0bf843708be1ee411f84311bce37946748e0f1bde37fc07c82f90f963544338949304060c6c418835d23f643fc436886b001a025c428889f05320f84205443184aa)) (q (ReplayFast.packedGroup 6 0x4aa428041498f86177c0fb401180225b5208ec243048a455a089d4410345038e2ef928681a74c3c9318c6e8143532c22e409b865a184a02fc8a11129017629d8e2706fe17aa02dd2af033e235ca10405999ee39ba021c0430c0a010c55c83dd05fa010c189922905ce5c9c5838b950f5a0fc45e78ab902fe067c359832922ba3d943288c25044619bcb808a7f0d222294616404ba86250d4249404380860d1422087dd0cd9010e021818908be012a026c43503a5012e3ee83ec8087117c3ee8840804f2d0c32288ca80130b8c6c440078ace03d2002d46b00124bfca188085010611942c180070136125c0138987054a0f7400296571a7e410c17c8af0804f026c2c1846507a20f3c1ba8261000a009c1c78f3f07ba34fc7c190431d96057417c8112804f11947428b068013125c004809b1572525cbf74009892e3bcc2328ab916b6061c0c88b3a800f119436b40059d82421c0f28f768007001c001954700ad000e003805700b201340ec821f042608ac013823b0142000c1ba8021000a49cc795970d1c890016799970d1c99000e050804b0006015c109822b000a009c11d80d706360764003805900b601741239503107a0bbc437943306c6002402192731fc23934be782f720f2352c0b6982309821b3a021c057009a43440b780d30f0a4352004c0a100ae013408e800928724342004c05722b6179400180050636076402d802700960174109822b0476540c177943300b2091c41c88b10142001c004805f24e645547f090c905ee12e46a5853d0085028635f80268097015c109822b004e08ec10f81d9000e016402690491e1a49cc827802122aa387c5b59046804f015c11582130476015c109804d1f1e000c013808b011244d2013c0570426001c0268f8f000600147b080d70636016402e8027305614347d1805505865f7c7a28f8900961dec6ef404b80b2017402540279ec20c6c01382c7058645547d187871e8a3e24025c36310e61b22013cf611f4e142c7d187871f120d8c43688bd0d9234c47a24005800e4084001c00700ae000c002821326c1001602580571ea6009c11596df0096000c02b821f04563c24809828f07a20972001c00308be01340259019000e455402b80270456404c1098f53043e3c240ec828f07a6401c939845f0096405c02b800500b2016c80f80bb287a38542f680a08007012c0038057004e08ac1098f53043e038c025804d2032455480b90131e120764663805900b6017c02e95632dbe1b9c5008a0313ca26fc12383d707a61eb441b883b1056000cb67922b29a9038e0258057004e08ac1098f53043e3c24b6f83750096076402b80592e1a008470a404380b601749ce82ef2a05009e02580271ea6015c971980a804f001c02b82b32c1d001e02c805b00be0174025804d044e09b4003802720323c242d18597203a010c18d80e101c6404c19a8fef291209ec7a981490ed6259c4b1825b200e0ff41ff87dd2f764be40ef896084f7012c360901c8293012c013804d2032010c113800704da3c242d18597203a03840719013066a52247f7831b1ea605244f7827b200e122c158427b8e86016402d805f00ba012c1fe83ff0fba5eec97c898903bf349c1858fb0829306144fe40e3809610dc071868713de258c0ef8f5304b6401c7f7833f05ba19444be902305f2070469340e380960f4c80381490ed6259c071825b8096070c32890228293061452c40438096009c0219013000e0972071c6c11ea5010e02b822b000e1172013c05700860cdc0134043800e038c07080570426013412e90b11f06165c85a80430d7a42e2071c26d044e01340718f2b2162013402b95571c8a001402c805b281e4d8c8398f8f08d2077c147876b12ce02841e983d70e35038e02b940f22924b8c3de400784da001c17380e3066e0fc2071c00705ce09b41f88007009611347f782b11ea6113402b804b102a3fe423f8a0c800f09ec02b8299004e001c24595ba804f08ac01380e300520aaa013c08501060a940168868800f015c14c822b28d609ec136804b009a406469385a30b2e167c013808501063fbca07804b1e12015c0038ff9029200b408e8e1504b619ec7d8425b86025c8c1454027809640747a980570456038c01391f304b50a661e8826d00ae012c150829920263c247a9828f08da3fba147c05900b6077c14742a1820a084c15042b3804e4b5214cc26d2e820aaa147cf972342091a13dc057053256ec147826d009609ecabe83371ea6401c23c8fee84f7015c13682c528d609ec02b428f853209b402b82b3051e0b1611583ea851f015c4b2809b051e015c02583372aae4b2470a9007137e20541bf8ff885670a64158d5bb00ad0a661368057231a0a64126810505434b5401380e2853309b41f5918d00ae08ac147d46b04f7555c0e6426d80ae098610f917e844f015c113821f26f109764f089b5088a27f212dc6bd203d089e8bf970680771df4359829b0076081c2ee801f09da2e8c5ef8b692da2327a103c2c50d65080ebf2968883431f7414d4179849a113c24b41578b3a1bec137875882ab1c942f0826f0b9d049e2b8864f0b6d040639285e10b9e17cc2fa8fa50ce903364248c08807b07cc01e868e81775e5c30440b7919651fc5a140a5830608b446f80a51cfe28b423087d91919029635c86ad036e3b8a051cfb30da5) (q (ReplayFast.packedGroup 6 0x144628880108b5b1decae545a3a60600422cfc77b1dd5162e57280108b1322b4008410f821e00422c1d709002115febec80108887110c008457d9f5200422bad1d1002115c68ca80108adf45ec008456da3ce00422b3cf8b002115964cd80108ac7264c008455faca600422a7c62f002114ae29580108a9b16bc0084545aff600422a1d27900211496bfa8010830f061c008451daac20042285d591002114063bd971689ff1dec76e44f98ef65412276c77b2ee51356ad680108987234c00844c19192004225cd45b002112be4c8801089535bfc008447facbe004203dc07b002111e6b80801088e73454008446daece0042234c63700211196b45801088835cc40084431a3320042210d6bd0021102e2be801087870f0c00843ffa8a200421f0d19700210f76b36801087b7462c00843d7a27600421e9cb4900210f3eaf98010877f44e400843bdaa7200421ddc90500210e76a798010873752ac008438fa7da00421c2d4270021023e047801086f7494c008436da41600421a6c34d00210d964e2801086bb25740084357a41a00421a2d24d00210cb6387801086531e3400843258f160042191c77700210c663ba801086231d5c008430b8eaa0042182c75100210c0638b801085fb1c5400842f18b9a0042171c5c900210b362e380108597170c00842c78b960042162c79500210ace3c8801085631e3c00842a58f2e0042150c5bb0966153a14cc1ab034a0a3e020860684b7104424b849313ee0fa20c8d5e9169a1f7432a41839ebe5ab209ac3f1262a0fa40d4863e80d33aa478681ef1b69017e2dc86830b11016e37a92250ee100462f4805b002219440344011826a31fc2f487dd187a00440c88c08802317a43ee8c3d0f92017c0ec805b030600445de8407166260748c38be318a60d9c147825b02a2323446f8cb52dad0a3e2f48011177a101c598981d0fba30f43e5818300be076402d86290d26054446f8ee2802304d40088c7e84f7069443d407f888201fa07dc42701f509e63ba8e52824f130c093402383fe008a136c51906490986020984084bb105c239425b91ae017a116c2cd10c5089e29b84a88007000c6e8421fac360db2109c5751f41081621389fe83ef513430b41e583b240a20efc1d9218d068e11f8a30830f1d547df41738d8a0c12034c05f03b2016c31486ab05fa01a409a8c7f0bd2323434981730f9a4c3c4a68c5311e21754337863b214a1044604417380be016c2f4818702e63022034c5e90e961d140344187826a31fc2f487ad26362ef20c1c05f0cfa016a09dc36f107d0336211849a8173109c07b405f80be060c423405f80b618a450a82fd191a57a417e824d026a31fc2f4805b0ca2033402f84512c3e59cc24c8b31177a1e841d687ad06d2298c9878069826a31fc62980691941016e64c813b00b602e209dcc99017204ec0c38ab9026a606c5614187817204d40c395e91841061e05c8c9930360bf20aec19f0aad02e617e80cd030e2f8c05c8af9193217a42ab817f02ba4b9c0c8c3fd2ce62ef20aecbe3017232640c385e915f2323456c855702fe1a040a1839d06de225c44d91bf1102238c41a8959075208141d6823f0d721afcb6096730c321e84ad940b78cee02da05cc13518fe02e417e815d193102e617e8c99032a2f8c97680b9030e5bacb74968128e619dc28f8733019a17a45858be30f7e32345de8c5318d22cc432e87ad27c22bac5268b6f086e25542c58ca48173093464c8135084e31fc0ca866528e6021cb3e81d301721cbc39b8537026602fc188803304f20a720c3c13518fd05762118665027a59f209ac15d05fa17a432d87ab0f7e061c5de81911812471c2088b3117c64c1c203894d000204d464641918322254c0c38bbd06d217a465295d9191906462f48187177a0ff41e882fd0cb61eac52693111662228444a952b18a5061e17e83c5030e057412696c0830f32340ae82fd030e4e8460441878bd22cc432d87ab07fe29344a985e90f56176c17e842300020ee45f1415d82ba06442f4865b0f56061c5f1415d82ba0bf409293c082bb05745de83d115f217a432d815d06d20ff43d587eb11c232340c8917d17c506460c182fc82bb0bf40c18be30bd2196c3d580cd02ba1aac64c8191177a0d9c646861f22fa0d5c47087232d45064617e85e90cb61eaca728125030f32348be931726c90576066805b80b60bf209dc7dd0bd104d62ed941280b7104402d4073884601cc88440d188462222034c069099e488a034c0d10a52440492b82cb0cde04e403440d183e616b40688133220209fc0ae40d183e604d492b86f90bd2034409d87dd030e101c5d58baf17722e7c5c8861b2bd22a6a0c3cb2116562c4458d8b030c3657a4544413ba4ae07cc37c813b16422cac5888b1b0abe519a09dc0d1026a495c0f986f90bd204ec5d58baf17722e7c292861b0d8e46bc3b78a9b122e064cab188e7166d04ee880925703e6099c2f487ad024a1be43df8ca50d8e32341168367071a21e443a91bb282646bc2ef8c6081a304d42f480d115e60ff41ff8ae881a3440492b82cb026a0a2c014943303e64a7437c84cf0a7a19bc09c850100aa147c060856d0b620344083868f027606bc54982731dd22b2456086dd15a504ee52d8dc31a7a4ccc21041358cde4f74880828124ae0b2c09a813b00ee1c720aec0770cde) (ReplayFast.packedGroup 6 0x764936810724fa4dec4658697086e04ac19185c7086e076411d851d054a172c3dd833f0932451c0218e83160d04ae08381d911961a5c4bf87d10f76298207bc1d911961a5c06a80dd933e573206ac1d90d2e232c74740b18cde030c6c480f7278e04cc30381d503ae063c9f3406d80da19bc14c816880db19bc0618a9d026602e2032d2cb033202e2023c66f01861d8c9ee9101099e04cc13f8810806f00dc3e8800a806f0194005848d006e00040238489079a17041e2959d00da14ec6b985cd03ae03cc22e834f0f4101b61e2800b091a00dc0008047079a0f2c2448597020e3bcc57f87cf089a0cdc0c587e3115e21240f481431d720ff42308ed680cb002c246803728fe000402383cb0b822d0c03287e3115e35cc0ef87bb0345019657f85ad0c561822023cee91c06041c3c283cd0f9e395a01bc451089e002c2e087e70fca21243a082d72dd61f642e285d90a4622bc49781e9239223da005c2cd05c6014c376800b00020b2c1668319073600dc3dc8a492b12162cb7b859b0f26011a01bc2cb0016000401b9545032608d49ce82cb0016000401b9545032608d406e831908a60e6ca0b859725be59c4b7583ad00ca166c03687b900020b2c0c9823509ba0fcc2cd85e50c960f4464b8609095603540588eff1186351491c83670cd902c605a8223095a0bdc0588f0d022a387a06ad115165217843d486b3163e4c3c587406d8c0204cc4db40658f7218fa01bc7b70016000422a831b26da119401b86ed00ca05dc36494af2ccd019600096eb086a200416682cb0af647bc043862b0b3605942f286090b16132457b806d0d9a16e475c8d3104b204ac0328f790d4e42a2032c5090c4223bc47588fd10161c3403282b501aa368a095d00321262724851403785c60b340bd8ff508da599a005c6ed05c60b3402981d90596568c22b800b1dd24b3477487b91ada021c35f80f303621a9473f8e010bca18244768af71f1d002e0ec845708b60b9c18d95a306320b2c2cb859126aa03d4335839b0ade505c3dc8037259a021c07981b10c6633b42f289e31d0a02d400582af1a3e0ed205acd4b0d7e345a005cc971d2e002cbae8df91f7a3fbcc1a8ea880174ef41b0886d10d620648f080b5001604ac7218e50806f3a5c0ec8e571c06076c32492c7057e00dc07c8b430c7e072464b84ad05ee4ef4a038509012a3cca256cfe10d7e3d12251c3e50055103e2cd87931ded08de374823700011026196858a86b3058c0ac815f1cfe555c700434fa5ea0c3cb0e866083f7197c3518dd903f63b8a199c421054a157c7c64201ac360c3ca9e945481eb0ca407a41ed804607b41008d5a862b146cc164275892e0ef422e41f98bc20d3c32a40938002128c3e840718ec6030c337831525d615da000c07108122a940008093084e12b4b048aac812719c43ec8a9f151a12ec0fc8ac7012649dc4a685d504ea19c425d8a8d01262b1c93b8955118e1d3455f833306da0e6c255831929d62b0213aca8d08120d74a1297d5155a05fc38b41f98ce212ec54687d9153e0d9c3d6897108121794c0d8665155a0b540338a950cae2b442fc830d260e225c32e870f157e02ce0bf92ca8003102400084270ce22b3c3288071153e2a941b387ad151a4c1c4fd8aca809717942fc40018ce22b3c3288971154a01c454f8409081e2a3425d930700021f640598a950cae2b4413a804b0bca17e4556404b8cf61134397804b0c1902ce3388651260e255442e88c7240e1d341b3896d12e20b4c4ec8ac106320d741cd8abf15a2148c1ac933f2fba0a84531916d01660ecc0fc440f8ce21f6403884ad155a0b845528409062219ec8a28a9515aa0a5c17084090622163c2be8671159e19445a19023036a103a2c7c58f0d2912b633887d900ce0c4454a83e10cae59bc1de921322a621c2038c4090ce2203c55283c5095a2a5497e8657155a2b441b787a90da22b3c328871b2d8e124c21b8aeb151a18bc03884648e37108c20446d18812203c2568a95154a4bf4556836f084619c420484ad152a195c56887a925fa2ab41e296c7092610dc3688a8d15d643c404946d185ba18bc1eb86d108c90e760cf86692faa46741ce471785aa1c3a38ac53328e51c3e1b487db07bd1c2e303813313a2180a008d6690021096e12d80108307060c00842038406004204bc097002102963bd80a48be317c40084705904e004237dc8bb00211bb642a801083fb07f400846e790ae004236fc70500211b768ee801085e70bcc00846d78f32004224fc49f002104a609480108da748fc008441388260042368c76100211b3eb7380108d9327dc008402b8056004235ed817002109b613680108d6f1c2c00846ab8da20042350c6ed00211a46a1f801089cb139400844bf897e0042036c06d002113a62748010895b12b4008468994520042102c20500211a1e533801084d709ac0084681b07a004233dd703002119aec1280108caf5c7c008464fab1a004231dd727002118de8c880108a6314c40084631ae5e004213cc279002118beb4280108c37464c0084619ab020042306ce1d002117be9e180108bd34e7c00845e79b1600422e9c6df002117363bd87648b1f163c00845cb9ebe00422e4d6170021171e94b801084a3094400845c3a5b600422ddd5fb002116e6ba880108b5f2d140084389871200422b9c5730021))))) (q (q (q (ReplayFast.packedGroup 6 0x5a0433294c50bea0b442de861309e62234bac84df052a1be440f8f2926ba518c9e786e307aa1c2c2ff830721210e1e2fa81030cea09dc30943598002046c2de86170e8217642e2867924d2177c4a888f711a20d6439082d705aa19542f093bf1de217d499a87d086b31d0493488f706b227ac363861286b31da4309411b8be61f743f38c17023600041ac95e917e10d661ac836f17a10d6608d8001182e09341ac8fad17390d6608d8001182e09341ac8499075a587c58787ad07a20e1c4018aeb14c6275432b8c4e870f046c0008c17049a0d6424c83ad2c3e2c3c1e8838713aa195c1d08c4f0c96298a1d0c499075a587c58783fd07960f3432b8c4f1262243c37c84ab09aa0a9400d8602870f1eb457585c5130a06543dd847f28e50d6622883a08237305c1ac87e717e200fc08d83870743019c5a94387807e2e743d683fd17a2195c6278361161e46dc97d864b10060c3444b43618646109c068862f08821a24a24435986b2219c60b435986b2305c0068c4d0fb210440cf93d703aa2f44b048b0f2d8e126c5ce8f7f075a0d9c03d8a63189d0d665a98359182e18a40ec800d08222c3c170981d0fb21e6c188857d0b1e51acc0481b51dd10d66328867d0fb2305c0068411093610345e883ad173a0d9c20c8a631882313c1a4c3190735076e20d83bd274e0b8436e863b03b634c435e41838306105c01540d186320dec34484270abe014c261849a807f108cb6380d1098600fc9f442f5884e15b4b6042d983360bb4bd042c38fba173c20085e0824f049c3f6840110190ade185855b0e710ad657a8bc717961bdc5e4429988621a3a147c235046e035c22a42698fb21782132c2950fc6212410591d884bf2f445f08bd912822f4a105c7e3028622ba100c031109d037e22d8335066e037c09182650065069e2dd8648828b2fec5ec844516c1028618583e080f31bec36983050521003612d848d001a00fc3de400d801a096c245848d04aa094c03c94e50db260dc38395410082051203cc00d04b6122c17986f9089a087c15a400d8416096c245848d089a0764006819f035606940d38299014201e412f82d880f3096c24682c3001a096c2268349055601e4245848d03b2069405081a7033e0f9c1008693001a096c245844d091a07640d280a12ffe0a640d381ab033e082c134828e84bf1a54345863904be5ffc952828f9d0a2bd43c085aa84bf1ef427f897e841b3fbc81683591d5100360d2820d2ce2096c226800d19d5083612d848b089a12340ec80a1041a082c22f825f0356069c17a82b7051e094c12a819f04b612343c99187001a1bca15bc361056e0e1c6998db91fee37fc83042b79a060adc75f4387857a05641ac8e13112240121b0cea720563fb41acc3a10fc50bd612d848d05b3130c161c00d0f790ade6b78dff1d310ad60f487e3031622bcc0f87e484b73f5415a821f0822067c0d581a5034e096ca1894e50532124c1e5841505160bd43c090851c763f441c3818a856b10441f5423d860a134a10fc411086e125c126821f086e100c21b848f0d920fa210fc00110ce1f9422587e282b75d0c2d140f982b636e2077c2b701dd00e601c80f92fd2136a0f5c1310245079e4d2854903ce0b3a0f1c0012aae06c40de8ee882b700040ee81e31e2645fc758411b97e20da47874119ab0a339c0f381eb19b9025662480950fba139c25b853e81bb00b4153402380460372084c3bf20b21ce2082c3352925025660e8c49096e309a037c4351f8501ae241804f857a046a013c027046e01ac000804f038606f40e0866f0cd2041410f81091686094c7658f2305b20ad4821809505f203e451a956b20d642b444985a712fe0a92035c0270cd2009c3378237047a076429e8027037a070412682c323ea3c8c85c8e3d1a7e04648589155215a01ac03790b4823347d47658f23023208dc01381c11a7e06f485c948702b6208c85691e10b4e4b448b242c38fa215ca0f8c1f10001096602a89a908dd009e11b80270002092412c8f23217608f41ac82c30d6a42d2161c21b1c7a1ee48358ecb0222006c2f2939b271a206cb2b88070586410c7e98c79210e06fcbe98d3e86b3096485d86b12171056e0ad948709f6184489b4259846e009c000823d049a096432183590d661944081435986c20d6472e4361a3ea183c1da859706c21a7485943b58c2a3c6c1acc62d0d65096611b802700020934764835904b2183c30a90b7215e0d8610d850f2136521212cc25907310d66a85864506b2096476343598c1e185485b9395215d09663ee8102804f0764013823704b20d640208ee086b31ac4790433f8b2e14344bd425983b207c611b81f1009d087e0f8823683ff2bdc2d284b9294507c6082800103e2070c0de81c126865e6473d8109072a087c40041f1800207c49f382691dc21ac4a9241f19cf20964000843b03fe07c479686bb1e6509660828259038639ec1898ecb0d523b12190d0eb0c61096600082591db6549215acd0503e234fa035c16100d50abe3f18789301d09feabc846284d319dc5a195891195096633b8b432cb2232a0f6c4351002421a011c1ed004635940f58e74809f09a4027422380022d0c34980dd81ba3a3a0efc6930f26166c5b141db862212fc350862e83ab192c95885c4831f36547a783211eb905963da82a482670d646888f6c8257) (ReplayFast.packedGroup 6 0x65c0cd80a70446001477986a1003638fc909839b047602b43f68973299a1c0a002c7d106ba4e7408d83190b8e039c2a481b7000a036c35540a78fa2029a071c05704c2015c01280910fa2038ca4080010d262d0c1ae80f30f261c0a071c057004a4b8c067c693046d015e104802580ae1f4421b809103b6060c1ae8307019e19dc07482c303b6009430240cf8fa2076c02b818901220d74183818301c606440c984370632025c06780e907e6049c9eb829102463d147f186c10b3617f47ee81cd05c63a8a091c1db02465e12074c11b03b603a40ac8b95186e04541378af482b3076c091c7dd02a903a608d81890322076c074811502b20d2c091885b10b2217443b88f1115206041b383af26e610bc243879d0f5a157435c91c08303046c3ee810324d216da0acc11b03b62ca4406815915da1f149b9415983b621d443b88f112a633fc08192690ad5048e3a790f4822b2e541b38c370f621b1435996d7185903a657a8bdf0e9e03a442e811521ea2dca08ad53f179d03a647b86b324ca2f62067d115084a3bfc6a2839904de1ec4a9f885b10ee4dcc06740e380ae1f440c481910326076404883190c3a076c11f82490496087410a87b904360864234972306ca161c08d808d055a53242f283070b163a8c29885350246182c2d8864b03864f5c14882ab136e13640719115084a3bfc6a2826f1c0a3a1c923938c81c71b0c48188ff237623cc07480e30a461aca074ce371c8233cc68c8e0c81c7038c7608eb308ee5b62071d38d26be51bc497835f185d015e34980910fa2045416582e3059a038c00081db00ae03a4313879302ea05bc77b83e51f8503a602b80910fa204545a182cb05c6038c2bd81db0c4a03a49718469067e00dc22d97e7066e1fb481185ab09c5015e04887d1022a2d0c16582e3059a038c000831903b6166c2f286250bfa0a742fd845b25c611a46fe82ad063600dc02b8ea302665f9c4f180e9066e0cfc0a183e50bee49ec0ac850309ee43520acd08d20e231e4720414380ae395c701927b09fa140c86140e9a5c600040748ee8822b1f44048831903b6171c349835d04f2046c5a180e7022a15242cd862508b604ae34382a4822b4e7428840e7863207fa071c6930fa20244053c5f12bd902463e8809101ce076c04880a70fa21a3c8fa80e3022a4b8c31180011dd24dec4bd8e03054a278c3dd813320ae5f9c22d87d106360cdcc0891f0822b1f4407496c302c903a61f383e50fa24b8c312800101d21b7c29d8ce108b60c8c1a08d31295e2fac5718e2681d31f4407340e38fa21a3c04892e30002038c01180e7a7ce0592071c09125c61a3c0f891f500025384b61812b22ca1b047c140a7812200040538699223a098404c948102de22dc6ba40a781224b8c3e8809104c21b7c88e868f03b6029c0cb83e52ae2038c2cd8fc281c7024400087d10d1e098488e80a724da0f9429d86df032e55c41f380e304e2149423d8e2100ba2e52071c7d106160c8c23c87b50562156415b8128814f00042078ee9061603a419d8337246d026611b926d044502463dc91f50d1e024404c97e681231ee40ed8b070fa2064c053830506da0cb4254834905e20242053c0a70fa21a3c0c98099012208d40838164814f1f448fa861d0306064c0a087b5012211b415283ef05e20fcc08d80e325721acc61696cf183502463e885250286076c0c48183012205bc02a8469029a00b46cd409181321f44292868f0286076c0c4818303260f4411a946101ce00a404882ed014e0a441f7811503921baca3e80a2822b08d4a3091f503b25abc0ac81152e8d05662f2803a822b04546868ef9240a577204cc7d10a4a47d4347820903b606240c8819303b20f44124824b18325ddc2d494850f72086c23486ab0bca11b42e883ef0cde06fc0c08d3101320d3c58382d72d223f8cb71907a81333c348168db51c3e3aa40ac8098830347d473e82d703020d3e1a587dd0bc106068168e1f1d5206047f741438fa2064c182836d065a1454183868f054a0d2415983790ac20e3ca42814286931bac15983792dda52942fd81ce860f1f441a442098fa2064c10483f085af1acc328860481c706240c881db02060b5c071835e85af2c1c33986f70bad08263da846c83b7076c0c4934883b71f440ed93488287073c375863e8157196c58c404b8ca2012c03d8be9172a2c1c3d683690e9a0b5417d930715d600044aa8c3b086e5784b008c1a809718a45f48a0d172a2c1c61b820700964c1a052d6eb002d014630b866d06de046c2de810305ae111c0a1846100a2200c33a861f22fa238447488e321fe221c48083a90d860eb43e8823f2d82126c2f083f305aa46e2028d69d0b9e040c16b84610cda050c30b844706de046c3e8820925e60ea414a83ad01561f44b4e85cf020611843368617088e07642ab8665002e29fc0bf8199033a010402896c1093611742f080a5035e0b549f78697129622643bc80c70a820d0439282e500310826b4e85cf08c2040c3368143088e076443f888511e643fc41a932327de17642f085570cca005c21388a702fe188c020849b124e08243dd80530caa031c696810b069d02ae2ec85c501560e044c742d785ae000408183590c2e1f0c08d96eb0bea19fc4ad861285af040c1ac8001032a046c30b82d50bc20b5c32a96eb070e51cc29c87330e5e)) (q (ReplayFast.packedGroup 6 0x104b6086652d3a1984b7280190522016435c958f0f0a084a02cc7d100825b04134820b00b10276971884280d705743e880410f72117424c404f841634b2024c0290fa21ee424d841107e65b04000861d16861f8c457884904d2082c16a91b9112e439c98e40298f720c641ae839b0a4a02ecb60849b0822108c22e831b2992189c149815302ea00a45a186930b361e4c7cf8e4f20a63f8c83d80fd070601aa014c7b90176126c299960506320e6c05d87b90936104421196c1151e000497180bb0f72126c208845d00920d7408d80290cba037c2bc87b900024b8c05d849b0822117402484232d820c641cd94c905260d7408d80290cba3fecaf585250c4e05d47038153223a0c6c22f899d2b1e027423e927b0f6a12c44d38a2680930c641cd835d2bd614943dc849b0c4e05d421196c129920a4c70381530636117c08d863d0396037c6bd8d5313722af466f804f057a0e0c1b187d710da012440c87f909624e6a06fca1d02c902ee18c839b06ba57ac29292e301765324313817501c6115c0cf960909d60a4cb8385a1044e037a071c00508ad02ee18c839b06ba57ac08d92e301c602ec0cf845681774b8c00089b9014e02ec25b91da81c7077c00040e18002079c0b78272805300a402087b90932031601480410f720314208849a818b5bac00080290c3a031418c870506ba0e6c08d86590cda118430b877f0eda040c3e185db25de28443d98546818b00a43dc96eb000210dc299804108ba1de402881030c2e19b49d5917d0bc2238416a90ff07b20fcc24d402981765bac3e8831907361f4418c802906221514a4282ef0176038c3c9859b023600140ec87b92bd6031418d8725096e41bc8228f3d1f0d03162a58455024242ac25b87588053038c3c9859b02360014014854b060e57ac39284b708aa42aa014c0bb01c6166ca6487d10632038401480c506da171cacd94bb0dd60444017803112be073c1148690818b17843c9859b023657ac0628725096e350c82282f71fb10316146914705ca599a014c0bb01c64474a6480c500520ba4153966681c71f441ae40bb8fa202ec06ec35d023502ee130800129921f443dc853d01760c141b6807b0a2a40bcacd86eb0c4e05bc06e80e30b361e4c3498f371ded038e3dc94c90fa202ec182807b0a7a0db481786eb01ba1454313816f00021184130831308ae038c30c8a750c7a19643f940e3a05e00043dc8ecb2c0a11d437740dd8fa20c6400283bb2e46369a05dc53d0fa2000423095eb0e4a12dc06e80bb0776196430e80010e4a118429e95eb096e02ec0cf81030bb64b240aa8c7281bb09843dc861d0cb2185c25b80dd0f86038c32985db18e65d3413383692f8a1672071c4b7000210f4071848308ae3dea071c001048a3da206ec00120de3e1c06e82450cc5037600087af0d8a120c3298ce50d9502ee2cd87930d26432a056c0a70e96476c3d595e3302501a60348612814f5f8c33a40698bea1b1c3b780a7015a01a459496fd0ad102b65ef96fd0d3d029e13b865280d3562c5fd96fd0a0d0186aeb8a8e80af1f440ed8007082e11ccb9b4015821a0052012c1c32f010056002800726861ef400080070fa200149a1825702d62d0c045897b03b6290c012805700c205c412e832d064a4fdca9897f30c0e1e040348e85030e00544f3835480d3076c3c087d103520f8c03494fd069604a43f44061868e06a40314057800a001c3e88b431486095c012808b12f605c40b5825d02a64d0c0008057065a181c103405783b6181c3fd81fb00c23b8c727806305720f9444890a4804b1f4412b816b0356004e2ad86e703e1001e3498001000e09140128b430026166c3c98f9e80271f4405680bb00ae1f440ed8005004a001c31f853d000209145a180131f36105c0db81c90396029c77c8e010cce345c1b6807b065a52cc0b085a7286614147d18805250a3d4a05dc7d1000e001419182e70176021c34d841729fa0db405340bb8fa20b9c19180050175001e3e880250d26001400380870b3602b402b832305ce02ee15b8e4680af000416c845b01d6015c07b40ad86160d94535946b0ae5001e34980250ff62d0c00280070d7e004c7cf859b036e07240e5853d1df2380468b81612966201440c93930c3e30b2003cb4300023e6c870859b036e3ccc9ac9607000e391a053c0250341026615b83250f7900963e880250d1e001404c845b014e02b49d680dd05ce000405d8ee90336129472384a30bde07843de40dd82a2053c017921f011608f41ed40bb800a009434780a7304e391a056c6010c7d029e00280ac81331f4401280050d1e000402b8023046e0264441814b010a18dc153862b0176181a02bc0012a8e015a012c0050d26029c01280e30c1100960538005004a1a4c3e880dd01c7555c315823681bb4eb4303931506321cdc2e3832081770bac98a40a7804a1a4c3e880a708b6036c28840a7800a009434987d1014e02b457b850a815b182405d862b258d029e18c832d05fa11a40ff809182721822012c02516861a4c2f28001000a02440538ee919c200dc1f2862b1c4e017423a8df30bd5029e3e8831908b6053c0a882e70682022406e40918d2600041118057a2fe35d2012c6930fa20014350873106521ef4a078037026900160ed87d101220c6401280570002038c312862325c61a4c5a1835d03e2) (q (ReplayFast.packedGroup 6 0xc2c01c863f0492092c23486070c0647d43de81ad037200843158471099601d41ff8e85093e1b2421f83ef08aa009a01cc5e5012a57dc3e8830b0c4a09b400291f501560bc42b18469093e0ab427884550872000c85f90bb21621ae427e8f830f72086c835860b1c7a057ca5c8d3f007207b41ba97f32b6900e61778039208502ae31287d10156028a04ac7d1012a028c12480ab84961aaa050c455087207b204ac0950142188c58640a1812a4ed42e8824b23ea17147cf9053090a13c404ec3a721a502569d9809d012a1744125911d0c7d02563c987d10a32144c1b691f521964384053861f012902769d98793013a47d43cf409d81461f44124824b08d24ecc05187b90f26046c3e891f50c4e086c86e90e520f6029c27a850f0a2a56646fe85bf0582057c001884d2195017ea9583608097012c433805f080e1d343d683750f7e1f64191809d17e627f44fc86570d0652d45e28c0504de0284983842b2472298c4aa895312ae1be428183ad05820ecc46388770fde108415287bd071a046c2d8861d21e6131436180ed2d761fdc08b93568143012c433809d0cb619740408bf709a2046a04ec7d90646012c433805f05de0dd404e811b0142108417880ab0c96196c32b830108d22a3c14e81390c0d02ae17d84070f5a076498391b7129a1754969817f2faa2f7204ec2d50e9a1eb43df865d260e46dc4aa8bd30a4256a45f0404b80be012c08d865d260e25344788955118e1f443a681d90fba306c50694eb09560db461b84c5014e17e45f4815d185a5c44359404b8fa2017c3d681d90fba012c1ce86b305ae2f3c9838367064d012e3e882ef06ea012c35986690b121a5c22c405f813a038404e87ad06ea076443380cb00be10dc57787d901420c8c18587a11602195c17882c708424b94594846900a61be42618b250212126cbea86690a5a0b440d9817f28fa440c25586d480bf027443383750f4202744338b01013a017c39f8657213d017e1b480cb013a2c4c0ec80ab129a017c07380c701c502ae3d687d90f9a0c8c185865101560d5c1f08b252c8e0c54933405f92aa253446888f10baa039c9dd82d10e421ca4592805f0b05039e0ec88f10baa4eec1ef84331649032e04e886716261a0c3d6837503b2046c32e874b0f422c043e6895511a2039c14a80cb01d23bc43908afd0f4503a632e87ad0e961f344a685d506d2031c07481f501c60f7a074c0c70cba1d2c3d180e385a21f642ba40cb8cba219c589874b0f5a0dd43d087cd12aa231c88c89570fde25342ea8953110223445808369132a16cc34187dd086e038c3d1927f15ea032c0f793210e4207741d2880528121b0c1d8816681cf02744338b1302361d2c32e83750f422c043ee80e7086e038c3d180c705a21f6400840e782360764073865d0f5a1d2c3e6895511a20cf47c280c70b6a0f82073d4c506460cf47c28107246d038e3a5865d10ce1eb41ba843715de2c4c3d091330f461fac39088cd1de1018e0318b63036e3ba2031c1a90386018a04ec09d03b2038c073409d8fb2109c0ec8311088259bc9bd8d310139039e3e88457068a0f749bd8d3104d5038e43381db01c31f7458340df809e021a038c07108d9035625584b72c26046a00cc019002d03362118281182903161e2842305124c347db83910e2204dcba580548177000434b80d524da07c204ec3232cc101363e8818906461994b74819506fa190c39b85370462087404e8011009a34c403d404d8a6e1cbc33287d10ace182c2bf813d300a013204ec72f06465984698807b04d64e9c2b381c50c1501ae19187b90f6a11ac21082a50b5e5292030c31906f611a42af400ba81e002a02ec49b0fa101660008023290235d2022ce2719c20af429d8ee9036a06c44f1811900ba17ac17c8044809f4b8c3e8804100b200040278e030f0a1ed472b404f8fa2010403087b90936108c20896c100b2013c00081af0366523404e806b0d1602ec6708ce71c4e35cc2f597ff17d60bdc1c18aec81774474936409d89321f42035c061009e1f44020804880c3018402c804f00021eec5a192e304163b9c3c28ea880c35a742f28059009e1f44020845f00025b0424d841125c601847748e27035e52346b985eb2ffe5b8c5a18bea80c34b8cb4e8059009e00043128b430fa2010424c84370936031c20896c10c3a09a40c58849115e4fbc44c889710ca238c19787e5066e083410587e30f0a0abc7738a3b2c5a006c3898c9280b31a4c027c7d10082000400c911d009e01649718acd259613e202cc01925c6013c3dc87d100825b04030950b2a46566c08d939d0a02038432580190f721f4402096c1009e548c3ef80011c061e2402c827e80c31f4402087b90932013c0008a1d25c61ed44d740598fa201043dc8499086e126c21184112d8209a40c5884905aa1e8c0628674809f006488e94c90f721f4402080012902067402c929301ca14cc24d8499036606dc08295a52c0a287402784ed2bca1b6c08d820b059d01663dc87d1008203343e880190f72010424d87b50932067c22e83f32d8252040bf911d29920004134818b1092082c4578d7325a61f0c1b48d2d0d2e225c2cc84f9078207a4a68806080331ed43dc87d1008212643e8806b0aae06740cc817f25c605740208001086e02742cf81130d2e287424d83f3035e06cc23e82650fa2) (ReplayFast.packedGroup 6 0x1bd414b86ff0e023f9c08e8f4680b71f643e8866d0b9e0d9c43386550822087c05d95e90002003424d80bd0bc207e4169805b0c2502f63e884110eba502cc0e82e12af602f405f8033041e014a05dc7d12bd2013a05cc7a90f5a2eda042d0ed010902c6025805481531e8458f8bfb25a62eb2051cc0127de2c92050cc63003e3192046cbb717be30149f08b68810b2eb45fd8b61028a00d203ec7d12742539496c804f0c5501de00083f908ba503ca6795f480eb2e9c5fb8bd527c22d72039c21f103901565c38b7d25f62bb2004c4270072192c061952b230e00240468089268203ec1428055017204fc54e824d08ba030c00484272682124a02ac7630186109c97585772a5604b4bd88a9c8013030c213864b001201d4039805503ae047c0e940558ec6030c213825500aa4bac266857680e7094c03940758186109c01c807c80e704bc0eb4009884e1d8c06180390c964bac00484c700f900e601c8073085a192c87883c50f260e5421683c504fa4f8c1088763018601dc2bb813701f60a0c02a825504f6074a01cc07300ea046c01c842d016101d6039853d0b8901ce216864b00ea01cc04287d1078a09f422c8697032a09340508086810b01cc03a864b007e0c4409880692c1210b404280a1010e06e418b852f0c8d0286098813700d210b410d86eb0c4e1ee40e9850f04fa02f41138032810b00840ca81a50c56115c189911d017501ce03a813700c214cc325842d0fa21904346807301bd01d603a93c10fa101d6325807500d20f3c40140758c9601d4216820108b21a5c0438195042e07ac297973480eb10b43704069885a5a74994813d27be08049ba860b08b24fac1be862500c21a5a01dceb91c6e4d7c76040238fba008a016c3cd0d560a943dd82550d5d008e5a6806717d100569bf8ef88027004c3e8802d030601a403a8e47002a00ec042866f0ac20db40114085805a00ec0ed91f500261f440c48183032201a403a8e47023607843de832d2fce045415a403b80261f4401681890306064c03480751c8e16c400a864b2bee4ed408d81e10b4e4d243de836d27ee54dc37c851f00763b1c25680a702ae51648ed403b8fba0402016c06900ea391c00980a123ea57dc0ca8ab7014600ec04280d702160a3c010814d039a00b4b0282a710e100ee03a8069014247d476380a30fa2005400981951c8e4ed42d3836d2bee046cb2284650075028e0348075028d02860348075028e1f44191831b00d201d4723801303b2005432580a105fa4ec490e80b5015214f4afb866f056e4e14055833504760b6c05140ab9bae1afc6cc40a9802a01a403a8e470fa2028417e921d06520c8c1cd80132c8a035c90a80a91a625d0c1728010815302a43db97c4815302d43e8923d086a200425697e71d0a40dc0778dc281431f44191839b00d201d47238013002a11fc21087bd08da54dc2cd81e1027a4c041e3805928a6035c018936680eb1f4400a80a90bf60db4311866f00ea00148fa80690612028419180ab0f6a0a9423290f3243a564c21a8801010a0f041ad40ab8cde1ee43da87d106460a9423695931cee5f12054c075000a47d40348013002a1f442cd87b90612028419180a90a4a0e6c2f48627066a05bc0ba8235036e0e5401140a980d201d48fa8005002a0c2430e864b0476028e05180c9185a306c1d3868481470e9c85840a188aa10e485897ef074d02761858323093e0bc416240758fa2004c9da95f7032a5bb43da81a680d31f44009824904961aac3e880130492092c2348015037a01d403487bd038606ac1f5809d0d6e016204ec7d108d207040e1830b058e158c2b0849f04b20b241b681d080eb004c00a8519294a16a433794c880d31f440098249049611a400a82a508da01a4a5280250616127c22a4069802a070c3e881c100260924125846908da17240d586b7054a06f43de91f5004a01642f484430646028202cc59b2c7a174201dc0a70fba01a2011c1a1040d004e00a803b0356004c01181f10fa2172c01284568077004c72387d102c9008e9b18022804f19242cd402380264b8c7234013802a1f4401d80230356004c5214023804600ec01380150fa20164163856112f600040f18d6d10be17ac2f680a680b3008c00a859b0076000402c8ee901ee03cc22b4059ad86484c32440238076000400a866f0cca290c003845700465b0c0f8403b804e1f4401d804585fa503c3de403b941e009c00080150fa225ec0a7816d29062adc3de86690ab60c9400380a90dce35d2013d2e327ce14644bd8059002a232c000864b00c614ec01386270f72054c5238044804f4f9c3328074802b1f440138001002a18fc051851912f6232c02c92e319c200ec3dd847f0c8201d60038456807700045b18ee90c7e01645378457033e0b5a00ac0270fa2232c00a8a0f054a1ed403a4015804e232c01d80952b464f949f3801502e2115c1898607129e5fcc61240958fa215fc03a80010fa200143dc95ed1cf2115c1c297f30fda07ea01dc0270fa200ec2bf864080eb1e7c35a86b121b100eea0c8a428073029c3fd864d06bd009e3e880952bee00e41368027049205ec8fa84f12fce00ea013c7d1012a00e413680270c4d00ee04a95f723ea009c3fd809c80731f4404a863f0492009c29587bd2bee0a94210856308860c8c164807b0075009e04a95f70fa2)))) (q (q (ReplayFast.packedGroup 6 0xbf490a94a30122127a00cc007003200ac332801500730024216831106f60d344d490ee80430024010402b801204f4034860700430054312806080331c9433a87af000e076c21680190bb2177401080090caa19b430b836f0f860fb430287530e32184c081951b08ee0d42010c00925ee1194220811b0df202bc51f4019800e076c33a861700121c9400380d50f5e19b41b787c3085a00e436281030bb635dc09d812523760e541e4841300c20fda003c019000e007e004803e800f00642f087250d8a19b43028021075a007c2ec81030bbe001c30b95b70f5e19d409e839700121c94362866d0bc2040c302801f0bb2177c00c8021075a001c30b95b70f5e19d4913889b11f249a408d866f1132217416a84670e92099c17f80af0c260f4caf085f4800f00241bb825d082e00ac1c9814d000e064cb5693d702b5007e30280190bc21c94336801f09d6185c9138897113620d4000866d02060c0c33a855702fe01fa00fc021075a181400c85e10e4a19b40ca8103003e185c9138897060619d409e93df0cca1c24a39401fadaa105c1c98a072bf219d4133864b003d008630280190e4a17843a486c50cda040c01086750f5e176cadb861706ee00f427595f92dd6046cb7e85f4807b185c12e814d082e040c2ed86050cda1d4c38c877d0bb2001400381d903260624b5693d70caa210417697450066187c24e861310c20a5ca8d85271e0a0dc41b9882e800f002420b802b000e4b242ca81ab0d260252010c0190e4a17843a480210c2e5b5420b83c72c9e4ddcaa094310326067c02b4021801204f433681030c0a489c1b782d5105a226444b889b10ca220447c93470002184c985865500424f7c026806a8043002408185d924d2578408d85f50cde14a4165909b10490076004809c8033040c0aa8725003a00642ec83f305861e84302981b284a075433a801f8236187c395401d8e4a173c3d8866d06ce05542f0801d0c0a0ebc9b9924510ea195443e85d52696489c00081890c2d0076004872502aa00642ec85cf0bc2007c00e87c30c2e1044c0d9425033e32fc9eb81012ffe01e200fc0090f6219b41b385db0cea1994c0d830d0c2e225c48a82d524664fbc0bf91b90caa10dc32380010646493c23f80d704a1007633687b106ce1b1441f893d2826481c44b8875267e10bc37c83ad0f7a010424c849b086e10449f78616803319b42e787b106ce178436287c10bbe007ca098173121221d430290fb095600741c681250c16184c3378018803b19b42e7836707e61e8443381790caa00043d3861280330a8c08d40158d1e004a004c7d90032185c00480152d3a19d43d787d108460f1408186c50cda3394bd7800080331f6408180152d3a19d43e8861f078a108c9f1886700fa4e840a881f9009e107c75240158fb2040c00487d10b9e00542ec8019255e5094c0d866d0c96046c33a83670b7a176c30f92ab0e4e284200cc7d9002a1764028801d0cea5ba400c401d8fb2185c00e85e10012173c08185db2512184a00ec7d90b9e185c1b487c3002a1764028866902061f44032971d2a5605a433a80010caa05fc22490fd112e575c30940158fb2173c00487d1003e00542f0801d00da014200ec7d90b9e002400f80150bc21ec408186c5230e19b408d83672dad00563ec80090f621f4413780150c2e219c33686551216184a00ac0090fb2040c2ef87b10d8a0f44028866f002a0ee433640158fb20fec16a8369001209bc314873d0fa2216c44b801d05fe4fbc96993310caa02bc21b817f000209347978021039d00263ec805b0c2e1f0c39280510eb6005488086e50cea1be4309803d0b9e0da43d980090bea3d54081400980121f6402d8051008e1f44392875b002a1b943898494808f1f6402d80510e4a00548808675007a173c3d9861706d21f44004952b0f42184c36385e105aa1f0c00081032bae052444b85d901664b4a01ec7d10fb21c9402d8051253a1d6c00a86e50e26204c7d640158fb2016c30b87d100a20024a9585e105aa1c943ad929d002a173cb4e83c508460a1c33a84911026000433688b30bb219a406f40158fb2016c3e88051001254ac1ba8613008e0a2c039800100ba1f6402d80510c2e1c94081804f08c2024c33a81f30cde00f42ec948d030a0052049c7d900b6185c3e880512a5617841fd836905aa1f0c392875b0f66227419c85d92dca17d2039c7d10fb2016c02880092a560dd402e872528664a74228950d01ae0c7a023c00900ba1f441e5804708a21262023c0010fb21c9402d80510e26495c33a85850fa254ac1ba95650c2e011c2f0405d8fb21c943e8805b00a254ac1ba95650bc24a7430b824d10260004389858524ae19d4023cf670bb219a429682330c8d00263ec872500b601443ad929d0c2e1f4432a8009049a204c0008fb70e260a1c22485e10f4253442e788b51271002600487d90fa2109c0fc83f30caa016c30b809b0cd900263ec872500b6014494e87d100ba0eb402980c1001207e43e340098fa21f64039805b00a21c9402391850aa20c3c33a82df0bb217743ec87250fa203142e7805b00a2011c33a87b30c2e0da40048fb70caa1f0c33686130d8e546c21487ff212a0dfc37c88d52b3e4e2a02dc7d90e4a1d4c38c87d110ce087c208866d0caa016c1ba83c5018a03342f0809303f25d14169800d0c26) (ReplayFast.packedGroup 6 0xf2c029865d15fe0b8c34b8b628077002401782a5002e4b8c00080410a4a12641e5805315fe0b8c07b40118012109c1f9802f054a16c42368017016e4b8c000800b0082189430e801f08be001c21b845d09120c6c32b801d213e046c32e80b9296a1f344a9894d12ae22042ea87ef00aa02c43618243048200ecabf8a1d02fe0044ac780f901520a548d891f0807751fc77b80f1014500be004801725c6000400580410c4a007c00387bb09361264208845d06460074343811b00961a5c32e8b7d114a2eb2005c0170f6a005c020800b082218d2005c00908fe0a9401d80170bf617f401780b71bfa4b8c000836d0cde19940208525003e001c022849709362b7413a800b04c6505c0258e8515d9011600480010c96010422f81b70396018c0678e571c06278c4bd8e3f0016117415f81330636050a017c0090076001c337811b0e96005c2fd836d0bfa199432580410c3a007c22f81d92bd200bc3da87b928be0a9423f849b057610dc22885b107e606dc3d280510a9a08acb578045006b3bfc2c6803517e901163a58003017202343e68955129a255c46385d50fde5e1c3618523008a5afa028c11b0e96564c11a81412e4a02e4a5a87cd12aa254c4a688d11102175412f978707565b5c1c5402f801200ec3378017008214943da87b909de0a9424d802f1c7e06dc866403b8012199400b86930d1e013401d859302c90136020822f28bd00ee00b80410cca1a4c347800728be002422f864b008219bc2fe803b0f4a0fcc36b83192bd2076433b811b0e9617ec1b686650c4a187400f848904625abc3278d690b620b8c14e8469055a02e404687cd12aa25344ab88c70baa1fbcbc386c3009a148c022c2a12d0d00ee00480d10a4a125c24d84dd0f76014c17185c2802f0024028866f002e093402295e9003e015c723805b23ea00ec30081c90362071c549836d020e0bd47ed96450f420d6a01dc009002e093402b8e4700a219bc02d8ab7008a47d4af481d90bca007c304805922aa52e4083823900ba12241c481cd04421e8401d405d8012093424d87bd036e0cb49f994370469016e004824d1c8e153c04b8565011e014c0e4824f09321ef4304822b0811015e00480510cde005c1268045009e1a3c02b805b0c1204e40e380d90d55016e004857f054a0c6412690eb04061edc24c4057801209342b282e3059a07240478053049e08bc24c40518c06005c12680450c7e1abc289868f00120b8c3038139011d013e0048305065a1b4c347404580121994301837d0d5e144c399839b27d5005e00b8009008a094c12a96f70d56144c0474045809e011402886931c8d01460048083029e03b432580010bca041c171810b0d2a1a2c05a81a319c2078c03180ab1eee39fcb1c8e00808b0024027866f0002007c3498e4700a21744b228059008a11b423f81c903620fbc13a87a110a5014600483190aca0b341cd81c900a6182424c87bd01ea162a027c04f0d2618fa027c00904a609543558b0d011d013600482a5056616c439d96be808f0024723863f0ac6166a01ec009056500de3d08a8f0236001c37c81f72e1e019c5b44025800e32249208bac803300240448007003200dc37c803d007e046c012801f00be219c1298499296a02e454787a103ee10dc27040258112006401b803f023600f437c8007004a01341f98046809b002408d8007010e21141de804d08ce011a026c2e701e60fba012c00702e2011c1f987dd072a081c1fa92b105ce0092023d1db2e1e029a01fc00906b900f63db80378012022400c87bd14360f241e682a500121194044829302da05dc21888030106022c01b808700de0fcc0c480010c7e60b42404037801210c426b811b08ca001c2cd96eb000200f494180f3006e60b44dc91db096e029a01ec00708ce10d422b83132112476a00cc009063201ec1b6832d0b8e11943de85590dda0d4a003c009000e0e6c004800706da01ec6988019007a2bdc08185e102361d3c30986c70cda1d9c19183190caa0fdc2fa82d3052e45cc29084df19861ff201ec009000e0cb421885f5071e19d430983050cda040c30f867f073e0a5c1ab86548033002400c80070c2600fc2a1803c807f0024003803f06da0c8c2e38559077900fe003803f0012195a01fc0072652184c00c803d8caa00ac9a485cf0cda18141d7861707ea28e2015c00906da109c1cd84a906f2172200cc0090d9e001e00480070032109c01583c308165bec038829a80570024392811b0e8e006400386c50056195401e824d04aa0004006861708ba107426083190be900f6004802b0caa1c9408d8747000e006421383110d8a19b4b60803d0bea16cc01f87352e26451436e8613015e518414b8047054a43cc29085b3009a063c7f58cc51b521ae4740404d8a4216cc35886bf0aa63d1c65c831d1b0d011e0048325045a3d3435f901a807f00240038019007a109cb6086890a3a51241c4403d80120342015c009000e017c00cc00703b600641fa86170c0a19b42e783af000e00ac14d8009007a0c44336861314721954191846505ba18bc17e8571129100f6004866d07ae195451c861280570024003802b0d02134400a402b801200641fa86170c0a19b42e783af000e046c0158625020601842fa8613237a5d6432a86f908c900ae0048007062219b43098a390caa0c8c232862f077a)) (q (ReplayFast.packedGroup 6 0x1eac00184a122c6476c255836c80171f7400340038012000c00780110912002c2b280090006003400583cd064604aa005c009001a00442288001000e000c1e6801d0236197400f800b0cae2e8c02f886700962df45c391b715d90046004800f00060f34006801d0cae017c43383cb0016007c24b869107e60044003811b0cba427cc09894d17461efca5a8a8f076e5c941b58024802300241e680db00a60b34355400f8012000c1e6800d06460f2c12a824d091a204c355928b0d220b34072400d8012000c1e583cd003e001c0068255049a130c246848f10261aac12d84e9059a144c2b183f925be4d841b6811b0cba003c0e08205282e1e840c6400fa15e42f480884a70de22db2006c0090006002c00f800f005a0034244801104c63642008c0030912021a006c009002257a40038003079a0f2c007802d0ac6046c3a5865d0016007c24b961f07e61ee4006800906da16e4289909c802300240038003079a0f2c007802d0ac6046c32e801104b60fe47c086ad00ee42ea008c0090016000c007802d000e0f341e58563023619743db8001003e122422e81e5255e178c8958ef303ae2d8c2e98332801f0024007800307960f3400587b9002e166c00882a508fe00643249605033e2b7200cc0090016000c1e683cb0f72005c0a780010d2e18f419884890ac900463db8002801f00240058003079a0f2c3dc80170b36046c007801f0f6e11b4152801900f60db401580110515006600495e90c96000c1e6800b003e001c00c81fd04ce0e242d8864b015e1d2c03a808d26a603549fc40198e9657a43d0800c802f002400b400f80061ee4004800307960f34005800f002f19a41ae868f008d003e004842707e657a4005801f000e046c00782a5095200da007c009001e0db42dc80118062027a007c74b0c960036c09895311b21d2c54780850119000e004800b003e000c00680110032126cb608499003610440e481cb046208bc00b87bd049e11a4087800e802f002400b866906ba1a3a00bc0090b36003c34680168033002412681c303560bcc1d140118012002c008825304aa130c35581110f79004600480070cae017c84f83230006192c005801f093612641f98451302600044a685d5004e00a43de80190d0d0036001800d0022126422880090016007c001864b000e003432b805f213e004424d83f3302625342ea8001004e0d7442296050b35009e004805f10ce007c0588006802300240058253098606ac00e847f004d003600180110002006c0e1800d0745006e24d924b09310046004824d0932000c24d81cb039206dc1f996c12bd20764325800b003e001c0088301065a003c84f98130a7a19a41ae894d23ea17543da8047016a391c04c817d05a208ac055937d270a1dcc5479725053e5e1a008c0090c96001c152847f0b4e54dc1b6859b213e604c1ae894d23ea23c42ea8a8f0142490cbc3400f80120cb401b40038012004400184c30685000e004800b000e11fc008864103761ef429282a50222126c24c8411001e0c2c1ae835709e247d422e81d90005003e00480110f7a11fc320800b054a0444b6084990a4a189c50d816f223a532400381bb003e5bb418c80491d460e6c0ec8451039e0a4c26b82a9044a003c5134017adda0a92008c00900220a9400587bd293e149423f8677003e117c003811129925464313849b2d8212640a983f3082228746b4801703b21144b9a82a92b2a06ec347804f0f4a16041ae909f174610148cf811b01a6023464a86fd0425005e00480168023002426180112a321ed435740118012130c24c849b0822007c0058007065a5b040088a1d00360764228822f1ad200bc32d8a8e805f0024b1f84c3093610441f9801f065a2e8cb6083010526427c37c845f0f4a16047fd9813080a41048cf8955151e023425a92b68037002419486930d2e179c22e853309ca0b942aa929a80230024261849900161abc008801780521a5a008c009098615fc24c82310c9e5cd4347400b8012005c0b280090022005c020803b09321144017842707e657a40ec800b0c3a007c22f80070b62006c156830108fe0df401a867704620a64a8c804d009e35a408d909f0cba1e9405c808d0f9a25544a68957118e17543f797870d86148c20290410542467a01ac0090022006c180847f06fa00ec00b80410932114421b802f2bd207640058525003e001c022835d0da6046c39d865d00a200d40014051a45a38fc0d78a92808b002401d801b0602004423f837d002e010424c8451005e57a40ec800b000e13cc8fa80030ca202040338b648007000c22f87a521a6414c7cf907b21ca058c27e84bc803700242d88011002e010401d849908a20764005862508be001c14e801b0ac60aa407682e30216046c32e8045276a47d46a68dd92046414c5bf907a808b002422f803b005e001c32e87a50016005c27996790e960044020849908a2109caf481d9003e1a3c026837d0b02147c399847f2082091c1cd86f927ee20ec05c808d1ff61fe425993fa8077002401780110016005c02086250a4a0f2c3dd802d00a6122457f847f05c608e41be868e805f005c020863480230024005801700821894003800125c600bc1528011255e1044349849b30120f2c00d4011801200ec01782a5002e4b8c000800b00821894292800708ba004400e849b0236) (q (ReplayFast.packedGroup 4 0xeec2758b07185a2e5430f85db080e0c1c05640018012001c002800d0cca000c05387ab0fba003c000800b0a662fa40338b4d077a2c1c8db8bce801f5bac002400d801e00340028003007e046c003800b0fba029c5a68c2d0bb6187c0338be92dd613ac958830707e602b2007c00d000e000c0028715033e008a006c0050006001c005800d001e0044a3f8195000206740cf860325c6182c0d281af027a0fd46e094c3065500460048005001e06540cf817f0a660ef4001803f0236001c3ee80a717d22c1c2338933086e010a007d29b00090036002929b001200140cc819d001a003c30d96e50065003e00482cd000a06540cf803f06325534c16800f0736135a007c00905c6000400280070006002c05292e32bda115c3f9400d801200fc13d8319054a0b1457b8517060a12bc26b8009060203fa005c0090cba0372002c0090006002c00287ed06ba0052002c003002a002406e80090006002c0068007185a1acc18c926911f2255c61d800f004200142338cff0736476a007c0090006001c616926911ea238c5e788f7118e177c4258b95027a003c51d800111f2255c18c8609007212ac58394ef0dee16c45a685c70312476c2338cfe801f187435d8aa90c110036001801500061acc053800b073230b430f800d007e046a006c009000e) (ReplayFast.packedGroup 2 0x30002004c34b8005032a4b2c0018009014e001c3ee8001185a306c08d82771875002600180070fba00040028c2d032a306c8d2947302361cbc399803d0df25d6461d40018012003c002800d0cca000c01f811b000e002c3ee80a70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34570 : (runProg 6 (evenMask 217) (s34570,get4 s34570 0) p34570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h63 h64 h78 h88 h91 h112 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34570 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,Z7590,(R u1 Z4 1)⟩,⟨Z725,Z4427,Z725,Z725⟩,⟨Z1511,(R (R Z5565 u63 63) u127 127),Z1511,Z1511⟩,⟨Z2180,Z7079,Z2180,Z2180⟩⟩,⟨⟨(R u68 Z167 68),Z3575,Z7733,(R u68 Z167 68)⟩,⟨Z899,Z4905,Z899,Z899⟩,⟨(R u64 Z1624 64),(R (R Z5788 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2408 48),Z7200,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3760,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1107,(R (R Z5114 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u4 Z1833 4),Z6758,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,Z7310,Z2673,Z2673⟩⟩,⟨⟨Z612,Z4143,Z612,Z612⟩,⟨Z1301,Z5328,Z1301,Z1301⟩,⟨Z1986,Z6926,Z1986,Z1986⟩,⟨(R u64 Z2868 64),Z7457,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3422,Z7625,(R u65 Z25 65)⟩,⟨Z743,(R (R Z4510 u63 63) u127 127),Z743,Z743⟩,⟨Z1537,Z5613,Z1537,Z1537⟩,⟨(R Z2266 u60 60),(R Z7116 u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3601,Z7760,(R u65 Z208 65)⟩,⟨Z944,(R Z4952 u91 91),Z944,Z944⟩,⟨Z1680,(R (R Z5859 u63 63) u127 127),Z1680,Z1680⟩,⟨(R u48 Z2458 48),(R Z7229 u88 88),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u65 Z424 65),Z3793,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1135,Z5168,Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z6808,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z7366,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z641,Z4198,Z641,Z641⟩,⟨Z1349,(R (R Z5372 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2021,Z6956,Z2021,Z2021⟩,⟨(R u57 Z2926 57),Z7484,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3488,(R Z7656 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u48 Z765 48),(R (R Z4587 u63 63) u127 127),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1559,(R (R Z5662 u63 63) u127 127),Z1559,Z1559⟩,⟨(R (R Z2342 u105 105) u125 125),Z7149,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z269 78),Z3651,Z7799,(R u78 Z269 78)⟩,⟨(R u4 Z990 4),(R (R Z5011 u63 63) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1738,Z6409,Z1738,Z1738⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7254,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨Z493,Z3840,Z493,Z493⟩,⟨(R Z1178 u88 88),Z5223,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z1931,Z6858,Z1931,Z1931⟩,⟨(R u53 Z2756 53),Z7403,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z693 78),Z4266,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1431,(R Z5418 u91 91),Z1431,Z1431⟩,⟨Z2057,Z6997,Z2057,Z2057⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7512,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3538,Z7693,(R u4 Z149 4)⟩,⟨(R u65 Z843 65),Z4679,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1607,Z5728,Z1607,Z1607⟩,⟨Z2379,Z7182,Z2379,Z2379⟩⟩,⟨⟨Z327,Z3718,Z7843,Z327⟩,⟨(R u117 Z1058 117),Z5074,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1787,(R Z6719 u88 88),Z1787,Z1787⟩,⟨Z2605,Z7284,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z561 4),Z4051,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1205,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1205,Z1205⟩,⟨Z1961,Z6906,Z1961,Z1961⟩,⟨(R u117 Z2788 117),(R Z7431 u88 88),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z709,(R (R (R Z4367 u63 63) u91 91) u127 127),Z709,Z709⟩,⟨Z1473,(R (R (R (R Z5502 u63 63) u91 91) u115 115) u127 127),Z1473,Z1473⟩,⟨(R u57 Z2100 57),Z7038,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,Z7558,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,Z7595,(R u1 Z11 1)⟩,⟨Z731,(R (R Z4465 u63 63) u127 127),Z731,Z731⟩,⟨(R Z1521 u14 14),(R (R Z5583 u63 63) u127 127),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7090,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩⟩,⟨⟨(R u68 Z171 68),Z3581,Z7739,(R u68 Z171 68)⟩,⟨Z908,Z4917,Z908,Z908⟩,⟨Z1633,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1633,Z1633⟩,⟨Z2416,Z7205,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z371 68),Z3775,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1120,Z5130,Z1120,Z1120⟩,⟨(R u4 Z1838 4),Z6765,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2690 u60 60),Z7329,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z619,Z4159,Z619,Z619⟩,⟨Z1310,Z5342,Z1310,Z1310⟩,⟨Z2001,(R Z6934 u88 88),Z2001,Z2001⟩,⟨(R u64 Z2879 64),Z7465,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,(R Z7634 u88 88),(R u65 Z29 65)⟩,⟨Z747,Z4548,Z747,Z747⟩,⟨Z1541,(R Z5621 u107 107),Z1541,Z1541⟩,⟨Z2295,Z7124,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z218 65),Z3617,Z7766,(R u65 Z218 65)⟩,⟨(R (R Z968 u91 91) u115 115),Z4967,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5871 u63 63) u127 127),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u64 (R u48 Z2462 48) 64),(R Z7235 u88 88),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R Z461 u14 14),Z3801,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1146,(R (R Z5182 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u117 Z1900 117),(R Z6819 u88 88),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z7377,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4218 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1364 u59 59),(R Z5382 u107 107),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2026,Z6966,Z2026,Z2026⟩,⟨(R u57 Z2951 57),Z7491,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3495,(R Z7670 u88 88),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u78 Z785 78),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1567,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1567,Z1567⟩,⟨(R (R Z2347 u105 105) u125 125),Z7160,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨Z289,Z3677,Z7809,Z289⟩,⟨(R u68 Z1010 68),(R Z5025 u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1746,(R Z6453 u88 88),Z1746,Z1746⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7261,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),Z3866,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1183,Z5233,Z1183,Z1183⟩,⟨Z1939,Z6871,Z1939,Z1939⟩,⟨(R u53 Z2760 53),Z7412,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z697 78),Z4306,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u124 Z1436 124),(R Z5435 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2066,Z7011,Z2066,Z2066⟩,⟨(R u64 Z3171 64),Z7522,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3545,Z7701,(R u4 Z155 4)⟩,⟨Z869,(R Z4702 u115 115),Z869,Z869⟩,⟨Z1612,(R (R Z5749 u63 63) u127 127),Z1612,Z1612⟩,⟨(R u78 Z2383 78),Z7186,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z332,Z3724,Z332,Z332⟩,⟨(R u117 Z1065 117),Z5084,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1791,Z6731,Z1791,Z1791⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7295 u88 88),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨(R u68 Z574 68),Z4115,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u57 Z1242 57),(R (R Z5302 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1965,Z6910,Z1965,Z1965⟩,⟨(R u53 Z2807 53),Z7436,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z713,Z4374,Z713,Z713⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5520 u63 63) u127 127),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2147,Z7042,Z2147,Z2147⟩,⟨Z3325,(R Z7568 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3386,Z7601,(R u1 Z16 1)⟩,⟨Z735,Z4474,Z735,Z735⟩,⟨(R u78 Z1529 78),Z5590,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2198,Z7097,Z2198,Z2198⟩⟩,⟨⟨Z175,Z3586,Z7748,Z175⟩,⟨Z915,Z4923,Z915,Z915⟩,⟨(R Z1653 u88 88),Z5826,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7216,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z387,Z3782,Z387,Z387⟩,⟨(R Z1124 u88 88),Z5144,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u68 Z1854 68),Z6785,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2706 124),Z7343,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z627 78),Z4182,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1335 u89 89),Z5348,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2007,Z6938,Z2007,Z2007⟩,⟨(R (R Z2907 u88 88) u128 128),Z7474,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3462,(R Z7643 u88 88),(R u65 Z33 65)⟩,⟨Z751,(R (R Z4552 u63 63) u127 127),Z751,Z751⟩,⟨(R u78 Z1545 78),Z5630,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2308,Z7131,Z2308,Z2308⟩⟩,⟨⟨Z238,Z3633,Z7779,Z238⟩,⟨(R u4 Z976 4),Z4981,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1723,Z6193,Z1723,Z1723⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7244,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u78 Z472 78),Z3808,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1155,(R (R Z5189 u63 63) u127 127),Z1155,Z1155⟩,⟨(R u117 Z1909 117),Z6829,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),Z7388,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4248,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1396,Z5395,Z1396,Z1396⟩,⟨Z2030,(R Z6976 u88 88),Z2030,Z2030⟩,⟨(R u57 Z2955 57),Z7498,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3501,(R Z7680 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z792,Z4642,Z792,Z792⟩,⟨Z1587,(R (R (R Z5701 u63 63) u115 115) u127 127),Z1587,Z1587⟩,⟨(R u48 Z2351 48),Z7170,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z302,Z3684,Z7824,Z302⟩,⟨Z1023,(R (R Z5046 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1760,Z6541,Z1760,Z1760⟩,⟨Z2573,Z7268,Z2573,Z2573⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z3875,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1190,Z5256,Z1190,Z1190⟩,⟨Z1946,Z6884,Z1946,Z1946⟩,⟨(R u117 Z2780 117),Z7419,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4312 u63 63) u127 127),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1447,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1447,Z1447⟩,⟨(R Z2078 u112 112),Z7019,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7535,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3550,Z7709,(R u68 Z159 68)⟩,⟨Z885,(R (R (R Z4708 u63 63) u115 115) u127 127),Z885,Z885⟩,⟨(R u64 Z1616 64),Z5764,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u78 Z2393 78),Z7191,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u4 Z339 4),Z3733,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1079,(R Z5089 u91 91),Z1079,Z1079⟩,⟨(R (R Z1816 u107 107) u115 115),Z6740,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z2623,Z7299,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4119 u63 63) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u57 Z1250 57),(R (R Z5312 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1972,Z6914,Z1972,Z1972⟩,⟨(R u53 Z2819 53),Z7447,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z717,Z4397,Z717,Z717⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5531 u63 63) u127 127),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2157,Z7050,Z2157,Z2157⟩,⟨Z3339,(R Z7576 u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7615,(R u65 Z21 65)⟩,⟨Z739,Z4499,Z739,Z739⟩,⟨Z1533,Z5604,Z1533,Z1533⟩,⟨(R Z2212 u59 59),(R Z7108 u88 88),(R Z2212 u59 59),(R Z2212 u59 59)⟩⟩,⟨⟨(R u1 Z186 1),Z3594,Z7755,(R u1 Z186 1)⟩,⟨Z938,Z4938,Z938,Z938⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5834 u63 63) u127 127),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7223,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z3787,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u88 88),(R (R Z5156 u63 63) u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u68 Z1862 68),Z6793,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2715 u115 115),Z7359,(R Z2715 u115 115),(R Z2715 u115 115)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4187 u63 63) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1339 u89 89) u122 122),Z5359,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2011,Z6943,Z2011,Z2011⟩,⟨(R (R Z2911 u88 88) u128 128),Z7479,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3470,(R Z7648 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨Z755,Z4582,Z755,Z755⟩,⟨Z1554,(R Z5645 u115 115),Z1554,Z1554⟩,⟨Z2320,Z7135,Z2320,Z2320⟩⟩,⟨⟨Z251,Z3642,Z7788,Z251⟩,⟨(R u4 Z984 4),(R (R Z4990 u63 63) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1734,Z6299,Z1734,Z1734⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7250,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u78 Z479 78),Z3833,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1174,(R (R Z5207 u63 63) u127 127),Z1174,Z1174⟩,⟨(R u117 Z1917 117),Z6840,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7398,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4254 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1406,(R Z5408 u115 115),Z1406,Z1406⟩,⟨(R u48 Z2038 48),Z6988,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u124 (R u123 Z3088 123) 124),(R Z7503 u88 88),(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3527,Z7688,(R u4 Z144 4)⟩,⟨Z811,(R (R Z4647 u63 63) u127 127),Z811,Z811⟩,⟨(R Z1603 u127 127),(R (R Z5716 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u48 Z2359 48),Z7177,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z316,Z3710,Z7834,Z316⟩,⟨(R u53 Z1041 53),(R (R Z5053 u63 63) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1765,Z6557,Z1765,Z1765⟩,⟨Z2585,Z7279,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z554 4),Z3879,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1197,Z5269,Z1197,Z1197⟩,⟨Z1951,Z6901,Z1951,Z1951⟩,⟨(R u117 Z2784 117),(R Z7425 u88 88),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z705,(R (R Z4350 u91 91) u115 115),Z705,Z705⟩,⟨Z1469,(R (R (R (R Z5480 u63 63) u91 91) u107 107) u127 127),Z1469,Z1469⟩,⟨(R Z2082 u112 112),Z7031,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7542,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3568,Z7724,(R u68 Z163 68)⟩,⟨Z891,(R (R Z4729 u63 63) u127 127),Z891,Z891⟩,⟨Z1620,(R Z5781 u115 115),Z1620,Z1620⟩,⟨(R u48 Z2402 48),Z7196,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3739,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1090,Z5103,Z1090,Z1090⟩,⟨(R u4 Z1825 4),Z6753,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z7304,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z590 68),(R Z4130 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1294,(R Z5319 u91 91),Z1294,Z1294⟩,⟨Z1976,(R Z6920 u88 88),Z1976,Z1976⟩,⟨(R u117 Z2848 117),Z7451,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z721,(R (R Z4417 u63 63) u127 127),Z721,Z721⟩,⟨Z1504,(R Z5551 u107 107),Z1504,Z1504⟩,⟨Z2162,(R Z7070 u88 88),Z2162,Z2162⟩,⟨Z3353,Z7585,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7592,(R u1 Z8 1)⟩,⟨Z726,(R Z4435 u107 107),Z726,Z726⟩,⟨Z1513,Z5575,Z1513,Z1513⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7083 u88 88),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩⟩,⟨⟨(R u68 Z168 68),Z3577,Z7734,(R u68 Z168 68)⟩,⟨Z901,(R Z4906 u91 91),Z901,Z901⟩,⟨(R u64 Z1625 64),(R Z5792 u107 107),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u48 Z2410 48),Z7202,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3761,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1108,Z5123,Z1108,Z1108⟩,⟨(R u4 Z1834 4),Z6760,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,Z7317,Z2678,Z2678⟩⟩,⟨⟨Z614,Z4150,Z614,Z614⟩,⟨Z1302,Z5336,Z1302,Z1302⟩,⟨Z1990,Z6928,Z1990,Z1990⟩,⟨(R u64 Z2876 64),Z7458,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3424,Z7627,(R u65 Z26 65)⟩,⟨Z744,(R (R Z4511 u63 63) u127 127),Z744,Z744⟩,⟨(R u78 Z1538 78),Z5615,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u124 Z2282 124),Z7118,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3603,Z7761,(R u65 Z212 65)⟩,⟨(R Z964 u91 91),(R Z4964 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1689 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2459 48),(R Z7232 u88 88),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3795,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1136,Z5170,Z1136,Z1136⟩,⟨(R u53 Z1879 53),Z6809,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z7367,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z651,Z4202,Z651,Z651⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨Z2022,Z6961,Z2022,Z2022⟩,⟨(R u57 Z2927 57),Z7486,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3489,(R Z7657 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u48 Z767 48),(R (R Z4588 u63 63) u127 127),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1561,Z5664,Z1561,Z1561⟩,⟨(R (R Z2344 u105 105) u125 125),Z7153,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z274 78),Z3671,Z7800,(R u78 Z274 78)⟩,⟨(R u68 Z999 68),Z5017,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1741,Z6423,Z1741,Z1741⟩,⟨(R u48 Z2476 48),Z7255,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨Z512,Z3841,Z512,Z512⟩,⟨(R Z1179 u88 88),Z5225,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z1933,Z6859,Z1933,Z1933⟩,⟨(R u53 Z2757 53),Z7407,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z694 78),Z4270,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1432,(R Z5429 u91 91),Z1432,Z1432⟩,⟨Z2059,Z6998,Z2059,Z2059⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7515,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3539,Z7694,(R u4 Z152 4)⟩,⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1608,(R (R Z5731 u63 63) u127 127),Z1608,Z1608⟩,⟨Z2380,Z7183,Z2380,Z2380⟩⟩,⟨⟨Z328,Z3719,Z7844,Z328⟩,⟨(R u117 Z1059 117),Z5075,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1788,Z6721,Z1788,Z1788⟩,⟨(R (R Z2607 u113 113) u122 122),Z7287,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z563 4),Z4067,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1207,Z5290,Z1207,Z1207⟩,⟨Z1962,Z6907,Z1962,Z1962⟩,⟨(R u117 Z2789 117),(R Z7432 u88 88),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z710,(R (R (R Z4368 u63 63) u91 91) u127 127),Z710,Z710⟩,⟨Z1475,(R (R (R Z5505 u63 63) u91 91) u127 127),Z1475,Z1475⟩,⟨(R u57 Z2102 57),Z7039,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z7561,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z7598,(R u1 Z12 1)⟩,⟨Z732,(R (R Z4466 u63 63) u127 127),Z732,Z732⟩,⟨(R Z1524 u14 14),(R (R Z5586 u63 63) u127 127),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R (R Z2187 u105 105) u122 122),Z7091,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩⟩,⟨⟨(R u68 Z172 68),Z3582,Z7744,(R u68 Z172 68)⟩,⟨Z911,Z4919,Z911,Z911⟩,⟨Z1635,(R (R (R (R Z5810 u63 63) u107 107) u115 115) u127 127),Z1635,Z1635⟩,⟨Z2419,Z7206,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z373 68),Z3776,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1121,Z5134,Z1121,Z1121⟩,⟨(R u68 Z1848 68),Z6768,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2691 u60 60),(R Z7337 u88 88),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z620 u14 14),Z4167,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1311,(R Z5343 u107 107),Z1311,Z1311⟩,⟨Z2003,Z6935,Z2003,Z2003⟩,⟨Z2891,Z7469,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3441,(R Z7639 u88 88),(R u65 Z30 65)⟩,⟨Z748,(R (R Z4549 u63 63) u127 127),Z748,Z748⟩,⟨(R u78 Z1542 78),(R Z5623 u107 107),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2296,Z7125,Z2296,Z2296⟩⟩,⟨⟨(R u65 Z219 65),Z3620,Z7772,(R u65 Z219 65)⟩,⟨(R (R Z969 u91 91) u115 115),Z4977,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1712,Z5989,Z1712,Z1712⟩,⟨(R u48 Z2463 48),(R Z7236 u88 88),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z462 u14 14),Z3803,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1147,(R Z5183 u115 115),Z1147,Z1147⟩,⟨(R u117 Z1903 117),(R Z6820 u88 88),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z7380,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4222,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1367 u59 59),(R Z5386 u107 107),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2027,Z6967,Z2027,Z2027⟩,⟨(R u57 Z2952 57),Z7492,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3496,(R Z7674 u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u78 Z786 78),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1570,Z5685,Z1570,Z1570⟩,⟨Z2348,Z7161,Z2348,Z2348⟩⟩,⟨⟨Z290,Z3680,Z7812,Z290⟩,⟨(R u68 Z1012 68),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1749,Z6493,Z1749,Z1749⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7262,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z541 u107 107),Z3868,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1184,(R (R Z5234 u63 63) u127 127),Z1184,Z1184⟩,⟨Z1942,Z6875,Z1942,Z1942⟩,⟨(R u53 Z2761 53),Z7414,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4309 u63 63) u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u124 Z1438 124),(R (R Z5438 u91 91) u115 115),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2068,Z7012,Z2068,Z2068⟩,⟨(R u64 Z3174 64),Z7523,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3546,Z7702,(R u4 Z156 4)⟩,⟨Z873,(R Z4704 u115 115),Z873,Z873⟩,⟨(R u64 Z1613 64),(R (R Z5752 u63 63) u127 127),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u78 Z2384 78),Z7188,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨Z333,Z3725,Z333,Z333⟩,⟨(R u117 Z1067 117),Z5086,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1813 u107 107),Z6733,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7296,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨(R u68 Z577 68),Z4116,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u57 Z1244 57),(R Z5305 u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1966,Z6911,Z1966,Z1966⟩,⟨(R u53 Z2809 53),Z7440,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z714,Z4381,Z714,Z714⟩,⟨(R (R Z1496 u89 89) u125 125),Z5524,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2149,Z7043,Z2149,Z2149⟩,⟨Z3331,(R Z7573 u88 88),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3388,Z7602,(R u1 Z17 1)⟩,⟨Z736,Z4482,Z736,Z736⟩,⟨Z1530,Z5594,Z1530,Z1530⟩,⟨Z2204,Z7103,Z2204,Z2204⟩⟩,⟨⟨(R u1 Z176 1),Z3589,Z7749,(R u1 Z176 1)⟩,⟨Z916,Z4935,Z916,Z916⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5827 u63 63) u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7217,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z3783,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1125 u88 88),(R (R Z5147 u63 63) u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u68 Z1857 68),Z6787,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2707 124),Z7349,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z628 78),Z4184,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1336 u89 89) u122 122),Z5350,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2008,Z6940,Z2008,Z2008⟩,⟨(R Z2908 u88 88),Z7475,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R Z7644 u88 88),(R u65 Z34 65)⟩,⟨Z752,Z4560,Z752,Z752⟩,⟨(R u78 Z1546 78),(R (R Z5631 u63 63) u127 127),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2316,Z7132,Z2316,Z2316⟩⟩,⟨⟨Z244,Z3635,Z7782,Z244⟩,⟨(R u4 Z978 4),(R Z4982 u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1724,Z6195,Z1724,Z1724⟩,⟨(R u48 Z2467 48),Z7245,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u78 Z473 78),Z3809,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1167,(R (R Z5192 u63 63) u127 127),Z1167,Z1167⟩,⟨(R u117 Z1911 117),Z6835,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z7389,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4250 u63 63) u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1397,(R (R Z5396 u63 63) u127 127),Z1397,Z1397⟩,⟨(R u48 Z2032 48),(R Z6978 u88 88),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2956 57),Z7499,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3503,(R Z7682 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u78 Z796 78),Z4643,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1593,(R (R Z5704 u63 63) u127 127),Z1593,Z1593⟩,⟨Z2353,Z7173,Z2353,Z2353⟩⟩,⟨⟨Z303,Z3686,Z7827,Z303⟩,⟨(R u53 Z1027 53),(R Z5047 u115 115),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1761,Z6545,Z1761,Z1761⟩,⟨Z2576,Z7269,Z2576,Z2576⟩⟩,⟨⟨Z546,Z3876,Z546,Z546⟩,⟨Z1191,(R (R Z5257 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1948,Z6885,Z1948,Z1948⟩,⟨(R u117 Z2781 117),Z7420,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4314 u91 91),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1450,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1450,Z1450⟩,⟨Z2079,Z7023,Z2079,Z2079⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7536,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3551,Z7715,(R u68 Z160 68)⟩,⟨Z887,(R (R Z4717 u63 63) u127 127),Z887,Z887⟩,⟨Z1617,Z5766,Z1617,Z1617⟩,⟨(R u78 Z2394 78),Z7192,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u4 Z340 4),Z3735,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1081,(R Z5100 u91 91),Z1081,Z1081⟩,⟨(R (R Z1817 u107 107) u115 115),Z6745,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2634 u59 59),Z7301,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4120 u63 63) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u57 Z1251 57),(R Z5314 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1973,Z6915,Z1973,Z1973⟩,⟨(R u53 Z2822 53),Z7448,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z718,Z4398,Z718,Z718⟩,⟨Z1500,(R (R Z5541 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2158,Z7053,Z2158,Z2158⟩,⟨Z3341,Z7578,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z7618,(R u65 Z22 65)⟩,⟨Z740,Z4506,Z740,Z740⟩,⟨(R u78 Z1534 78),(R (R Z5607 u63 63) u127 127),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2215 u59 59),(R Z7112 u88 88),(R Z2215 u59 59),(R Z2215 u59 59)⟩⟩,⟨⟨(R u65 Z202 65),Z3595,Z7756,(R u65 Z202 65)⟩,⟨Z940,Z4948,Z940,Z940⟩,⟨(R (R Z1658 u88 88) u128 128),(R (R Z5837 u63 63) u127 127),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u48 Z2455 48),Z7224,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u1 Z402 1),Z3789,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1129,(R Z5161 u107 107),Z1129,Z1129⟩,⟨(R u68 Z1863 68),Z6796,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z7363,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4188 u63 63) u127 127),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1343,Z5361,Z1343,Z1343⟩,⟨Z2012,Z6944,Z2012,Z2012⟩,⟨(R u57 Z2916 57),Z7480,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3471,(R Z7649 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨Z756,Z4584,Z756,Z756⟩,⟨Z1555,(R (R (R Z5646 u63 63) u115 115) u127 127),Z1555,Z1555⟩,⟨Z2321,Z7141,Z2321,Z2321⟩⟩,⟨⟨(R Z254 u14 14),Z3644,Z7791,(R Z254 u14 14)⟩,⟨(R u4 Z986 4),Z4994,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1735,Z6309,Z1735,Z1735⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7251,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z482,Z3835,Z482,Z482⟩,⟨Z1175,(R Z5209 u91 91),Z1175,Z1175⟩,⟨Z1919,Z6844,Z1919,Z1919⟩,⟨Z2753,(R Z7399 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z690 78),Z4258,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1415,(R (R (R Z5411 u63 63) u115 115) u127 127),Z1415,Z1415⟩,⟨(R u48 Z2041 48),Z6989,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u124 Z3098 124),(R Z7508 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3530,Z7689,(R u4 Z145 4)⟩,⟨(R u1 Z814 1),(R (R Z4648 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5721 u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u48 Z2360 48),Z7178,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z317,Z3712,Z7835,Z317⟩,⟨(R u53 Z1043 53),(R (R Z5056 u63 63) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1770,Z6561,Z1770,Z1770⟩,⟨Z2598,Z7280,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z555 4),Z3881,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1198,Z5275,Z1198,Z1198⟩,⟨Z1952,Z6902,Z1952,Z1952⟩,⟨(R u117 Z2785 117),(R Z7428 u88 88),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z706,(R Z4362 u91 91),Z706,Z706⟩,⟨Z1470,(R Z5486 u91 91),Z1470,Z1470⟩,⟨(R u57 Z2086 57),Z7032,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3279 64),Z7552,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3570,Z7727,(R u68 Z164 68)⟩,⟨Z894,(R (R Z4730 u63 63) u127 127),Z894,Z894⟩,⟨(R u64 Z1621 64),(R (R (R Z5782 u63 63) u115 115) u127 127),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2403 48),Z7197,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3741,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1093,(R Z5106 u107 107),Z1093,Z1093⟩,⟨(R u4 Z1827 4),Z6754,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z7305,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z592 68),Z4134,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1296,(R Z5325 u91 91),Z1296,Z1296⟩,⟨Z1977,Z6921,Z1977,Z1977⟩,⟨Z2859,Z7453,Z2859,Z2859⟩⟩,⟨⟨Z722,(R (R Z4418 u63 63) u127 127),Z722,Z722⟩,⟨Z1505,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1505,Z1505⟩,⟨Z2173,Z7071,Z2173,Z2173⟩,⟨Z3355,Z7586,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z7593,(R u1 Z9 1)⟩,⟨Z728,Z4463,Z728,Z728⟩,⟨Z1515,(R (R Z5576 u63 63) u127 127),Z1515,Z1515⟩,⟨(R Z2184 u105 105),Z7085,(R Z2184 u105 105),(R Z2184 u105 105)⟩⟩,⟨⟨(R u68 Z169 68),Z3578,Z7737,(R u68 Z169 68)⟩,⟨Z903,Z4907,Z903,Z903⟩,⟨(R u64 Z1626 64),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2412,(R Z7203 u88 88),Z2412,Z2412⟩⟩,⟨⟨(R u68 Z365 68),Z3762,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1110,Z5125,Z1110,Z1110⟩,⟨(R u4 Z1836 4),Z6761,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,Z7327,Z2679,Z2679⟩⟩,⟨⟨Z615,(R Z4154 u107 107),Z615,Z615⟩,⟨Z1304,Z5338,Z1304,Z1304⟩,⟨Z1995,Z6929,Z1995,Z1995⟩,⟨(R u64 Z2877 64),Z7462,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3425,Z7628,(R u65 Z27 65)⟩,⟨Z745,(R (R Z4512 u63 63) u127 127),Z745,Z745⟩,⟨Z1539,(R (R Z5616 u63 63) u127 127),Z1539,Z1539⟩,⟨(R u124 Z2284 124),Z7120,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3613,Z7763,(R u65 Z213 65)⟩,⟨(R Z966 u115 115),(R (R (R Z4965 u63 63) u91 91) u127 127),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u65 Z1692 65),(R (R (R Z5865 u63 63) u115 115) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 (R u48 Z2460 48) 64),(R Z7233 u88 88),(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z440,Z3799,Z440,Z440⟩,⟨Z1137,(R (R Z5171 u63 63) u127 127),Z1137,Z1137⟩,⟨(R u53 Z1885 53),Z6814,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z7372,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z679 78),Z4206,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1362,Z5378,Z1362,Z1362⟩,⟨Z2024,Z6962,Z2024,Z2024⟩,⟨(R u57 Z2928 57),(R Z7489 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3491,(R Z7663 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u48 Z768 48),(R Z4614 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1564,Z5670,Z1564,Z1564⟩,⟨(R Z2345 u125 125),Z7155,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z277,Z3674,Z7805,Z277⟩,⟨(R u68 Z1004 68),Z5019,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1743,Z6431,Z1743,Z1743⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7259,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z514,Z3854,Z514,Z514⟩,⟨(R Z1180 u88 88),Z5227,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z1935,Z6860,Z1935,Z1935⟩,⟨(R u53 Z2758 53),Z7408,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z695 78),Z4290,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u124 Z1433 124),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2060,Z7005,Z2060,Z2060⟩,⟨Z3158,Z7518,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3540,Z7695,(R u4 Z153 4)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z4690 u63 63) u127 127),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u64 Z1610 64),(R (R Z5742 u63 63) u127 127),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u78 Z2381 78),Z7184,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z329,Z3721,Z7849,Z329⟩,⟨(R u117 Z1062 117),Z5076,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1789,Z6727,Z1789,Z1789⟩,⟨(R (R Z2608 u113 113) u122 122),Z7288,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z564 4),Z4071,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1208,(R (R Z5291 u63 63) u127 127),Z1208,Z1208⟩,⟨Z1963,Z6908,Z1963,Z1963⟩,⟨Z2805,Z7434,Z2805,Z2805⟩⟩,⟨⟨Z711,Z4371,Z711,Z711⟩,⟨Z1476,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1476,Z1476⟩,⟨Z2136,Z7040,Z2136,Z2136⟩,⟨Z3321,Z7562,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3384,Z7599,(R u1 Z13 1)⟩,⟨Z733,(R (R Z4467 u63 63) u127 127),Z733,Z733⟩,⟨Z1527,Z5587,Z1527,Z1527⟩,⟨Z2194,Z7092,Z2194,Z2194⟩⟩,⟨⟨(R u68 Z173 68),Z3583,Z7745,(R u68 Z173 68)⟩,⟨Z913,(R (R Z4920 u63 63) u127 127),Z913,Z913⟩,⟨Z1638,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1638,Z1638⟩,⟨Z2442,Z7211,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z378 68),Z3778,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1122,Z5136,Z1122,Z1122⟩,⟨(R u68 Z1851 68),Z6776,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2692 u60 60),(R Z7340 u88 88),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4170 u115 115),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1313,Z5344,Z1313,Z1313⟩,⟨Z2004,Z6936,Z2004,Z2004⟩,⟨Z2897,Z7470,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,(R Z7640 u88 88),(R u65 Z31 65)⟩,⟨Z749,(R (R Z4550 u63 63) u127 127),Z749,Z749⟩,⟨(R u78 Z1543 78),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2299,Z7129,Z2299,Z2299⟩⟩,⟨⟨Z225,Z3621,Z7773,Z225⟩,⟨Z970,(R (R Z4978 u63 63) u127 127),Z970,Z970⟩,⟨Z1718,Z6061,Z1718,Z1718⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7238,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R Z466 u14 14),Z3805,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1151,(R (R (R Z5186 u63 63) u115 115) u127 127),Z1151,Z1151⟩,⟨(R u117 Z1905 117),(R Z6823 u88 88),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z7385,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4230,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1394,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1394,Z1394⟩,⟨Z2028,Z6968,Z2028,Z2028⟩,⟨(R u57 Z2953 57),Z7496,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3498,(R Z7675 u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u78 Z787 78),Z4626,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1581,(R (R Z5686 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u48 Z2349 48),Z7164,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z291,Z3682,Z7819,Z291⟩,⟨(R u68 Z1016 68),Z5034,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1750,Z6533,Z1750,Z1750⟩,⟨Z2560,Z7266,Z2560,Z2560⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z3873,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1185,(R (R Z5246 u63 63) u127 127),Z1185,Z1185⟩,⟨Z1944,Z6878,Z1944,Z1944⟩,⟨(R u53 Z2762 53),Z7417,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4310 u63 63) u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u124 Z1439 124),(R Z5441 u91 91),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2072,Z7013,Z2072,Z2072⟩,⟨Z3183,Z7527,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3547,Z7707,(R u4 Z157 4)⟩,⟨Z879,(R (R (R Z4705 u63 63) u115 115) u127 127),Z879,Z879⟩,⟨Z1614,(R Z5759 u107 107),Z1614,Z1614⟩,⟨Z2391,Z7189,Z2391,Z2391⟩⟩,⟨⟨Z334,Z3726,Z334,Z334⟩,⟨(R u117 Z1069 117),(R (R Z5087 u63 63) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1814 u115 115),Z6734,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2619,Z7297,Z2619,Z2619⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4117 u63 63) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z5306 u63 63) u115 115) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1970,Z6912,Z1970,Z1970⟩,⟨(R u53 Z2810 53),Z7441,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z715,Z4382,Z715,Z715⟩,⟨(R Z1497 u125 125),Z5526,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2151,Z7048,Z2151,Z2151⟩,⟨Z3335,(R Z7574 u88 88),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7608,(R u1 Z18 1)⟩,⟨Z737,Z4484,Z737,Z737⟩,⟨Z1531,Z5596,Z1531,Z1531⟩,⟨Z2207,Z7104,Z2207,Z2207⟩⟩,⟨⟨(R u1 Z180 1),Z3591,Z7751,(R u1 Z180 1)⟩,⟨Z917,(R (R Z4936 u63 63) u127 127),Z917,Z917⟩,⟨(R Z1655 u128 128),(R (R (R Z5831 u63 63) u115 115) u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7218,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z3784,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1126 u88 88),Z5149,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u68 Z1859 68),Z6789,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2709 124),Z7350,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4185 u63 63) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z5351 u63 63) u127 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2009,Z6941,Z2009,Z2009⟩,⟨(R (R Z2909 u88 88) u128 128),Z7476,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R Z7646 u88 88),Z35⟩,⟨Z753,Z4566,Z753,Z753⟩,⟨Z1548,Z5641,Z1548,Z1548⟩,⟨Z2318,Z7133,Z2318,Z2318⟩⟩,⟨⟨(R Z249 u14 14),Z3639,Z7784,(R Z249 u14 14)⟩,⟨(R u4 Z980 4),Z4987,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1726,Z6221,Z1726,Z1726⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7248,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z476,Z3823,Z476,Z476⟩,⟨Z1169,(R Z5193 u91 91),Z1169,Z1169⟩,⟨(R u117 Z1913 117),Z6836,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z7392,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4251 u63 63) u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1399,Z5406,Z1399,Z1399⟩,⟨Z2033,(R Z6979 u88 88),Z2033,Z2033⟩,⟨(R u124 (R u123 Z3086 123) 124),(R Z7501 u88 88),(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,(R Z7683 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z798 78),Z4644,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5707 u63 63) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2354,Z7174,Z2354,Z2354⟩⟩,⟨⟨Z306,Z3707,Z7830,Z306⟩,⟨(R u53 Z1032 53),(R (R (R Z5050 u63 63) u115 115) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1762,Z6549,Z1762,Z1762⟩,⟨Z2581,Z7274,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z548 4),Z3877,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1193,Z5266,Z1193,Z1193⟩,⟨Z1949,Z6886,Z1949,Z1949⟩,⟨(R u117 Z2782 117),(R Z7423 u88 88),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4322 u91 91),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1455,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1455,Z1455⟩,⟨(R Z2080 u112 112),Z7027,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7540,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3563,Z7720,(R u68 Z161 68)⟩,⟨Z888,(R (R Z4718 u63 63) u127 127),Z888,Z888⟩,⟨Z1618,(R (R Z5767 u63 63) u127 127),Z1618,Z1618⟩,⟨(R Z2395 u112 112),Z7193,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3737,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1087,(R (R (R Z5101 u63 63) u91 91) u127 127),Z1087,Z1087⟩,⟨Z1818,Z6748,Z1818,Z1818⟩,⟨(R Z2635 u59 59),Z7302,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u68 Z587 68),Z4122,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1288,(R Z5315 u91 91),Z1288,Z1288⟩,⟨Z1974,Z6917,Z1974,Z1974⟩,⟨(R u117 Z2835 117),Z7449,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z719,Z4415,Z719,Z719⟩,⟨Z1501,Z5543,Z1501,Z1501⟩,⟨Z2159,Z7065,Z2159,Z2159⟩,⟨Z3351,Z7580,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7620,(R u65 Z23 65)⟩,⟨Z741,Z4508,Z741,Z741⟩,⟨Z1535,(R Z5608 u107 107),Z1535,Z1535⟩,⟨Z2242,(R Z7113 u88 88),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z206 65),Z3596,Z7757,(R u65 Z206 65)⟩,⟨Z941,Z4950,Z941,Z941⟩,⟨Z1659,(R Z5855 u115 115),Z1659,Z1659⟩,⟨(R u48 Z2456 48),(R Z7227 u88 88),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u65 Z415 65),Z3791,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1132,(R Z5163 u107 107),Z1132,Z1132⟩,⟨(R u68 Z1864 68),Z6797,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z7364,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4190,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1346,(R (R Z5362 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2013,Z6949,Z2013,Z2013⟩,⟨(R u57 Z2917 57),Z7481,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3472,(R Z7650 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨Z757,(R (R Z4585 u63 63) u127 127),Z757,Z757⟩,⟨Z1556,(R (R Z5649 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2325,Z7142,Z2325,Z2325⟩⟩,⟨⟨(R u78 Z262 78),Z3645,Z7792,(R u78 Z262 78)⟩,⟨(R u4 Z987 4),Z5000,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1736,Z6361,Z1736,Z1736⟩,⟨(R u48 Z2472 48),Z7252,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u78 Z485 78),Z3837,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1176 u88 88),(R Z5216 u91 91),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z1924,Z6845,Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z7400,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z691 78),Z4262,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1419 u60 60),(R (R Z5414 u63 63) u127 127),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u48 Z2044 48),Z6992,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z7509 u88 88),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3531,Z7690,(R u4 Z146 4)⟩,⟨Z833,(R Z4674 u115 115),Z833,Z833⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5723 u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u48 Z2362 48),Z7179,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z322,Z3713,Z7837,Z322⟩,⟨(R u117 Z1053 117),(R Z5058 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1773,Z6714,Z1773,Z1773⟩,⟨Z2599,Z7281,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z557 4),(R Z3915 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1203,(R (R Z5276 u63 63) u127 127),Z1203,Z1203⟩,⟨Z1954,Z6903,Z1954,Z1954⟩,⟨(R u117 Z2786 117),(R Z7429 u88 88),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z707,(R Z4364 u91 91),Z707,Z707⟩,⟨Z1471,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1471,Z1471⟩,⟨(R u57 Z2089 57),Z7034,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u48 Z3280 48) 64),Z7554,(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3572,Z7728,(R u68 Z165 68)⟩,⟨Z895,(R (R Z4731 u63 63) u127 127),Z895,Z895⟩,⟨(R u64 Z1622 64),Z5784,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2405 48),Z7198,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3756,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1098,Z5111,Z1098,Z1098⟩,⟨(R u4 Z1828 4),Z6755,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,Z7307,Z2669,Z2669⟩⟩,⟨⟨Z595,Z4135,Z595,Z595⟩,⟨Z1299,(R (R (R Z5326 u63 63) u91 91) u127 127),Z1299,Z1299⟩,⟨Z1982,Z6923,Z1982,Z1982⟩,⟨Z2865,Z7455,Z2865,Z2865⟩⟩,⟨⟨Z723,(R (R Z4419 u63 63) u127 127),Z723,Z723⟩,⟨Z1507,Z5562,Z1507,Z1507⟩,⟨Z2175,Z7072,Z2175,Z2175⟩,⟨Z3357,Z7588,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3376,Z7594,(R u1 Z10 1)⟩,⟨Z729,Z4464,Z729,Z729⟩,⟨Z1518,(R (R (R Z5580 u63 63) u115 115) u127 127),Z1518,Z1518⟩,⟨(R (R Z2185 u105 105) u122 122),Z7087,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩⟩,⟨⟨(R u68 Z170 68),Z3579,Z7738,(R u68 Z170 68)⟩,⟨Z905,Z4908,Z905,Z905⟩,⟨Z1627,(R Z5805 u107 107),Z1627,Z1627⟩,⟨Z2414,Z7204,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z367 68),Z3763,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1119,(R (R Z5126 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u4 Z1837 4),Z6764,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2689,Z7328,Z2689,Z2689⟩⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,⟨Z1305,(R (R Z5339 u63 63) u127 127),Z1305,Z1305⟩,⟨Z1998,Z6933,Z1998,Z1998⟩,⟨Z2878,Z7464,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,(R Z7633 u88 88),(R u65 Z28 65)⟩,⟨Z746,Z4530,Z746,Z746⟩,⟨(R u78 Z1540 78),(R Z5619 u107 107),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R (R Z2290 u107 107) u112 112),Z7123,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3614,Z7764,(R u65 Z214 65)⟩,⟨(R (R Z967 u91 91) u115 115),Z4966,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R u65 Z1698 65),(R (R (R Z5868 u63 63) u115 115) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2461 48),(R Z7234 u88 88),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z456,Z3800,Z456,Z456⟩,⟨Z1138,Z5181,Z1138,Z1138⟩,⟨(R u53 Z1891 53),Z6815,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2733 53),Z7374,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u78 Z680 78),Z4214,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1363 u59 59),(R (R Z5381 u63 63) u127 127),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2025,Z6965,Z2025,Z2025⟩,⟨(R (R u57 Z2929 57) u59 59),Z7490,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3493,(R Z7664 u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z779 u14 14),(R Z4616 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1565,(R (R Z5671 u63 63) u127 127),Z1565,Z1565⟩,⟨(R (R Z2346 u105 105) u125 125),Z7158,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨Z281,Z3675,Z7808,Z281⟩,⟨(R u68 Z1006 68),(R (R Z5020 u63 63) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,Z6437,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7260,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z515,Z3861,Z515,Z515⟩,⟨Z1181,Z5229,Z1181,Z1181⟩,⟨Z1937,Z6865,Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R Z7411 u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4294 u115 115),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u124 Z1435 124),(R (R Z5434 u91 91) u107 107),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2062,Z7006,Z2062,Z2062⟩,⟨(R u64 Z3170 64),Z7520,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3543,Z7699,(R u4 Z154 4)⟩,⟨Z864,(R (R Z4692 u63 63) u127 127),Z864,Z864⟩,⟨Z1611,(R (R (R Z5746 u63 63) u115 115) u127 127),Z1611,Z1611⟩,⟨Z2382,Z7185,Z2382,Z2382⟩⟩,⟨⟨Z330,Z3722,Z330,Z330⟩,⟨(R u117 Z1064 117),(R Z5079 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1790,Z6728,Z1790,Z1790⟩,⟨(R Z2609 u113 113),Z7290,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u4 Z566 4),Z4091,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u57 Z1239 57),Z5301,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1964,Z6909,Z1964,Z1964⟩,⟨Z2806,Z7435,Z2806,Z2806⟩⟩,⟨⟨Z712,Z4373,Z712,Z712⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨Z2143,(R Z7041 u88 88),Z2143,Z2143⟩,⟨Z3323,(R Z7567 u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,Z7600,(R u1 Z15 1)⟩,⟨Z734,(R (R Z4468 u63 63) u127 127),Z734,Z734⟩,⟨Z1528,Z5588,Z1528,Z1528⟩,⟨Z2196,Z7096,Z2196,Z2196⟩⟩,⟨⟨(R u68 Z174 68),Z3585,Z7746,(R u68 Z174 68)⟩,⟨Z914,(R Z4922 u91 91),Z914,Z914⟩,⟨Z1644,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1644,Z1644⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7212,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R Z384 u88 88),Z3780,(R Z384 u88 88),(R Z384 u88 88)⟩,⟨(R Z1123 u88 88),(R (R Z5137 u63 63) u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u68 Z1853 68),(R Z6781 u88 88),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2703 124),(R Z7341 u88 88),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u78 Z626 78),Z4175,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1328,Z5346,Z1328,Z1328⟩,⟨Z2005,Z6937,Z2005,Z2005⟩,⟨(R Z2906 u128 128),Z7471,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,(R Z7641 u88 88),(R u65 Z32 65)⟩,⟨Z750,(R (R Z4551 u63 63) u127 127),Z750,Z750⟩,⟨Z1544,(R Z5627 u115 115),Z1544,Z1544⟩,⟨Z2302,Z7130,Z2302,Z2302⟩⟩,⟨⟨Z228,Z3632,Z7778,Z228⟩,⟨(R u4 Z973 4),Z4979,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1720,Z6129,Z1720,Z1720⟩,⟨(R u48 Z2465 48),Z7242,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u78 Z467 78),Z3806,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1153,Z5188,Z1153,Z1153⟩,⟨(R u117 Z1907 117),(R Z6826 u88 88),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z7386,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4234 u115 115),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1395,Z5393,Z1395,Z1395⟩,⟨Z2029,(R Z6972 u88 88),Z2029,Z2029⟩,⟨(R u57 Z2954 57),Z7497,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3500,(R Z7679 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z790,(R Z4630 u115 115),Z790,Z790⟩,⟨Z1582,(R (R Z5697 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u48 Z2350 48),Z7167,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z301,Z3683,Z7823,Z301⟩,⟨(R Z1018 u88 88),(R (R Z5035 u63 63) u127 127),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1755,Z6537,Z1755,Z1755⟩,⟨Z2572,Z7267,Z2572,Z2572⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z3874,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1186,Z5250,Z1186,Z1186⟩,⟨Z1945,Z6879,Z1945,Z1945⟩,⟨(R u53 Z2763 53),Z7418,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4311 u63 63) u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1441 u91 91),(R (R (R Z5442 u63 63) u91 91) u127 127),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R Z2077 u112 112),Z7018,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7528,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3548,Z7708,(R u4 Z158 4)⟩,⟨Z882,(R (R (R Z4706 u63 63) u115 115) u127 127),Z882,Z882⟩,⟨(R u64 Z1615 64),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u78 Z2392 78),(R Z7190 u88 88),(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u4 Z335 4),Z3730,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1076,(R Z5088 u91 91),Z1076,Z1076⟩,⟨(R (R Z1815 u107 107) u115 115),Z6738,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2620,Z7298,Z2620,Z2620⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4118 u63 63) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u57 Z1248 57),(R (R Z5309 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1971,Z6913,Z1971,Z1971⟩,⟨(R u53 Z2818 53),Z7444,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z716,Z4391,Z716,Z716⟩,⟨(R (R Z1498 u89 89) u125 125),Z5530,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2154,Z7049,Z2154,Z2154⟩,⟨Z3337,(R Z7575 u88 88),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7609,(R u65 Z20 65)⟩,⟨Z738,Z4490,Z738,Z738⟩,⟨(R u78 Z1532 78),(R (R Z5597 u63 63) u127 127),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2210 u59 59),(R Z7107 u88 88),(R Z2210 u59 59),(R Z2210 u59 59)⟩⟩,⟨⟨(R u1 Z181 1),Z3593,Z7754,(R u1 Z181 1)⟩,⟨Z935,(R Z4937 u91 91),Z935,Z935⟩,⟨(R (R Z1656 u88 88) u128 128),Z5833,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7220,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),Z3786,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1127,Z5155,Z1127,Z1127⟩,⟨(R u68 Z1860 68),Z6790,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2710 124),Z7353,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4186 u63 63) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1338 u89 89) u122 122),Z5355,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2010,Z6942,Z2010,Z2010⟩,⟨(R (R Z2910 u88 88) u128 128),Z7477,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3469,(R Z7647 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨Z754,(R Z4570 u115 115),Z754,Z754⟩,⟨Z1553,(R (R Z5642 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2319,Z7134,Z2319,Z2319⟩⟩,⟨⟨(R Z250 u14 14),Z3641,Z7787,(R Z250 u14 14)⟩,⟨(R u4 Z982 4),Z4989,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1729,Z6253,Z1729,Z1729⟩,⟨(R u48 Z2469 48),Z7249,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u78 Z478 78),Z3830,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1172,Z5204,Z1172,Z1172⟩,⟨(R u117 Z1914 117),Z6839,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z7395,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4252 u63 63) u127 127),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1400,(R (R Z5407 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u48 Z2035 48),Z6986,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u124 (R u123 Z3087 123) 124),(R Z7502 u88 88),(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3506,(R Z7685 u88 88),(R u4 Z143 4)⟩,⟨(R Z809 u112 112),(R (R Z4646 u63 63) u127 127),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5715,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2356,(R Z7176 u88 88),Z2356,Z2356⟩⟩,⟨⟨Z315,Z3708,Z7833,Z315⟩,⟨(R u53 Z1038 53),Z5052,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1764,Z6553,Z1764,Z1764⟩,⟨Z2582,Z7275,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z551 4),Z3878,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1195,(R (R Z5267 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1950,Z6898,Z1950,Z1950⟩,⟨(R u117 Z2783 117),(R Z7424 u88 88),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4346 u91 91),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1459,(R (R Z5479 u91 91) u107 107),Z1459,Z1459⟩,⟨(R Z2081 u112 112),Z7028,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R Z3209 u122 122) u125 125),Z7541,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3566,Z7723,(R u68 Z162 68)⟩,⟨Z890,(R (R Z4720 u63 63) u127 127),Z890,Z890⟩,⟨(R u64 Z1619 64),(R (R Z5778 u63 63) u127 127),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2401,Z7194,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z345 4),Z3738,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1088,Z5102,Z1088,Z1088⟩,⟨(R u4 Z1822 4),Z6749,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2639 u59 59),Z7303,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R u68 Z589 68),Z4126,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1293,(R (R Z5318 u91 91) u107 107),Z1293,Z1293⟩,⟨Z1975,Z6918,Z1975,Z1975⟩,⟨(R u117 Z2836 117),Z7450,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z720,Z4416,Z720,Z720⟩,⟨Z1502,(R (R Z5550 u63 63) u127 127),Z1502,Z1502⟩,⟨Z2161,Z7068,Z2161,Z2161⟩,⟨Z3352,Z7584,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z7624,(R u65 Z24 65)⟩,⟨Z742,(R (R Z4509 u63 63) u127 127),Z742,Z742⟩,⟨(R u78 Z1536 78),Z5609,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2243 48),(R Z7115 u88 88),(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3599,Z7759,(R u65 Z207 65)⟩,⟨Z942,(R (R Z4951 u63 63) u127 127),Z942,Z942⟩,⟨(R u1 Z1663 1),(R (R (R Z5856 u63 63) u115 115) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u48 Z2457 48) 64),(R Z7228 u88 88),(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3792,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1134,(R (R (R Z5164 u63 63) u107 107) u127 127),Z1134,Z1134⟩,⟨Z1871,Z6803,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7365,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4194 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1347,Z5369,Z1347,Z1347⟩,⟨Z2016,Z6955,Z2016,Z2016⟩,⟨(R u57 Z2918 57),Z7483,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3477,(R Z7652 u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z758,(R (R Z4586 u63 63) u127 127),Z758,Z758⟩,⟨Z1558,(R (R Z5652 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2336,Z7148,Z2336,Z2336⟩⟩,⟨⟨(R u78 Z268 78),Z3649,Z7794,(R u78 Z268 78)⟩,⟨(R u4 Z989 4),(R (R Z5001 u63 63) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1737,Z6363,Z1737,Z1737⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7253,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨Z490,Z3839,Z490,Z490⟩,⟨(R Z1177 u88 88),(R (R (R Z5221 u63 63) u91 91) u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z1929,Z6853,Z1929,Z1929⟩,⟨(R u53 Z2755 53),Z7401,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z692 78),Z4263,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1420 u60 60),(R (R Z5417 u63 63) u127 127),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u48 Z2045 48),Z6996,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7510 u88 88),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3534,Z7691,(R u4 Z147 4)⟩,⟨(R u65 Z840 65),(R Z4676 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨Z2365,Z7180,Z2365,Z2365⟩⟩,⟨⟨Z323,Z3715,Z7840,Z323⟩,⟨(R u117 Z1056 117),(R (R Z5072 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1782,Z6716,Z1782,Z1782⟩,⟨Z2602,Z7283,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z560 4),Z3918,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1204,(R Z5283 u107 107),Z1204,Z1204⟩,⟨Z1959,(R Z6905 u88 88),Z1959,Z1959⟩,⟨(R u117 Z2787 117),(R Z7430 u88 88),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z708,(R (R (R Z4366 u63 63) u91 91) u127 127),Z708,Z708⟩,⟨Z1472,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1472,Z1472⟩,⟨(R u57 Z2095 57),Z7037,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u48 Z3284 48) 64),Z7557,(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3574,Z7730,(R u68 Z166 68)⟩,⟨Z897,(R (R Z4732 u63 63) u127 127),Z897,Z897⟩,⟨Z1623,(R (R Z5785 u63 63) u127 127),Z1623,Z1623⟩,⟨(R u48 Z2406 48),Z7199,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3759,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1101,Z5113,Z1101,Z1101⟩,⟨(R u4 Z1831 4),Z6756,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,(R Z7308 u88 88),Z2672,Z2672⟩⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,⟨Z1300,Z5327,Z1300,Z1300⟩,⟨Z1984,Z6924,Z1984,Z1984⟩,⟨Z2866,Z7456,Z2866,Z2866⟩⟩,⟨⟨Z724,(R (R Z4420 u63 63) u127 127),Z724,Z724⟩,⟨Z1509,Z5564,Z1509,Z1509⟩,⟨Z2177,Z7077,Z2177,Z2177⟩,⟨Z3359,Z7589,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34570 ok34570)
