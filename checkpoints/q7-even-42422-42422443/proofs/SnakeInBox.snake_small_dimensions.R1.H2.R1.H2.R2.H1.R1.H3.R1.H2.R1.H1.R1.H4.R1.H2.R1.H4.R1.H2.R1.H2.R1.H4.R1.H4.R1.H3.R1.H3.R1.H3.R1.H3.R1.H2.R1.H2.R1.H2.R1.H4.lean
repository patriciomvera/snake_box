import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s31208 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 125353386082350) (lf 972874282441343024) (lf 548869)) (node (lf 91277957943850287122169870) (lf 8486529189186280128556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564384969) (lf 1080983764853276756) (lf 14564384969) (lf 14564384969)) (node (lf 9224480056518695862450) (lf 5903624714399380570126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835723) (lf 963872583899070522) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228309039) (lf 1080990361923141678) (lf 4228309039) (lf 4228309039)) (node (lf 15101321435) (lf 76972458213388) (lf 15101321435) (lf 15101321435)) (node (lf 8523751521) (lf 7010438369321756573716) (lf 8523751521) (lf 8523751521))) (node (node (lf 102264984453258) (lf 1035945570965700694) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758980291) (lf 102260219002934) (lf 13758980291) (lf 13758980291)) (node (lf 9003056068993060733092) (lf 1044959919126413348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440973) (lf 7231817313704694988822) (lf 3440973) (lf 3440973))) (node (node (lf 55528894275619) (lf 837764092583591980) (lf 55528894275619) (lf 55528894275619)) (node (lf 15101206729) (lf 8265123232001670463546) (lf 15101206729) (lf 15101206729)) (node (lf 7315693613) (lf 7969660049559096819724) (lf 7315693613) (lf 7315693613)) (node (lf 3416479) (lf 7969849208440028119066) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 5637570565) (lf 972885277557686332) (lf 7158066364012550996100)) (node (lf 12550824099) (lf 138546787024942) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 1144052852273938516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798647) (lf 8191029986742780477454) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 112159112200268) (lf 3288604689) (lf 3288604689)) (node (lf 1613893) (lf 918836583665713204) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 1022405086275698708) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 7231844334202947633172) (lf 3211543) (lf 3211543))) (node (node (lf 6241394709) (lf 1080983764853276677) (lf 6241394709) (lf 6241394709)) (node (lf 100344237589254090412032012) (lf 119852807913526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454227529) (lf 1044959919931719728) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490135) (lf 6125057705276382412822) (lf 3490135) (lf 3490135))) (node (node (lf 11208507526) (lf 1144008871808237612) (lf 11208507526) (lf 11208507526)) (node (lf 5704933443) (lf 9298194943326812946490) (lf 5704933443) (lf 5704933443)) (node (lf 8523751535) (lf 7674539165976971395084) (lf 8523751535) (lf 8523751535)) (node (lf 131950455947269) (lf 855771894291857440) (lf 131950455947269) (lf 131950455947269)))) (node (node (node (lf 1368199) (lf 139646432870405) (lf 8117540278809540624454) (lf 1368199)) (node (lf 1531963) (lf 1035930175722176558) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 8855446081551400173658) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056315) (lf 7231844330904412749838) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1135019265209892940) (lf 12013707411) (lf 12013707411)) (node (lf 14430052551) (lf 117653516222516) (lf 14430052551) (lf 14430052551)) (node (lf 123710025113761) (lf 1022438071759241238) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 7674638249566820237332) (lf 3522861) (lf 3522861))) (node (node (lf 2214780943) (lf 1135030260460388448) (lf 2214780943) (lf 2214780943)) (node (lf 8707800064226900869260) (lf 1080987063388209206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893003) (lf 1022438074443595838) (lf 893003) (lf 893003)) (node (lf 3391845) (lf 8117423158830949711894) (lf 3391845) (lf 3391845))) (node (node (lf 11611234443) (lf 8486340038001930223660) (lf 11611234443) (lf 11611234443)) (node (lf 102762089264516544363790356) (lf 8486466156383682871372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 738667308729532428) (lf 62129454063665) (lf 62129454063665)) (node (lf 981879282806915077) (lf 8560226086891635212320) (lf 981879282806915077) (lf 981879282806915077)))) (node (node (node (lf 1646725) (lf 125353251864630) (lf 1646725) (lf 1646725)) (node (lf 4094124085) (lf 139646433132590) (lf 4094124085) (lf 4094124085)) (node (lf 138553499295962) (lf 9298240000213807661152) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105000128732) (lf 855761998687207438) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 84023517546404981246148614) (lf 131950321729620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7047094345) (lf 1135026961187029044) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 1022431475360464928) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7674728321559367811092) (lf 3359035) (lf 3359035))) (node (node (lf 10551960982613844508694) (lf 1135033558861054054) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1071978771065159878) (lf 8486421110491804434490) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2056431) (lf 1130531064717836382) (lf 2056431) (lf 2056431)) (node (lf 3285391) (lf 8117288053041151606810) (lf 3285391) (lf 3285391))) (node (node (lf 97318390292621) (lf 1144008871808499756) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441649815) (lf 8855464088253328293964) (lf 119311441649815) (lf 119311441649815)) (node (lf 679987) (lf 972854491232043020) (lf 679987) (lf 679987)) (node (lf 8925904942) (lf 8191291207615796346916) (lf 8925904942) (lf 8925904942))))) (node (node (node (node (lf 1204357) (lf 131950455947310) (lf 8117423173124600873008) (lf 1204357)) (node (lf 91882494582086001678942224) (lf 8855473077860397006892) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232909840411) (lf 1035951066443415636) (lf 52232909840411) (lf 52232909840411)) (node (lf 8389566517) (lf 8117234003248553295886) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891447050372) (lf 1026922978548154426) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114325179) (lf 1144046255204073518) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 1022438071088152588) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 5903651739295679725588) (lf 3449251) (lf 3449251))) (node (node (lf 2214813717) (lf 1080981567373705302) (lf 2214813717) (lf 2214813717)) (node (lf 1794251) (lf 1080966172666970166) (lf 1794251) (lf 1794251)) (node (lf 108203214782563847118798918) (lf 1130507971215212582) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 8191048005539336503318) (lf 3178833) (lf 3178833))) (node (node (lf 88253503491431971867082756) (lf 1144008871808188460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16174948497) (lf 9298140900131284402234) (lf 16174948497) (lf 16174948497)) (node (lf 16175177957) (lf 5682272791614206427148) (lf 16175177957) (lf 16175177957)) (node (lf 3539325) (lf 7969930273233320935450) (lf 3539325) (lf 3539325)))) (node (node (node (lf 303109) (lf 123154228576308) (lf 990906273405468732) (lf 303109)) (node (lf 33538661834773) (lf 119852807667758) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956382669815962) (lf 9298140915524447191126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023639) (lf 6493947546356924235790) (lf 2023639) (lf 2023639))) (node (node (lf 10805715087) (lf 981896874993221637) (lf 10805715087) (lf 10805715087)) (node (lf 97926681115943860034904068) (lf 1026922976333217844) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332555800609) (lf 855765299705135124) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522845) (lf 8191075026037589147668) (lf 3522845) (lf 3522845))) (node (node (lf 4093812749) (lf 1135026961925505114) (lf 4093812749) (lf 4093812749)) (node (lf 121510062301387) (lf 138546787287094) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108608659657) (lf 138001863180348) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277145) (lf 7674593214670058078230) (lf 3277145) (lf 3277145))) (node (node (lf 126455045701766) (lf 963864884029079596) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430134467) (lf 9372080998813587701818) (lf 14430134467) (lf 14430134467)) (node (lf 8523735087) (lf 6125039685380314759180) (lf 8523735087) (lf 8523735087)) (node (lf 94567060111404) (lf 990879885126238240) (lf 94567060111404) (lf 94567060111404)))) (node (node (node (lf 335877) (lf 102263507337270) (lf 8560289163674697580624) (lf 335877)) (node (lf 94905178124558541550665754) (lf 112155823800366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321741) (lf 9298185953719744233562) (lf 6510321741) (lf 6510321741)) (node (lf 1007675) (lf 8117288046444081840142) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 117653516222469) (lf 14161207443) (lf 14161207443)) (node (lf 15503777987) (lf 131948912214068) (lf 15503777987) (lf 15503777987)) (node (lf 123709622460577) (lf 84669039607834) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522863) (lf 855765297222090772) (lf 3522863) (lf 3522863))) (node (node (lf 6375612431) (lf 1035953267681312868) (lf 6375612431) (lf 6375612431)) (node (lf 14027415751) (lf 1144039658134208566) (lf 14027415751) (lf 14027415751)) (node (lf 909387) (lf 1022435875822960708) (lf 909387) (lf 909387)) (node (lf 3539301) (lf 8117540252421261557782) (lf 3539301) (lf 3539301))) (node (node (lf 1417261) (lf 918828887621337132) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 8265123241897275113548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587536) (lf 7231871351402665394188) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 1008900883457245228) (lf 8560280130087163756576) (lf 1008900883457245228) (lf 1008900883457245228)))) (node (node (node (lf 10403029131) (lf 131948911968261) (lf 10403029131) (lf 10403029131)) (node (lf 8389107771) (lf 1144031961552699438) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 9371981942711529554020) (lf 1826911) (lf 1826911)) (node (lf 8523800639) (lf 7674701296663068655630) (lf 8523800639) (lf 8523800639))) (node (node (lf 1677910037) (lf 138547525812308) (lf 1677910037) (lf 1677910037)) (node (lf 14564270279) (lf 1080987063388209204) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076773038304280644) (lf 1044959918857977888) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 8117504222524730900500) (lf 3506491) (lf 3506491))) (node (node (lf 794657) (lf 1144040758250029158) (lf 794657) (lf 794657)) (node (lf 1071978771065127054) (lf 981886979388637242) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1859755) (lf 6124958620587021942796) (lf 1859755) (lf 1859755)) (node (lf 3359091) (lf 7010510430214329516058) (lf 3359091) (lf 3359091))) (node (node (lf 130303739076749) (lf 8855401020266358947884) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191327264458147414166) (lf 9371981929517390020684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007267) (lf 7231979437793722482700) (lf 2007267) (lf 2007267)) (node (lf 112159112134702) (lf 8117360117232259432486) (lf 112159112134702) (lf 112159112134702))))) (node (node (node (node (lf 1335431) (lf 139646432821253) (lf 8560289146082511536176) (lf 1335431)) (node (lf 16174686381) (lf 9372080991117006307372) (lf 16174686381) (lf 16174686381)) (node (lf 104576584816600607743361050) (lf 1080989262411497556) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072821) (lf 6493929531958414721038) (lf 2072821) (lf 2072821))) (node (node (lf 1187857) (lf 1080966172666970117) (lf 1187857) (lf 1187857)) (node (lf 12819243169) (lf 5637586996) (lf 12819243169) (lf 12819243169)) (node (lf 17114587351) (lf 137998239236110) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 7231817312605183361044) (lf 3178761) (lf 3178761))) (node (node (lf 1812111373) (lf 1144031961552699397) (lf 1812111373) (lf 1812111373)) (node (lf 1679437) (lf 963882476215304246) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 1044959919260631078) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 7010483406417541988374) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 94563637559340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085556881) (lf 8855446063959214129210) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484325) (lf 7010438364923710062604) (lf 16980484325) (lf 16980484325)) (node (lf 3441023) (lf 8191345245313766752282) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1351813) (lf 125353386082356) (lf 999917870841004092) (lf 1351813)) (node (lf 11363716796102272647188) (lf 138546787041326) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 68725987057755) (lf 9371954913417183887446) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577798361) (lf 7305604285601620901902) (lf 16577798361) (lf 16577798361))) (node (node (lf 11879456909) (lf 1008918475777507404) (lf 11879456909) (lf 11879456909)) (node (lf 1026930679425286276) (lf 1144016568389681204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332287299617) (lf 1022438071625023508) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522847) (lf 738671706776043540) (lf 3522847) (lf 3522847))) (node (node (lf 10478164998020239933460) (lf 1026943869269082208) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 114912724033677) (lf 1135024762163740726) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 124809065988156) (lf 16175145189) (lf 16175145189)) (node (lf 3440987) (lf 8117360108436166410262) (lf 3440987) (lf 3440987))) (node (node (lf 3288670245) (lf 1080958476085542956) (lf 3288670245) (lf 3288670245)) (node (lf 981902380672499858) (lf 1026932871938080844) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114718439) (lf 7231844329804901122060) (lf 17114718439) (lf 17114718439)) (node (lf 837764097751072812) (lf 7969849211738563002400) (lf 837764097751072812) (lf 837764097751072812)))) (node (node (node (lf 335897) (lf 5637586949) (lf 335897) (lf 335897)) (node (lf 105015911276699) (lf 1026932871938015278) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369941) (lf 9298239996915272777818) (lf 8389369941) (lf 8389369941)) (node (lf 2056379) (lf 7010501416418004992014) (lf 2056379) (lf 2056379))) (node (node (lf 5704687637) (lf 119855827861588) (lf 5704687637) (lf 5704687637)) (node (lf 4899528773) (lf 1026938369496236084) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976446263456) (lf 1022407286104293408) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424565) (lf 990873288056471572) (lf 3424565) (lf 3424565))) (node (node (lf 6375563287) (lf 1135032459349426276) (lf 6375563287) (lf 6375563287)) (node (lf 16040730823) (lf 1135039055815114806) (lf 16040730823) (lf 16040730823)) (node (lf 614443) (lf 1022435875957178438) (lf 614443) (lf 614443)) (node (lf 3457383) (lf 6125039693076896153626) (lf 3457383) (lf 3457383))) (node (node (lf 33538393350157) (lf 8412634126500250615852) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775720983) (lf 9298140910026889052236) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367650955440) (lf 7231916387398939181068) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 1035922479140667397) (lf 7231871364596804927524) (lf 1035922479140667397) (lf 1035922479140667397)))) (node (node (node (lf 11476787339) (lf 138547391594550) (lf 11476787339) (lf 11476787339)) (node (lf 8389107757) (lf 1144034160575987758) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 9298240003512342544486) (lf 6510338135) (lf 6510338135)) (node (lf 140203773386943) (lf 8117540248023215046670) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5972959257) (lf 139647037456468) (lf 5972959257) (lf 5972959257)) (node (lf 15638012101) (lf 1135032458745249844) (lf 15638012101) (lf 15638012101)) (node (lf 130307766132901) (lf 124805576097828) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178821) (lf 8191345242015231868948) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 1144046255673950320) (lf 2885984291) (lf 2885984291)) (node (lf 12396644407632368042000) (lf 1080966172667183162) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224444023323630321834) (lf 8190993956846249820172) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506547) (lf 8117360110635189665818) (lf 3506547) (lf 3506547))) (node (node (lf 1062946280693907596) (lf 8412697176895033917484) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798001593970114710) (lf 1008923970718318676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023651) (lf 8560145011103226118156) (lf 2023651) (lf 2023651)) (node (lf 117653515911173) (lf 7231979452087373643814) (lf 117653515911173) (lf 117653515911173))))) (node (node (node (node (lf 1597579) (lf 102263507337268) (lf 972881979022753852) (lf 1597579)) (node (lf 1466419) (lf 119852807651374) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 1135033558256894036) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800679) (lf 7305586271203111387150) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957263) (lf 1135009369739460666) (lf 5435957263) (lf 5435957263)) (node (lf 4765294659) (lf 125351036895284) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1022438071222370318) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 8191048004439824875540) (lf 3293449) (lf 3293449))) (node (node (lf 6241345549) (lf 1026940568519524357) (lf 6241345549) (lf 6241345549)) (node (lf 51132458688525) (lf 1035940071326974006) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870067985174806694) (lf 1022421580829409328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 7969714098252183502870) (lf 3490133) (lf 3490133))) (node (node (lf 1368103) (lf 1026915279751774252) (lf 1368103) (lf 1368103)) (node (lf 8855446076609772716176) (lf 8855464078357723643962) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980484269) (lf 6125012663782550487052) (lf 16980484269) (lf 16980484269)) (node (lf 9060073477) (lf 7674638256163890004000) (lf 9060073477) (lf 9060073477)))) (node (node (node (lf 319495) (lf 131950321729588) (lf 7969930293024530235454) (lf 319495)) (node (lf 34638307581975) (lf 963872580610506798) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869909) (lf 9298239994716249522262) (lf 6241869909) (lf 6241869909)) (node (lf 2007273) (lf 6125039686479826386958) (lf 2007273) (lf 2007273))) (node (node (lf 14027202705) (lf 1035940073407561804) (lf 14027202705) (lf 14027202705)) (node (lf 12027664485213765386246) (lf 1008918473160097844) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123710025212113) (lf 137998776107030) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211559) (lf 8117315071340380995604) (lf 3211559) (lf 3211559))) (node (node (lf 2214813719) (lf 1035951068658057312) (lf 2214813719) (lf 2214813719)) (node (lf 121509793800333) (lf 1080983764853276726) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 138004279394364) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244383) (lf 936831191234347030) (lf 3244383) (lf 3244383))) (node (node (lf 3154485291) (lf 837764094328520748) (lf 3154485291) (lf 3154485291)) (node (lf 48933972254741) (lf 1144026463994544204) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 8191075021639542636556) (lf 62129856913489) (lf 62129856913489)) (node (lf 94563637493765) (lf 8117459193125526880288) (lf 94563637493765) (lf 94563637493765)))) (node (node (node (lf 1106053) (lf 119855827861558) (lf 1106053) (lf 1106053)) (node (lf 1126004372998013082) (lf 119852807913518) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766861) (lf 9371972933313251541088) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389369917) (lf 792711603769704462) (lf 8389369917) (lf 8389369917))) (node (node (lf 10000416900) (lf 125353251864660) (lf 10000416900) (lf 10000416900)) (node (lf 5436416069) (lf 1008926169741606964) (lf 5436416069) (lf 5436416069)) (node (lf 1876195) (lf 137999447195680) (lf 1876195) (lf 1876195)) (node (lf 3408183) (lf 7674701299961603538964) (lf 3408183) (lf 3408183))) (node (node (lf 4228046863) (lf 1144039658738401380) (lf 4228046863) (lf 4228046863)) (node (lf 16040730767) (lf 7896125300132025040954) (lf 16040730767) (lf 16040730767)) (node (lf 2056429) (lf 1044959922079203408) (lf 2056429) (lf 2056429)) (node (lf 3391851) (lf 7231844337501482516506) (lf 3391851) (lf 3391851))) (node (node (lf 90673421184014633310388236) (lf 981879282807242796) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 103367511432038939215151126) (lf 8855446073854818779212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958515) (lf 8560081960708442816524) (lf 958515) (lf 958515)) (node (lf 1135001673023848492) (lf 855774093315112996) (lf 1135001673023848492) (lf 1135001673023848492)))) (node (node (node (lf 1155085) (lf 139647037456438) (lf 1155085) (lf 1155085)) (node (lf 69823216705591) (lf 1144037459110920238) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604059) (lf 1022398488668962828) (lf 8523604059) (lf 8523604059)) (node (lf 1148555359906676926) (lf 5682272796012252938260) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6107389979) (lf 1008923973335646294) (lf 6107389979) (lf 6107389979)) (node (lf 8560262142083443769540) (lf 1135039055815114804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 134705543946405) (lf 1130511269615927332) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211591) (lf 6125012669280108625942) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 1144052852743716988) (lf 11476983971) (lf 11476983971)) (node (lf 14027432137) (lf 8486466146488078221370) (lf 14027432137) (lf 14027432137)) (node (lf 7584194637) (lf 666609714691473420) (lf 7584194637) (lf 7584194637)) (node (lf 3187075) (lf 972862187813437466) (lf 3187075) (lf 3187075))) (node (node (lf 26941189316623) (lf 8412724198492798189612) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691760790363645214744) (lf 1144031961552699476) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056403) (lf 8191327223218675843084) (lf 2056403) (lf 2056403)) (node (lf 119855827861550) (lf 855780690384879664) (lf 119855827861550) (lf 119855827861550)))))) (node (node (node (node (node (lf 548899) (lf 126450682675205) (lf 990888681219260464) (lf 548899)) (node (lf 91277957943849737030778894) (lf 8855464070661142249516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101272265) (lf 1135026961187029076) (lf 15101272265) (lf 15101272265)) (node (lf 2007157) (lf 6124985643284297842702) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 981886982408585274) (lf 112711552868493) (lf 112711552868493)) (node (lf 69823216672815) (lf 1135033558256893998) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862875) (lf 124803965485068) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389533793) (lf 7231799298206673846292) (lf 8389533793) (lf 8389533793))) (node (node (lf 119857170497674) (lf 1035945571099918422) (lf 119857170497674) (lf 119857170497674)) (node (lf 14698520779) (lf 981886979388424246) (lf 14698520779) (lf 14698520779)) (node (lf 9003074083391570215076) (lf 124805710315558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 7305604289999667413014) (lf 3457357) (lf 3457357))) (node (node (lf 29140078370853) (lf 918828887084220460) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174948553) (lf 8412697184591615311930) (lf 16174948553) (lf 16174948553)) (node (lf 8389501005) (lf 8117234002149041668108) (lf 8389501005) (lf 8389501005)) (node (lf 3441021) (lf 8117423161029972967450) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1089541) (lf 8926167092) (lf 990899676335603772) (lf 1089541)) (node (lf 12550824083) (lf 139646432870446) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 8265123247394833252438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 8559964868217642598414) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 112159246417996) (lf 5436088337) (lf 5436088337)) (node (lf 55531042086981) (lf 102260219002932) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 81370504724500) (lf 6510338081) (lf 6510338081)) (node (lf 3375389) (lf 7674566191972782178324) (lf 3375389) (lf 3375389))) (node (node (lf 4093911053) (lf 1080983766262743130) (lf 4093911053) (lf 4093911053)) (node (lf 100344827939109294114947084) (lf 123151745450038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960214593576) (lf 124807320944700) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178841) (lf 738672806287671318) (lf 3178841) (lf 3178841))) (node (node (lf 126455045701766) (lf 837764092583657516) (lf 126455045701766) (lf 126455045701766)) (node (lf 5704933395) (lf 9371981919621785370682) (lf 5704933395) (lf 5704933395)) (node (lf 7584210991) (lf 7969687071156861091852) (lf 7584210991) (lf 7584210991)) (node (lf 139646903238663) (lf 882793492458733600) (lf 139646903238663) (lf 139646903238663)))) (node (node (node (lf 1630343) (lf 139646903238708) (lf 8191345269503022563398) (lf 1630343)) (node (lf 34638710399003) (lf 1080966172666970158) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057749) (lf 9298167939321234718810) (lf 68725987057749) (lf 68725987057749)) (node (lf 1024123) (lf 7305631307199385174030) (lf 1024123) (lf 1024123))) (node (node (lf 14161191059) (lf 1135019265344110668) (lf 14161191059) (lf 14161191059)) (node (lf 15503794375) (lf 119852807913524) (lf 15503794375) (lf 15503794375)) (node (lf 123709890961617) (lf 999881587292880918) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408175) (lf 8117360107336654782484) (lf 3408175) (lf 3408175))) (node (node (lf 4228128791) (lf 1144037459580928096) (lf 4228128791) (lf 4228128791)) (node (lf 8707854109071898132620) (lf 1135030259721961526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 892971) (lf 1130531062570352702) (lf 892971) (lf 892971)) (node (lf 3424613) (lf 8191210135125922136086) (lf 3424613) (lf 3424613))) (node (node (lf 12550758563) (lf 8855274919476792344620) (lf 12550758563) (lf 12550758563)) (node (lf 102762974726248130400632852) (lf 8855401037858544992332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7583965233) (lf 8191093036038052151308) (lf 7583965233) (lf 7583965233)) (node (lf 981879285692973100) (lf 8117540257918819696672) (lf 981879285692973100) (lf 981879285692973100)))) (node (node (node (lf 1646737) (lf 125353386082358) (lf 1646737) (lf 1646737)) (node (lf 68723570860085) (lf 981902372551442478) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520908) (lf 9372026976508780085344) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105000063196) (lf 936826793187835918) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10134634630) (lf 131950455947348) (lf 10134634630) (lf 10134634630)) (node (lf 7047159881) (lf 1144034160575987764) (lf 7047159881) (lf 7047159881)) (node (lf 59930430971973) (lf 1022435873407041568) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391803) (lf 8117450179329202356244) (lf 3391803) (lf 3391803))) (node (node (lf 10551960982613441822734) (lf 1135033558995271782) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 999913480043151502) (lf 8855355991966666555450) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958091) (lf 5534662810227242549260) (lf 1958091) (lf 1958091)) (node (lf 3457393) (lf 8191075029336124031002) (lf 3457393) (lf 3457393))) (node (node (lf 95119232770189) (lf 8043744281021662281772) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631447) (lf 9298185946023162839116) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 990868890009960460) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 8925921326) (lf 8191327236412815376420) (lf 8925921326) (lf 8925921326))))) (node (node (node (node (lf 1335429) (lf 138546786975749) (lf 8117504237917893689392) (lf 1335429)) (node (lf 11216124826914795094032) (lf 9371981911925203976236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961290) (lf 1080987063388209236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7852564565) (lf 8191020979543525720078) (lf 7852564565) (lf 7852564565))) (node (node (lf 918828891648401540) (lf 1026922978682372154) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 17047216314) (lf 1144052852273938478) (lf 17047216314) (lf 17047216314)) (node (lf 14967070935) (lf 1022407284896333838) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 6493947549655459119124) (lf 3514795) (lf 3514795))) (node (node (lf 2214813709) (lf 1135024762163740677) (lf 2214813709) (lf 2214813709)) (node (lf 1663115) (lf 1135009369000722486) (lf 1663115) (lf 1663115)) (node (lf 108203214782563847118798886) (lf 1022424878693253158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 6125039690877872898070) (lf 3244369) (lf 3244369))) (node (node (lf 88255274378863047984037892) (lf 94561624293420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 123709085556937) (lf 9371927876426256826426) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980517101) (lf 5903633720499123699724) (lf 16980517101) (lf 16980517101)) (node (lf 3359103) (lf 8117504225823265783834) (lf 3359103) (lf 3359103)))) (node (node (node (lf 565253) (lf 123154362794036) (lf 999913472794427452) (lf 565253)) (node (lf 33538661720085) (lf 123151745204270) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 9371927891819419615318) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 693632411967373326) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456911) (lf 981896877879017548) (lf 11879456911) (lf 11879456911)) (node (lf 125907840344261) (lf 1035930175722176564) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321745) (lf 1022424877485293588) (lf 6510321745) (lf 6510321745)) (node (lf 3408159) (lf 8560009907512451268628) (lf 3408159) (lf 3408159))) (node (node (lf 6241296397) (lf 1144034160575987717) (lf 6241296397) (lf 6241296397)) (node (lf 114912724082829) (lf 139646433132598) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 124807857881148) (lf 16175145191) (lf 16175145191)) (node (lf 3293529) (lf 792716001816215574) (lf 3293529) (lf 3293529))) (node (node (lf 2751782949) (lf 981879282806997036) (lf 2751782949) (lf 2751782949)) (node (lf 14430134419) (lf 963882476215369804) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 6493974566855176880140) (lf 16175194343) (lf 16175194343)) (node (lf 94566925910060) (lf 999887084515196960) (lf 94566925910060) (lf 94566925910060)))) (node (node (node (lf 598021) (lf 102263641554998) (lf 8191345279398627213400) (lf 598021)) (node (lf 94905178124558541550600218) (lf 963882476215304238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402717) (lf 9371972930014716657754) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 8191075022739054264334) (lf 2072827) (lf 2072827))) (node (node (lf 12013756563) (lf 117656804573268) (lf 12013756563) (lf 12013756563)) (node (lf 15503909063) (lf 139646433132596) (lf 15503909063) (lf 15503909063)) (node (lf 1013431976714764496) (lf 124804905009178) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211569) (lf 882786895388966932) (lf 3211569) (lf 3211569))) (node (node (lf 6375858209) (lf 1080989263820882020) (lf 6375858209) (lf 6375858209)) (node (lf 14966989003) (lf 1080990361923141686) (lf 14966989003) (lf 14966989003)) (node (lf 909355) (lf 1022439174357893188) (lf 909355) (lf 909355)) (node (lf 3359079) (lf 8191327228716233981974) (lf 3359079) (lf 3359079))) (node (node (lf 24741897609229) (lf 7896125292435443646508) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 8412697194487219961932) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 8191102043237306908684) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 1008900883591462956) (lf 8560289137286418513952) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 11476770955) (lf 131950321729590) (lf 11476770955) (lf 11476770955)) (node (lf 4094074925) (lf 1026940568519524398) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034775) (lf 9298240002412830916708) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523735103) (lf 8117423154432903200782) (lf 8523735103) (lf 8523735103))) (node (node (lf 5972893719) (lf 139646433132549) (lf 5972893719) (lf 5972893719)) (node (lf 15638012103) (lf 1135030259721961524) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280612) (lf 1022408385884373028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 8191291198819703324692) (lf 3522875) (lf 3522875))) (node (node (lf 15100813457) (lf 1135039055815114757) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770662473870) (lf 1008908577555513402) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2056395) (lf 639588116927201292) (lf 2056395) (lf 2056395)) (node (lf 3391859) (lf 792718200839471130) (lf 3391859) (lf 3391859))) (node (node (lf 792728653582860428) (lf 9298122878036193493036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571222) (lf 9372026965513663807564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007251) (lf 7674701295563557027852) (lf 2007251) (lf 2007251)) (node (lf 112159246352430) (lf 855775192826740774) (lf 112159246352430) (lf 112159246352430))))) (node (node (node (node (lf 1597575) (lf 139646903238702) (lf 882809985133166652) (lf 1597575)) (node (lf 132503030833297) (lf 3624304686) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584825607806998102042) (lf 1135032458745249876) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007269) (lf 675618013457858574) (lf 2007269) (lf 2007269))) (node (node (lf 1140973581) (lf 1080966174076698682) (lf 1140973581) (lf 1140973581)) (node (lf 1450145) (lf 117653515976756) (lf 1450145) (lf 1450145)) (node (lf 1144037465621479638) (lf 1022421578547707918) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211529) (lf 7674539170375017906196) (lf 3211529) (lf 3211529))) (node (node (lf 4093861909) (lf 1144031962157006934) (lf 4093861909) (lf 4093861909)) (node (lf 44535388921925) (lf 981896874993221686) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394310) (lf 96763667513392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391829) (lf 7231844335302459260950) (lf 3391829) (lf 3391829))) (node (node (lf 125355399856260) (lf 963864884029063212) (lf 125355399856260) (lf 125355399856260)) (node (lf 132505178579089) (lf 9298167921729048674362) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906676941) (lf 8117243009348296425484) (lf 15906676941) (lf 15906676941)) (node (lf 3473791) (lf 738678303845810208) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1613957) (lf 126450682724357) (lf 999920069864292412) (lf 1613957)) (node (lf 93091568025196665124454420) (lf 139646432886830) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510321755) (lf 8855464093750886432854) (lf 6510321755) (lf 6510321755)) (node (lf 2023657) (lf 7674539167076483022862) (lf 2023657) (lf 2023657))) (node (node (lf 14026940557) (lf 1026932871938015237) (lf 14026940557) (lf 14026940557)) (node (lf 1026932878448541828) (lf 112155823800372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510288929) (lf 1044959918052671508) (lf 6510288929) (lf 6510288929)) (node (lf 3178789) (lf 7231862348601457147924) (lf 3178789) (lf 3178789))) (node (node (lf 10478164998020239933452) (lf 1026943869403299936) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 130306960662733) (lf 1144031961552699446) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 138003205521468) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473755) (lf 8191147084731138834454) (lf 3473755) (lf 3473755))) (node (node (lf 7046766629) (lf 1135001672419295276) (lf 7046766629) (lf 7046766629)) (node (lf 46734814781461) (lf 1035940071327039564) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958119) (lf 7674566187574735667212) (lf 1958119) (lf 1958119)) (node (lf 918828887084204037) (lf 8117423164328507850784) (lf 918828887084204037) (lf 918828887084204037)))) (node (node (node (lf 598041) (lf 9060384822) (lf 598041) (lf 598041)) (node (lf 105015911211163) (lf 1080976068271767598) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369933) (lf 9372026973210245202010) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 8191093037137563779086) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840614172431630340) (lf 123154228576340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 5436416071) (lf 1080981565829988404) (lf 5436416071) (lf 5436416071)) (node (lf 1013430876934635680) (lf 1022408385615937568) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473717) (lf 999880487445430292) (lf 3473717) (lf 3473717))) (node (node (lf 4228079631) (lf 1135032459483644004) (lf 4228079631) (lf 4228079631)) (node (lf 14027382927) (lf 1144046255204073526) (lf 14027382927) (lf 14027382927)) (node (lf 109412288176133264657432618) (lf 1130524466037358662) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539303) (lf 6493974574551758274586) (lf 3539303) (lf 3539303))) (node (node (lf 33538124849165) (lf 8855355984270085161004) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106488855) (lf 9371927886321861476428) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 7674638245168773726220) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 1035922481221517356) (lf 8560036937906308562980) (lf 1035922481221517356) (lf 1035922481221517356)))) (node (node (node (lf 13624270987) (lf 138547525812278) (lf 13624270987) (lf 13624270987)) (node (lf 1564735) (lf 1026943867054456878) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 9372026979807314968678) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678942) (lf 8191327224318187470862) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1269787) (lf 981902372551442437) (lf 1269787) (lf 1269787)) (node (lf 14564335817) (lf 1144039658134208564) (lf 14564335817) (lf 14564335817)) (node (lf 134705812644037) (lf 137999715631140) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195205) (lf 8560280123490093989908) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 1144046255204073479) (lf 11208532131) (lf 11208532131)) (node (lf 12396716465226405969936) (lf 1135009369000935482) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941613) (lf 5682263784414951669772) (lf 1941613) (lf 1941613)) (node (lf 3539315) (lf 8560081968405024210970) (lf 3539315) (lf 3539315))) (node (node (lf 1062944631225090188) (lf 8486484153190006341676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 1026938369496236116) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 8117450174931155845132) (lf 2023635) (lf 2023635)) (node (lf 117656670355502) (lf 7674701309857208188966) (lf 117656670355502) (lf 117656670355502))))) (node (node (node (node (lf 1335443) (lf 102263641554996) (lf 990896377800671292) (lf 1335443)) (node (lf 3691421747) (lf 123151745187886) (lf 3691421747) (lf 3691421747)) (node (lf 121510733373595) (lf 1144040757645852756) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800663) (lf 7674521152677973508110) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 1144016568860000314) (lf 2214731789) (lf 2214731789)) (node (lf 13356277955) (lf 131948911968308) (lf 13356277955) (lf 13356277955)) (node (lf 6510338137) (lf 1130531059349127182) (lf 6510338137) (lf 6510338137)) (node (lf 3326217) (lf 6493974571253223391252) (lf 3326217) (lf 3326217))) (node (node (lf 6241624091) (lf 1026940570734198874) (lf 6241624091) (lf 6241624091)) (node (lf 44535388872717) (lf 1080976068271767606) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1022424879364341808) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 8117288050842128351254) (lf 3359063) (lf 3359063))) (node (node (lf 56628540153895) (lf 1035922479140732972) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 9298185936127558189114) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 6493947545257412608012) (lf 15906480301) (lf 15906480301)) (node (lf 9060139013) (lf 8117360113933724549152) (lf 9060139013) (lf 9060139013)))) (node (node (node (lf 581639) (lf 138546787024901) (lf 8117540274411494113342) (lf 581639)) (node (lf 11437512784544503578662) (lf 981886979388424238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 68725718605901) (lf 9372026971011221946454) (lf 68725718605901) (lf 68725718605901)) (node (lf 2007257) (lf 6493974567954688507918) (lf 2007257) (lf 2007257))) (node (node (lf 1543675923) (lf 1035940073541779532) (lf 1543675923) (lf 1543675923)) (node (lf 12027736542807803314182) (lf 1026932871938015284) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025212065) (lf 1022424877619511318) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375405) (lf 792714902304587796) (lf 3375405) (lf 3375405))) (node (node (lf 2214813711) (lf 1080987064797626464) (lf 2214813711) (lf 2214813711)) (node (lf 130306960629901) (lf 1135026961187029046) (lf 130306960629901) (lf 130306960629901)) (node (lf 909421) (lf 1022424880303865918) (lf 909421) (lf 909421)) (node (lf 3318163) (lf 990874387568099350) (lf 3318163) (lf 3318163))) (node (node (lf 3959791659) (lf 8043618180232095678508) (lf 3959791659) (lf 3959791659)) (node (lf 51132995510293) (lf 8043744298613848326220) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856716849) (lf 8560009903114404757516) (lf 62129856716849) (lf 62129856716849)) (node (lf 94566926155820) (lf 8191246169420499304480) (lf 94566926155820) (lf 94566926155820)))) (node (node (node (lf 1187975) (lf 123154228576310) (lf 1187975) (lf 1187975)) (node (lf 1126002723126591642) (lf 123151745450030) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218701) (lf 8855473106447699329120) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852565098911132447113276) (lf 7010555459613533536270) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1220740) (lf 126450682986501) (lf 1220740) (lf 1220740)) (node (lf 5973286981) (lf 1026940568519524404) (lf 5973286981) (lf 5973286981)) (node (lf 1892579) (lf 1022421579755667488) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 8117423157731438084116) (lf 3424567) (lf 3424567))) (node (node (lf 6375530511) (lf 1080990361923141637) (lf 6375530511) (lf 6375530511)) (node (lf 14966939847) (lf 8043699252721969889338) (lf 14966939847) (lf 14966939847)) (node (lf 1941707) (lf 1022438076188426328) (lf 1941707) (lf 1941707)) (node (lf 3441003) (lf 7305631313796454940698) (lf 3441003) (lf 3441003))) (node (node (lf 90673421238059478307651596) (lf 1008900880974118956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511432038389123694614) (lf 9298167931624653324364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974931) (lf 855760899175579660) (lf 974931) (lf 974931)) (node (lf 1135001673158066220) (lf 999889283538452516) (lf 1135001673158066220) (lf 1135001673158066220)))) (node (node (node (lf 5167489035) (lf 918836587491065914) (lf 5167489035) (lf 5167489035)) (node (lf 4228341807) (lf 1080989262411497518) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 1022401787203895308) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 5903633724897170210836) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6107389979) (lf 1026938369496236037) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 1144046255204073524) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229124) (lf 1022425978070679588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 6493947550754970746902) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 1144052852877934716) (lf 12013854883) (lf 12013854883)) (node (lf 15101206733) (lf 8855401027962940342330) (lf 15101206733) (lf 15101206733)) (node (lf 7584194605) (lf 7010429357724455305228) (lf 7584194605) (lf 7584194605)) (node (lf 3219847) (lf 990876586591354906) (lf 3219847) (lf 3219847))) (node (node (lf 34637904994319) (lf 8855446056262632734764) (lf 34637904994319) (lf 34637904994319)) (node (lf 12691792317210438467608) (lf 1008926169741606996) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1859795) (lf 8191345237617185357836) (lf 1859795) (lf 1859795)) (node (lf 123154228576302) (lf 882802288551755824) (lf 123154228576302) (lf 123154228576302)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126452763508782) (lf 999895880608219184) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 9298185928430976794668) (lf 1450033) (lf 1450033)) (node (lf 123159866687688) (lf 1144034160575987796) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389566565) (lf 666610814203101198) (lf 8389566565) (lf 8389566565))) (node (node (lf 774698310208405636) (lf 1008908580038639674) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8523341879) (lf 1144040757645852718) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1022424876948422668) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 8117243013746342936596) (lf 3162371) (lf 3162371))) (node (node (lf 119859250946194) (lf 1080981565829988357) (lf 119859250946194) (lf 119859250946194)) (node (lf 13758980235) (lf 1008908577555300406) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 137999849848870) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 7674539171474529533974) (lf 3490125) (lf 3490125))) (node (node (lf 55528894308389) (lf 1026915279751725100) (lf 55528894308389) (lf 55528894308389)) (node (lf 16175079633) (lf 8486484160886587736122) (lf 16175079633) (lf 16175079633)) (node (lf 8389500973) (lf 8191020978444014092300) (lf 8389500973) (lf 8389500973)) (node (lf 3473789) (lf 8191210137324945391642) (lf 3473789) (lf 3473789)))) (node (node (node (lf 106501) (lf 119852807651333) (lf 990900775847247932) (lf 106501)) (node (lf 102266595197074) (lf 102258474139694) (lf 102266595197074) (lf 102266595197074)) (node (lf 9224371956933029609626) (lf 8412697199984778100822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089207) (lf 5903651735997144842254) (lf 2089207) (lf 2089207))) (node (node (lf 5436219409) (lf 963882479369502796) (lf 5436219409) (lf 5436219409)) (node (lf 97926090784102505085681668) (lf 981886979388424244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555800657) (lf 124804502355988) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440925) (lf 7969714097152671875092) (lf 3440925) (lf 3440925))) (node (node (lf 6241394701) (lf 1080983766396960858) (lf 6241394701) (lf 6241394701)) (node (lf 100344827939107644646129676) (lf 125351037141046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404901) (lf 138001460478012) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211609) (lf 8191093041535610290198) (lf 3211609) (lf 3211609))) (node (node (lf 126455045701766) (lf 918828887084285996) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107619411) (lf 9298239979323086733370) (lf 6107619411) (lf 6107619411)) (node (lf 8523735143) (lf 8117261023746805940236) (lf 8523735143) (lf 8523735143)) (node (lf 94566925844524) (lf 936836688792485920) (lf 94566925844524) (lf 94566925844524)))) (node (node (node (lf 139269) (lf 139646432870407) (lf 8117540284307098763344) (lf 139269)) (node (lf 34638576115739) (lf 1135009369000722478) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 9371954915616207143002) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 7674566188674247294990) (lf 1040507) (lf 1040507))) (node (node (lf 10403111059) (lf 1144026464464650316) (lf 10403111059) (lf 10403111059)) (node (lf 127008023060679) (lf 123151745450036) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890961569) (lf 1022439171270885398) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440943) (lf 8191147083631627206676) (lf 3440943) (lf 3440943))) (node (node (lf 6375612439) (lf 1144037459715145824) (lf 6375612439) (lf 6375612439)) (node (lf 8707854107422429315212) (lf 1144037459110920246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909411) (lf 1022425980218163268) (lf 909411) (lf 909411)) (node (lf 3457381) (lf 8117459187627968741398) (lf 3457381) (lf 3457381))) (node (node (lf 12550758539) (lf 9297996777246626889772) (lf 12550758539) (lf 12550758539)) (node (lf 102762974708232082422267924) (lf 9298122895628379537484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111225344864161882050265136) (lf 747674507984289804) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 981879282806915079) (lf 8191327234213792120864) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 109960827551876) (lf 126452763508790) (lf 109960827551876) (lf 109960827551876)) (node (lf 4094124077) (lf 1008923970718318638) (lf 4094124077) (lf 4094124077)) (node (lf 138553297944780) (lf 9372081019704308629600) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089087) (lf 990869989521588238) (lf 2089087) (lf 2089087))) (node (node (lf 14362534022) (lf 138546787287045) (lf 14362534022) (lf 14362534022)) (node (lf 13490512069) (lf 1026943867054456884) (lf 13490512069) (lf 13490512069)) (node (lf 59930430971941) (lf 1022438072430329888) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440955) (lf 8191237155624174780436) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 1144040757645852677) (lf 1318945) (lf 1318945)) (node (lf 1071971074081079438) (lf 9298077849736501100602) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958059) (lf 5682236762817187397644) (lf 1958059) (lf 1958059)) (node (lf 3482023) (lf 738675005310926874) (lf 3482023) (lf 3482023))) (node (node (lf 97318390243469) (lf 8265105209906579554348) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068439) (lf 9371972922318135263308) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023669) (lf 999876089398919180) (lf 2023669) (lf 2023669)) (node (lf 102263507337262) (lf 8191345250811324891172) (lf 102263507337262) (lf 102263507337262))))) (node (node (node (node (lf 1138823) (lf 138547391594542) (lf 8191291214212866113584) (lf 1138823)) (node (lf 11216124826914660876304) (lf 9298239971626505338924) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608357357961242) (lf 1135030259721961556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564533) (lf 5682272792713718054926) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171471) (lf 1035930177802911802) (lf 1171471) (lf 1171471)) (node (lf 1564849) (lf 102258474139700) (lf 1564849) (lf 1564849)) (node (lf 140202699612375) (lf 1022413881966198798) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 693635710502256660) (lf 3547567) (lf 3547567))) (node (node (lf 4093911067) (lf 1135024762768031830) (lf 4093911067) (lf 4093911067)) (node (lf 14698504387) (lf 1144016568389681206) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563297027211302) (lf 1022435873809694758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260753) (lf 6493974572352735019030) (lf 3260753) (lf 3260753))) (node (node (lf 88255274414891845003001860) (lf 837764092583641132) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 132505178579145) (lf 8412724206189379584058) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177933) (lf 6124994649384040972300) (lf 16175177933) (lf 16175177933)) (node (lf 3383707) (lf 8560226083593100328986) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 125351036878853) (lf 1044949469739221052) (lf 1155205)) (node (lf 11363716799950764785700) (lf 125351036895278) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 53332555817045) (lf 8855446079352376918102) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114783959) (lf 7010456380421731205134) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940559) (lf 981896878013235276) (lf 14026940559) (lf 14026940559)) (node (lf 918844288368394372) (lf 1080966172666970164) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510321697) (lf 1130511268542185492) (lf 6510321697) (lf 6510321697)) (node (lf 3440927) (lf 6125057704176870785044) (lf 3440927) (lf 3440927))) (node (node (lf 6241624085) (lf 1144034161046044762) (lf 6241624085) (lf 6241624085)) (node (lf 121509793849485) (lf 1026938369496236086) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404873) (lf 138001997414460) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359067) (lf 7010555464011580047382) (lf 3359067) (lf 3359067))) (node (node (lf 3288670247) (lf 1008900880973873196) (lf 3288670247) (lf 3288670247)) (node (lf 14698569923) (lf 981896874993287244) (lf 14698569923) (lf 14698569923)) (node (lf 17114734831) (lf 720652910220017676) (lf 17114734831) (lf 17114734831)) (node (lf 94567060127788) (lf 1044923081459990560) (lf 94567060127788) (lf 94567060127788)))) (node (node (node (lf 204817) (lf 112159112134710) (lf 8560289170271767347292) (lf 204817)) (node (lf 94905178115550791936065562) (lf 981896874993221678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718556749) (lf 8855473103149164445786) (lf 68725718556749) (lf 68725718556749)) (node (lf 2089211) (lf 8560009904213916385294) (lf 2089211) (lf 2089211))) (node (node (lf 14161240211) (lf 119852807913477) (lf 14161240211) (lf 14161240211)) (node (lf 8486466154191170060422) (lf 981902372551442484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764448) (lf 1022438072027676698) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309873) (lf 936830091722719252) (lf 3309873) (lf 3309873))) (node (node (lf 1812127759) (lf 1080989262411497479) (lf 1812127759) (lf 1812127759)) (node (lf 14027415695) (lf 1135033558256894006) (lf 14027415695) (lf 14027415695)) (node (lf 811083) (lf 1044959921273897028) (lf 811083) (lf 811083)) (node (lf 3408231) (lf 8191345243114743496726) (lf 3408231) (lf 3408231))) (node (node (lf 33538393350181) (lf 8043699245025388494892) (lf 33538393350181) (lf 33538393350181)) (node (lf 48934106587207) (lf 8486484170782192386124) (lf 48934106587207) (lf 48934106587207)) (node (lf 8892402629997261095088) (lf 792710504258076684) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 1026915281966759980) (lf 747687702123823140) (lf 1026915281966759980) (lf 1026915281966759980)))) (node (node (node (lf 13624254603) (lf 131950455947318) (lf 13624254603) (lf 13624254603)) (node (lf 68723570810925) (lf 1080983764853276718) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701915) (lf 9372026978707803340900) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523604031) (lf 8191210130727875624974) (lf 8523604031) (lf 8523604031))) (node (node (lf 2214797333) (lf 139646903238740) (lf 2214797333) (lf 2214797333)) (node (lf 14027399365) (lf 1144037459110920244) (lf 14027399365) (lf 14027399365)) (node (lf 107598382910851810972958756) (lf 747687706351681572) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3350935) (lf 8560226080294565445652) (lf 3350935) (lf 3350935))) (node (node (lf 15033704592) (lf 1135039056419192944) (lf 15033704592) (lf 15033704592)) (node (lf 1712209) (lf 1026922976333430842) (lf 1712209) (lf 1712209)) (node (lf 2056363) (lf 7010402336126691033100) (lf 2056363) (lf 2056363)) (node (lf 3424627) (lf 7010555466210603302938) (lf 3424627) (lf 3424627))) (node (node (lf 1062946280693907620) (lf 9371909854331165917228) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076770979996205891734) (lf 9372081008709192351820) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007219) (lf 8117423153333391573004) (lf 2007219) (lf 2007219)) (node (lf 5637521413) (lf 882796790993616934) (lf 5637521413) (lf 5637521413))))) (node (node (node (node (lf 1204363) (lf 139647037456430) (lf 891817184522125372) (lf 1204363)) (node (lf 16174686353) (lf 102258474123310) (lf 16174686353) (lf 16174686353)) (node (lf 122610379350227) (lf 1144039658134208596) (lf 122610379350227) (lf 122610379350227)) (node (lf 16980549861) (lf 7010438366023221690382) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214731791) (lf 1080966174210916410) (lf 2214731791) (lf 2214731791)) (node (lf 12752126112) (lf 119852807667764) (lf 12752126112) (lf 12752126112)) (node (lf 1843297) (lf 1022424877082640398) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 7969687075554907602964) (lf 3227913) (lf 3227913))) (node (node (lf 6241345557) (lf 1008926172224684122) (lf 6241345557) (lf 6241345557)) (node (lf 51132458688581) (lf 1008918473160097846) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076870068535266394278) (lf 124806381404208) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424597) (lf 7305631311597431685142) (lf 3424597) (lf 3424597))) (node (node (lf 1026915284114751620) (lf 981879282806980652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 132506252353737) (lf 9371954898024021098554) (lf 132506252353737) (lf 132506252353737)) (node (lf 15906676909) (lf 8191029985643268849676) (lf 15906676909) (lf 15906676909)) (node (lf 3506559) (lf 8117315077937450762272) (lf 3506559) (lf 3506559)))) (node (node (node (lf 122887) (lf 126452763508788) (lf 1044956066809086012) (lf 122887)) (node (lf 11363716799950764670996) (lf 918836583665713198) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 51133398294605) (lf 8855473100950141190230) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023641) (lf 8117261024846317568014) (lf 2023641) (lf 2023641))) (node (node (lf 11879587985) (lf 1026932874152804428) (lf 11879587985) (lf 11879587985)) (node (lf 1026932878649892996) (lf 963882476215304244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510223393) (lf 1022407285433204758) (lf 6510223393) (lf 6510223393)) (node (lf 3195173) (lf 747678906030800916) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998019837231116) (lf 1035951066443415557) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 121510062301325) (lf 1008926169741606966) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241481) (lf 124809334456380) (lf 15638241481) (lf 15638241481)) (node (lf 3490139) (lf 8560081966206000955414) (lf 3490139) (lf 3490139))) (node (node (lf 7046832169) (lf 1144008871808253996) (lf 7046832169) (lf 7046832169)) (node (lf 51133264076869) (lf 1080976068271833164) (lf 51133264076869) (lf 51133264076869)) (node (lf 2089199) (lf 7969714092754625363980) (lf 2089199) (lf 2089199)) (node (lf 918828890909671468) (lf 8191210140623480274976) (lf 918828890909671468) (lf 918828890909671468)))) (node (node (node (lf 598057) (lf 117656670355510) (lf 598057) (lf 598057)) (node (lf 1126004372998078634) (lf 1135019264605519918) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977997) (lf 9372081016405773746266) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389566557) (lf 747675607495917582) (lf 8389566557) (lf 8389566557))) (node (node (lf 10000416900) (lf 123154362794068) (lf 10000416900) (lf 10000416900)) (node (lf 5973286983) (lf 1135024762163740724) (lf 5973286983) (lf 5973286983)) (node (lf 827491) (lf 1022413883174158368) (lf 827491) (lf 827491)) (node (lf 3506485) (lf 1044916484390223892) (lf 3506485) (lf 3506485))) (node (node (lf 6375563279) (lf 1144039658134208517) (lf 6375563279) (lf 6375563279)) (node (lf 16040845521) (lf 1144052852273938486) (lf 16040845521) (lf 16040845521)) (node (lf 1958125) (lf 1022439174492110918) (lf 1958125) (lf 1958125)) (node (lf 3309929) (lf 720660606801412122) (lf 3309929) (lf 3309929))) (node (node (lf 90671650296583557193433100) (lf 9371864818334892130348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232641372183) (lf 8412724216084984234060) (lf 52232641372183) (lf 52232641372183)) (node (lf 974965) (lf 8117360102938608271372) (lf 974965) (lf 974965)) (node (lf 1035922481355735084) (lf 792723698397610020) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 11476885643) (lf 139646432886789) (lf 11476885643) (lf 11476885643)) (node (lf 34638576148527) (lf 1080987063388209198) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 9372081023002843512934) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443678910) (lf 8191345238716696985614) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 483355) (lf 981902375571374166) (lf 483355) (lf 483355)) (node (lf 15638077641) (lf 1080990361923141684) (lf 15638077641) (lf 15638077641)) (node (lf 134705812644005) (lf 1130507971080994852) (lf 134705812644005) (lf 134705812644005)) (node (lf 3342661) (lf 5903651740395191353366) (lf 3342661) (lf 3342661))) (node (node (lf 11476967587) (lf 1144046255808168048) (lf 11476967587) (lf 11476967587)) (node (lf 12396716473473078722576) (lf 1144016568389894202) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194661) (lf 5903624713299868942348) (lf 7584194661) (lf 7584194661)) (node (lf 3252619) (lf 855768595756974106) (lf 3252619) (lf 3252619))) (node (node (lf 1062946280693858444) (lf 8855419034664868462636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 1080981565829988436) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023603) (lf 8117504218126684389388) (lf 2023603) (lf 2023603)) (node (lf 117656804573230) (lf 8117423167627042734118) (lf 117656804573230) (lf 117656804573230))))) (node (node (node (node (lf 1597587) (lf 112155286732805) (lf 999903577189630012) (lf 1597587)) (node (lf 3959857203) (lf 125351036878894) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 1135039055815114836) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800631) (lf 7969669057857863204878) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 1144016568994218042) (lf 3288473613) (lf 3288473613)) (node (lf 14161600707) (lf 138546787041332) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 675621314609987604) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 720657308266528788) (lf 3195157) (lf 3195157))) (node (node (lf 2214764557) (lf 1026940570868416602) (lf 2214764557) (lf 2214764557)) (node (lf 51132458639373) (lf 1135019264605519926) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454243941) (lf 1022431476434206768) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408215) (lf 8191075027137100775446) (lf 3408215) (lf 3408215))) (node (node (lf 56628540203047) (lf 1080958476085526572) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839167571) (lf 9371972912422530613306) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 693631312455745548) (lf 1957999) (lf 1957999)) (node (lf 9060384773) (lf 8191147090228696973344) (lf 9060384773) (lf 9060384773)))) (node (node (node (lf 1171591) (lf 138547391594548) (lf 8560280146579838173246) (lf 1171591)) (node (lf 11437512784544503578646) (lf 1008908577555300398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 9372081014206750490710) (lf 6241869901) (lf 6241869901)) (node (lf 1908953) (lf 720654009731645454) (lf 1908953) (lf 1908953))) (node (node (lf 10134659219) (lf 1080976068271767557) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821732469624815622) (lf 1080976068271767604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 1022425977131155478) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440941) (lf 7010555462912068419604) (lf 3440941) (lf 3440941))) (node (node (lf 4228128795) (lf 1080987064931844192) (lf 4228128795) (lf 4228128795)) (node (lf 8707854109071898132676) (lf 1144034160575987766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893027) (lf 1130512370872401982) (lf 893027) (lf 893027)) (node (lf 3514795) (lf 999881586957058070) (lf 3514795) (lf 3514795))) (node (node (lf 3959808043) (lf 8264979109117012951084) (lf 3959808043) (lf 3959808043)) (node (lf 64327135043605) (lf 8265105227498765598796) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 6125057699778824273932) (lf 7584161873) (lf 7584161873)) (node (lf 963864887183458348) (lf 7969930276531855818784) (lf 963864887183458348) (lf 963864887183458348)))) (node (node (node (lf 1646727) (lf 123154362794038) (lf 1646727) (lf 1646727)) (node (lf 9224227823600260169882) (lf 131948912214062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520908) (lf 9298194964217533874272) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054703836) (lf 8117360104038119899150) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237015) (lf 126452763508820) (lf 1237015) (lf 1237015)) (node (lf 7047028805) (lf 1035947767908483124) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 1022424878290599968) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 8191210134026410508308) (lf 3473719) (lf 3473719))) (node (node (lf 6375858199) (lf 1080990363332509798) (lf 6375858199) (lf 6375858199)) (node (lf 16040845511) (lf 8265060181606887161914) (lf 16040845511) (lf 16040845511)) (node (lf 1941675) (lf 1022439175700070488) (lf 1941675) (lf 1941675)) (node (lf 3457387) (lf 7674566195271317061658) (lf 3457387) (lf 3457387))) (node (node (lf 90673421238057828838834188) (lf 1026915279752036396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122610110881991) (lf 9371954907919625748556) (lf 122610110881991) (lf 122610110881991)) (node (lf 974899) (lf 882782497342455820) (lf 974899) (lf 974899)) (node (lf 1144008872278605868) (lf 8117423166527531106340) (lf 1144008872278605868) (lf 1144008872278605868)))) (node (node (node (lf 5167521805) (lf 102263507550266) (lf 5167521805) (lf 5167521805)) (node (lf 69823216705583) (lf 1135032458745249838) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357932669026390) (lf 1022405085738827788) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 8523849841) (lf 6124994653782087483412) (lf 8523849841) (lf 8523849841))) (node (node (lf 120409073868947) (lf 1026938371710943318) (lf 120409073868947) (lf 120409073868947)) (node (lf 6107537483) (lf 1144052852273938484) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229092) (lf 1022431475628900388) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260743) (lf 693636810013884438) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 94561490026540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16174948557) (lf 9298122885732774887482) (lf 16174948557) (lf 16174948557)) (node (lf 8389501029) (lf 7231790286609372577804) (lf 8389501029) (lf 8389501029)) (node (lf 3375485) (lf 999883785980313626) (lf 3375485) (lf 3375485))) (node (node (lf 34637770711055) (lf 9298167914032467279916) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709622509769) (lf 1026940568519524436) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859763) (lf 5534689832924518449166) (lf 1859763) (lf 1859763)) (node (lf 123154362794030) (lf 891809487940714544) (lf 123154362794030) (lf 123154362794030)))))) (node (node (node (node (node (lf 1138821) (lf 131950321729582) (lf 1044931877553012784) (lf 1138821)) (node (lf 62125695688749) (lf 9371972904725949218860) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 1026943867054456916) (lf 1794139) (lf 1794139)) (node (lf 8389566549) (lf 7010429358823966933006) (lf 8389566549) (lf 8389566549))) (node (node (lf 918813498284261508) (lf 1008908580172857402) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8523341871) (lf 1135039055815114798) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 1130511268005314572) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 8191029990041315360788) (lf 3416479) (lf 3416479))) (node (node (lf 119859250946186) (lf 1080981567239487574) (lf 119859250946186) (lf 119859250946186)) (node (lf 1663171) (lf 1035930175722176566) (lf 1663171) (lf 1663171)) (node (lf 57731273252903) (lf 1022421580158320678) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539277) (lf 8117261029244364079126) (lf 3539277) (lf 3539277))) (node (node (lf 55528894341157) (lf 1080958476085477420) (lf 55528894341157) (lf 55528894341157)) (node (lf 15101206673) (lf 8855419042361449857082) (lf 15101206673) (lf 15101206673)) (node (lf 7315497005) (lf 8559955859918876213260) (lf 7315497005) (lf 7315497005)) (node (lf 3506557) (lf 8117459189826991996954) (lf 3506557) (lf 3506557)))) (node (node (node (lf 172037) (lf 119855693643828) (lf 972891874627551292) (lf 172037)) (node (lf 33538661834789) (lf 112155286749230) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224362949183415074970) (lf 8855419057754612645974) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023655) (lf 6125012664882062114830) (lf 2023655) (lf 2023655))) (node (node (lf 9731956877) (lf 963882479503720524) (lf 9731956877) (lf 9731956877)) (node (lf 97926681115941660810297348) (lf 1008908577555300404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321753) (lf 137998641889300) (lf 6510321753) (lf 6510321753)) (node (lf 3490077) (lf 8117288049742616723476) (lf 3490077) (lf 3490077))) (node (node (lf 6241624097) (lf 1135026961791287386) (lf 6241624097) (lf 6241624097)) (node (lf 100344827939109294114897932) (lf 131948912214070) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257893) (lf 124807723647036) (lf 15638257893) (lf 15638257893)) (node (lf 3227993) (lf 7231871356900223533078) (lf 3227993) (lf 3227993))) (node (node (lf 15436406918) (lf 94563637575724) (lf 15436406918) (lf 15436406918)) (node (lf 14698602707) (lf 9372026955618059157562) (lf 14698602707) (lf 14698602707)) (node (lf 7449927727) (lf 8191048000041778364428) (lf 7449927727) (lf 7449927727)) (node (lf 94566925893676) (lf 972865486348320800) (lf 94566925893676) (lf 94566925893676)))) (node (node (node (lf 204805) (lf 139647037456436) (lf 8560280156475442823248) (lf 204805)) (node (lf 94905178124558541550665770) (lf 1144016568389681198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057741) (lf 8855464095949909688410) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007707) (lf 7969714093854136991758) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 1144026464598868044) (lf 12013723795) (lf 12013723795)) (node (lf 14430036163) (lf 125351037141044) (lf 14430036163) (lf 14430036163)) (node (lf 123709890896033) (lf 1022405086678351898) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457327) (lf 8560081965106489327636) (lf 3457327) (lf 3457327))) (node (node (lf 4228128783) (lf 1035953267547095140) (lf 4228128783) (lf 4228128783)) (node (lf 8707854109071898083468) (lf 1080989262411497526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007727) (lf 1022431477776384068) (lf 1007727) (lf 1007727)) (node (lf 3506533) (lf 8560226081394077073430) (lf 3506533) (lf 3506533))) (node (node (lf 837764100167843978) (lf 9371783753541599313964) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974726246480931749908) (lf 9371909871923351961676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132506789224625) (lf 7010510422517748121612) (lf 132506789224625) (lf 132506789224625)) (node (lf 981879285827190828) (lf 8191345248612301635616) (lf 981879285827190828) (lf 981879285827190828)))) (node (node (node (lf 9597722763) (lf 126452897726518) (lf 9597722763) (lf 9597722763)) (node (lf 68723570860077) (lf 1080981565829988398) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295948) (lf 8855473108646722584676) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523800687) (lf 999877188910546958) (lf 8523800687) (lf 8523800687))) (node (node (lf 117657878806662) (lf 138547391594580) (lf 117657878806662) (lf 117657878806662)) (node (lf 14027399367) (lf 1035951066443415604) (lf 14027399367) (lf 14027399367)) (node (lf 57731139018789) (lf 999887084851019808) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 7969930269934786052116) (lf 3473723) (lf 3473723))) (node (node (lf 270361) (lf 1144040758115811430) (lf 270361) (lf 270361)) (node (lf 1071978771065159822) (lf 9371864826031473524794) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1859787) (lf 5903597691702104670220) (lf 1859787) (lf 1859787)) (node (lf 3539313) (lf 8191093043734633545754) (lf 3539313) (lf 3539313))) (node (node (lf 130304007577741) (lf 8412679162496524402732) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571270) (lf 8855473095452583051340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056437) (lf 1044912086343712780) (lf 2056437) (lf 2056437)) (node (lf 102263641554990) (lf 792724797909237798) (lf 102263641554990) (lf 102263641554990))))) (node (node (node (node (lf 1204359) (lf 138547525812270) (lf 8560280138883256778800) (lf 1204359)) (node (lf 11879686289) (lf 9372026947921477763116) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357895706) (lf 1144037459110920276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7852433461) (lf 5903633721598635327502) (lf 7852433461) (lf 7852433461))) (node (node (lf 79174434898054) (lf 1035930177937129530) (lf 79174434898054) (lf 79174434898054)) (node (lf 1564833) (lf 112155286749236) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 124804099702798) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 7010456383720266088468) (lf 3383707) (lf 3383707))) (node (node (lf 6241394715) (lf 1135024762902249558) (lf 6241394715) (lf 6241394715)) (node (lf 14698504331) (lf 112155823800374) (lf 14698504331) (lf 14698504331)) (node (lf 135805324288167) (lf 1130524463889874982) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342673) (lf 720658407778156566) (lf 3342673) (lf 3342673))) (node (node (lf 94569074278532) (lf 918828887084269612) (lf 94569074278532) (lf 94569074278532)) (node (lf 132506252353741) (lf 8486511182484352008250) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177901) (lf 675616913946230796) (lf 16175177901) (lf 16175177901)) (node (lf 3408255) (lf 8117540254620284813338) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1220741) (lf 125353251864628) (lf 990910671452045372) (lf 1220741)) (node (lf 11363716799950764785684) (lf 131948911968302) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53332555817037) (lf 9298167937122211463254) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577781975) (lf 7231817309306648477710) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 1008918475643289676) (lf 10805715085) (lf 10805715085)) (node (lf 8412634141899923931268) (lf 1135009369000722484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288977) (lf 1022435872601735188) (lf 6510288977) (lf 6510288977)) (node (lf 3490079) (lf 6493992585651732906004) (lf 3490079) (lf 3490079))) (node (node (lf 6241624077) (lf 1144034161180262490) (lf 6241624077) (lf 6241624077)) (node (lf 121510062301381) (lf 1080981565829988406) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257865) (lf 124808529051708) (lf 15638257865) (lf 15638257865)) (node (lf 3391835) (lf 7674638250666331865110) (lf 3391835) (lf 3391835))) (node (node (lf 7046766631) (lf 1026915279751790636) (lf 7046766631) (lf 7046766631)) (node (lf 14698569875) (lf 1008918473160163404) (lf 14698569875) (lf 14698569875)) (node (lf 1974511) (lf 7010483400919983849484) (lf 1974511) (lf 1974511)) (node (lf 837764097616855084) (lf 7674701306558673305632) (lf 837764097616855084) (lf 837764097616855084)))) (node (node (node (lf 335889) (lf 112159246352438) (lf 335889) (lf 335889)) (node (lf 94905178124557991190806554) (lf 1008918473160097838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241820749) (lf 9298194960918998990938) (lf 6241820749) (lf 6241820749)) (node (lf 2056411) (lf 6125057700878335901710) (lf 2056411) (lf 2056411))) (node (node (lf 5704458261) (lf 119855693643860) (lf 5704458261) (lf 5704458261)) (node (lf 1646665) (lf 1008923970718318644) (lf 1646665) (lf 1646665)) (node (lf 1013431976714698912) (lf 1044959918455324698) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375413) (lf 972858889278554132) (lf 3375413) (lf 3375413))) (node (node (lf 4228079639) (lf 1135032458745249797) (lf 4228079639) (lf 4228079639)) (node (lf 14966988999) (lf 1144040757645852726) (lf 14966988999) (lf 14966988999)) (node (lf 811051) (lf 1022431477910601798) (lf 811051) (lf 811051)) (node (lf 3424615) (lf 8560289131788860375062) (lf 3424615) (lf 3424615))) (node (node (lf 26941055082509) (lf 8265060173910305767468) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 8855419052257054507084) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919390896) (lf 7010555458514021908492) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 1026915282100977708) (lf 7010510435711887654948) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 10403045515) (lf 138546787041285) (lf 10403045515) (lf 10403045515)) (node (lf 8389107765) (lf 1135026961187029038) (lf 8389107765) (lf 8389107765)) (node (lf 6510338139) (lf 9372081021903331885156) (lf 6510338139) (lf 6510338139)) (node (lf 115457101795695841518534718) (lf 8117459183229922230286) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972893717) (lf 139646433132551) (lf 5972893717) (lf 5972893717)) (node (lf 14564270277) (lf 1080989262411497524) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076771388835266596) (lf 1022413883442593828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 8191327227616722354196) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1135039056553410672) (lf 2617548835) (lf 2617548835)) (node (lf 62128917192781) (lf 1035930175722389562) (lf 62128917192781) (lf 62128917192781)) (node (lf 1663147) (lf 8117206980551277395980) (lf 1663147) (lf 1663147)) (node (lf 3473779) (lf 7674638252865355120666) (lf 3473779) (lf 3473779))) (node (node (lf 8707655931444491223180) (lf 8265123224305089069100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061472918) (lf 981902372551442516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 8191210129628363997196) (lf 2056439) (lf 2056439)) (node (lf 8926167086) (lf 990883183661121574) (lf 8926167086) (lf 8926167086))))) (node (node (node (node (lf 1335435) (lf 8925921332) (lf 936853181466918972) (lf 1335435)) (node (lf 131953275011216) (lf 5637570606) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610379350171) (lf 1080990361923141716) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023543) (lf 7231799294908138962958) (lf 2023543) (lf 2023543))) (node (node (lf 3288473615) (lf 1135009369605242938) (lf 3288473615) (lf 3288473615)) (node (lf 1597507) (lf 123151745204276) (lf 1597507) (lf 1597507)) (node (lf 6510338141) (lf 1130512367651176462) (lf 6510338141) (lf 6510338141)) (node (lf 3260681) (lf 8117261028144852451348) (lf 3260681) (lf 3260681))) (node (node (lf 4093861901) (lf 1008926172358901850) (lf 4093861901) (lf 4093861901)) (node (lf 42336231399437) (lf 1026932871938015286) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 138000520937520) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 7674566193072293806102) (lf 3473749) (lf 3473749))) (node (node (lf 125355869642884) (lf 1008900880973856812) (lf 125355869642884) (lf 125355869642884)) (node (lf 132506252353681) (lf 8486529196882861523002) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980484301) (lf 5903651734897633214476) (lf 16980484301) (lf 16980484301)) (node (lf 3539327) (lf 792721499374354464) (lf 3539327) (lf 3539327)))) (node (node (node (lf 188423) (lf 126452897726516) (lf 1044957166320730172) (lf 188423)) (node (lf 34638307680295) (lf 102260219002926) (lf 34638307680295) (lf 34638307680295)) (node (lf 68725718605909) (lf 9371981935014948159574) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443580633) (lf 8191048001141289992206) (lf 16443580633) (lf 16443580633))) (node (node (lf 14027071633) (lf 1035940071326973957) (lf 14027071633) (lf 14027071633)) (node (lf 1630279) (lf 981896874993221684) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 124804636573718) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 7010510426915794632724) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020239884300) (lf 1035951068523839584) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 130306155323533) (lf 1026940568519524406) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145161) (lf 127558583386172) (lf 16175145161) (lf 16175145161)) (node (lf 3539291) (lf 855766396733718550) (lf 3539291) (lf 3539291))) (node (node (lf 1400875) (lf 7527109346167288709164) (lf 1400875) (lf 1400875)) (node (lf 51133264076821) (lf 1135019264605585484) (lf 51133264076821) (lf 51133264076821)) (node (lf 1974385) (lf 8117288045344570212364) (lf 1974385) (lf 1974385)) (node (lf 918828891043889196) (lf 8560145022098342395936) (lf 918828891043889196) (lf 918828891043889196)))) (node (node (node (lf 79791760605869320014184452) (lf 119855693643830) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1126004372998078618) (lf 1144026463994478638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218715) (lf 8855464099248444571744) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566525) (lf 8117315068041846112270) (lf 8389566525) (lf 8389566525))) (node (node (lf 10000416900) (lf 125351037140997) (lf 10000416900) (lf 10000416900)) (node (lf 7047028807) (lf 1144031961552699444) (lf 7047028807) (lf 7047028807)) (node (lf 843875) (lf 124805307662368) (lf 843875) (lf 843875)) (node (lf 3522869) (lf 7231979442191768993812) (lf 3522869) (lf 3522869))) (node (node (lf 6375858203) (lf 1144039658604183652) (lf 6375858203) (lf 6375858203)) (node (lf 14966988943) (lf 918836584202731578) (lf 14966988943) (lf 14966988943)) (node (lf 1941731) (lf 1022435876628267088) (lf 1941731) (lf 1941731)) (node (lf 3359083) (lf 7010483408616565243930) (lf 3359083) (lf 3359083))) (node (node (lf 90673421238059478307651620) (lf 963864884029325356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151174) (lf 8486511192379956658252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958547) (lf 8191147079233580695564) (lf 958547) (lf 958547)) (node (lf 1080958477495304236) (lf 8191147092427720228900) (lf 1080958477495304236) (lf 1080958477495304236)))) (node (node (node (lf 13624369291) (lf 139646903238710) (lf 13624369291) (lf 13624369291)) (node (lf 4228341815) (lf 1135030259721961518) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 9372081028500401651824) (lf 6376087639) (lf 6376087639)) (node (lf 1148555360443547838) (lf 8560289127390813863950) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 745499) (lf 1008923973201428566) (lf 745499) (lf 745499)) (node (lf 15638143177) (lf 1144040757645852724) (lf 15638143177) (lf 15638143177)) (node (lf 128108474179749) (lf 1022424878559035428) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162439) (lf 6051225692985136201750) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 1144052852273938437) (lf 12013838499) (lf 12013838499)) (node (lf 101553901350691461164236816) (lf 8265105217603160948794) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389533805) (lf 6493920523659648335884) (lf 8389533805) (lf 8389533805)) (node (lf 3449251) (lf 936833390257602586) (lf 3449251) (lf 3449251))) (node (node (lf 34637904994343) (lf 9371927868729675431980) (lf 34637904994343) (lf 34637904994343)) (node (lf 103971162662587912732344344) (lf 1135024762163740756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056419) (lf 8560226075896518934540) (lf 2056419) (lf 2056419)) (node (lf 119855693643822) (lf 7674728331454972461094) (lf 119855693643822) (lf 119855693643822))))) (node (node (node (node (lf 1597603) (lf 112159112134708) (lf 1044939574134423612) (lf 1597603)) (node (lf 3959873587) (lf 131948911951918) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1144046255204073556) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798679) (lf 8117243010447808053262) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 112155823800325) (lf 5435957261) (lf 5435957261)) (node (lf 8338874188302428700867) (lf 139646432886836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 1022401787740766228) (lf 6510338129) (lf 6510338129)) (node (lf 3162391) (lf 7010483405318030360596) (lf 3162391) (lf 3162391))) (node (node (lf 4093911061) (lf 1035947767908483077) (lf 4093911061) (lf 4093911061)) (node (lf 100344827939109294114947140) (lf 1144026463994478646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243913) (lf 1022435874480783408) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424599) (lf 8560009908611962896406) (lf 3424599) (lf 3424599))) (node (node (lf 88859811084653856798556166) (lf 1135001672419278892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 8855473085556978401338) (lf 6107603027) (lf 6107603027)) (node (lf 7584211047) (lf 7010456379322219577356) (lf 7584211047) (lf 7584211047)) (node (lf 119855827861509) (lf 8560081971703559094304) (lf 119855827861509) (lf 119855827861509)))) (node (node (node (lf 1237127) (lf 138547525812276) (lf 8191345268403510935620) (lf 1237127)) (node (lf 93696104730988573316399126) (lf 1026922976333217838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369947) (lf 8486511200076538052698) (lf 8389369947) (lf 8389369947)) (node (lf 135256306680024) (lf 7010483402019495477262) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10403094675) (lf 1135019264605519877) (lf 10403094675) (lf 10403094675)) (node (lf 12027736550504451858438) (lf 1144026463994478644) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 123710025179297) (lf 1022435872735952918) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 7231916391796985692180) (lf 3457325) (lf 3457325))) (node (node (lf 6375612443) (lf 1135030260326170720) (lf 6375612443) (lf 6375612443)) (node (lf 8117504253868195217548) (lf 1035951066443415606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007725) (lf 1022435875420307518) (lf 1007725) (lf 1007725)) (node (lf 3375461) (lf 7674701301061115166742) (lf 3375461) (lf 3375461))) (node (node (lf 12550774955) (lf 8412553061706957799468) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726248130400632900) (lf 8412679180088710447180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 6493992581253686394892) (lf 7584161841) (lf 7584161841)) (node (lf 963864887317676076) (lf 8117504229121800667168) (lf 963864887317676076) (lf 963864887317676076)))) (node (node (node (lf 1187973) (lf 125351036895237) (lf 1187973) (lf 1187973)) (node (lf 33539064504365) (lf 138546787287086) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160135155916) (lf 9371981940512506298464) (lf 123160135155916) (lf 123160135155916)) (node (lf 139105000128748) (lf 8191147080333092323342) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 5838921751) (lf 131948912214021) (lf 5838921751) (lf 5838921751)) (node (lf 5973352521) (lf 1080983764853276724) (lf 5973352521) (lf 5973352521)) (node (lf 1859747) (lf 1022425977802244128) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 8560145015501272629268) (lf 3522871) (lf 3522871))) (node (node (lf 6375858191) (lf 1135033558256893957) (lf 6375858191) (lf 6375858191)) (node (lf 14966907023) (lf 8412634134196832010298) (lf 14966907023) (lf 14966907023)) (node (lf 1958115) (lf 1022439175968505948) (lf 1958115) (lf 1958115)) (node (lf 3539307) (lf 7969714100451206758426) (lf 3539307) (lf 3539307))) (node (node (lf 90673421238059478307602444) (lf 1080958476085788716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122610110881943) (lf 8486529206778466173004) (lf 122610110881943) (lf 122610110881943)) (node (lf 811059) (lf 936825693676208140) (lf 811059) (lf 811059)) (node (lf 1144008872412823596) (lf 7969876235535350530084) (lf 1144008872412823596) (lf 1144008872412823596)))) (node (node (node (lf 5167751181) (lf 102263641767994) (lf 5167751181) (lf 5167751181)) (node (lf 8523341883) (lf 1144039658134208558) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195735) (lf 792710506875322380) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523849825) (lf 675621311992741908) (lf 8523849825) (lf 8523849825))) (node (node (lf 120409073868939) (lf 1035945568885194757) (lf 120409073868939) (lf 120409073868939)) (node (lf 1679563) (lf 918836583665713206) (lf 1679563) (lf 1679563)) (node (lf 8707908163813707907236) (lf 1022435873675477028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375437) (lf 7010456384819777716246) (lf 3375437) (lf 3375437))) (node (node (lf 1351717) (lf 94561624244268) (lf 1351717) (lf 1351717)) (node (lf 14027432081) (lf 9371909862027747311674) (lf 14027432081) (lf 14027432081)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645)) (node (lf 3391869) (lf 7674701303260138422298) (lf 3391869) (lf 3391869))) (node (node (lf 91277957943850287122169894) (lf 9371954890327439704108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101272279) (lf 1035947767908483156) (lf 15101272279) (lf 15101272279)) (node (lf 1728691) (lf 5682263785514463297550) (lf 1728691) (lf 1728691)) (node (lf 125353251864622) (lf 936845484885508144) (lf 125353251864622) (lf 125353251864622)))))))
set_option maxRecDepth 524288 in
private def p31208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226a2f3c0b90bce17bc31f864d0bee15843288065217a0044021851504220a344a48837123a219c32c8879113a09d440a46598cb2194433f866d15e2343c261888704ce1f2a578c043007a326c2838d53192e130c5784c9b807a358464d84bd15e307f43fe48679a8634242838d3c906f223c4b4883710ce1f540c3826304f23f624a9c19d1a11069644585f70ac2179c0d285310b96172427d84fd017200cc0328011129308440c7491d9a7234142838d2c834b0694445c5ef0ac2179c29b85c910630bcc31f41a5834a458432686511062455c10a9159051a256413e8d249063085441841a58ada158432885cf0b9614ac31e8953034a20c405981f11116457c554488b84c62bc2418c83100ca2224131882e9063222c1318830834b34cc48e81a51a0a329c4a48863033a2002653cd3300ca431c0198ca71a520ee446c491d8c9a02dc1cb8cd9123a12cc62c495392a2254c8ae5163816e01928b0c95112a64522578c26915e1457e13689be923b19fc8af491b923a246c032515f926224cc8aec38900c9456e21d80fb2159456640087ff2291455e4458889229145565ce8b4904ea29fa8a9c0570316454635a8692a29f41bc36c469780ae1a5c394514da29a1a52393c727229b1dd4385495992ae25640324c13886a304a083c64f0ca204160828106a2970ffc1f54105802a04128a4c21500c9451e12591410825451632785b5061219ec2f98420860b088c1108304a287191c10f80fb20f610348a0c6eb0dde1cda89fc64d0c5616c433a51298c4644a238fc7770e3d445e88b8674a27b02e403250a78c9203e421e90a6a2771bbc37551398dba44de3b28750a1bf154c86f86e6a1bb192413c90dca26b192410f8277048d44ce1658512a26342643be512f874a11ac205512d8c9203ec237840ea257159c2fd8426a253037c11f51278b16197a892c07f05460c92891cedb023e3eca890c37d06c9447e17f833ca1f30bc403250558ca2414412d90550442088c87c511d8d2e015a828c6510ade070c0e29050a2370e941ec468f8d1e1aea88cc58d0b910fbe32885ad07dd445e2fa8254a22b1d742a951138b5a19ca888c58f0612441a87bc4570cc217ac210477f8ca217fc110822321ee10a2211c651084617fc12e46878d0e1dfa185c30b0e3d1cb63c6872ca21f16a485150958ca203fc18790950ca2071407f825aa21b018c0b650c18b5e4302885c0c501cd44261fa83d887df0a2433c43e987de17cc1f451078b5e15c2185c7770f210c1e18583070041143626b850ca20b0bfc87851038c5a19ca880cdef0252407287fc4db09be068a87ec68f0eae154a831c65b0aa61df43c68756a0af418c85147358e6a415c851468b8d161cd287dc7810e5d43e618790f7861a0082182c3050602008284bd0970e5d43d600e8102a1d343a43c850f389ba137c01047038eca1c0a834c45b20d143c62cd90c0a1df0e7c21a840aa1db136430a859109f943ae04683648d9313642ca90c08d1b1a3436446c58d8a43a63bb874ea1cf06e410381fea1cb15942aa81eca1c715942b08254a0c341842a950d58cde43540ff50e18aa61ccc86fc7650eb9437610f8246a1b706f410f824ea023170c2de9010a1b31cb43c6877ca1af1d9436350d58d8e1d943c950d380820682868c99d134219f44cf46978ec21a5a867c03102e6064a866c3a70845432e06180c10c01432601780daa18f00bc032419182e60642862c5930b1a14e21adc35b21860b341a7829b0679430e17282e70679430632881bf0ae142fe2d982ff0ae142f60208064a17704040818253083e15c285cc3030ae142de02182eb00c942d629381929f8316fc2e18fc081ab02fc06a50b3810a021c2cd81ec810b00b404246b58ef61ad20d2c041034942c614782931ff106960d2800b00c9069e02081a68def1de437b50af87160192371c6e30f021aaa856c6432152103c124872d0bb242ae347877d0cb542a632186e10dd21a3c345877d0e6a103420785d70a82196a853c24d0bc21042344c18704d61a22852c64b0b22185432f50a38c8a1874142866ea143427c32d877d0d1e1b843b482470a9e178a84fc53d0a86178c123909d8eda1ddc37240d9817a036283ac64f090241d284dc64504fe41fc838866e8d13113c151860b00fe135427787430d121af4380906d0aa20c9284cc78d0dc1425e343878ea12b17fc214504fa09e10a2849c2c7004142468098ddb0636405a847c651037e0962836c58720d942362cc81f0a0cf1354306858120cd422e06883c2a113165c22f50878e5a0e7c151868f0e220efa842c4d909f5420e3278303084d42063279064a0d3165c3314be798e611cc33f8c7117ce1a3c3c59068a0ff191413f80f504ca06ec12550698c8a41a45a58a810c3a16a43374c6784d6061c0688eb097cf192c308865f0b22319c26a85991412165c5f385730e7e305c1518af5030e182c277507d85de18fa83dc0fb049d41e606f8160a0ef193c1d3848b20eb0c2421050738c9e0e9c2458309085141c63c7906f8f021b8a836c07f03b941ae10e8246a0d30a1c5405067830e13ba832c309074e10a2831c5530f1e41863c08758a0bf191c1cf84370815417614d82e50c260ac282dc64701f6092a82cc78d0f15415e3458794a0ab109c2ff825aa0a701fc0995051884e413e1d683af0041) (ReplayFast.packedGroup 6 0xcc100805f0012001c1398289011e038c87587570c3a1e2c480826d0fc220d42d481b9033a41947908e4f1b7a056c0e890d4a0cb06e42d481cd03a643546c6815b1ad1240613787a68f1700cc100800b00b200c4016906b0342179c14490eb04e6190c48087ff105e1f344a381b9043606743c58855a0ca23623c5c5a90c3a1e143c1877d0eca1ddc3c686c70db61e2c1018855047d41962c286090c86196c33f842b089a24c475988b4920300cc100800b00b200c4016906b0342179c14490eb0c3a002407182730afa181483289010fc220d42d4819d1f9a45443b287852297452c41151518372135401680330d8e1d440ff850b039e139c6e4514b8c86196c40d842b089a3acc40f49018c3a09cc018821b030e3f348a888050b52452c31491591201452e30284d50c86455c3c687690f16178c337839b08d211ec2398901229624da8a8c21b0c3a09cc01885a5033a454431487f322b3037c79151518c0a135432191570f1a1da43c585e30cde0e6c234847b22a1455e367822ca2a311cc3f9914b0ff54536302857d09aa190c39f86cf0efa13bc11983bb0cb5419630e82730bce1e943d387d3033a32d442bc8570f7532d610d878319171ddc36d823a90af18142be86430cb620fc215844d1d661ed23abc031005a41ac14490eb00120164071800700be023c3218861102e1f8c3d588650afa18142d4826d0372061c30c85af04e600c47e887570f1a32d4645878b10ab056c337475789aa09cc7e8878d0eae1e2c2a9866f05f611a423d84790ae2215442b825320c943ae02c800b034200c4409884312ae21dc3ee896704da42f60c3909d833a3f322f3c4db0bcd41ae10881bf03dd418e31286409fa3135439f86bb09d6075c7dbc51b040a172a76fc6d30d7f1d9435f4eb3805a00cc1c783469d5b04446634df19ea63a6c0888daa9ac316bc1c283689aa7112c42d4d43837a41aa2f3c52b0c4e179a699c3450fd134b62d78d05870a173a67cc52b0b56172a676c3a508ea103265cd01f09ce404a656cedf1be204747db49498ed636b40888f548ed7042408e8d9c8d8715f426a86090c8600b4019889b0d86204c0de821d048e0bec370878d0e7e1df4274865b08560c541a288c48d87226c40981bd043a091c2d390de8767037c48641a38d8614ac4b0851b006608044a884d5005e01640058031101a068c2d3894910e218840ce8ced1fa23ab4285874d0f021dac295896110e21884019820112a2135441e860d0436178c1d988e6992319240de8275048d1d1611687450eca1b4a643c7430eee1af24a4c83d006608044a8802d0062061c3ec891d842207d246ec50b1936091a467c5650b9d22e686b86e6911742742f14759890a13423a7c5af070a1722361c83d11ce00cc1008951005e00c406886c31d660a8c46085af06fa1722361c83d030e1f6410885ee8c8316b433a45ef805a00c42e5856503dd179e2d585148ac318a41ff863e84031364309853109f506962f7802d0062179c0d2856d0402171c0f7837d0a561354327864d0c8219442b0857f0d86249c4bc889712c21f6417e81bb0b4a154c3ae87650e660e1417e893f08da43bc47346c38afe146c26a864f0c9a190432886050d861d622b5c7650e89158646288c10cfe0e1445742018bde00b401985e70a56146c0d284d50c9e1934320856b0ac219442e78341040215f430282110e9e1d6241fc7dd0cfe1f2240dc8430cfe20a23acc87d0f76228447688dd119e099c0dd85a505fa10ec831474f8c0a193c32686410ca21b0c46288b910f61ed445587e90c32099c21b839f04fa428410f884c8d8718142be802f005a00c401984d50c820a8c22684e9190e32b467c87430eee1e0c32d81d304561e9a100c20509aa249c4bc889712c2230430c85a5042215fc17e87d9101a06ec13e85530eb61d643bb87810e9e1b0c40d8201056e43aa40dc5a50a111a563ba869500ad1fd61ba914d00ad17be2f789490ac224742e747b180ae45440c447a98e861ddc3c1469f8ef21a7a2fcc7810ed6178a2f7c1a5107e179c270888b0ada19442e3863d07120194008819303da17bc2fc87b104da206a2fcc26304ce1ea22f7c5f9007e17bc02183ed008200f46998c911a0a345c6968cb903f20f4c3fa469d8ef61a7269ec263137934e64d08263138d34262188d089a5325a433f89389a1f2fec2268bc89a1310ec21b8bae99e733cc6848bdb086a3032684c42d085e2eda679cc4317a211046014953872e019241fc56112a6173c0d284e1111615b441f8cf300ca00440c981ec99e715842e7856d016607c241fc4e1032e457432888990fb620fc12f818719e533d611e879119b31ddc36d4ca78c1a1db63bb876d0bc5254e2f3888b12a52bc630c85a506ce0d9423482b70cde43a428449538a562bc4328828d2292069c44c8963101e21cc13e8952993744dc3734af18c9a2bc264bc0ab216d2bc64bd9148929315ac2b08658923b222c8a44867816a019232cc03d00860d922f3c1a5111617dc2f785610ca2172c2e480b90bce196403290bd0086226428a8963042220fc48e825f0fb519663288897042220f4433825f0fb1179e32885e7006208441468867106e196440c87af030e33d2433c031006634e467984e71a5119663288659106e1f941418848906f099c13187a68cb3193432887dd04ce)) (q (ReplayFast.packedGroup 6 0x35a071c03f01c513f626c84fc8a031364280451789b6145a28ac4db0a29144e26d8512831f00c40c741978062065a0c9c031032506560188194855f00cc15742ad80660ab2159c03305650ac601982b0856b00cc15a42558ca2095212bc65104ad0966328825884b7194412d44ff89b213fa281c4d90a05198e32586628cbf192c32f465d8c96197249bc643126d08062c482009e43193c8954f13808243fa759c03320b9394623b8e4f81f642a482d4685850e11ec43e40058d0a0012039c0df14cd01c6047807100e615c2720c41702090a7616684dd053a18026decd8b1cf6044477a43a987520eac0104d059a0a3e942578fa69a0b12d42599026996b17a42f8863e92cf184c298863e92af16040c381d6926f191c3228c54920318a42d784db0a5644ca46ec04307d121f62d386190cdd07be26f8569032607ba43bd04d1fca139c81f44fb8c2641f427d48579092134a42ac2e905de0a7a424c40300c91b6e36d8bb708722f4241ac109023a3692402c5af05fe0d9a3c5c78b024204946c2478b9de204746fd475d8806134c20b84d08eaf3904789814d1eb11d467b08f1b029a3922370c00d001e040a36dc44f087a300a363c5af0d870df42e745ef8b5e0e242e7450b8f561e9413a87ae8347135c2d386211c9d06863e987ab0f4a1ebc26b85a70c4206740de88dc80b306940d187571b7a1b1c83180591032210c40d81a10f4e142c3be878d0dc241fa285c033040220bc302857d229506860168031042207bc2b28d0480b30694363906303461d5c6de86430066080428580590ffe22244ab827d10a901660d181a50eae36f4363850b20c6016400581870bde068436187e5102609e472846c3906a06e42f381870b0a182432180311f9e06744b3888d0cfe437449b86e110fa42aa2f7c1a503461d5c6de86c70a16061c83185ef0fca204c13f8e508bdf069483185ef0db609f443b45ef830e068c6de8e508a17418c3ab86430066080436187ff11121f344ab82110bde09f42d48cf90a36350c4a386e709ae18643b287510a16067443046c38c12418c3ab8643005a0164005803109aa15f4361821b0342179c3c587a50fca204c40282110bde07bc13c85a50a3606dc2b282470b9e1b84373867f0f1a1d943fd873f0efa1d741c784e90cb6154c18a87e88f171d5c3c5883584ea0a0c44d478b80b2002c0d085e70eae00b40188cb48d871f8c3ab86c304f6418c36dc28711351b0e2be84d50c12418c3ab8643005a00c401986c310ae16a410885ef03de146c0db856f0db6350c37086e70f1a1d9439f877d0eba13a432d8553062a10ac1a2884c8db71d5c42446c7834606943ab8dbd0c8600cc1008059001609cc3c581a10bce1b6c3f0882f103220d426a81bd043e1b1c12346db80b2002c0d281a30eae36f43c581a10bce09cc321803304021b6c48087ff1112251c0dc8d4309ae1b1e0ce86210b4e1b9c3b286c70ea216bc0ff8fb70a1534ce28d85ca9203068c0d287571b7a1e2c36d821b04e6190c0c38d3312021f92699c1a503461d5c6de878b0db6061c00585850c1201640d082730c8606e46998d430dc21e342d78fd09a67061c2f381a31b7a00c484e888c8db7016400581a10bce09cc3ab86430066080436d87ff11121f344a38d430422135c0ce86210b4e1b9c2f787650a361d4428546db8436182413987570c8600b401880330afa1b6c3d287e5042207bc0db856f048e1b843c6877d0cb610ac2298d328db7016400581a10bce09cc3ab802d00621b6c65ac6c310ae08442f781ef0a3615942e783850b52187426a8643196a350c373867f0eca24dc3a88e4f833a142a65ac67f11091b6e02c800b0342179c3ab8625222612242be821b0c1209cc3218cb51a861b84372878d0eee1df436d865b1c9e1f4c0ce912909221ef2727c42b005a00c4019821103de15bc1a2844b08a622ba65ac57d0c1209cc321888d110a06743108cb50896196a6dec02d0062247441b881904da1eba6a9c6e10f1a455a42acd430dc21e343be8854920306ec12386e10f1a45343f7487d8372061c26a86090b0a190c2158eb310fa08746a186e10f1a1cfc35d914d09de077418e88a090fb21ec226887c8d1f1a3c370478b8eae1e2a42bc643006608043d287af0f9a350c370878d0efa215a3c5c81704e6190c01982010c12212443087e31a8615f4370878d0efa196c229842b0f16354a361c0330402255c3ee82110bde33e428d86c312cd1d5e02c800b0342179c018802d20d600cc100875720c624046de8e4f04da1f844218835050606747e781d31b8d393e01780310f4a1f743d387d3050606747e7822b1d6d36f602c800b034200b401880331b7a393c30e8f210fc220bc41a85a903720a0c26a819d1fe23f3c6e384e7039e142c362c6c503fd3c8602c800b03423c843ff8947050606747f54f21830e0a14728c0311fb1393e01888131086255c4b38187033a0a047e74dbd8c8600bc01687a50fba1e9c3e687d305061874304857d033a371c75b8cb50256196a480c031005a41ac02c800b0342017c0038861102e21dc3f187ab0afa061c2d481b904da24040eb808f050e3f3c0fc8e50920309b40c386050afa135432186bd0d821ddc37787430f121d7c277865b0aa619fc215831510b61e2e759884c8eaf016400581a10bce00c4016906b0c86) (ReplayFast.packedGroup 6 0x198420b825b22b1463e322827f043a19bc8c1c5f90f1d14fe244853ea2ff1a2c3b4453f96961244597861f168211a42478b390a7e2d443088b27228f0e941fa90eba14a197c5a385970c162c6c84ec2a321fd422e037808e9fc743ec8c74fdfa1163f7c84e8fe31fbe18a41ff90eb16a611e459c83a72102436c1f5508b9fc63f7c5a591a7165e468c5a9908b16a2451c8458b5110da21ac8cf917323062c9c3c7917f1635422e436886b00ca467c54d838722e6182426784d10f2210ac1f98715164e0e7484551a79fc63f7c436886b07fe4696032919f230b0e1c2684fe39682452c7ef9185165e468c5a9867f16a2184454d865f0b2216645a389b1032e2c9c202818707ea3f8a8d1cfdf20f546168a58fdf20f62d4c33f8b510c222a6c8c28b392343197c8ab85910b322c6c5a389b10d122c9a8c2ca9b0c2218a48c2519f82d601928cec3a507e60f5c593871d233743ec82f5069a1f641a28ccc71f0e613f7e5a58fdf090a2cbc30f846909ae21b44358065153605ac2448b5309020e1c59c91730f1e43ec8cb8b510c2245b28cbc78f21f60e94322919720d6134a8cbc3f3164e10dc30487910f1e1c543b690fb0d0e0f0c20582290a82196a8cac6112327115c33051918cde0a1c517518f81ee103a8c5d17d081d45be10e82489fbf2d045a5918b165e187c29f8b510c2210148b7849322ae197c54d85910b322d1c29c89b1032e061c58d8b27056a0fd48b88fdea2df1844312916ea31b032c1128017020114fe33f8b53145e123c2da8625167219d454d83a5086209cc14486091612439c10e82630a7d462e2348491091618a45a98b390cfe2d443088a9b230b197c2c885971636461429c863ea30b18441f9863d164e0e7c3079184a313061c285516fa2de18fa8c3c6990d9a082a84ed09d165d42ae2bf90aaa30b45c487fc43521fe1d2a8c1c37b08b6133a8c0c78f22ff43ec3a5517da1b2196a8bdd06922f31a2c3ca9172a2ef161432d51758f2245ce3428a2ea22719fc5a89161222545c615082a3168e1644842516fa14a14e28b6c0f7074a104c3b282fd08562c6c8b5c5970cb945a60628100a2cf0dec17f8360a2cb18943395161885e0bf43b1505382d2414a8afc4e9077e457638c8746a2b3426c58451578b2e116432e515188d241ea8a1c1bd2285452e234847308e22d4c8758b2ea28f2ce43c0c3090f01451618484570841450e134865b2262092a899c5970cc544be1d2843b22570bf4205512788aa108288bc625222b16d42448672a2272c6c885c5970cbd440e1078064a1ff0efc87bc7150e6143be1d384290c020fc406580e2a1d718b483150e784e60a2458482630cb644c43b950dd8c5a124483150db818a038a86ac2fd081d083634c86cd04190eae1f483e70756038a866c47f074e1082859c60b21570a8c27450a78afa196a850c0b502d9427e0de824ea13b11ec5a9907b8c4a418a835c42b20d303dc3b243638ac60d8a832c29b0599418e2da8672800b0014348504f8c22197a3a5c2fd0e95142e30691568343142c0d04af18c8a2bc26a1c649228d33b632190a080e300f403841ef89b207ba4a9c39512a5247617e90a690fb09dc8a148358c9e413a3c6c02d216514fe29f909e89f7136427d47818c9e43da3bdc64d222d0d6e021835a8ef3192483d46858c8a1a123bbc64510f91dd609088348ed7047c3b547738c92350a3b8c58f12391dbe2c7906a8ecb191467647638c8e44ba3b0c5a321cd1d6e13a90da8e97191c87740db805a036a125c649049513a626a84e88a13135c284418b8052062a0c6c029031906260148188854b00ac15242a780560a9a070c03701c1034e01380d2833f00e40cf42a980560aa215dc03b05750af601d82bc857300ec15c42bf80760afa389c7810e251d063c087408e7b1e343ad471b8f1a1d2a386c78d0e351bf63b0870c8df71d8437e46ef8eea1bea36fc6ef0dbd1b5e37786d68d831bbc36046b18dde1ac2354c6ef0d511c8639e87208e331cf438c47058e7a1c12357c73d0d5d1a9e39e86a68eab1d9488a47438eca1d8a368c7770da11c563bb87148deb1ddc3a146ed8dda1bd2387c6ed0e1d1cee39d87548d9b1cec36646f38ef61bca002c77900091ade3bc86b68bc71dcc2f147698ee2178a3afc76f0bc51d6e3b485e28aa71d7c2a9469b8eb6154a02bc69b00ad1a6634c80568d271a4c02b46918d22015a375c6eb0dde1e5c337472f88f209fc07d82490bc2191412585510bba152c337878f0f021cbc20942478c92091a127c649049d09263248248849b1924126465b8c86196a337c6450cdd103e323840e8827191c209440b8c8e102a206c64708191046323841089d7135427544ed89aa13b2277c4d509dd1a262c3868890ab137442a505d8c9a418a320c64d0c8120161be88048d8f163436341a58c960692826c64b224d409e32691129fe3123c8a24fe58c9a440a7e8c03f22153f3e32590689f6f193c86640d5805e03520d4c04103510b3602182cc8cef193433b46758c9a19d233cc64d0cf119ce32686728cf7193433d44258c9e109212ec65104b910a632784288843193c21044278c9e109a330c64b0cc102260168088810f00b4043417d89be05f214fc4dd053d146626d851881b300bc06c40e7807e039a072c03f01c9023e01e808e811700b404540d7805e))) (q (q (ReplayFast.packedGroup 6 0x43ae10f8248a16742a41245069850209dc521503f9fbe2be41308ba49fbf09bc1348aac9e970e940de887c8ef715542ae877a9d6717942f690e30ce939ce739826f04d62832739caf904e22672673c0f504912ce67a581411ce52cbe13791aa964f1654281486d843a0932333c1bb049514fe0df825487af01ac04242298a7e3f7c8738b5304520f5c23d9191165d0f5e11485eb21d614fc7ef83d71672199c8a28b508ccf3f7c87582290bd614fc1eb8b3916962c6c2f290e716a6184c5a38b270afa11341518ce707e60ffc4368b2f0b3a199c8dc4ce78c262d1c59385eb16962c6c151844d0afa2a6c3018ce7165e0e748d64ce78c262d1c59385eb16962c6c1518a9b0bca0fac1f38eb301b203447724b4b8606449a436c613168e15f426a8a9b164e180c2f590eb0a7e3f7c8738b5307fe2cbc30d839d231d0f5e8d790e716a646448348b2e845314fc7ef90e716a608a423c847b16722cbc32790ee845308a45a890eb22d62c6c29f8fdf0c4e45ec1eb8b3908ae19742c88b47056a2c9c151844f207d0f5e2d98b270c4e45ac58d839f0e961ccc398856b0e3e42cc31f91710a260fcc1ff82b721fe2cbc2ea83d6845343ac29f8fdf10da21ac313917b234a14fc2d9886b10da3f7c8758627233a2ce459384db16962cbc1f980e52392472c58d844d0b060e7430390e716a6186c3138645238a46ec3c88b47236e0adc11485451986339c0a1866ea3970dec22a84cea393189c8bd919ea38b0e7438a871f077e465c1518b46a36f189c8db4b4b8c9e0e9c1ff860116960faa8cec53f21d63f7c8e38b2f164e439c5a9861b0b66189c8bd8645073e10dc8ce8b4709aa15f48e48b1b0e9646ec39983f30ad647128e4c86d10d60dec17f8361056e08a41f9919f09a108a630383d70e3a1c4c3438228a38f189c1ff82cb07554716313917b10da21ac31f90b3233e019458d839109a1470e3c391c18d4e04ca8dec2cb06c146462d985eb0bca0b2c289863707cd43be31790eea167149c859857f168d452e293863ea1d72d048a5853f1fbe439c5a9867f16a2192c31386110b6643ac59c915716362c9c22091bd21df0c2426d82cb21dd43ae29f8fdf21ce2d4c593867f16a218448a5839f085a442c58d82fd0e961ccc38190a50cbe43ac5a38573095e0a8c18f50e78c5616c43394fdf8a7e3f7c23490e716821224240848516a62ce459791af20d32c9c21b91c10c364644834878ea38316a451750e7a1ce46be3088b50a1cf19fc5a990e7227d444e307876c86170c2c1ec4fdf8a7e46bc5a89113091212042428b5316722cbc59386271fbd46fe31f851307e645b615b83d6a167146c29390b3168d3f7e234916d0e621c7c399856b0c360e948cb86610cbe2d1c25b8fdf228f146c31f5113968214fc8d78b510b6611a4593914716a6189c8858b1b0882444c24591bd965e186c1fa90a5168e46ee151857f2373182c1ce83bf0e2e1c442b5870d09d20f5c28d82b70a25444e234910b163614fc31385b31672124c3a582cb0e66144c2b5851b0a4e444c5a35147964e2d048d78b5108d212442478b2f228e2ce28dbc5270a2d46c6345840ca35f46bc234848116721214597848916a6186c593919d168e15f421b8607074a46c432d91b58efa1cb48d9c0f7081946c61378a9aa33b10dc3038627074a190c2938517232e18fc15b871d07e6467438986870a821534114c2290bf146be2348b410cfe2d4c89f8491091e0a241398b2f167228bc58483a5086203ec0de840d0e6e44ec134905aa3570344098518fa31e2c248d58b1b054611348d6c0d104de0f1c32d87190f0d46ae54d8b270606115421380fd01ae11448d4c0d104de3b42114c6070786196c1148a9aa32f189c293863f07e60f5c15b85178a26145c2aa90d302e613f2873c6030c22184c5938a9b16a22d1c221857d21ce28ba297c62b0a5e465a8a1c0f52285465e8cb863ea34f1c843b4516b88b645aa8cbc5b10c560ba417b8512a2f7100c297863ea2b3450439751139fbe197a840d0cb01ad3f7e30591589697031c071453f9fbe018c29f911316960e04184917b07fa2cbc23d919716a50ff684082c107fa436c1f451978b6a418c1b385f3211610a28bdd11316962c9c7ef83810a7e100c265845716a22a6c864826f01a23b4a5a5cfdf222614fc5a59197165e0e04201907b16a6132c215917b1671468e137865aa22714fc83d8b5322262d048a58fdf00c619fc5a8861122ae197c58d8599136205b4045816900fe36e2889cb390c8e2d0429f8fdf1696135c83d8b530b4a19fc5a886110cbe15cc2cb8599163626c417e9197165e444c39991a30ea9465e314840105820eaa8bcc2a50dda015a8bac5910c2a19728b9c2e905d618fa8acc5730b2e13a41518b1a89f714d427d453f969614fc5a984691fbe4564240848516722cbc8b98b510c2245e48b65173890a2cbc2408b39070211a4593843709ae169430c83a5153618248c78b090c8a45d43b6821922e62a6c3c7919721f60a3c3b280f304ad46862c982ab210945665a5853f16a618642d28fdf09ae2d0433f8b510c22456454d91a72342124a8d3c67f16a22a6c30886450802122c31f8b390a3614d432f8b470ae6165c2cc860d163626c417e818709d61cfc87e91a3837228ba8acc61116a611a42fa86290926197c2ae85991362) (ReplayFast.packedGroup 6 0x15bc0f6524786560cdc2b8524581de02ec1e980e0a48744dc3af5241819618020bbc177032513d627a8192a47f3a7c0948fa089ef13dc158523d80d2021a91dc06b0166021a87cc03321f148de1d383ea8e770e941ce8c028a471cec2915235874a0e74602522987520faa8d6c609235941961729064a37b05bc0c4510983ca0652039c073082e46f4215922908ae116411490a5246648d430e9237091648ec8848ac914ba277c6089225037209ac0c387930d7e41b2884c61d247a037c88491ef0e3e287c3c89224a47b2b4c619868913d148ee5e18bb5157a037c8f75239a21a101291bcc0b17b22ba462b868913f548d660f8beb15f631b43448a0ea46748240df85ed04b548a60398481245148c61ce873ca45f460c639522b8446096a914d22b245248bc6308c390c3608a454392250f221c7c06f9109183948be914922b00e6105c33f8c2d0c3608a453a828501be48943c8878f19b21a1c2158c0b243627ec0df825b043208f2915d1bd245248aa916c0af011548ae63182291876188c06f842b15f647bc60f5229891601ca913c5b30ae1422603481028e5f029c045407380e61cbc8de8c5321123004613839d0c36429462386450452489c600860b09aa1e443b6821b15bd422624290890e5d489e5369225850e488e2d4866ea443053471f521f8da208ba90ec0d1045d46f63bd91bca433086c8e751ef87ea0e74884860f01a247ba8dec289237a105c90c51bd80e646f28edc60723b5486e1389176a37b46f462851778c0e45da90cc25704b217d42b286749fbf15fc7ef521785fa0c9290ac0d1078d0ec606683b10032040a909c6110c7d48462b2825ca40b06f482d5147895e0c7a759c3f3228d01ce759920500e548262cc865ea40b10ac904845b240a4294399868b0e061e54908904f0ae6166411490a30a9216a45298a5d14f644944c352118e621c5460f8c6d17d60e7c30582a3078e483e0688afaa41b165c827520b8b6618bc1658512a413101c844d089209d481e0c3860d09d5481624291272365480e33f8b90a403098c3b94073880e01ca759ceb3045147fe31282730ce93ace203842b0e5e1dec759849123fe03ec893840ca3ff10ac5bd83a523653ace203872f0c8e1cdc89d8eb304ee087c07d875b0ef206ec4c391fd8b32413a759c73119b2101c397877b092216d45bd80df0c46189433a918f04e608f23bdc2891d661dec32f51fb8b6a19d28fcc27b037a1de28fbc543049947d62a1865aa3e703ec12651ed830e08b28f5c40708c147a607b91d7873e10327efc2a309dd01ce21582291fbe31440398ba504ee087c07d91ed18ee475c20785510a921de483890a2a3af087c13b91d6a3cf0bf4896407384523f7c39791dd18ee118462880f7085630740398464a38f425c2074fdf8e5e3f7c8de91c6a3b306748944307860e15c28e3cb87020a09a407a8f7ca37b3f7c3978229238e314c600846108ca181c30e864308562b7c10d91e904de0344368823302fe47643be9059214615142d282ff06f61db462691bd073a309a8ecc42b234647442b9857d13ea311c0df81f30c260ce428151c7a38e47641408a6ca3b30a2480e51c784de2b7a7efcfdf0452476414286650e5e0a2c8f34073873e01cc2064fdfa3b210ac11480f71fbe1a2c207840d0a8215241cf90a315921e3c34391a29fbf08a4215872f23b211843218795214616947ef91c723d501ce14287370d161ac43ca90a30b3a16a42d2837b05fe0d9c54091bd011a01cc0b150e38cee19e42fa90e2a37703ec8dd51e386f60bfc8dec5b3237947668f682290856476460f51e18c2646da8ecc39f15f6182432180f701a21034398868b0e2a478c3c383c30c4e47641f991e0a3e3153420551d18c1216148e851ef87861c4c38e51ed8e5e41ea8f3c0f7020a3e128efc58317b14776144914b8c4a19da835c0df05023d0a397c22923be479c3978c5118ee30e4835868b0f2a428c2d48a868e5f479c8ef893708c212dc114872f18a6309c2158adf043618248f491dd0c3a465c8a58627189947a63c18791234614ec85151978b4a473c3c890a28e5f477c8f3893704521cbc8f451838c26465a7efcaf52306305a397c42b23d603dc7ef918f21521cbc5bd8aad074a1d9430491d2a3d703dc2158465224e0bfc206868b0f0e1e54851853b0b3a16948d18af51592136c30390f11ce6196a8f4cc3b074a188c21580f7081a1cc4345878723b1479e2428460a297473c3b68c4d09aa452c62351a38c12468a7f1cfe30f1d4796854872ea2f706fc14a8255220617b48bd51d9a3b22bea8f1cafb18e6086c30491cea3c3175430e862115f631cc137865b0afa31b48a5c6132295477e2448460a3bb0e7460051db8b06196a8c7c21f231d476610d86090eda14f48d151d78e6e1a2c89d87950ef2152c851473581f621f4206854b0e6947563ca90a2a3070e7c30e821b0c1e474c20585490a9a460c85151d38c3a1cc4345876d0f2a151485150e98eee43a40d151398c4206740d1913904754746136865aa39f135c310876ca39b09bc57d51c9838a09628e2c51b0a2946ee13490b2a37306ec1339134a35f1cf43be51ab843e44a28d2d1a707b1467606f862322130e748845191a282103a8c7c21b155945c62b781f0a24f0e941cf8bf4a1ff037c31183f5223543be06f86232235)) (q (ReplayFast.packedGroup 6 0xee40c984e1054e1bc48dbc6f705710b46168869d1ff51a7e31e90008d3b007427b451181d200dc027801505ea0bc47ff8ffb0d66077c6e643a9829a396202ac41708c101460a28f96809f006c288932907523ff40278f2b00aa006c00e8d151a2e18f480083d300a213848db81a91fce06ac7ea84f71ff60a6434e8ebb07720a9c37886f70d3e0af40cd92448d3b18cc8654051809e3cac00d801d1a2a345c0c98fd503563f9c0d485050a1e432c75d9327053201541e982bd0df21a743798050a653006c31c8510a16b034c7cb43a980360ea4288d007035e1a621d4c009003618cc17586390c7a14447f381ab1faa42d40278f2b002a003c004801b003a345468b82cd07520fac300835f01964ca472c45118a2206a2994c14d1ed51a668698fe681a704749828dcc80a3015402880d307721a62993cffb264b0bc4158531d89ee3fea98cc2eb05994c560c7859503254c4e0888dcd015e458e19c808689f30534802835f1cb1013e05e8ebb018a3dac0278ffb263642c427c80a9262513e6007801b25f643e41729007036606bc7ea8fe7032606a427c91b686ef003c00482ed22c5013e68b8d15262a400405e8ebb00aa01441dc804f263a0fe2027d3251ffa4c647cb80bd1d76345c68a9315200203147b58055009e005400780090e521bf40888dcd015e0d6404390b705ce0c448038fff0b7a12bc1bb5325a6323e5c05e8ebb1a2e345498a9001077203147b5805500a2005414c931d07f21c943798111054a3734991c311264302bc043531f857a4c761e580e4a63704247cb5319817a3aec98bc0c502123daa98ac6350c764932989c1531cb14c46188831b010e3732987c14102763cac0628f6aa61b0ee41568ffaa6170a6c17282aca61318b4248867685a70b4c15c53078a6216242e5530582824c0e3668e58a603019c053808686630cc404352ff817a039a97ec0690f194bee004800f00c94be6003800d00c94bde2fc874d0a1945e601d829922f14bd6035806d0ae14bce1ef8fd089ef0bc427b4d0f8532141c15d42138b1e084a679c0a701090d6601680af00c90d361a683590ae11b6e36d8cf29a1316243a74cf399e6343c221844717591b6e6848cf286d31b6c228843f08a62eb20efc2cf00c61bc41b48311010d07560ea854303bd4bc625d816c87c70f8c064c0c901cd0636031840482df06ac0b7818c8df71bec88e800105711dae3b58d73021a35e2977c61503254bb62cc92eb8bd2197a972d2e50246043463d52e983da07cc05880868e8315a426c84df25b6021c058819303d913ae27587410e99333e69b810d199d4b6e2b492c303e5356696d8d4d05b235628dec22b23794b9e033808ea5cb332c0858c82a5c700c401681f2a5c30bbc15852df866a021a96ec02b005233da96dc2e105ba351a3d8c16f0f613296652811f021a327a652cca50212332a96ad2d51906047465252d5823e4b5296cc00d00b6021a96bc55f0ace0d8296ac12318f14aee17492baa5a7171c29c52d18b6e14e2967c7550dce0932966c4c70cb94b2e124813125931a9c37452c7a1321b3a6abc5f10bf60fb41a783ea99c3355c67052c58aa21042961c4d909be064a8afc57f0546457a960c46b074a1032109c2130b9d4afe25a8d46a57b136426e82b083df017c05980b903dd338667084af19c54aee26d84dd07ba0b326abc4b3096a355a95cc4d909b6017429c524ba496322408e8cb0a49704840928c78a2e702cc9254d5d9ab2170c69048318be217a417a88309aab17c42f49172998b35546ae83d319894ade2f4865ca56b1cdc89d82488d2f1a5c1fb52b38df61ca22cac59521094ac614d82b0a55f0c241b352ad82e6063a955c0b101094aa60fe8fe6a54f371411c8d8ea54b08840e18254a547434c28c52a19eca37040888eb0a53f166c0f94f239fb23f3411c8f22a4fb189493e529d816e02e414a4fdb9bca3f6c0e79004a53702c405c8340a53316341be83650d9a0d0a94bc0a921154a56181845508491dfe2ff877ea52715bc0e181c510694a461d28412a51f13440b580650a6e4a3614985d0a513254c2b1855b0b9e4a242e4528b8b5614ac2e452898a6e4522943c2190ed9174e8a485d18ba615542e852858b1a0e3c2e452838c224132940c1591c7949fe2ff8415083a414412e527d851219d293dc62d0ced49e616583f10a32038c00d90d2831706cc0c552778906452a3bfc429061e1dfa93ac3a707cd49ce2ca81f0a17f136c85f527188fe3eda937c47f169549b629285ab0b9149ae2d68fe48d7743f435d52698eaa1d7a933c48921cd49962b58732a4c713a418f92618e0a1d1a83ec2b505e241f292fc4830ce5436617882b48bab4364206423d8bb2175466c823ca4bb06ec123525b8c06197288fc37b223d41e61429078a4b31abc0b052578a3a13a262dcbe718b549560d1819d0ea61b7c11f525380b20192063c0c70192494631b86310c01493e85f82cca49b032406386008d9b019c053808e81a70ee405d80d2868f15542b1834086770d1c2ad833e865b0cec19685708d6f08840e1825a833f141c0cf46b3804a027c3484699830a0a9a1b4c3b905320a921b1c36306d1147e2d8867a84131a643668208831700e4014816f0a3e067c35b86b30d2214840c5524b866a0e628a9c5550ac60d0a28fc0290a3e14748a952498ab6) (ReplayFast.packedGroup 6 0x5448024001809a02f479580bf1ed600047fe815109f1000602680bd1e560b3c0288fff00360f4c0b78ffb05e2401c027800107ba02f479580eb059e014a027c04d00a23ffc0b78ffb05e2401c05e8f2b07a603ac1678063006e013c00a80950e461acc6e69163200612941fd416f817a3cac1e982cf053246dc01580bd1e5603ac029c037009e0dca028c04d017a3cac01b804f001e002402980b706ee40040328ffb01d60b3c17a82e70056401c7fe83d305320254378869100a20ed480180cf898e05b204ac01b0dee0aea028c015054a0c44043807d1b99013600a8ebb02de03147b582a7019e400402683b91ff60edc9899002809b0a9c04a816f018a3dac0289007019e4004171804d1d76009c027801500361444088811500c6373480193210d9a458c1888e591ff600d415442a782de03140efcf6b26363aea04ac16f1d76144404a82d11ffd02561538ffd02de03147b58051200e033c80082e31d76005400d82ed1ff60a640888dcd03be1bdc04a82bb865e0af204ac0cf20020a9c7fe8091079e40141ab8e59012a3e5c260816c854f05bc0628f6b1d7604442888dcd0d9a0b9c15d41f5882e117a0b7cf2b006e014480380cf20020b8c0268ebb004e013c00d82db1ffa0f4c0b78f97054e3fec0fa80910d220f7637b82bf065f141c34c42a7819e40041e98051200e0b8c0268ebb07720a649938fd509ce0a9c379872507f107d60289007019e4004171804d1d76013c00a801d03ea3ffc17683311b9a04ac80184c7065e4c341cc82af07f216dc27085230e5507d60289007019e40040268ebb006e0b8c013804f002a0f741db900322c6373404f911d0e5205b424a83fa82df401c80082e3002a0474090816f03ea373480182f900c6458a16dcf2b002a0b6c03182e705ca3ffc7fd931105a2033c8008ebb077200dc028900705c60134013804f00360aa634986f30552138427381931fa90f7601b802709e20f747cb44f1814613c21eec037004e0b4434b849502d90b4604f82d085b73cac01b8051200e033c80082e3009a3aec1ee83cb03ea0b6c7cb41f5804e013c00a801d02120474090816f1ed637348018fff09ee07d4278c4b10d2d0b6e7958ebb09e23dac088814d05b513c679584f31ff2056427844f384e642c21eecf2b006e014480380cf20020b8c0268ebb004e013c00a83dd0d2a1c2c2799005069e0d7c7ff8e59261e05340ac8f971ed63fe42879003025612946e6932306e1143e25d84171c820a2424944f3828a05440ad8f971ed613c694b8e5887bb02441ee900502a2056c7b5908b1cb10f761a7835f05773ffc04c8e5882df04740908dcd2006034e05992de819f3aec0678f9709e2034c75d40cf801e00240678f2b02de401425f910d00ca02a472c8159216105be0b78ffd019e3cac01b8051200e014c7ff82e1009a3aec013804f07aa0aec1778ffb05320ae437b83738d221acc168c09905b50aee007800900ca02a40ad8e5882df033c795800f00120ba403280a91cb205bc0ad900482df0ba41ee84bf0809033e75d80c51ed6033c0628f6b015e045480184c502d9013675d80e91e5603147b5804d019f04446e6405385e61bb2026cebb01de40040768f97009a014c0289007002a003c00d835905d20bbc1798ffd1ff63ffc99180cf0dee1c242de8372819f0a6468782bb1fce14140d440c7802a023a028c0511faa3aec68a8d17018e033c068869d22f23734088812b1ed6400c06280cd01963cac34f82d1006e009c027801b003a345468b83b9261a3fec19782b11ffe1384279809f05be180434986b502de3f9c28781a8a2f3005400780af010e42d480083b9076e3fec19c9002a16b0bdc1ac469d9f2e042408e8f6b1b9a03149828f2a83eb0ee498683391ff5031e75d80c70a223cac0fa90b489ef0244051923d066a3ffa0facebb018e14447958d151a2e13dc7b580cd01961a746e6812b20064bec0fa869fa4a240020fac0b71ffe02440748037004e013c00e82df095e1a5c1e583d107a640147fe84bb082e0b34147913f092507ae0f5855d03e91a76007835889ef003c08884f68a23003c0628f6b021204447cb84f786b23732063c063059e0bac17a82f705e23ff47ff90011ff603bc16880c71e550b4617b900105e23fec1758ffd05320bd47ff82cf07a6144437b82d2818f009c0278015018a3dac0888dcd0d9a021c72c831109ed014675d8027009e005400780511e5603147b582d10d3a3e5c34f80c7022204546e6900306b202bc3668087066a4c4c1758e5906223ffc7fd8ffd09ef02648bc40c7803a345468b84f71ff60ee406390008d3f03bc34f469d9d760144278d3171e550b6e9818dcc85a3014479582cf05a23ff434e8ffb05b60b648008fff07c24bec1c3840480a34c747fe82eb0d3a3fec27882d91ffe0d3c80280510ddb02dc97d44f18c7a4c747fe869d1ff60bac75d801b20024cac270818f0dda13c427083b905d603a401b8027009e005400e8d151a2e4cb415486f30e4a1a4c99481e3010e493c1e583f8a653373404f809326514cb601b804f002a0c440438dcd06363ffc1a78353200a396424d83d101261a5a376c3b901d200dc013804f001e024402b86ed055242d41ac80b71b9a0c6c7ff532b8036064a994cfff06a6396298ecebb003a0b4431e9001263a4c9e1e9801b0532)))) (q (q (q (ReplayFast.packedGroup 6 0x188c6765359a1321cb41cf80f926b1146602080430a3105f60bf817ca6d70bf41915369833a1d829b3c02700560f1a9a0c4d7268116e6151860b09aa0bf421a85790ad61c0c3aa90ab0b720c7a274c58109d14986930935ca6cb0efc9b1c7190ed14d861d38600a6bf11fc93a535d886a485a9adc0f304994d6620893578aa2092a9aac55104994d4e07c8f1ea6a33e8c08e8ecaa69f1aa4098534d9d764c3c6bc534ba1923b429a4c72d08214d1e3728411268b15343b6534382220f1a9a0c61f0ed94c8e2d8862b0a293f2e32487310e6e1db489d854f049d3c7e21a93229a8703ec6a14ebd886a0bf475e4e4d9f9639340ad8f1ea67f156c2b781f2a6530bfc994505b806200b40f546f7873e03ec21a82fd0dee416a99ec019003a040299dc37b26730bfc1a150b98b1a42e298dc43526351a7e26b869ea66f3e6c72e81411e61438603f858703b53af687093229b9f3af47b681111b9d4cd67688de3023a3ea278cce0102b639ea723cf1902b6391a999ce3d1e1e056c7d55331825204ac7d4532f9c923c6c0ad8fc689f34cbc27c8f3ca65f05140a08e66a65b39ec754815b1c01362e6dc8d6702b6362a995c1491c214ca61bd83668eff4a4c3bf825aa64f17cc214469f833a1a7a98dc60b05464c6c991c39f2639361e08f81231b0d4c7617e8410a5d34ba403481f2a6374994277530f8162022a986c5550ac60cf2982d305261a048498753179cca3ea40a08f3a8e1f1c3c7cb52cfa5324b3c15650f5803243d2989cf53022e36aa387cdcd02163daa02bc0570e1e0dc2988c1391f3513f627e850105ca0a6c2c982aca61f4c3408a8f52a61b3a2c0878e9aa60b3e6c76181091ee10dde0598376a607147463a52f7873e1042211c4230ade109296fc0e307e14b6e110919704b94b3e94c82f1031e13f2959c57b03b54ac6323839f0bf14a660c78502a4df16342d782ff100a0d8439287230681247617e85530eaa44ec399891ca32346ec31282730ce6092c2349190a4db1a2c207525d80d2022292bc21124ab163c2e746dd837a087c0ce823b03fe435c36e5253843e03ec1d2888b21d542be10285d0875b0eb4186842087230e44857524fa0de093a920c5af09020d9a90dc58f23df06fc0f651d3a32e1ada362c19d0d8a44728e5c649259d46f60dc8956a377189433a50c18b1e0c2486051b7874e49ba8d7c193253d465e00b801b0205462e17e843b23151aee10381b90d76076a8bcc07f04d637028b1cac305fa2aca275c5750a3a13ac88e514592ae1b043c4511d8a3a068a865c21d04c2339a861c21d04be497284ec4d725ed41e629b925295e3135c57846fb80761bea829c44523dd400632291d29ffb19148cb4ff18892414a14ec043053913c623d84f08e83155c3a04fd588f641e27c0c62124a9345e21f91ba8e6b11e439a4d0f8c1642720d7c1ab2379067e0d7819e80e711a40394cf38902472a1fec48107f907be2ab81ee9887155c96d4c198b1249b25b9c45124351d6e24091448e5719243ad472580ce33ca391c2e52561156617792bc8a3f18ac28f41a58ab20692384c17321a5064601881908def1ba434584108de7189481346f181f2103a359c6f1180e1acc4ed85850af63034605861520991ace3598c0d0aee302c10885830d8e2eba359c6b30de315d42c0857f1816276c5d786ed84221b1a36cd0970cdd1ace8528c068d3f17e436c823a812b0ab404a82b0893302cc04542b9879e126415c92b307ed0ae61e782b88d3b184c27e46998ab60d9a34bc0b106ed1a46055908a8a4715942b7836a8a2302dc0b6450f81660cd491e44f98292384a03bc62907e101d603b80750ae113de05b8398866302cc19844f38b5e0bfc2c68570847f087c11f914f048d1296055807087f3468c10d91ae867f184433042a985520cfc0f18bfb181a1294607842b05a20c0c1fc84f308410fe6181848b07f113ce18183a707f30fe415e44a588560b442478303084217cc831433f855211442278bdb094a10ac19f44f1a0f21ac43cb90a285770aec19e433f928244340b68359015202dc19f915306c90cfe19f83430b264ac2252c1e308a2113c621830317b50aa622282a887bb15d492b42a98896078c2158c0308922edc18182a905220f7461086810d8e30721eec27305122ca45b98a5f0c9203d410f875b0dca3364247842121ce0e9c60c91d917ed0dce130824885530f74610842b03c6300c2248bb706060dcc210848b05520fe62c685af06fa4a6419e829b21860b3493692b087bb10ac0f18ff118050ea6057837780d202121b9c1e3180610ac1d3923906e63fc46104373875a0ebc2248bb7060623a4473842b06e649fc21280ff254a00821b9c3a717ee11c432785fb0be617ac8408b7301ea09fc1b984a71f010dce1d7810100d210746f7812b1db9078e21981e2865f2fec2288c4285b716342e390f906790b462298451175d0af633e8c0a8577166c042833a85531a0460e42a78be617ac31f42a5830e3f520f1c43f087230320b7d11d0e520fea066c36320ca4c2c17f85b306cd02f606692408127024c6e640958b2613f2029c1e30ae1013692380868003013405f80bd1ed63cac00081391f2d014617480648003013400092fb017e3dac05e8f2b01520ea2027c6350c76432a000c0012002018c02680bd1e5602fc7b5816d097e) (ReplayFast.packedGroup 6 0x15f45b089c1172e0e3c10894398a621742935cb6f01a248245d08451170a041407b90c91d2d497e5b792091742181c32186250b5a1bcc935925f08d22de45838b850436188c82f542ba4122e8433e911717454fbe9048ba116de11442aa857323461df43969439173e19f45d18625285619cc5c2846927dd50e65b7858d0b12163c5b09439172d072e0e58324a41348345b090a524122e5aa24c625273148263088b6f241250e455554478b5a189427d51478e961ccc38182fd054615fc8a38d0ea86f11c4239943716f147a623791e8a88b16d41b0516980de45a2a21c36105d30ba416654418612123c210510d80de040227bd10d09ed50fe10893ae89f71624298930709f644f42e4543b88de05a407b943f0e6e1ac40b080df287550fe20683a5287550f617a8064a87743745bc54398d1227022fcc21b0c1e17e2a1bd0dd174505e60bc90d28eb70e9c3ad47b183561ec2a1ac0e501c618a492642d985fa161c03f832305b2485aa19d0ab05464982a17c2ff06fa0cf20e2c08924ba071412d517f8c8e45841d2917e85730b5415c53f1a3a209b40c393f10f05128622480f905fa50bc20784a10265485e21e9216a8531634a14543185fa1d52956d0ed255a1452998c11d26614b6e0e192daa173193c85c5241870a49022e6c5890b993f7e3058fde8a1b1864286523788fe48da9cac58d272942ae30590aaa40f160490343f98c120fe2931c2fd24c550be17e842f06451d162c09207030e1d12a16c26104ca26823c5c78b1f8e3aa40958db89917087c6458c90a857120c2aa855b24be17cc210538f837a437c648505f873e10dc8f8865b0a7a15043b6873120bd4c96315938ea50b0e3c1a1833b22a60c049929284a8530e3c2e742db8b1a172416d85cea84f0df41b051b98b0a46e2a12c25f14214e2e21c8c5489fb1c2427e516d8c56439c9c7846922d94b261cf839d185514962c8938a89ff149427f4ff181ea339c9648ff08d1f1a3c8364ce7843e09dc673542384ea288aa10c2772589324610f8c90a4d7121c935541f837a091a14dc29b055d50762d783648b9b16ac2e643078b5e0c1aa0dc11f1d090dce07c8372a8330c242408428a303460433754178b521b62a0ac63d0ba1504e23c8f7ca8231214265523b8b1e48eaa07c26504c2267291dc21103d643940f6923b24ad501e1089406a81b115c562540b81f24c7621e931ca23316bc88c51c1a3821ba2510c2611441502634781daa80f163c696540585160a52921c38f0ba114b626b92430345144e89b81a2858b14b431785ab058a144a9b2c4d505464d92a01ce9f024e3b228f1c48523c549ce0df9272a80309ac0dc820721c1450e2289142a7ff03dc78f52b3837a099403f8207048e1a3c95953fd80fe37729e8c58d05fe4f429fdc1bd27e526f64de8b8ca7d34fa432e53f981a2098411753f7873a1db29a3c21f049d4b1610f864701f63f2c9a392c4a64f123c184932727314fd62c785caa7e744c412351b984ce46e4898d1310cb54f6623b93d8a7e31b4411653ad886e2dcc07b93ad0ef94fbe07b9378a7db0a0453c53eba1f60e7c208854d2561400623c90010819487e0ce87fca437468c90f8782a10b084490d4517a10a4c2c28b5157860611648ab93e98bd61082645c19d19161b920e3c1c727cf006c080519981a21cf48cc53e5850a2c129f1c3a709164f6c83951f18f061df43b6872d23e14f8613a8a78a2330df488c4fb7874e10a49f08fb6993741bc34391f5048d1cae3958c9b03454f861818466a7bf1144134936ca7bb0e749a08790a58b4b1412751998d9e08ba88dc0df08ee03dc88d919908194f6e31782cb07e3436c1f853d984ee087c324839f01f63f2c209888b8aa2153444587789f9709dc10f80fb1f954f5e23c840ca4df0df49374c878aea081c9038c8712ad4c860349320a7ab0b9c1cc53d3832a319a4dec9bd0d122d729e8c5af06fa4e0c391833ca58f08740dd8187049a4b1c11950af80fe0a8c2c0856b0e061afc855832721c2146c1b690aea79f06549e6c18704d63ac283fc0f520fe4f2e9648134a79311e48c09224a78f1a2c3ca9224a78b1bf41b853c38b32198a9e0c76d277f1cc420553bd8b16198a9ddd0990e7d4d1607d864923f23f2c372934508254ee60a48e60a76f084414a53b58aca07c29d9c0d127631e0c38a83c2a75f163c0f8450d8b4a14329d6c72d23ad4eae9bd8782a75342648f9520584f64812176c2ed06c14e9e0799072a74b117c8ba52a3859618bc2d992a2a74717d433d53a188f6308a899c45922654e7e0ce850ca73b43ec8f845df8c9241bc2ef538386fa4e0c99c42eb85d60fa29cdc0ff01fa43ca9ccc48f20c53f962468fe48bbf177c2fc45cd8a4a173299cc58d06fa4ce29cbce6b1e8205047d9539586fa0bfc1a053938252365a9c8c73123ad4e3e2d88512a71b0bbc15a538b806600c428153898a36482a687c39f1a1d3e8e6d68fa506363e8a9c3c30306854e1638a83bea7071c941b253438efa1cb478f839f0f061c543c2870326864d729c0c5670c014db610f860726d94dfe171816ea6fb03e4208537b8c0e190c1ce93408bbf153c2ef8246884b0c24212536d873a4db291bc3ff0c5248da9bcc43723ad4bde21b92f6a6ef04446db537581a2210a9b9c47716fd4dc6503851d14154dbe3138512a6db)) (q (ReplayFast.packedGroup 6 0x418203dd15100f604cc0be83a105a611ec61c42d388d21e0416943a182fa11a463b8c3b08e21e04631417d874231dc308862912e225d41d3864f08d241cc07e80ff21e605f430043a1874e193c1d0907301fa03fc2398469127624f463090f30c2218a423e8600874311a418483a0852f03446bc413380f6454414b83fd026511f61d1804302f90e861d383a108510ff683983a181fa038c91b417d8442424c1d14133826611a4239893b127a41cc83b80fd01fe10ac8798ae904de302c06b80d10c520e8462d8229050a05f481082511d9105f6114821b04de182449e893b0bda2e7c30982b7058e315c010857d0386468c3c28783226e1b442868233033205f21d0d073074e4f6a14bd15100f604cc14b82d388f611cc6164297a2a201ec099847b00f6454414b80fd17ea114416980d723522b4a169d15100f60a5c07e84551786160c7e88bf508a203cc06b8ad32346034413787870d4e04c40a28e7e852f04cc234847b120e24243bf413388d225d44b8877f026630ec57d8c1f01aa034413782291fa2060606f8e7e826747340998c6320e603cc83b842b02d208a460f860715f6086c06881310d4a1b4490e4133a36e2fac0998c1f04522bec9b087830da209bc301821b243904ce8db8beb0b06114c24a83a7079625c44ba864f080e11a4184907308fa03cc07e80ff183e1ce487986070dde0e8414b82c7053e0a840c091cd0cb61e143c387030d4e0e8c29f8a0f00fe0c8409982d3029640521d1c5f525bd06061288180874325d44b890f3004208840c0c6290c0101f622a837b067501ee8a88ba7292a2e949019495174a45445d394970856115423d8b7b07fa41cc079903f08f62dec5b8860716c6160c44a889308d2196c3c386a7155a0344098816507fe13441c38064800b03449b087870d4e04d403d807d02621e0c38a87850ad6181c2c182a316c23f7c8d683c903660b8c0c083a1074603c40025497a2a22e9c83b9496a933166c88f5495a2a22e9ca4a949788f62deaa4ac75b22a22e9c2398b9089fb184c29384fca92709fc9129071213d0146021805087c70f8c2135357a03637b40948edaa383099403f91c10ccd1b8e371816086e708741b9466784ca199a811d0231da20ee481750ada6ae42b2a48c2ff06f60d92a47c289291b12248a548b98b4e22e28fbd1f723454666323839f0c1e4662a45c58504e2196aa44c27926d93b8e0688ee2a90f01fc6f25485890e19da8d5c2772355520e08e8ddaa393023c84591c8a90304ec736547f8b6a0daaa3ec54b0cdd4c763be872d263951ee1518ecaa7974f2c126547985ce0b32a3bc21d0c124fcaa3ac0df047d51ce84c8c90a703193c9c08428a8e31864337540b8be610743394c8b8c42322a889c39f222521b613080f910d94d0e1d2940a864f06f49a14321864e1504190536b8b0610ec9b5546f8f0a15ac903546d8b46068c0ce85bf03fd51ae2bf86050876196aa34c61b08f619ba45cc2751922067445c81fe9aa7087490082630c12354aa33c2210386097211ac60904d62dcc06887830da208d28e1d1c323a151967308fa102823cdaa31c461203551863969059081e10342a485db0cdd465e8cb8194a8bf183ca2ec0d10465516e06b80d524554d86229858323454c960348020a043193c9b044fd8c5616c499284fd0a290eee76783bb2041509e17f9426a8b311148f45457a1ba2fc2a2ac26908964fca8f9c0fb23e617842064413874a03ec209529384a64a4aa29c3030b1a495c2e7834100d64aaaa28c58d071e513e1818455067951360f092aaa15f06e4857544b8ade0cf2a1dc07f1b6336c408f8d7ca86f4d446ee54338afe01fca194bef88f211ec5f7542b8b5e0d829fec30924814fbe2cd833ca7b316842d48a5ca68709ec12550af889a2dcc8578784a4f3400c73281f91fdd49be21484bb084d072e2a881caa15f09c4857526b854615f490b93430cb6045c0948f1f21ee44ba830c1b920c1498613f824a9be701fc6f9525f87723b228fac62327b146961b284a50d8d450e2208ba3873a2e8a897c39f054610d41e350ff85464ff265cccb91fb13426376926e97470fd41df4ba1854649847ef4b9f8bd6179496f4b9788de43fa5c7c39d07ea2e16324821f01be188c8d24b7988ee44ba5b7c27b22852d8622690ab0f52196a583d06f0d0e47d41254aab861210a2520c5b324f12706013802b07911d962c6858f13a11b6623a86d90ec9223e9048ba107b22e7c33e8ba30d06445c5c7488d8a6234221ecd20917422aac5d1867f171e0f641c2888c87b329045b089c104220f62446d209174219fc5c7888d111e11a423d928f07fe2de21ecc88f111a0f649048ba115562e8c33f8b8f280a12ec26384c5251d29065558ba3160e18745204b61a4122e845b98b6e948329043be905924492aae31291150e26482423083d88e27123c37943d996de48245d086070c862d845c78443286e1a0c5cf8b07170a2de41ce83f501be188c1ec871d0e260efc1508201172e13542fc8aaa970b48245d08b61171e1a0c5cf867f174641741398b070c4a409c5b78443091a50ec5c24b6195564824446888f27de50ac5cf838516c2133c947816b080641e42e94b61a4122e845b7845128562e7c5b091a30efa4164137925f174611a4935847f16f2186c9128a4096c348245d085830b0a) (ReplayFast.packedGroup 6 0x3b4105c28f19b902466858039004e082c68d81ad03f232540718015011e024405480ad19ba351c07686930d730b7c6ac863d1a91082e001828d1a75000e139800304160a1c0cd420b8be2157c33a40039a161b2c43c8d1b035a000c6a380a50b86082a001cd0b10f2346c0d6855f04e61b2c2f884d909b619d40cd866d1a960d5c0018c951a9a025c17a819fa5a2082a001c2dd0d721be41a78d450a0e067c001931e90f30a4c40accdd023e349a0d5c4d909be06ac0d68cf71a36442440a8c84908f0f2c26d84dd07a20f546a482e91a8920560948d2687c30a4c66e42dd859e0b7416b83e11a89019e03392aa8cf709cc33d47b1853a351233dc67b0cda066a3aec5a10b4a28223a6c68316891d1607d846f086242ca36ec1bb27e5172e84c850a8743083c57e82691561083e1378261175107be69c8ba9284a2bf20cdc19b03de34dc1078293196633a2107c19b03de348469b8f131a22155c2b484db258634040f681cd141626d40ce898883df3c4c0cd855f0ad213642ab84db03de083c1d085cb18e62d4c0ce92c319d607b43a243a1841e07bc2b485fd09b608141468255074231cc5a98ba70c42169c13a86dc87431d342fe8569051a095410285e90aae197c0cd855f09b21724108821500b20bcc8a4895912f61f7ca4b8846841f07bc1078a890bd2155c32f874d0336157c2e4821500b20bcc40a8064841f07bc2ab819b0abe172c54441ef8b6e1d7466784df09b2064c2f485570cbe07bc2b485fd09b61ec4146825510f24b8c107896904c60e845ce496989be13640c9874d1e26136c6818683046e212462f48798bfa15a412a85e90aae197c0f785b7042e34e494e85bd1a5d1ec62b4855703da4b7c3d8826d1a291ec610392de8ebb136426d8a851512147453f474d833632d232cca3304ee291a16ec2dd05c635221e6c3cd181e114463243cd88961114610423790f225a40ce881483df136426d93028337066c96184d909b6196429c82f525724dc487c81ef0c7a15a42ab85e90cbe07b411b83cd1a2a34bc67885c30e8b31b476f8afa879b1364a3f8d3919fa33bc2e18c76846f17a42ab865f0ace15a42fe825504b60a3c3ae84d325fa4f6a0cdc65925724dc487c92c325ba136426d85391aaa0bd416781ef0c7a137c0d4851b0ad217f42ab85e9051a0a4c12a865f0e8a066c6838d03046e0f341378a8b04ea2ea21e6d423156108de5aa8a9f04c62c320cdc5e90aae197c2fe856904aa136426d803903362d245a78b55153e2c342ba8605043a098c6788d2b03560f320cdc5e90aae197c26c84db0e9a31a46378af3033615dc30482368e9b17a42ab865f0e9a18343028afc8e9b15d42f485570cbe1d340cd82368e9b17f42b4825509b631d457b888f04c6348c13a8a84846f00e4269842b0bd2155c32f85fd0ad209542cf819d0c422a2c11b85091a9e354467d8cdf1a561d3407880a3292e1a1c8d187b0846f06742fe856904aa08dc5238263144508de01c8d23046e0f323a2c5e90aae197c26c84db18e625cc6368b5315f6463c63b8ba70c1a098c2be8d031a56066c1e646598aae17a43a285c70cb2085467046598abe159c32c474583de155c69645c789b2136c17a92d283df18f426d84df035213642ab85e90e8a4b0c62f8cff05ea14e42e38cd503de323469f8d19096607e466d8d0d192507be26c8a7f102620540f78065016e3342646c4d909b60bd429c85c70c7a155c2f481fd03ee334c6468d0d816e00f4670c65f20f1335667f84d909b60bd429c85c72586137c0d485690bfa155c2f48ceb0cbe09540f6947f1a05317e2fe84d909b6317c62c8a79168a2bb40ce8d0719d609d40c38b950a7e27fa669ccd50966347a3a2c63d0a3615a426c85570bd20a3414792c30cbe07b46868cd318b22d145768c6513fe086c306826d0e89334e961828f0c7a136c26f81a909b234c46708cd319a20bd40ce8a7f102607ba698c4d9169218f42b48557051a0a3c9618a9f03da33440c389b49a1b136426d8c6918be2bdc505818719a1219e26c84db0a72219ca4a4cd39a1a12cc6694cffa58618f42b485fd09b2155c2f48ce10526197c12a81ed1a6251fc67e84af19fd34c669884af1a5d334667f84b319a107be5118815030e01940f78988a7771b040ee489da40e4eec8614847908e255c44e549b81624be697c80849d5b3ab464fc11d0216327aa3fcd3928fe2bf269ccd39292f09b41338ab09907320c693831b1a5d3ab67568ca0a92b157c2ab85ce87c3136c26e83e105994c0e9818c6ea5d7155c975547f98de061c5084ccf89b2136c579851d15ed32ce08f8ccf01aa32ca0b7c0f102dd0f366978d310c8612542698cd70856028c078865b02de1e0c1e69340a7b70d04232537189b2136c0318538a5bf136426d93709dbf061c5074957843a18340dd818712ae3b7c11642f785ee14e2907d20f183d321e0dc8c86a08b4b7c25a84b320894b7e7e184af1f7d484e1ff9212a4072bf40688c20a24315742b285ca841b03a410650f38896078c2228c028d33155434c509380be00bc01880611086256463388eca0c309ac41e4b619d7604847cb48958a6e019239cc37b06c51bbe01e80431ac116c6184947e8a1b16d417f836a88fb017420243fd8b5e010c01e82ff22410e8628e888e85a716c4315851882fb14ac9b741338b0a))) (q (q (ReplayFast.packedGroup 6 0xa92189c3190626416c3ec4313863220f42bc85a10c8a00b40188033040e4184a00807f0d8236fc63f8dd10d761d9c0c383130b8a254428d85008aa716ac2a9469f843e4aca2d5c5b700be47f410b45538d02154c82d85250d020c64017803319661e9c3e48fcf0aea18343dd87b501a2113c1518c8d1d7e115c2df85c324c61f0a2a9c525005e00c41038553126220a40c38eaf01a2234a2a9c525005a00cc7e785530b56061c41186f9103d16ae017802d105e236445a80d100fe35da2a9c02f005a00c46df8eaf00fe331445043198cfa0c621ecc02d006206fc94f431987b20c64470431584da160c26a831486331a7c2c183d90ca6191401987ef104616a4100805911b2163c26a87bb037209b418ac1870632419c18a91d10f0a1afc2d58754862b0c5418e93bb0aa50c6613685830e7e1d2437a90fd0d821e0c0ee831923a116ae18b81dc82fb16ac0be469f87b2194c47080590b1a22821ecc69f07b2194c02c858f006608043b788610f5632fc40b476f8ca601642c7858d0066080465d88b4800f017c003808f248113fe2c484fe8d3f21ac1ecc3d9100e16a4141869f0c3a1dbc3be9059213219bc03d920110711dbe1ec845116e61f5c385894b0afa468c41c43d98d3e19fc48382830ede0f6410f81bd0c0e194c02c85730b1e20dca0f93f3227611343c488aa87b3002c8698653005a00cc44282010bce0164a28888907b2163c43d82a3033a1ebc03f8dc88edf00b4018876f0cfe1a7c00590d30ca60024019820100b2163407187a90f9a251c49888b5105e48dc226821b11fa4eac8e847a98ca601642c6867f0d3e1874303864509aa1ea441388af103e09b491b821b030e2294918914c8f531a7c33f89070b5218743328645089a0a8c3de881b0f5220fa3dec2a3089a002c8698607006648dc639821b0f521ef43e9839d033a42749b283d31e4d31ce30390af0f4d241e32980330ff6080402c94510ffe163c3f482a30f4a11343d487e089ff00c401984fe9157194c02c8b73104f16342c787b48d3f194c02f803300c21a7c49188270402016448d858d0b1e22ac65f87c28d3f1874329869f04361f8441c80590b1a4f2440f469f873e187430386530c8a00cc34f87e1107216a41008059105e15cc2c6858f09aa207c3d382fd037249a234fc437073e18743038645120e474434f87d70e16252c26a857d07f11a7e21b91d1073e002c869861d0c0e194c32280590b1e1e943e982830d3d241e00590d30c3a19143c191f1239e31cc23a89470016241c951895c928f00cc10085e7128d334610d8c72999f10dc303858322fa1d2a662c0d1103d32fe151844d0f5132f606888388a03184c28045038c26140a65dc02f0062207c63387b499671f6429287cc8a0700c401985930a051c2e01880330e151ea68e887a920cd32be2c39124995732ac33e867f127532ae49f868112d9329e0cc85e6992b00cc4a8820112d91f4e3eb85e70fa532360178033191a324e1518ee2991b00bc01687cd00fe03446c14c858d0625e2639c4d5194d317e0c3917896a70e948d390ee969f07447eb4b499d4a36d40888f5e964f44b42a891f2950b160c8c54a0982aa053478e49739c96054470749699eae4884788487981f6211e95a840c902b3a9c9bb8f608f631494849472784d603e4963470b8c262c9a37cc2a300fe374236ecd791d3a042c74646cb9ebe0ee474446b98b0a1b72350c43d08a6249a34ac60b22bd19ee03f826b01a24d3230ac21d0c1e11342c1861480fb00b4019807c8c2b098c89882488a4b185429245f78b16115c331429b85ca0a6a2acc5c105c2461a296c1e107ad0cbe310852c83c743cc0f1832e8a0f095408243f799ca331c08d8cd687c333340848cb086e3356c0908cae835f0b7c1b8872707ed000e0d7800286a716f46ae42f18cfa2d0a16ec4d909b60e3c29c42d7873a0f1a0d7c559035d015e0778056857f056c660429d998a0a741e783d119790a766a883d5197d019e01f80c500cd082e6508ce5025631f20d7d2bd05e232d20d5c5f10bf6067e01f804307d903a6057816c81c30cd423340bb866a1262050c557256d000e00190c919550246054816c80cf137c26e802d2649000e40a8003016e0a3c69d816d0be2157c260867b1a95000e43c8d1b1e26342c013803900061ad403381ad014233740768d470122170c34a870b257e0dd2050c8791a363c4c685828f1a7607dc2af85691a8e17f42ab85e90b9e349c12a865f0b862a1c1348a4280cf351c26c84df014a026404f8d1b192a321488480671a4e33dc0e481ae80073c4c0138d0b0072000c65d80e90356067c34980a10176351a050cd0b000632ec0cf80a10df20bcc17382f51a9235146a683d30a0e0afa05dc0a501460f8468d40a19a16000c65d80e90356009c01c86a1033e1a4c2f885fd0bee136c2f480bb1a92355c14e8d450142491205dcd0b000632ec07481ab004e00e4350819f0d2602ec1e588471a9612f420240bb817603a407080a1847234ec14680a11a35067e65d8091033e18f46a682d71a8a0d3c1a98d4b02b632520cfc2cf0be217f42fb84db0bd2352416a8d570f61024635c8d468007000c69d8091051a346a048c0031a760244050c0a10415024668581ad0122000c69d80390d96009c0cf89690d25067e26c84db059e0b740cf8d4c92d3) (ReplayFast.packedGroup 6 0x41dc34d86a1086210b447446a191a2110c49446738ce616bc4ba89450d1e1a6e01e80430bae198a347c68312f519ce4a2803d00860d9417f8309118e24bc21789450bc7016c01e803f02da1b840b487508baf15542ad83648b9b17942f583ec80ef010c01f83a700ed172e0a381431c4116ae1bd916706c61b348a945798e9649948554513a5561732204d1190d8e0df42c682ff0b5e137426d800326320a841b2939525364b9a1f2c00522321b1c1be85af05fe201464b836087bf0f7c07242e381c603941f2924c84130014a1e418b835a00dc07582e303160822127c39f0c3a168413c92b10bc649a43c7913b0cde1024127450b8932021c0f392f4882b01a420b810287b33b74703815b1d010f26002939b20410f060fd81f91fe90ece72e8e5703ee39aa0ebc57b0372081c0eb431d84be30540c38b2b043a142ca398a60862f184428d851d0c7e189c90443158792175c1e0431383d608060f8817503250196002806480fb1624298869c80c3181c21b917d25ed017e0dd9409192100ce916930f052900c66cb802d9b1205046b2400b8c12002a011c2632402140c37385bf0a25002e13193fa801315bc1a04007840e46f2002c20100160024003803112f225c401987dd005a250c00291d111da113421b88c500fa24b2002c0070062204c002889b00460802019c0070062001444d8201001625c4003802d12860c4c46280330012001c9b089788067001c4098023801225e43be909904f64802002c007001600c44b8800912f2008c0028683128500b600480071909008e0038813040a081c82d87dc800b0024003803112f2204c100805f005a00cc0308005118a0dec17f83d906760d043ee842b0b2609b40dc91d1228a2562002c007006200244bc800b12e215dc32188130b4608040168033000a416c3ee826d0372344c7fd8dcd062e0c7487e877d23a10016003800b0062080402f8061042e1c2c4768959051a00240038979089a1e8c011908f01e609bc00240318062002440683b3222e1a0c3fd403187660c541028201001200b40188207082a07ac3ec44158b6a49f43129117237609cc83d939908d21a0c42d8885122a086c68b43b38b6a47fc31285b50cea002c88b893b0c4a00244b68201051221ac449918f2732098c3a28922862b08040058315063209cc1d98807051221ac449918f04c6140c4ae862b222a24ec3a2939912450ece18c827304020c5430485b50c4a445c1d9868321ba19cc9cc88f708d224541d2828910b6221410d862326890ece88b862504e61fec14490dd27321f8c3f287f30fee188c21883a525890c6631291fa862b16d48dd8009101a0804139828910e2225c10d862520f606f49cc90dd08d2249c48683a50ef2188c06f9345047a1b92100c00b1072002441e800710861a0c88b882880b3430c017c1870b95002e0048007005a00c40198771040201642aa858d0016210c41e87a7105e207c379927d0c0a205c40c84892372111c414400b801201642aa802d00621dc4003800b005e25e43ec927d04be225a017c007106e09b43d7927d0fb9002e00480590b1a00cc100802d00621dc400590d30bce00bc43887e30f56218442688650343190c0dc85a7062900be00590d30bce00cc100802d00621dc4004802f101a1f644a890bd12c100be10d800b21a6179c00480590aaa00cc100802d00621dc42db80070c8600bc3ee87a50fa61f3493e819d03423f342738fec805f002c869800900b215540198201000e017c016803100c200bc4ac89470ffe49f40ce88891b8a3f340e78502805f00c40c3802d1b8200bc7588609043604ac9f840098632184432f8597076618942aa86730aae1984325800900161dec1128601082a117a2a9c553095e12cc75145539dce12d47524525823a04246cd4503837a22e227fc60d23d90ece00387b123fa1f7218cc3190b161d3c1d98fcf000e445c46283190b16198c22b892d09fe182c28d90ab0e8e1c649ba912e89ff001c27f4319800e0c6427fd11711d90c661d98fcf000e017c88b8813118a25c48fe87dd042e081c18c43b38a4a001c02f8061222e256218cc02d00661be2152c6471239001e18c83b3054a32541d983190a06230447384ff0af21f64151800711ce230449f8441005a00cc2338df2800f0ecc18c850311820bf449382fb054a001c4b644ff86320ecc152896d005a00c427f87710fb113fe18c83b30a0623042a982a30afe0a944b684ff101a16a432281b90d361bd4833883c8af30ecc18c8031054a25b401687708aa70c6415283b3192913fe26a84d712a213fc4b0450386320ecc152896d005a00cc9ca43b3854a0ecc94191fd0fad0ece292802d00660ecc281894b272a22d2281c3b3005a00cc28188e1272a2282281c3b3005e00c42818839197a4f32281c1c9005a00cc9ca8cba8a0309940c3868f21850ece03f83b30a024a0c41c4501805a00c462f43b38a4a00bc01688d9105e03441358d78854b0c6434082a5101a1fec29291fd1f9e1ffc3d287e10fde1a243f442a58aa60c642db82a500be085c38589510a02230441e8cab005e0024019887111ce140c15180d101c63a0c91b83b28a072304350802f0066239c2328c928a03017c10b8cab062700b401880330b364cfc1bd8340854b0c6418988c10a062544016803103d61f64103883d20c2)) (q (ReplayFast.packedGroup 6 0x1b443e8882c808f18a49af4045871608cc27687990afe21843a387050d0a1bd43c187190e7e1c6c3028495004a00ac1a4832506421524022936110410116022804700960124015802713820f1c1fd85db0e521bf437d83750a3a14221a4c42b089a232446683ff0c52433423f92750692132a3ccc6050afe21843a3871909de214411991170c0a15fc43087470e3213bc39f905911d6169436bc47b21451a16012802b05fa10ec19244ef8056009c22682d689db1ecc43784ed0c162392276c57f005600a427787490dae1a1441d438b84661ecc1c584ed117d1a1601480270c1a1f42276c80b0d0a25ac2ba84ed0e7e1c6c88e886e8d0b06942c6838f1016445c4bb802b00060a1c17f86c7223216bc252851b15e10f1688b8976871708cc01580270afa1814430873f0e8e416438c87c10d0a1bb41c583f307fe0f141cd839d11e62d2c24184690f3d0e2e2be860510c21d1c38c86f50f061e74376873f0e364164119802b004e1e641c584cb08d21e6c8db84830f3e114416b479f8fe2244430c92248f371bb4228879a8f3b1bb421584550f37196c13788248f3313843cf879d04661e643d0911d0f351e7e1c784d302d60194009879f056251423e8c21b04611e76417839109a51a163e8857d10c21cfc37a878310061c6c82c82330fda1a1446f911d10a11a161c7843f119a46dc464879d0996120c34288ea8f3b1e7420188190d8d1f462be88610dea1e0c3e8480388561f468d188208ddb10dc37647c18afa218437a87830f811f0e134869a8f83227c22891a310391ee622888ea8f6746543d987b9214a24623dcc7b30f7218443e090a510591f063e090a511ad1f0617e8025005610d430786ed0e2e1c0c19285730cbd1ee67e790a511651ece8fe8fcf0f7215fc2c087b28f7346548fe802500521f4440187c10f861ee2401c7d1232a4a0c40188cd0d122092401c025005200ac90b87c30e02237c37a84ec8fa346547e7861111524a0c33088bd113e10ac276860b22ba1bb2276c0290056147427642338466257c3e8891f1006465449a480390062594119895f25061a044ad48038fa2512448f47d18fa210e446d47d19006215c3e8826b1065215e11991fd12bd200e40188db0c1e20ca401c025004e03dc09a86a50e2a236c376c39f26cd08ce46d86ed116e160c42d80290056009c30384510cb61e0c38a86d1078e178411988328ddb216c012802b004e1bb448f886711b6181c40186e50dd21c5435382d7026a4e9c47f48038dda247c42b895b0056000c43585850fa2200c860888f10b61a6a435c8db0c0e219c42b895b0b5e00ac00186ed123e42e40db885b004a00a4013865b0f0a1e0c3be86bf0e2a42640ee83c705ae1f442f088ff218241cc9ad888e90cf114446d46ed91b6216c42b895b0c0e10dc1cf93670e2a1e0c8bb86ed0fa121963038437073e4d9c38b8703004a00ac2c1935c90c300a4015860509dd216e137883290af1a0c33e8935222e2592002c00510cd2136002889480a300140284849800a4a4a421c005288d13ee00284fa8ba700142e94307800a0c1a3bfc0050efd0e460028390907f0014947483d800a4a2241cc00524fd20de0029228906b00148bd482f800a467a414c0052205209e002885690470014424481f800a254a182c0050609206e0029050903300148a44817800a4152409c0051069203600290b68043001401048098b521b62403c605214d1ffe977865e8ffb0014179913c835f03ac1e981ae8ff709bc8e147f78aca514a3f9c60b24d51fbe2388b8e8fd3190c82f46bb8b461aea3f2c64722251f8e14091d88e4f1834393450183761402005c21d00151f8613194768267190c09943a38bfe0e8a0e5c54303951b6630d86d88fbb18249f847d9885a451a3ebc45127151f4e3038b6e8f4f188c3d347a38b5e1e8a3e6c25f12ad0d4e1b6835285bb0bd416e47c98c1644ba3e1c57f174110f623b90ee85b310f416c47bd84ea322a3b3c60f0ecd1d1612f87448f7715fc98d462d8c5a52122d8c48f0b611d962c487648f6b192492947b184f64d1235dc57b0d750fe632183f88f5f01d485d47ab8b1a4a123d4c26520fd1e9e1d2911a8f4b191c8f847a385fe4e0a3bbc6471d791b162cf86c48c5f18bc520476f84ca3fc23b3c21d27f11d3e307921c8e8b183496346f988724d622dcc6470b7119ce22891ac8bc709ac55445d784d2339a2a7c5510a9e191c1cf9113277d146601e804306c6175c339851909260c241b285af0bc624f433f866312dd1a6e07a83268bc719cc28c8043007a0d8c249830906ca16cc2eb869b0bc61ff449c86f90e1719f44a046f991f21a143c9856b0df245d449946f98a3a0f74150833d116242ac46a469b808600f42eb85e324b6250430388d48bc71a0433945198a321a6c37c9077115a234422085e28df3146434d86f9085e10b445146f98a3241dc2f146a18276387a28cc69b20ee19cc01e80430bae0d8c234891711621be449e85af0a3210ec35045198a3224e417e87fd050e3f8c3bb46f9807a010c2eb867d0d41146631785188d371a6c021803d05fe0d942d983fd20ee19cc1b184690df21c2c492880918b6238c14387770f1e43ec8f4470b8d021be648b87fd12722354143839f0eee1e3c87d91b28d37010c01e85d720ee1a6c48b88d5086e1a8633189408d37) (q (ReplayFast.packedGroup 6 0x46048c989f08c5726bc1888a072506281433f89f9050a26bc9418a0513ba181c1888a070c3a266410d862b219211440688ca91db6486c8cc858313e211544e8462b93324a0c1378a04872b05ac032884d072a4a322efc9dd043e4a0c5028311140e18743e786070bbe11a43ce845113e2522467689e7073646dc41e899913a210a407986148bbf181c10f8311140e18743f489f10bbe1e3c16489848bbf181c10f8311140e18748378c9b0bbe43ac215844d073603cc84189d0862326143d08a010c560c449cc89f086231e8450086650f3e43744fc8407135e0a044f3877b137e03ec35683108f4326bc140907b033a43744f3848f13e21dec4df81bd043e1de48a791aa8d5b12b4356479fa4ce281a3cec47904d210fc07c91e48f37277421c839f0e6a26ba3bdc2890cca070c502877b222e27e23bdc68320ba280a356c0df08e20584356871f172e2772188c9e713e20e944c289f908e206f443e89ae838b147490341c3838a1dec8278a230ef607141888acb1f9e2afc8528af303862b8c2c58afb01ee1e6a188c77b038a0c449068abe8623070c188845f067d1e6e2d1857f09aa070c3bd81c515c61ddc0dc91fd13411e662d3939e838b42940e2471b837e423237dd02b1dd608ac7f044eb9d3e048c6bd41c589d647f40e1877b038a27dc602861122161a245e941c58df61dec8fe861122164a0c0e246fb89d6184432f855d0cc210ac88591fd03861deca2d91d3032a319c27fc39f13aa0bf406880f70f9243dc20844418c4e15ac86b920708824712275c6110cbe157488591fd2506070c3bd8c4b140e31b45f2864705fa3054a2d826b01a201fc65186bb14fd11060cc90d30ec209cc95243fb830e03dc1358f648387070c19f41c5977227842758a60838711043bd845903862ee48528c1523fa278453084eb209a17b40e283fa89d7307c1358c1528021af43688b2b043613fa0e1c4590ef6070c27590a517c913ae22080d10386116422b877b214a316494191fd0c22197c6368a070aba0dbc03f826b28b635e424c8ecc8387138422c845708821dec0cd864b01a21bec5ee91fd13aa13ac0e185ed0bea088484093ce8387275413584e10dfa070c0ca90c927991bf6a2d825b082e3b4a37dd1fd0546110434484e125061dec22b89ff0882034422c819b0c96283c1b786110df617d483e90811d963b8424c8d7d0246144475046fb8ef6115c4ff84410336192c308865f0aba096c4da84190c02185c31489ed08e2037c829444188821dec9418afa88831dec220919515d911068fe86fb0dfa11041b790a50ef62684579807f0546182c19087010dea1c540248ba315ee4f8c56b46fd8ef62b2a37dc77b22662afa275c1870c1a11a48ab81c9212a02243bd824107f6295c58f8471178e4f8c5f484eb250601ea1fdc18709c2072416ac19722f1013697a804c81d703ac16a83d307f5199e21986f08bf315242a293c08af3136430986008ab30abc23691b089df15e47598d0e881706d42ac42c984fa488a161c61d055e1a2c2368645085a0e7c20585490a9a19bc2fc878e855f11b43ca86810cfe0abc164866f0b520b0c54342c98d0219fc15784ef0c3a0cfc5a842c389de0cfa157c4ef0cce1c6c37d85e70a5605f42368495080e1994384807d14fa240416482c32232124c15786fd14a91bee37d871b8cce11b43ca85ab0b5219bc30e861b169a240459846fd885e21da37dc66708da1e542d58a828ddb087c3bc46678b1613bc33145dd81f2199a277c4ef0c22442c24a840708bd13b607c87950dd209242f084ec89df1774277867f165113be2ee846d0f2a1a042d584070c3a19bc2d484ee8d0b189c8df44ef8cfe125460e845d09de2a0a2eec7950bba4a0c852868108da413c2cb86850c3a19bc2d48a7b0fb2294a342cb1b0fb22d1a2eec49523d516ae2d2947089df14ac88c44ed908e092c2ee947c878b1b3c3b343ab8e4616aa1c5c58b0b910dd683283648693191ca18430186020a7a185c28920b909160128027279508ce03481008093182c1ee404584661ecc0248045078908c623d80df06161b5a022c2330f660124022894f0462242c2d28619107621bc10d828501be33d436b42318b4a20ec43782310f22428c23483248463086c01480270da208c430788e48093011402482330692445c4aa8613048a1584488424590ea0dd431084d711d60e74122437584362102122c6070c861cf4367824486930d2488b89548693445c28d8233102223ac3038349090224ac1ba86ec86930c94488834906eb1c5c89b81a310e90d26303802b004e1ee416b42458052009c4208609046101261198045009209142348325111a19f423d8904864b184c1ff86290c7e14d41a48043064a20321a4c62907fe0eaa122c233008a012430985a50c3222341a482450cfa181c0158003004e22f4432844d1242193c24083750e2a13bc18a890507e618a4023908126163b921bac7910cde0a1443442458c0e223411985a50c32190c26b85930cfa0dd4490839f0dda1c4439690590e7a4de4337821901e60914139825711210dd61bd91b7289e41941ba4349846601141a4804886eb0dec2408455270e1b3439c4349911a19f446f4325905e4612024c8d70b4a0c9442f90a300921e42192c32508f22462192c47b11f6012e91b90db20e501263038029004e) (ReplayFast.packedGroup 6 0xf2477b815d1ecd1f3e25886810f9b290c1418b088a2f08ec13986110cbe15548dd91fd0f9a145c4e347cd8c22197c2ab864b04e650d411d82950ece442c8fe80330aaa46ec33092830f9a075e0eb82c28f9b12ec0ab814f1e663c940e78d948f4303dc4dd423b84e60a5430891fd0cbe155c330864b04821e8422b84bb286a041411d80f51efa1f060ae8efc847709042aa8273237609ec11d47b98f72170c2df8f8c8f733dbc2de8f728f43184432f855504e646ec12084b10c22197c2aa827323764a0c13d82770f411ece308910b0b891ec61b3836b253a4f523d0ca330d0228ba3cfc5bf20191d9e85291fd032d0a9613282a4863b2b2c4f0831d16e91d865808b25134e1f34548475f84520a1413b81c3174d1d0e0e191548dfb11cc238846f18550bae31482eb0c7d164634082288af70a141438a128a2f260414189a2896312c4281cb9527c22d12258d3e504fa09e451543c987921106140827b050e2c321e4c2c304ee284c4bf818714590b0e5238285144908ee11d8277050a291a11dca1312fe097c51241d784f60a041148b0d0d022c120e2c1d70f1e1e7c0eb87930476086c1618aff0ad64a0c308865f214a2c6c5138555162e11040e28b18858747f44d2423ba50647f411d89cf0f62274a11dc1d704760f241618bd70f52223a161c1d707921e4c2b581c50586070c852868117a90b0e0eb87930792435c5ae8aff26d21a0416143c9a50642945f0905904d6462211dc1d70f2233643c9856b2506184431384b107922d8c5f081c3240e197c58d851b0aaa14540cc823a8963189c30885910a4e145a1e4c3c917aa1ea45af43c98c4e075c3c88cd90f26435c2b58611240e146c32f85550a2a06643b082c304761a0458a423b8c3a08ea161c1c31469075e94191fd0f420b0c0e183c90dfa189c2d9857b03ae2d9c5b18b5f20c64e6486e84d50c1a11a45ad8b590c8e0e943158aff0c462d4c3af83f30ad60c5c90341d7a3fa16cc2bd86272506087412f90c3213246245f08be520c611a486e939921861ba4357868b0dca1c7c84c825f043a46242818bcb14a22efc06f843d0b46075c07d84b102c11bf616187a10e86087437e474383864a0c5b38b63111e18949cc8a35040e06e49d28aff0d8a2d7a37ec2c30f42097c86190990dfa2fa4312939923124e945ef46fd8f42430c374868b0dca336484c825f05861d0c37e85028e872c7c12f87bd14ad1bf6312939921ba46249d28bbf0fc62942281c25f163e1894831939921ba46242348b1316222c5c07d83a522ea10ac20643c98586070c3d0928323fa2f645ae821d04be430c84c8a4f0dfa081c5eb850316290b0e3d082c321861b9436883c90ece2eba37ec5b323122f542bdc6270af50f26941868121861b94368876717690b0e3d0928323fa18441e482c30e86198432f90a50aba516c3408be100f62ed413580d10dfa4f3411081948e871a045b142c387924a0c3408bcf16360b0c5da45c588be19821e4c7a125062f645ae85a1162a187433783c908f22f221e4c469116218443bf80d5175e09ac068847b1d922ef41288629079115ee29392ac83af15ec86186e70e8644dc86b86bf0376097c103876103ae001c2e2819902fe146c99190ed17be51b458b47a1a50647f44e789d30f421ec64db87a98d02070a3d0c21d04c247f494189d30d0227543129063273243744c18469139a272ca0f83a50dca269406f8623047a1ec2371c21d22fe26ac07a90cb02d211c406f86e280b3087402c44a18d161a9c250479fa0de432a3cdc79b096612d481c479b9f6212bc7d747659e12050471b45879f6a3d0c09c8f84894301fc2c384a0854b06ec2c382a48eb701fc3d4473da2d6115c550943315491c9e39e86cf28b918ae57f821b154117de552821b1605177e586821b156111661438a3688130a1c50a431181a21c9a0b1c0d10d121c9c58f8459167902361888a07081203cc2ef8a05011a27c44c289af08f21874912878f21f64de44ee408d881217dc4fc808d13ce436c91b408d8812177c50280f30bee27e431582730622281c30d847b130a26bc91280df0f2a1abc0b1808d27fa1d922efc9990c56177c4df840904a617dc4fc879b1f9e26bc4f889dd13a21e0422b945b08fe034422789e71fa2037c74244098eb627c43cd8a05081226bc1888a07130a16a423c90a30f1e43ec3cd8a050622281c23c89dd0e9619f44e88d0914051e6e1888a070c5626bc30e8479130a16a42fb89f904e63f3c4e8918113b910262fb89f9090a0c4450385df137e26142d489af0eb627c423c90a30f1e43ec3c8871f0c3a17dc4fc865113ce2de41d280df13a20f6c15b84090ecb19f450144098b5e1d9420486c7094a52423adc5f713f212042ef89bf0f9e1dfa2fbc75b0bee28123adc3110cfe281a2fbc311140e4a0c3ad45df8622281c2ef89f90bee1d6e3408a028bef0c4450385df13f219fc9418a048bbf1d6c2ef8a050622281c3cd85f713e1177e2ef82631331177e3ad89af0c5609cc2ef475b94061d6c3c7906f0c5609cc86589988eb70c4450385a10c5609cca3489e70f3e11e44f8875b0cfa28123cfc311140e168485189ae8ef7106c08146ada9063b22315c9af0622281c3158a030b421a0433e89f9140a0a14356847908f627c43ad89e68d5b3f3c4e8861113ba0c4450389af0c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1844330842b2216148423682af0ab21a2c1cf80ce845706149418ad915be1a0429041858c221984885845f0daa1ab4308865f0aaa08ac23491650cc20e1c06a90a522164e348fe925d01e615cc26283ff030a0a5c37d8f1f01a20f24a3d46fb97de19a60e1831c852f0234135807f1af203445f98475182906160c2826b00fe0a5c33446d58d5a184432f8555045611a48b280d523fa442c85286d5175a2f2c63389cc8dab11e45dc8be518ce2752115c6110cc20e1c06a91fd2216497435687b3098a12dc11546d38b421b62356d0a523fa465a34fc21d0bed1a163408b708b8b184488584950b8919ae1359486870f0e1c3d9459180661844330842b2216071455c8a8f15660e7c8eb85590e6e070c89d8aa103764d1a2a7c0330c22442c8fe81c5131d14860e18104830b061404643878c2219841c384bb08d242948fe819701aa442c92e80f30066197c2b985570aaa10ac941864b090a50d472090f503860acc290854f00e61644334cac317fa317c5d645918cd216446338ab68cd32b6c6128b3701a209ac0c045918b221a2456645918546168430d839d28d21e4c3c8856b0e3e42ac83380490a361a1456e454f88d210ac2a785910b4201ca2c8d1d70d161e5436c866f0c3a2a4c58886891659153e21580730b421b645d58bf318be2b02290c08d030a518429086ff081a1a2c3ca85910a9e4f6436c89d68b23272c4c1861b2449153e15183c926a2485a0c2c995139a27640c282a3286d14861d2839f13ad145e05582948457058c2818dc304563612281c12902463aa21c3c6110cbe0ef42aa8661221615742ad838708bd13ae056908a870f04141c084d106ce0a3c03782550446040a1c0c387070201921dec55b0aaa00f4021836a862b182c3078af285d718a41f482eb0c7e0b2c29c41d388f24e820e6cfdb062a07340e98dd6862b2d3c6e1422fa2023b720c2c18513b20a8c11741d7954a265455b8a9514321a7c56f416f82de48fc6d7416f8d5a047c275405984be0162067d163081e2b0a04dc9bd16d500ce3088661221600cc22f8273019e197c2aa855d0ab64a0c04d8259082e1a443d841639bca3b4c08e8faa813700cc13986110cbe15548dd90a522164a0c8fe809b0f9e2ac45b38b9d16ea1a244e3409b819e00cc308866104e608148fe865f0aaa46ec852928303ae026c0b782770e8626d40b18a9e82df09e42c8409b84fe140a019c0cf052609cc308865f0aaa46ec8fe809b00660c54135816e862b1d844d34033813609cc308866108ae197c2aa91bb0aba10ac852910b23fa00cc18a808d04d62aea18ac60b09aa09cc0c28647073e0ef44c78abf04ca19a43368314877b09cc130826b136e26944ea8259043619a433680f30fca4e420c2c9cd04d62ada019c09b04e6184433084572192442c8fe80330cbe15548dd85730aba42940c282a3077a145c0e182550cda17d483e84ef2876265228bc517132a0994552451787921d2c9a9866d15610f2615187330e621c0c38a935d02521f221dec185013609cc308866108ae197c2aa91bb0ae610ac8fe83bd04c209ac4dd89a3138e0bf410d839f0c8e182c26a86690cd619b42a743bd830a0a8c04d82730c22432488591fd0066197c2ae90a504aa17d483e822f81a235f40918ea0830b026c85291fd011a07d42f181c304d60a1454c409b84e6184433084572192442c8fe80330cbe15548dd855d214a026c0b7822f011a2bcc54c8abb15b61914334866d04f201fc1cf874b155235e464081850e6209541de9286845f1844330910b0cbe155413991bb013605bc22b855d08561354305822f157e2a3c55b86450cd219b413c839f062b2a8412a8259043203cc3b4868b23ad08be308910b214a09cc8fe803321924a0c32f85552376026c0b782a3030a033c2ab864b0ebe50d4117929d042d08be11785bd1e72050c7d2422f845e050c08e8e7e845f3eb486c8fa2830b36b46ee90d90566158400e80e70286363a0b7ca91050a2b2a04dc2730c22198422b84952192033c1028767221647f4019865f0aaa46ec21592830792183437d821b0f023a74758934d045e026c0148185030e1b3c396816f13c227644e4810b0cda43520b7c60d045e1b5438c86d30ad613540b789d50a2e27320b7c7c9054642ac3e289f5062a0b5c290816e8f0309cc01990c90df603443c0454f8a9e49a23c0c27300661d840c38f93023a37023b0c28513c11bee37d80d1161e317c4d346fb9d62061c4da89a71356269433687c921ee1d2a1e4c2732192184488591fd0066429404683c9164a2c5c03f8296879347f4852808d04e6184433084572192033c102910b0cbe15548dd821b0792328c9a6807f17ca2ec45e585178cd246621e4c0d1050a305211dc08d04d62bba0fac2650119075e120831d04f21d82067c61104e6198414a81d7253a033a0ebc2730792035411d82950ece184432f8555237615742ab86612506192ca1a81d70386095411181f508ae12ec081806f0a2e15ea0fac6110cbe09cc94186610aaa46ec3b3829504760f240eb81c30aae192ca1a80d502da02a42bd81f50a2f145c3af866d0df6170c802822b1d8907d6308910b03ea198228bc66d1ca6056479241d79c8204143c081d6879308ec13982950ece18448fe865f0aaa46ec2ae8557214a1984941864b04b250d428b81d70976) (ReplayFast.packedGroup 6 0x60e0398ed281db081c3408a7280bf00cc852928300be2bbc5cc83171821017e3088661019e115c019842b214a442c02f8183038a1a0407641838d022b92076cb8d180e03443ad405f8c22197c2b990a5221647f40768abb155207d403f8a1d1532081c02f40ed819e429407680330c22198406784572216071432f8557214a47f432582070306178c5b68b9d00fe034431290812699060e01986110cc2033c22b910b038a087495940eda89229fa067c611030603b40eb81850066197c2ae90a522164a0c8fe80cf17fa311c135807f01a20b645c18317a18642641e242d9a8b629ac103934c819f18440c180ed03ae061406780330cbe1574852910b23fa14043448b6903231adca2d81950791060e07681d7030a033c01986110cbe15742ab90a52216198494191fd0c960234306818305b227bc4ec82a301a206442fa86170c4a18a4313825b13ee278c4f9875d0d3e19149ee866e832341f4840819109763b9216cc1d723fa4294046860d09aa4a0c07689f5030a00cc34081c313ee26ec16c90dd13c50b668fe89ab0c461b8a0c1c0ed23fa4a0c4fa86110cbe1554234916513ee060c34089ee848b0e749b182d6832341f48408ecb1d220434750418381da47f4308865f0aaa11a48b289f70aae4294941864b08f6278c1ff943505d503b607681c308f247f494180ed0386033c0c882450306184432f855d04b617d40c282fd0cc210ac27789a701ee093e8e390a2848b16842d489868323060c06780ed23fa429435b819507f6075a0c1c0ed019e18440e181d7030a198421590a5250647f4046818308f2070c2d082fd0c8e09ac03f80f71992103c35d868b23aa28b20c1c23b01ee01cca0940ed830a033c8529283049e06440768b99147e0bf432385e300fe03dc66486ba81db0644127818505fa075c06780330c22197c2b9866108564294941821d04be06ec86186e70dd21c0c35f86a700fe03e48e0906d05b212848708323199209148e5813501da060c05285bb129a1fd20c8c24f03ae06140198501030a0bf412781d7030a033c94191fd03221a245b8419180fe09ac0c386110cbe15cc330842b0322481c3a387490e0a1b0419185c303a90646308865f0aaa4294885851b0a3a432444783c90c4e064428a424f8c221984215803303ae061417e824f062e11e407c826124da13b218bc24f23fa4a0c4e185a1030a0bf43088661085611e44d190a30f1e43ec3d0840e849f47f4852808d030a184432f8555049e271c312916508d213bc4dc424f83ae47f4852808d049e1844330910b13c210ac27f424f830a0bf40eb86110cbe15548b2846900661844330842b0de21cdc89d837283af0614308865f0ae6429494191fd03ae02344ca899d09aa0bf4127898d0c8e25f44c581bd0b46087c86f91f8849f4a0c8fe81d7133a26540c280cf0066184432f855d214a070c12d85a10bea13dc4c841d7830a033c01986110cbe15742aa90a52506093c56d8adf1586075c0e186b704b6168454a85f51432434c10381b90d8a2b7428a851b21561cfc82c946925462b320ebc24f250600cc308910b23fa075a127c185019e00cc308865f0ae6157485292830c8e0bf418b81c304b617d41c385a109ee2b1c548824f142d13de308847909de460430e8a98870f2b2454d8a1f0c3a4f2218bc18500664a0c8fe831715922ab40dd940f0ded0c5e0c28033214a47f42e2831703760e1c56381f50ded0e1e0dd82fd0c22197c2aa8661085642948fe84d5070e03e413282a5232216843344387837600cc2dc86e70bb90c5e17e86110cc210ac8528aa715522a8c1cf860b05461cf465783170e020fcc9c2424f89aa06e423c9056830b033c019861122164a0c0c28387049e071455c854f157a13dc3d48aa089ef2ae407c82651ef212cc2578f5509ee3dda127c387019e184432f85730aba198421590a522164a0c8fe85211576263c55e8ab3151e13541cf860b049e2a840e1825b04321642127c6470376087c1279117157d148630890a5219247f40cb8387019e00cc330842b2216148404689c9134a18341cf821b0d5a26dc13086f907891ab60e1859181ee4002290c26b07922ec406880f71d190f261358187279a3d949508109245a3e4a1c3c0cf0066184432f855d214a442c8fe8ab71796273402c8b5b175a1adca2d93d2830b033c8528611221647f40c28ab7179627345d690c901a2065c9e6418581ee061214bd10b250608ae0e28ab90d022af20c2c6110cbe1554852910b0cc247f40c281c3045612dc8b28abf17ca27545b3831d01a21d12115c0330c22197c2aa910b038a153c55f916508d216420c2c0330c221984215910b030a071455c8559073e2aca0c2c0330c221984215910b250647f426283ff096e43241e4818508ea3d8c7be811f1d3106164e58bab04d6034474640cf8066184432f85730aaa198421590a522164a0c8fe80f324ba0e1c1f9938d01aa061406784c507fe12dc8b2822b052e2adc1e4cabd0da62ad214bc297132a2b6c56182a300fe36c46ee429787920a5c56886d315dd0f2656486d315810a5e30590871e3d08ae0e18ae3063a26845798abf1e3e0f2487f40cf830a03cc308865f0ae6198421590a522164a0c8fe822b019e265c55c8ae915ca148426a85a1158a3c7c15187bb0eee1ccc38181ca819f08ac0c280f30066)) (q (ReplayFast.packedGroup 6 0x3bd2325c64b1d4519a609c8143028a3e12330c4df0c01192e74d85c11d55185e1d294208c233e647b781391e5d17762ee8f6d02b23bea2eec153029a3cb22acc5dd0ab1178e340870a815700f405545dd8bba04ec09c8dfc8bbb39ec0a68e00864b0c8c1928147028638322ecc5bd1e6917166ec85bd1ba516ee0a081451cbd168e7cc85bd1f3d13b676385bd1d8113a627684e91bf9164671d8f0d02b63e722b9c6230f6915666ff8e89028239e22a7c04305ca0192290ce3302823c1228ac1cf0119140601a8e1889ff05240a08f4e89ef05240a08e8689df05046ca44ed8282051c74044e98286381a250c1f703f6380a217c5c31bed0fee2e18eec87931634a1742318c3608c21d1c22307450f1e1438285144d0f161cf8558870f0cbc091876a86e70bf46a1436f9c7a3d540a68f0e86c3044c08b8d74865f252436e43259dfe3d5c0a08e2c86470c8c0a9813d029e383a191c969027604e470a429b86420a6c09c813f1c410c86190829b12e50c867128ef502b63d8a18bc42f23cd0bb61ff875885b3183c90a42d5816e082215ac3a508ee1032152c5670abe0d9214dc13b14110a5e7148f5302823bea123c3f30a361a52122d0cb20e251a211dce8f1eae04746cf4185802e06120bdc17b035108ae4d680df13c9037606e87510272050471a4227843a087c54f422589ae167c15241f59f1212d47af40cf843a033a0ecc11102163a7a055c0ab00c9075e18c849283a7053c78e41cd81ea03dc5c041c58dfa074c6188477188906ee0dd8dfb1b0a04546d341bb83763e440958e988377044408c8ef083230bfc2d98364830b005411240ed890a0c92067c21b1609026e15b91e080bf05a4a2c80f7269e1cda02cc21b065d00ce94191fd0c22198432f8555019e115c02c8033132e267402f8fe50d02268202fc6110cc2033c22b80590a9e47f4852808d00662644151860b250626744cb842b13260fd41ce8ba313161a5438886230a361474386899b0d0245b44d0403380be00cc0678059250647f44ef86812892278202fc03323fa429402c808d0c1a184433080cf08ae153c32f85570856442c941864b0546034404d805f0bc2086c1e387170ad63f7c11380ed0c4a26d434089b08137033c02c91fd0c8a19240e1809a80bf017c06886110cc2033c22b80590a9e47f4852808d054600cc30684d508564a0c0c2868113d2186c122418580be03443088661019e115c02c854f23fa429404682a30c1a135432f85570856442c32581c30136098407686170c4a09144f6409ba892271a02fc0d10c221984067845700b2153c8fe90a5011a0a8c019865f0aae155488592830c9618a47f2907d21023b2c130805f0d02070c4e3405f938601ec0398ee4806747f48528059011a183426a86110cc2033c22b854f0066197c2ae85570856442c32589db054603440c2809b0386516c32289ad0436187402f907d1dae09144f2902104a241ca0c2c9db01a2023430684d50c920874130805f01db41f48408eca80bf185c314824513c901663088661019e115c01990a5221647f402f80ed030a071402c85010135016602f81850066016401980cf00be0614308866108ae442c0e28689250600cc067805f01da0614308866108ae442c0e2819128922dd20c8c5010d121a120c2c0cf0c22198422b910b2506061455c8abd03221a0455f4191a892033a0c2c18501da017c3088661019e115c32f910b23fa06440dd944915d906ee30891fd2216033c330805f01da061403f865f006606440e682650ae610ac1b781bb05461dbc54841bb83760c8438086ff0e0e1bd484c86c1048e076c2ec85bf09d10736a248ab08323115c0c88681154d064603f84570ab615548528265039a06441518681281907362d0846909161a04567861b213506460c88ddd0e5e1264957419185360bb415a4185819e4a0c308866108ae017c0eb80ed155a1dbc11440ed80be184433080cf08ae00cc32f855d214a442c94191fd0482070ca2d818501da01ec0eb8191143e2a6c56485a900fe187430582a30cde1e4c3c8856b0e2a3f7c8a1817f15a6122c0e64191848201ec0c8925d082e19aa0ebcae90d12302a076c6110cc2033c22b80ed030a017c10387a914361a2452d41858386184433080cf08ae00cc14b40ed8386033c308866108ae00cc88592830456070c02f86110cc2033c019865f0ae61574852910b250647f40eb80ed28b606143408ac8830b01fc120842b030a05fc340807b00e6073684a80891b0a07341178de5023e0a446dc41d78386017c26a86110cc2033c22b80330cbe15742ad8555214a442c94191fd01da2a5ca06882b15d2187430582a300fe16840eb87010dfe1bd482c80490cde2b9c23486270efe41f492e8de9051a37420ebc5a100fe20ac322842b06420db40eb8469082e122c337825b159e1e4410c93f683af1dfc1b092af24ba0a6c3488dd0830b01fc7ef87470e921c143608caf0aa20762076c1870322497416a405f8c22198406784570066197c2ae90a522164a0c8fe805f0386516c07681d7038a061433d8c06830b017c0e191fd2506184433090a5019e197c2ae945b08ae075c340818483af2b943408aee81db429494180ed15de081c50e40ed8c22197c33080cf08ae017c2ae945b0386429494191fd030a42940764185848208ec608807b01a2) (ReplayFast.packedGroup 6 0x68451b47b5843e087454a408d88a22dcc403808c859341c416447b38d724fcc2be808c8f63005c9f346a9843a04c435186a921321e248fb4777974e09ec5444775927a25d433f896e858f0b1c0104765a65e1dd47a681411ce91d861cf86728cd7055471f45dd8bba1dda2ecc03308c10c861908e431e2a05347ad4321864238c40a08f02864304ec09c8e1885370a6c1908765028a19aa016c109005916ee07d85ba89db176427645df818a4222011c275004513e621b87f2885b13e499943c5885a0f1214dc0f30535089e11385de8dbb1b743b047a98b5e509a023c3ff008d1e7e31492128f2b189c41a418b8052062a3c5c46f164d102e052840a8f03182490d47779cb638440a78e288e9b1a0433e8c0c85e31d3434082f08e9b1d345aa42c3850e09fc1614775828a052470f476f827e052471a476b8ece29dc33e8a788ecf1a043418a8a8ec3159c2af83668d1f07e46e345e38bc61a3c4a24759a0221e7c82447179f563f1c0968ea88e0f3b4c0938ef08dfb137426d85670abe510a342d30129321c92087c10f0d0a3d8c0938f908d0b043408d8fc6821f3eac7be810f206511f6342847d0dfa3a9c0868e968dfb1d6408d8e8888fb1a1423e811f0e0d1a163428e9d0eb23b42342c47d1f5204247bd43758e2e1bf4342419183220dd2350c6970d590d861b086a10ec2365c0958e888ec3046408a8d748e8b38246b781111c690f8e08a83e28df3423c1eb825886eb0bfc8a98375067519ee07a80f7171119e65c9826115d5164621783fb025619ea27fc5910b7e13fc72646778cee19e42fa92108b770e7c423403b807641ea016c11d005916462c885bb26563cca371c78b0df24cbc0a286e28df31be40a48145024237f237ccd8b02564cb2292c0530b861492029c0531d261d147ae405380a61d140858d7e80a7014c75146618cc216fc37c475f9cc6050479c475d8eba168a276c4ed1e5d1d76217811d07f51d5e2de85c3200d00ee01d85b5091e49f408247498442008233ac4170d5917163a48fae8077122401d447d825a1d6408a8f54807700ec1798404807700ec36680e52472063614b828d064500ee0728625031a11f401d92390c7a019417783470cea0a342e245258a4a37c21e0c5a30f720f04084875e8de3181c3f446a18eea0d8408781251ae5193677485c31d850f8e095812d1b390ece08881150226378a19fc59b03e1079e0f38f051c6605647bf41e783ce0ecc70d41e782a6053479f403b807612dc19f86f1007612dc24183690c2212f420186a10c7a19ea01dc7a10c4a19343ab8f21219216dc0c687a90de21ab401d9301010e022c3ae83e3038201b40f386710ae11d5e2da833f06d216dc0c687a90de219343089301010e022c36e801521924bd4073803b03ce1daa378c4bf24711a8696c8829261d1a166d9812f1f4900ee01d86a08c231bdc3788fa88b8b168c3dc81390b8a17662e185d88b8b168c30885bf0ec110be2e285bf085d13b62df8f4687f713b42df83fa8cf71e043bb45218eae19ec09d81391c2d0a5e14b87950ece1dbc290403b8d0a00ec75147818b861e023d4c2f307311d863b087b886a716dc26d84d905ee0d4a3d0c03308cd0f8e33a83230ac60f8a342c6850d411e562e182968f0316f48074777a01616fc823476f827604e42e18e1a8ecf170c3b34297852e1dbc09d81391c211dbe71d814d1e191dae2e18f3126223dc23b3cf171c8a05347ae476182723d1a3afc4ed0b820fea3a8c3a510f10d861b088148d433e2c77481091f7d1a16090810f1d25037634280dd0d421d423aec5c326090f063dc85a30eba04242df8eec8767053c73441fd87820ecc0fe900886a735741a985bf1a391d767b78ec102123e622d1cfc10b451d6e0a181471c251d660908127021e3a323a5cf1b02b239223a4cdeb023a3b62382c7050e1b1d24093870c8e9336ac0978f9a8e0b400c7cb81251b991be638286f91aee048c75d47059f2e36ac0948e9a89ff13fc3828e228df3047408f8dcc8013157400446f78dee1be46f1810b1ef51c0608d812f1b2d1bde08681270ded1bf609381251bbd198637e86608a4b1c04292810b1aed1d16084811d1b411d0e2ab856706791cf62ab856706891b163628fac8e2f3efc81481231be91c360918dd483fb07f47f4470b85de513c082470782263d8201dc1151eb900de01b803a8e0b051473b468581ba3c1a1c3c6851f7d0d863ba8e970216360a197c387065e0d849c98e888e03149474546fd9b0e379c08e8ed48df73ab463e8c9f18f2042463d46f9824a043c6ce46f782463692378cdb7022e3d82371cd93023a3a121fbd2e507ed0f061e083b28dbb4aec15241e183c2079c2b846d58aae15a40f842bb8576021a369cecd02123dda360c6c10da6047c0938ef28da740d40908ed48d8b3e5c2e08fa48d833eb4755812d1f911aee2ad91708aab15549da46ad8d821ab435d8d75025e3a9a360c6c10246047c0938d828d834cd409081251af11aee09693311b6d1ab66d693311d3919867d68eab025236ea029c1111b6500ae26a84d718d1009e0f48052804b009c01580251af9140698a81770cc100ee01d8500859b0b34a2243259cf63a7c0ac8e0086470c94191469f8aba512a34ac14f1ea91a167cd85c11f9119ee71781411e0119ae0a48e0c864725a41918e2502b2))) (q (q (ReplayFast.packedGroup 6 0x160675d8dcd02223daa189c59b062507760c3858103b9218603f87fa904b09a441247a3983e1e8c4f0482b825240c2256c4ad04de09a450a47698ed220aa3f2c26b0fca2aba135c26b04c209bc4e2485f8cfe2be241ac83504e209bc4d0485b8c2614d48d0436b807a010c1b54805a62604340918d9a80db16bc392880500d9215e8e889de90a74c749b048518c46334241ec6230ed91da61378271132514f63c38609234614f43b447278c1e09ac393483b871e16341a14839a54e376a41acafd04d62842415cad504d627aa393c4d5030e1c9a23ac61b08ea46023f4c1191ee917162e285bd19591f961308265133d1f661348aa48f770f441e78f448f534e5483287a88f6b150c8be477381aa05ba3b8c62307f11db6304826f0cb60fe43be854d26911d2e0c7807c8e7b1e443c7939d0fc905d62d7904d25da14cc91d817510551ca630387ba8e2f188c10f876c87c30f84672470d994a335a164c27d05921dca383c67d1721140e13485770c0e196a11dc3fd25b1076611d81d91b5e04246bd416382c6140c6dc811f1b09079605881e525f119e63dc85a3021610ba32ec21f1a2d156e2ad85630b9113be2778ff88c9b3dd476481111bb5161e0d88dce83a307442c345f787a20f3c78a44f586f23d5c0ae8ef482eb05d427a453384224fd2213c839084d14562858e6b1e8205347c1450b8fd238d40a78e1e857b12cc15e44ef99723f6428a8dda83a714cc03241d183a2074a255ce6d1f0a05347a142018aaa4c1c10044a790a6037c465449b893604f4a40449b9f0a051c71b41d183a219a4784814b1dfd124e2bb91de876b18e4319860086f305440ab8f10857b12bc7ae41d1827a04e47a141c5827604e4709410f89ee382a05cc0b90bd2155c32e810f03c607142498d5e821f02e479080030542043c0e8874306ee1cf20e8c4a71e41043e00182a1021e1d0c39e808306f1043e2558f20817302e408782bd03a23f4406a86ad0d9a1d920e8c0d50172043c7e886ad0d9a10b409681271e31043e05c810f0172074406a88352065074605c80d503a21c5c0968706871306fca1f43839b7213bc6b842df9cda3d0c0a08fb4857b10940e2422b876a408a0e8d0331f5603540908ed281d71ed42fb40b9806603ac0e880b90d9a18420e8c0eb0172037497f847c81d73f441c182bd071202e41af872506ae07448178fa91e7640a46f1902505be028c1e980eb13ca1ca403f93c483a30d7c39286910e1a074413889e50456128c0918d9283a327f46178b4303a2037c6c943c98d220a521c4cfd1070602e415e931706b70f241378271132d0af615e86cd07110af67e880b907060af498b835b092f1f643a5939686b7124c860841f051a0354356849b06b62bac6308c0d01a219321adc26f0ee10af61c184b105164e5a0c0c67904d209bc55340b983c602e41c182d121060ebc06b847c824b36b408c8f54817302e407983831fa2060409284510a15060699c82d0824b30bc6328c611686168406f84f1024e04946c740b983c6193c1c180b924ba0ddc7e880d5079a0d6c24b818108a20af20c0cc2f181a2bac5a180d10301125e1e4827108a2276a1e4c9fd04d62baa05cc64f08d20e0c05c81bf10560f34168859b217e0f242288496879330bc6068aeb18ba2d0c1ce860f04363ff205cc38305a20f3436680b90792142c2288c2f17262bac53b88210b520912168c2d117b6113c60640b9883e193c1aa80b928090f2617f85af07920d943918c1920c91dc6576867d15d10eee3b883bb04da34f23b8caeb154e099c4cb43bb93fa097c5c943b587760ed41db8eca8a17303c24bc74d18150e0e1c18496817302e428543838706124a24cc0b30ee21262285c50b03c21dc61eb924683a7074c7b1449b86aa0ddc8788776840308442c782010ee10e0e1c1847d0c9e0c2421385eb0be642021c1c3831076126a1c1d3c309360e0c41dc37707110dfe1bf837986f201921c1c3090706125c1aa90f10eee0e2606a86ac87070e0c1c448358e2e047c77843898712206640e8818871340fc3408683071120cea0789c304d62ab2325c12d024e192a3bbc0b324791a3e34787768f47081c53045138c0e18143048ac687070e0c24d435b8b1a16bc9e887a325ea144c1ad4389841e2bf21c1c38307120192416cfc31e920504738482584e22632410c27f050e2912256ca21148912ae3a080691885129e06a925d0d59128e78d8fb907a63f0a24dc4a72089125e24b849a8727213431f438d87260e34032449b904a126c2518fc2894f12ac25684a71f79125e24b88209057193c8884825a09612cc7e34821894e12b47e2481d894e12b47d34819a05e12cc7d448159c96056478e48118b1e441a044c5af06fa4692036c7250112126403683669017491c2e748039db63e0c0888dec8fe7112c2198c508f9b1fcc7548db902223d8a347c27f0f9906c6401868e835b06d40d881ad1fa51a3e34781f703f635a2347c68f1ad9200e25081110feb1fd40fb81fb1c4d1fd671681f91ed112862508eb703f2381a3f9c7f31d32042c6c247f3823a04246d347f18b264a623f6c5ad24a91fa60a981591e0d1f663ec8143028239aa3eccf41028e387a1b5c5af06d51f4601e804306c51f3e73a813b1f211f162ad85630b9d1eee3048ac486530ca42e741a196ae2a8c4dc8b6d111e) (ReplayFast.packedGroup 6 0x19c2888067008e4284023806701d21b542af85570b9e019c0028003054215a42fe84d909b6137c0ca82f706a60a3c12a91bb09dd019e86480670416011c37d850f0aae198c06980a103c5034e69a8ce5023e32c2050c0a10416019c37d850f20ed0286033800505e6011c2024067a192001410586cd0db9001686480670142018c02d80b7000a32d2050c04702d9019e02380030be2159c2fd80a10222034c210815906e2019c36483eb25da078c6588d5f19ca33041dc849d07a22fc2069c20b0222028402385f10bf6136c26e80d300ce0fac96b93191969044605080470be217ec2fe85e92702176408840a1833602840ac81110d9217c42f4863f0b8e15a42ab92c303d9066e050815902221b2400182a100d2159c15d85f10abe17a431f821326e1044602380330d29034e07092ed0175028602385570bd21bec32f8054808f000c15085f10ace17ec2fe85570bd20284069819b008e035406c9381022213141a2866306d2357c6608151199904462fe85e90bf602842f8819b008e03549c080d300060a842b3855707ee130c1a082a4808f011c0cd85f109b2136c2f4863f106214e41cb92fb01ad011e05084cb25d6011c088419b81a602840d5815903360ffc26486fc8337034c0d5815900060a842b38557068a17ec05084210abe17a426592cd22ca0da40cd8d5f051e19b46a041ab81a606ac262820a83570afc019804780060a8406985670aae131c1a085e90be218fc2fd846524de0a740d580471aaa001214ec0a10abe45940cd80030542034c2b38557068217a42f8863f09b613747e89319053a0a3c621876919060f1c69142bf8416034e86482dd01a60bd42b385fb0142108426787770dc20e42069c5670bf6028416e842101a60ffc00182a10aae02bc26486630e860aec9808369002a32646af80e7057d0bd61f085670bf6028421080030542155c331911f06d10b7606983ff0142130c37e40d381a601a400182a10be2159c2f482f508b202bc99082bb05ba18fa22cc2f5014213321b8c37119c50bd606985690bfa0bd4990828f08aa141a17ac0d30a1e044605084d081a702842f885fb0ad2155c2f4863f01a602bc22c880d07ce0a4c07292c3053a07b43668769199632dc0a68c8e81a717a42f885fd0bf602849c084d105ea02cc19a845908c9028608880d30142082a152c03308c9044606a811081a7000c15080d3096e12f43a193010db9034e06981118ad204442fe825a81a704442b485fd04aa0a3405082a500d2034c2f885e90c7e4b0c3864111a1920442386c55f0ad2155c2e793710f19044608880a10df71c346528cc70226328222ccfcf25da022a17ac5570cc63c842f8855f09b2136c2f4863f09a60bd42e380b30a7250a496c8369218e0f82088c1111c821b2400182a100d2028415284bd0e861d02152c5f10abe136426d85e90c7e134c17a85c70eee50a429c41118142044486486fa8223028472080d502b1028600182a1097612fc2608cb50e8602840579301101a0a92050c4bf116612ec00182a109821d0c0508111020a120c14980d50142000c150855f0aae1b542e7828f04d6348c11584591a2904468648110916715a42fe88af851e0952088c5670bf649bc1b48ccd19120444658439980ba016c1cc48ab818a08ca454c0d9065d229600780d6912b38040948d66900b10741d844a58b5e0d5c25285ce8eeb0a0413d8b048e1f41a411443298b1a0ca42b846c980060a8492e83770e851a56790877483bf170c0ef4553825a0fea1a5c8050e1d0c1e2aa81eb0d761b240c942bd8b5e15c41a585ce84174b5463e8cd7025232820acd24b041504f679d81591cc904e609c813d0d2a3c3a0fac2bd03e9070600b800d002a070418344b38da634142598553095e225233ac675065d219e4338e3c8b2b17b42ca81768fcb3bf40a08e2a828716bc92a413d828604f477e41399f423cdc09c8f7484fb0e8413e84ac8f47398479b814d1ee910260a68d6c82330f8c6bc81191d1909f613e882104de1022259c4b30aa511663d1827f08b1077e0ef87e5021a047c74548a182d20dba44fc4db0c9e0c24913489b817e08ca44bd39505fe419404441e78bba170c0f3489582263d7a449c0f701ea2e1a3bac1e307c113be347883309dd1d5e21f8f7a8a5b1d5c81685bf1ffd07de0fb852c83fb3b7408e8fb4831707f48048ff51fba40f47a08e6b2076025c0c541159d923dd408a901a87af06fc1eb45e38bc61dd2448cecd1bbe04747d24825904a2d2234cc55d119d12d62d786990b9d12ce25a84b302123e2243bd123203521c60958ec8809b02cc0264865825e046c6b941f783ee21da052c097014a398a41bc03503f6461a163c7d1058e0d8a380c3e9008620da342c33b261a1a1499446f78bca17ac1f546119bc621947bd41258c221bdc380812490d321a409381211cfd21a6a0d8f3a904b20946c0810b1d29209608e81091b451f964388f528da721a4369426b8fca09ac412487990f23c3a444cf7f022e37aa200c40100c922167d08f7502123b2243dcf791bc2044476746d38da63e92435c86b0a7d21e673f811d1b1d21de0fd8e5490eb3ddc76681111bbd21c60898e9a90df05dc12d486b82ee47ba434c869021a047c74948699eba044c75148679c0a0424715452da5523962196c0b10a5a0cb2432c1111da1)) (q (ReplayFast.packedGroup 6 0xd142b3867d0881159e1a284df07fe039425b82e90c4e130c2b381d101aa041c08285b3255e01bc36681010b8a18dc05e43458aae137c25b82e921ce0ffc1148345174e307c0ef8c3a868b194c2ab84df096e0ba4873868f07fe03942b381d101e6035408281fd08aa0d122b3c4df096e439c14542e9a22e137c25b84c307fe159c14580e503a21a4499e82e906c515a62d184ed028a1d622b3d11728090bd63038605182107b633c80d50eb907460e882f503d9157e12884190659155e26f8403098618f42e945478b0615f45e545078cfa2d9a030c0fb0c0e0874131865b00c21df42a893a880b3147402c450385022a7a27ac1bd10d913ce10e80d1259513be8e98599037e48cc3ff92e889bf00cc0e0449d851219da00cd33d00310d4e287816285d705bc24e816283830e04015410b85d60d4c97f810a8007000c0e0404d80060132194c00306510af600182bc876b000c1da4089800602220f0c00303c11266001849889bb000c40844db8006202a013c003004d13460019020898b000ca1a44a58006441203ac00300e9116600190c087d7000c279439780064bd21a6c003069902f600180bc809f000c027432d80064942038c00300e10b8e00190f085af000c3d742bf800615c2150c0030c01089e0df945a805700ac24484d0843303dc9eb40d38b1a4a2a015c4d1090a00aa061c1a3165500ae00182bf005616340d286c70b5e4a2c1968896811b03dc9bc82b517f100ae15f845509a211a4215802b011a030c62a8c2918a22b845c485a101a5030e0618821043216a42d08a86843303dc36c8bf716fa2b5410e82610b75030e1d08c2115fa2ea410e85bb04f62a2a046c45509a211a449b842b00e6023462a8c0318522b8459d85a1073a186c307821b0dae3ff43c88c4f0e3e21448c18c48811b02342d080c317ee2cc456a839f0c3a086c105c73d2145030e2d080f706e21b62046c937187a30845aa8afd0e76086c31180f70c1e4fac206871d0e6221449a08c6f230631d2015c2bf08aa134421580c300560a84046820b0cfa01ca105c4690856082c2bb8072841713141d280f7081a1cc439b868b0e2a1ac43c391a3153e288c56580df0502181c16b8161023e196a061c0c30416314c56f8c27170e034c13f854b0a761f82105c5770cfa30145c587d314e1077e13b93de818711a4061903f03be40fc89382290c3a463c39a86f116e1077e5d380f721521a6c54440c388d2030c33e83a101ee2ccc1cb8b7e818715dc1d2867d01ee103434587872346089a024c787041500ae15f845509a210ac015861300920236171807280931154268842b00e6000c2bb84d108d219f40248bf9166611649d685b3220a27b2024c4d108d219f42bb83a500922a7c07b85d52345012626884690cfa15dc1d282190ad61944061808d037e166c0ef90bf0ce62bdc0248af2811b20d48da808c83bf19440df859b217e1292061cacb01ee0faa015c2bf09a200ac2ff80c3100a077a171c57709b5077e26880730006194426882e303be423c12e80090e4a0632015c2bf08aa134421580730aee00ac26dc67d180a2b8c59e817b84de034410d8780805715dc33e817b005613165fc876115ad00ae268846902f619f42bb83a5043200ac5958673153d00ae1d284d108d205ec33e8577226e00ac26281a723661a2c3c391a314462bdc0ce81a30b7a3fda22ccbf9186e2b5c1cf80f70c421db20bdc57709a211a433e817b17f20e7c07b840d0d161e1c8d18ad682f719f42688469246a05ec10cc733236505ee33e8577226e137426d802ba5b619f491a857709a211a4311802b043217d4111863f01ce146c0bd87950a4e20d428987a50cb505ee10c846902f6188c33e84590de209bc51181a315ed00ae00186510a7e18043f8862700561dc456593ad21a1137633e8577098a129426dc0f7056a1366345878723462a7a262c0030ca2189c30090c904a2077a252d1370cfa48d42688469034e46cc398868b0f0e03942bb91a30cfa1164252937b15ed129610d8a2321922bdc3d380df033a0ee473e44599836298406f819d08b2068a24dc0030b5e15742b7849a803f15742b285c88033006400f830d102512760ae887885ef0bdc0b744418882196224dc4a506c911662de8f288867314c23b8c3a844f089c5588ae3153e09dc68b442781ee0c6a211c559077214821fbd085037e21ba18dcf591eba0c6c6cb43eb874a20f21f0c5a50db10f1e0019080872f42a42eb410f821e4cb20efc28d03be1b4a1c8c0d701aa0ebc555437986f2391c0a481451c390de659c8fc485ef0bdc0b142c38cca0b0a1b8c285050e28c21a9c2eb0f990d1623d807b15a630e45fa8bc304fe18520f6c1d103da13d43348efe82173c246ca810b1e390bde0a5815f112a38f20fec2df0d9a07f217ac14b09e90bce17982f502ae052c0af8e2485eb0bcc24d8f6302a6392a179c2f305ea19ac7ab42f5827e052471642f389363ed2175d30105bb039414d41fd83fa37ba15fc46509021342152c29700e50a76001863905c509161bd86848427109c21140c38186035a105c4510a0507b609f8378835f11c48ce41ab8c462d4a0cdc6f705d506562a385f8813302640d7415984ee15ca088c6a108f9034e13f824480bf10cc02f40a1882e1b82033c41708c9011e13386b8800b19f44104003808e) (ReplayFast.packedGroup 6 0x519c8648a8b16aa434c140858683f72a2c06a80a9016a0aa490180551db63b0c0fd8e0885970b2c61e828f18ca11c45458c3d16aa039483542cb816e02a41b182cb015e02d486482a924062d545458c75034e067475c8eb508ce20d4939831285870b0c22041958c1e0e7c30e821b032910ce14d80d9086513f67b18f7d023e048c74c8da701b213f2289c7f50bb913f6366829a872f1144011438f81a23ad2157c2af17fa113462442af8876304a001c58f000509e60b6845502060414065853e83cb09e430e82af0d16199c2a885490dd61bb20cfc44d23b5034e1ff862903ca15842f5819f01a6207c2e840d381a60ffc0f286290ac217ac0cf84df103e171a069c29307fe07942e884c101a5079601981e4868f160c19ec5130cb507960f2802b08ca0ffc1c2941083cb07941c282ed27fa02a442641e587fe121427e402b805606940f0c58d05fe16bc363839703c24aaa069c4fd07290256312828d0c8100ae7e7809500560ff41ca402b871e0ff40154095812a14c43d5838f01a60ffc25b87a8805700ac2694095868e0e54921838f0ab6025441d858d067a017400981e50d3a0ac20f2c05d03c90d1e921838f0ab6025441d858d067a134c201834700264b840f2807c868f490c1c7809509a6156c41d80b11045025604a9243071e08442e74095871e490c1088403248616342e4863b29360d1c2e980130022063c04a45cfa48616342e482931f9e00ac02e80130022526c1a3874b0561171e14984d28b8b13543f7448787fe121c26645bd8b6a4c9ca0594408b67188c30b458ba1ba122401d85448ae71a0c522455f8d06008a2a2c4df0999070625d84b7038113f601f88dc84170ffc011c02316d605d460781c78b6a49f20baca5b050e1acc0e38bfb01ee11e4105817518162b149de8c0d03c613468d194610ef9082e2ec81c7838e082c0118b6b0ca202261be83eb0b1a0c0c94583e501121fdc24590648417296c14385a900462dac5d781c70b5e11644ed81b90066303423382d104e241dc5f894690f261e3c35f868721c2201c1029307180d071e60581758cca082a011cac50046303c0ba8bf108f6186c0198c0d04c60b2452d417582ea30240e389011815071e011820a82eb008c0ba820b181505d62688bfb14b6071c4ed8023181e09fc359848b07ca41dc0ba842b001630320e3ca5b037a13445fd83a70c9e008c60786190b4a135c13f864904821acc0e4825f21860b24373913b08d21d543c482fb0b5e41dc555842b23a230342c582bf00ea071a268c023181e186410e80fb08f2524c52d4023a1ba2c8c5f8827709a230240118c0b1646087406f84fd13b6097c2818a5a89fb2c8c2d685330a363e0452d44d1a1ce13442478bfa89a3008c6058a5b037a44fc1398b23043a1de43728cd928ae329c8d5402380661894606872904c6008c6048b2309fa301c26a90dd27322fc40ac8bfa804700cc6068a5b00462c8a105cc0f00661d320ffc62909a106560ca820a821719249c740f981f200cc5e240f982162f1c88b80f8821719f45e18b110c3a03e445385450216081410a8a4b070a07fc9128469104620fa0ffc67d17862c444e581b90b520a143c990d703fe06640ce85e71781042e33e8bc301f20e14525867d1786174428d80f90cfa2f0c5888285114e0e54085852b099e2f0423490e88a8b03e433e9407178503e60198bc50a8a2eec231855f16b2041407c455f8ae6157a0ebc28903ae47722afcbbd0066157c5e2457380662f145de868306162f0a2a2c54528922f1a2a2c0330a8915c6218878a8abf19fc5e34545978a19fc5de42038ea63e04346814d0405140e0de861f033a51d2276c12f024e362a26cc67d148d03e613480f90ead10ce2198ea91c02055474444338866382c09d8e988867052409f8dfe87f31b341974345a6e62e2a174c0f501ee2e2a0fec4b709bd023e047873883db140c511417b868a10ca08ec1bd1c9d023626f83ff01ca0474085817b011a00ec1f9842b03da30143d38bf883db15dc01d83f308564324964860703da2b5c06893b1234507b631180df0f4e2b8c0688c9d07f102360bd811d021615dc26f83ff007610ac59e8b3308ee1364046417b8cfa042a08ec4df07fe039422a810b00760ba420184c3096e194c0bd867d17f22cac08e8a6082f7137c25b82e908061154085857707fe00ec26183f3085619f42b881ed02f62b5a0f6c42b07e600ec2b880e5073a0fcc329842b03fa047686480df050207b408e41fd94ae1514511411d83fa3c447408149023a38549808d9083db432432881ed0536157c21684ed105220d22b8cb1f16662a7c1ce85458c0e4ecc9b041ed8ca24c0419786910abe07b2085c10b0aae137c25b82e923ba0ffc2a282288acf0e7421e82310e3a15248cd454587e610ac2b3854518021e9c5fa456798761e9c62945458c3a15146138a67224e0d149e382188a8b0fcc1ce87a70ace29b2085c55709be12dc17491dd04820ffc22a807b045203942a28bf501be042c78e80d51d0e047c79e454584520394215854518762fac1ce862301be160c66183f915f51516114861d0a8a2f0c5338583244a1e3c34391a315a5151611483f3073a151452985678b5208c22a2c229073a18742c185670a8a16a41fc8a1e8acf0e741188228868b11e423d8c2685d3137c25b82e921ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1da0f8c011044a00f40a6803f03e2037425b84b900b60034009805d08ae116c04382ad114a20942ac8423005a234421388a2844b10ac0f8814d040b229423e41f18022076e24086e083771224008414d802212ec260814d0be200cc006800f020600f401f828f0a2a023c04c88e9087224a20a6c48100210266228867d11e1023e01888e308a225ba03bc0311212187c48940118022076c3e8805b007a00fc0b6829b114a0d4c0a6401183b60ef43e88043007a148c03b805b001e003404780870376227c45281f10202058c26390750bd600c4008801300ba0a9c04c92cf0a7107c63e8803d007e0a6c26384248377003402d8043011e021c0ed87d1001e00f401f81030536131c06b81ba83b70ef43e88043007a148c01f807707d2016c007800d046e023c043823b05a616c4081829b098e4454a46849d0bca0a440ed865f03e2089423b8205115a114c494422580622424453890311ea220411287be8477003402d8043046e023c04383bd0fa200f401f807707d200c411d8909122611e447a8309114a0c6c37184570c3d0c6e021803f07d200c448484c727d2187a11dc043001a016c11b808f0fa201dc01f847b118e23c4227823b098e1eec82083d51e9108ee03b8043007a00fc1bc85f7079e0f440a48e18846f010c01f807707d200c4286823708f611c44a2423791f211cc48941db81ee03d4441414d914a010c01f807707d200f43b28379021e04841db88cb1f760f4c78e40998bfe0a3c29f407780b6010c0068099029a023c02e80770809053604c805b0086003c006803d007e040c14d808f02d90266006805b010e00c401e803f01321f441cc84c3114a1b8a04cc05b008600f40b684c906c500c6021803d006202640a684bf1ac105360218099007a00c40a684bb1ac1053618d809900b60534069836b001a00ac043800f007a00fc08181db0a2a03dc11b8f7b040a09c43df4205808600fc7c78f8707a63c1a0edc00d001e026411d80d30206016c018836b0056021c01e803f11ea24bc45688590a2a142c30082370982076c102431b863602621b5c0990056053422884531145026602d816d006300c4370814d013210ac225845108a60e2401188a306d620ea1c4c14d0132114c228830311450dae01592d8813302641b580308133026418dc03d27f902660a6809908960e5a04cc031082e0534007800d007a00fc04c810108b21f2c138931681330c6c018823b029a016c007800d0132251422583fd010e231c08086e102d20e2420b8db708b201fc3ef4389847602644a280310dc20534225836b807a00fc3b2841b06d50266018803d27fa1b82020c1451c7d00c611d814d00b6003401e803f013201044a283230712021c463823708a61f7c06e807f04ca24bc07b8030871308ec020809900562512099c0d7065d010604c804110ba00ac04c804110ba00f401f8323053611a40a6805b001a021c427823708a61eb406e827104ca216444680f7150a18144314041807a00fc04c8323029a016c0218041001a04cc0be83fd010e22c411b87cb04e201fc1f78dc4826700f49fe813284cb00fc01e829b08fe016c006801300ba12dc22a88a5055a021c2ac8521104a00b41dc84a71b7904ce1fe814d007a00fc09980dd08a610fc4564133829a00f401f832304e6003402d8087046e081414d8469008612e40ed817d026508160a687c7087e081211bc23b07120a2a102c0430f8e05f406980f70faa0f843df41db829a1874234827103b611a40a687f901ee2a1444686051001076e03f814d04e2160c229805b00ba48940dc87930f1e1afc343862103b6201c07b82052872246a04cc2650a0a08ec18d8169046e026218dc67f0299099624a823b029a010c0be8d28847708ec01f805b02da0b4c0a6800f001a00f4185810104ca09a407a831b11420fbe49c921f10b90c6e020803d007e026477c81411c4d0996007800d0202016c0b688870bd205a404c423b89121bbc02d816d007a00fc14d800f001a0fbc0804099808200f401f861680a7125401e803f05360c842ac852101ea12e425b802d00a60c6c7af86cb1c4a026477a414d806609940a6823b071105363ed805b001a021401e8043008200fc0be85f907fa230c03f8d691b1a05340a0815b1b3236a46e586e1090205b2132c0330a2609943ed45138066226407a82110066203c44c8627101e003c00681010516144a313c2d30b5a258c29988730a361caa289c041007a00fc2894265901e003444c8265037a003c08080f50d361b9c35f862107fa230a310c05b001a07240428041007a01fc8708d6503f2366230fc67d121d05d633f81748c2f3c2c71c814d1ea1185687d92908c1f010c01e83d3028239ba300c043007e11ec7a6904307a6412a2fec03d007e20b22fcc5f9101d17ee01988728bf3258c0ce88728be312243e84133807a010ca0e82fb07fa16bc45d84d70b4a16ac92b878f0fd604cc3db45e9911e212c0ce87e68643010c01e803f064117762aa86bb06cd175631087988ba70e9c32786290af1173e06587490201172617f85c88a1b00f402187d10a1a0e622e4c59b057d171e03d846b170d15862d4946884cf262c1338a9c89371c8c24d4531843e1874a49431381f60e9410f82770b66195c42341fd897607f2165c15702a23cda0fdc2cb051e02bc05480b503f6) (ReplayFast.packedGroup 6 0x23ac4f08c2100fe061c07b93610ff61e140b387030d7e4dac0ee81d50372102a0b8c09f02e22ee421c818913aa072c18d418982e206242ba809f177210e420382e116ce018418d42e189de06fc5dc80d117da1194137945b1da1082e23b841282e3027c105839f02e1082e0c4809f04160a960198c20841703dc306936104de214c3c28a850736176c1d2913708d211bc5fc8c0f0c5e306c2cf8509056e082c31482a48313027c0c48c1f048a00cc610843b039627842c7860d042209bc07b8a8508de34b46074189813e06245f582e1060a0c6e0198bec860b10e40e5940713a90b860c48beb013e2f74203845f277a03445f6826f00bd072ea3791d083130e7c04f8171854610d485587470e320b6204fcabf1596027c85583050e7d027e55f8acb013e1ccc9ff409f8a36138456583150afe10d415182fd108221142b587031fbe0c7c9ae81b3013e0b840e581710d6a1a4c0c48711060b1cb49ff41cb95960a8c2bf870305fa10d418f836d09aa0d242dc859d15f60e2c27c8afc83130e7c21a82a30f9203bc1df417182e2072c0c4419588f2065217fcdf910563bba16dc47908e6310216bc2ff218a0afa148cba50de6445c2478b931712191c5d2807717361894320828d161643743638b7d16ca0e948b0873110a22aba123c5c716f502b60198a4505b628dc16b8a4301a600ac06e8a39011a28d41ce844d070a223414880ad048e28fa16bc033148a0b5c26c42db8066291416b8a470cfe28f216bd0dd05b6290c88b82d685b701dc51f905d289228ec88b8a3d147211ac51b83f51a1e28d414686c685af28f4019857285ab10540b742d384c245ba164c1131f550ac6096842c855b3d5c0898e9e817b02f411942a5890a0f9a13ad1d7081e0bf4122426581e648ca122c24500662edc2af826504e90a4604684d284cb091433e8033176d0916019817d976a09145db817d1766034c06e8bab011a09945ab830b17722c3c2d286d70f2644dc5248bb502fa2ecc0d1851b04750996122826504eb445c5dc4265848a2ed40698bab176e05f45d9827f08f616ac3c7906f0f862922122cbb7176a008c33f8bb900ee2ec42be86050b5a49f45ab8a49037a41741398b0f043e51520becbb5048a2ee482e86f302fa14ac146834f0ba109169418bb70a5605d406e808d04770e14056c0dd0ba2134c10a803c808f00cc05680471641040e34c81f1224102b605681030386300a081cac304de194c0568c05051229645908281291a078ca3140ada3a62b0c52c803318062c84137867f0cfa008c60080dd0056023486983690bce3fbc0ce8bfe808f300c5618b6904c6011c602861d015a19f460080d314b22fbc1644047a22e300c561821f004608ec52c92010dce44dc3418c010b5a011c4ec82110b1e14cc28d81a319f22ffa023c02318061a0c60085ad0c12011c36d858d0c4a040c8dd8bfd051a34cc44e423b84ea2962056c175180501c62b2855d015a01c20fdc6810d0607ea11bc0e71fa20ebca0c423187560912004c3eb06fa078424d8008801b00342e741fd801a07f2112c00d0a89085e006882e842700342c541c1801a070200cc00d003108260068556840b003426f408d801a02320f8c00d05a9076e006840083a700340e941bb801a084a0c6c00d06fd053600683928173003405c4133801a0e32081c00d09f50406006838081bb00341ca40a1801a1ff204cc00d0411023e006884c810b00344244077801a210a032c00d05b50176006877e80b7003440f4053801a0d62026c00d2169010e00690f8807f0034413403d801a208a018c00d060900b6006881a8043003440b4013801a204a008c00d0041003e032800d801e0034144801100b6004c0b682948023003c02d801302da010c01e803f051a0c8c2d886e0801f003402d80130062003c008851900a6085c91985e28023003c0068013002200c402d83550732129410b400f801a1944008805b00ba013496c92f907ae166c016805b009a0034009816d002200c4007803d007e146420a82a4809b003402d801302da0044018803d007e013428c8073052e014e0508010809b016c009816d052a004c02d816d001e04cc0098031073200441aa800d0ca2003c16b85970bc500360098031001a00cc2f1400d807a004c0068043006616c4230400d80b6004c0b6800f001a040a016c3550099004e00881db0026023c03b814d0022016c007800d007a00fc19080dd2466035c042802c8027023c0a6801100b6003c006810101ba004c269837b010e0262009c011029a023c007800d0202037402d8013007a00fc02e845b010e0ab4452852100a620942ac83b910fd037625b88a506c23f3c96c408f829a0044007800d011e12dc06e81038202081206ec1030ca2037496c805d00b64be42cd8011011e12dc25e814d0026229423e86e1083a0944a2782b10c6a15e2081c011029a00f401f81db06450376008808f096e0534007809981ae1ab2047c1bb029a0044018800f001a00f401f808f02060c8c04c80dd09720a2c0c68072805b1564412802d07a636f204cc14d011e10ac269837b06d1023e0dd8077029a00fc0f8842b114a023c04c897b0bf623a42d080df073a08c41db88691cf507c60088077029a010c01f81f1082e17f4251860f114a21a20f8c14d007a00fc13280dc80ef06ec00881f1090a)) (q (ReplayFast.packedGroup 6 0x5ba01cc02900660a4c02d80a10266119c05c402984220854019829301a618a40ed800f029a00a409982e70b9a036411f40298c5208540ed814d0bda003c16281a70a6e0a9c14689670422065c06983cb00660a4c00f8255053200a40fa879b1a0a07bc1168243050602b2014c4b10776405c7d090191fb23fac80f80f1014600a40d9803926fd0a96161879a854712c41dd8e611f4204ec7ba4299a1b60b041f6423f88ce0442116c22d047d08d611a870f0d061dd4515426790be2bea132c2f1045108b6329822d04da098c4d1423f93662c2c12f8a9c846b2c2c13d8a30845b099c546420f850e28c4137857a83e7436c0e141dd84ee0a0405641d58d061a040198ba8827b04f480d41cb906a39cc33e837080ff01fc80e41c384ae088c07141b9822a3dd40fe81552039046608c8610807f00fc1f188650231062609183d9025237bc6b6815b1b2105e63878005800a11020a9c2e902a619ea03fd019202e3b2480a901301de01fc14c82b8829f05e479e8f7d029e40720bcc2cb0f823dd20b3c623047d054e33e8892818f1b34063415193fe19f44fe40c7818e0492038c0710699031e0638150822f37b408b901a818f02a406380d682a3054430883b3022e360a0a8ce971b4a04a43084137898e1442048c15b203a05b40578def0252024476e4123a03a3cdc0ad8e608243500c090812d1f4104360868123028a05246c886cd1c29048e16f86cd1bdd04367da8f111b5e056c3668e3e8123035402cd0c9012203a402c8e8f1b3e04a47ba409180b2024406c80b481233d5c19186cd1b3e048c7ba4059826e01640ec80d90272045c0868dae80b304dc04880d901ca05b40548058812302440a881170f4505462048d90826f03a43668137016b02d4442413781b203a41914135895604d40aa81511c2904d6716815b1dfd02d6156810d023e3a3a02cc059065d027e04f828527d9027e515828716890166074805880ff497c809405982da00cc86e80b500b20604847835a80b31934258825902f207dc53c8285145500fe9ab87450c22054c6d281291d2d00f601e8205007d012602e81fd004100262638204800f001c03f84e1034a00246844007813e0e7c270831500fe191c0248135000e166c0198137175231dc5458651037e2d5402c90bf18e904de203809f00661f5c03f8007026a012427083150afa059c0df945b23a646bc03c813708c246a209bc57d04de101c01987d70cb61e1c35380d1026e3b440b8c1650119059e20380330fae0ba410780d123461df43c3805f0e5a1a9c5ca937902620dec1a2816505d9001e0b88033026a027c1cf84e10c8e20d40c48c771516001c6438b550d7a059c9814171826a138404f831500fe283c2ba81b91f9e284421b91a302e226d20dcc9ff026a027c068805f036f00cc41a4171873e191c3c18851243227b48f18a0a82cf1bd44289207271230f209ac0491562194457d809f073e138403f8407144610e407b813515da00cc57e8167134206fc8e98a9f235e020436681711342166c2068733226e447485f8af682e311a423b8ad706f618a41ff82c70e0203149154167a75a2dcc23b878515ae44dc8f18af7223a2a7a09ac683018700cc57e4061886e0182024c033026a50b404f84390482101c08280fb09c20c5403f804902ce3dec0fe8f7d08ee030c57d8afd15ae2684a4591e307fe43243c28af71ef23a342b583b907b9030e21c8311141e030c5084135813e10e4019813515f631dc2be8060826b027c21c8241006601240b383a100fe166c07d839f09c20c540b88afd240608740db86a30e2204d409883c300f205941f98205267506de396909926aa08d20b8c575087201843e98a22809309041d0945900be1a2c90780492405059e5768c6318ca030e2ba8060813f0a9404f8b75159615f453081bd04f610fc3f0409f959601fc04f8033184227842be843f234603dc0e5877d0a361cb415a8bf92416306c28e9119183d027e0198c210afa1944565807f0b3606fc21f91a30f0a44dc1f590bf14c2307c60d851d018501fe0b3807f02e2146c04f8c1f0b5e14ca04fc167013e05c4122851b0a3a306c0db877d0e5a00cc6108b7924162fe20dbc03326c230820b3c1670546027c0db87310e2a06e20dbd3ff02cf0e7c0b3807f02e2146c04f8b670ca206fc21c81b709c603dc0e18411056a0bec5e384dd241607520e1c68b0f0e468c0e18bec83ab2fa428e8bea836f059c5b3839f00fe027c0dc87110e5a06dc1cf8673063506de2a0857d082209945f6416782e2027c0b384e703aa1c440db8bb903730e7c21c82d8836f07543be87110dfe05c40b384e7013e13940bf807f09c206e40db839f086a0b620dbc51b1842485c03c81b70dd21a2c9a1831717f21e7c60741b78b3221b40db81f283ab027c0ea909909ea29820eac09f03ba42643968bb910da154411a416782ce15440ea872d045a2ee411ac39f08724df2116c1d502ce06f453081dd8e5a4d4a0eac09f043a18340ea4167813e0874306816703ab1b3c130822c837310ec131834682cf027c84c886c80ff027c270807f063a059c4ea831116cd059e270807f063a027c34484e100fe0c74151857f073e027c019816680ff05c404f840703860da441a807f177227545f68189830e08d203fc57f00fe0e7c151868902cf19cc508407f91de) (ReplayFast.packedGroup 6 0x2b244ef809710c2091200bd297002b00fc366803f015e01dc02181f100660a3c37c80e90526005c026862d23761594872878d245a09ac00a930d01ce12ec0a7404d85260a3c00b803f015e01dc40681f10066019437c804d04d64394924836480ff170c73481f91fe501360f8828f0c7205e469290b1202e13142e18132802f00fc03b8053002e433c0b985290351005e01f80af00ee20340218065009a07c40198053051e1be407482930146005c864817900fe07f408a401784d609f425681e90a6a064c00b8087289e054c3fa8f6c81470a3c01f80af00ee010c0f8805301d2452c8dd853503fa158c0c98017057501de019803f00ca02bc14786f901d20a4c0808077015249dc05140a98d9a02bc14786f901d201dc296868f1cc2036c0dc4077a19201da051c28f0a5a053203bd03f07f6044c3dc4065807e03a4149806500b61742032c03f01d20a4c05781f103a6010c40687c5022202bc15d8065002e48b40c9923a807f0a3c1498033219200fc08e810304b209ac08c81370ba221d431e887b01ba41742578076807f00fc05b80a900660a3c14980a310ea160409085c30d6e423c0f9810f0452063c0d888391e46073c4c340a38146423c0f981e71ce5028e13584ad03d6155438491bb04fa161a01fc033051e0a4c0b690c9014600fc2aa908f237640fc13e8dcf0b86040444440a3a1920a3c14980a3023204dc090c5810c9a21d42e1870e814705b4019828f014609648e481190aca15bc09b81c106cd00fe019828f0526048413581370146472401f412b845220e47918167039e261c250812b24f1059e7fc8f2b04723f9a0acc285041d053638788931ee904ce38787a2824309ac73981f32392079a08ec55527ea07c492b4111897650aa087c28f254a434a06bd27901ae047c7248f9503f23e6a06bcec31d7207e470440c1818206fc06b80af25fa4c8414792a50326216c00740d7851e0962060c0c103d649cc8e981928183035c0df833f0e361aec02e80d5021e030420182170d59043e02e80d7037e0cfc93981eb0ca24e3420c86350c7a18ec28040d783d649cc0df80d702ee22ba06bc0d7037e4ebc93981eb02ee096c86d810f099a066c05c410f837e0cfc38d820508cd042e631807b05b50426217812907f503fe03d817a81af155414480d680c7422c2758063059903c63b284ed085903ae99684f71bfa051408740d7a74614fa060c05d01fa42543288467075a108400885eb0be64a941e3828f0d59028e06a80d70182095a032d30d00c9028627e843302120b2204ec0dd0476016c04cc63d0129025e22984510489025610284d281270e1406e808d099d022e0c2800c80ef12c402c405580aa025c04940559cb202746b5401d843e06f42d3819d0346080c395400b80160a3c82e400b8e26022c18580330b6e002c148809500ee007402a805b01320284550862b136e2d7c5ae84310fb90286312902708d210ec051946b01421df42f0872d2255028e312902708d2333c03b8b6c814318948138469199e10ec55187dd137102665ad80eb17062a945c089bb088e1f7202ac30b001602b404a905d04e6004c2e8851b0a56223c04c805501d644e458140998c5644e457f40558116004c2e8852b003a0c2c01985b700160a4404a8625204e11a403b8ccf0341002e185803300aa002a045c30b00660156135801d8b5a004c00e400b812a01dc019800b0856015404c86db008e121c303844d162629345e580f9192213541ce808b0dc9026602a800b012a00cc2db8437087605f202ac00b08560254312902708d241741398077006616dc02a86db090e026439d80a117c62c740be84d50c160562050c2af086a0bf41b984d50afe2ca452f854b0215026607c843517ed0156005809500ee00cc5378c491676324437284d508561b6c02384870c1630a439d808a80171894813803300aa002c04c84911851026600580950c4a409c23480fb01324814374868b04e90266312902708d2417413980331462087c2dd8a5e80170254312902708d24174139800b01f60284854832721d6289a005c047012a01dc2a380550c4a409c303865b0efa4264005849114c5002e04a80770a8e4174139800b19222a5202ac0950c4a409c234905d04e601dc019809900aa160c050804726da1f4c51440a18b060bf48ad40558c4a409c234905d04e600cc02a873b06e61d440de821f146101560198a6f1676037c82e8273006606f4648805502ce1b940cc823d0bce16cc627409981322c7452a8f4b17a1026604c8a27023a2c4a04cc09914a2293430285b28133037c0de80551c9e059c6538bcc803b1fb49fa801d0166026204ac0130b5a16343614013812a004a045c6490e2d0226327808880ab0a04281404f824221da01ec46d03c900e60fe80548013130c00440298c8e06aa00fc6430a7900761088200803709843544013842a0a4c01c803d042a003c29b8039003e156c146802900660a4c00992a504aa09642f685f50bfe032c7e8814d10aa00448e480ff08c2078c24b401380720854007828d0052084414980130142022c29b801f034a0faa009c00f0a6e007c2ad81a50066035c027801d0036005405f874b07d602e422e82b300260be41af82a50545028610882930222085400785370072156c146821100660a4c233858d06820bbc1358d050962))) (q (q (ReplayFast.packedGroup 6 0x4f20c2c67f02410046110801080ab123c02a417d86de07143f240c382fa1a0c34080c282ab06147b08e4902aa3f1a0c2c76f0f9d058637486af0d161b9438f843d258212a406f847102c1034e0fe847c802317fc1118301002102660c28b6701a619f45b1818516ce034c009867f16ba0e1406e80990ba106160c2800b16c50616069868316ba445c283415b98a611bc631415182a2043433f8a888083056c02041818206087c0884033806609f2002c033000905f6019826682f300cc33d4177806609920b9c033046905be019820e81c300cc070416d80660e820b3c03304d5056601982d082af00cc1ad415380661daa0a8c0330ecd053e01982f0829b00cc0c0414380660f320a0c03303c504fe0198fb6827b00cc81f413780663182099c033171104be0198af8825700cc5754121806628c208ec03316a9046e0198b92823300cc617411780662a2a08ac0331879044e0198c38822300cc5a8410f806631aa086c033150d04260198c76820700cc5d240ef80663142073c03318e1036e0198ae081a700cc5b240cd80663072060c03308c500b6016946703760974186830f0446004205ec47d017a1ab205bc0b70296055c7aa40b79f4204fc7ba40af85e61b3445481d081530bcc11982f680d71a64035944c807f00cc4d980af136a00fc33e89b0807f02bc4da897f0b5202a44d6803f13560a1c01580d3134a26a423a89a6807f00cc05489ad007e26ca057c0af23ba02a424489ac815f268c00589b1006626cc2bb89a70fa625fa054c03313661a0c33f89b1001626d2043c0330551000e00183eb0bde021a028c05108f9029637480df08e203d40b49258803b1254052801d015214bc86e840481531a0c114827b037a02bc054907a815f09a43de401d84f61a0c1148625014a18fc28d801d20f6087c0de80a9227e14bc293828d051e0bd486e80af15a62b242e28aee815f12540de82631aa62074682881902fe1ecc8b981ea815311a460b8af50886098c727936d189a123461a40a58c06184c83d8683045206f423480a5086221f486e9126814b1a0c11480a504c62b7c5648aef091a13543f78ad2814b1a0c11481bd226a1b9489d871f0f1202944038c47182212340d78c32814b1a0c329842b0b7a1fca051c26904f606f421f8e508127004c2d793068123087413f8248805f097c10e802e811f0344011408ba2b2086203fc1430e5d01e621f80f722fa0ad203bc2250526030203ac4850449019e102848109990196873805480bf11dc31186430626195402f406380f2043202fc21f04ee0e94445820b074a3f2a02dc0750ef60afa02bc449088a091202ad0dd0b6a0c24993801900c6014e95794790b61014619783350da5013602681171f0501360268ddb0236367a026c12f0fd1011607a84f280870ffc112403f8902024a01cce850282382201bc205219900d604785d08063034402f4025a36e120418484550b26447c1bd83430d9a033200bc0330071001e629800718d90056149828f002a00941d480af264203a40348279006a00c400b80432485005e1478015004a0ea499080e9015e01a413c80350062166c7e781c9002e03541498053059e00fc25f82e500860aac43581050f6208cc4558483032600dc872936f008a434c0bc818b009a00047648f370a5a02940d6820c809b154c81f40318b36513c9f7869f020a00c412a403f8b36030438584ca804b009401f805b0a2100fe14980250206005c147811d002a035408385d1007e00cc06e905d053a013441a815900a2019c2d7832880a300cc1549356809b14ac29b80dd0066041c02685af05ae019c36d813c809b105c154813c807f009400b829309690096012803582021442012c017006a00941b14035802a03541478293009a014402a8035007d01462608510807f071c087804d007e005486d8033004a005c06a828f03fa1304240848503220da49ab81cb027900fe00a90db0066005c147829302da14440fd835b00ad009600b8293004a02dc02885dd00a2009405b816b002e00541478293007e1ec40328033229609ac86d90d300ad019601f8833002a014401280b702d6005c06a828f21b61c3c7309017045e3cdc24f8090807f0144012816b002a0a3c14992a521c6063c0328033021e00fc86d822902ce3c8c41c81cf13f6283c33f8a0c80cb014401280b702d60a3c8718017002a03541498033021e436c02b818902b220d202bc76b05e207dc03f816680a3009405b801501aa0a3c149804d00aa00d40284055820e041499e8e41083a164404583b480a300940b5804d00660054149810f00a20d6c019816b038e07ea028c28f02d6436c01981c704ca07ec3b58167040e0542026c01521b600cc00b80d5051e0a4c01f804d00a24a94087818f00e604aa028c7b11c82434c0c7812a809b00cc01f822903d6155438491bb107200d43478e4110e24d5a01fce73207e00d69528306804b005c00a80d501e60a4c0b6800f00a2153c40682cf05ce00949788033007d009624a80d5004a04240198e73018240fa012c025051e0154296804d006a057c0ae90db1c2500d6012828f1cc242c480b901f212240647648035036a015a026c05505fe401480e8ed3206e399c0da80ef106d00fe14781650676164401f81eb0aaa16548dd853f207e1a3c115909102f900fe739822b183a) (ReplayFast.packedGroup 6 0x12c003402981f600a2025d48f03ad01060ae80408093004c67c404780120382014d0a90496150c85640258026505200ec58d09b5006e00e801a800f001c5b8402188f214ec2a0824e803b08a4142801908f2001c01e843f01ee19fca3080230efa19745b8801d003200f421f800707fe1214564807710ad0076003828500322fd44048a5c8037001c60f4019800e00740e38175003a006c024803d000e006c00c8ac904de3f4406a8015011a1ab4366931719e6025a00ec01d2892006a00ec01d003600641148007007a008406f848116e2307c0cb847b19860094046822520ea3d341f9839b0caa2e12012c21f02ca03d408740218032007e0038bf4803b0614114868f003200f400e8c3b18c602942eb401d8452087c00c861d013630b423d80f52926054200cc007008e437402580188037001c023401982ea001e00c801f003a00f4003844315f6483c0b480f50035007e114801f00420074003849502b60064629839f007a181c321802528b21cc48e992a317ce486457d4021803e007401e800700f6008433f8025800e30ec31180df20a6030a010c01d007a001c22180250cfe2bec90781690436008407981310d4a1b443a74021800e125409f80730041009600e803d000e19fc8e6803c803f0074003849503090076a24831904520a2401e80070c0e43740c5801d007a001c221860716f6091c5c383f5035e1c7487d87630a9a463c01440198136001e01e8451003e0064114805d00de001c012817b00c200f456f856707e6022c08080948117059407b8176803f0174114806f00c2186c1ce8007004a05ec01e8607032a086c7fe8c4d003e1c848c1808b188d01761148007007a01bc0308025184e10dc0bd839f14ce086484b910e804b001c0128a67073a01bc030803d000e017412080ff004a181c2288a1f0452186c01e821b1ffa007c5408721230629ec045c4d50afa1dc202ec025015a01bc030803d0c0e09fc02e845104d203d4583878f28d2152c29d913124c101760038a67004b01bc030803d050e017401285610f1e41bc3e1402580ba001c00c803d011611a401287d30b0603e2045c05d00de018407a853104510176003805d16f601bc07f80610b52022c3be9059214608a2045c03d000e114400c8607291627a40df8ad328b609bc068808b1da5017600c848100ba00f4228806f00c2001c07f85a901460062012c455004a08c2051c0f3007a08a47e880df09e205c47a6405d80de018414385610f1e1a1c00c9295014601745b140a3803200f40cf8049027901be88b801880c3018457d80d1007a09bc2288007048203fc61d839d0032181c11486230436007c38c83c307e601bc50781bf00ee516c045c1fd1da101be01e8451073a086c311801f0e42190c2c287270ee231b426b922e80c32e9c57d920f007a114400c80f50036059404682692695011607d806104c608742a18541049a450497b40078032012c11490dd007a11440038c53050a12140378b87008609a40b2804515bd01be00c804b000e08a403789f5037e474c53692a3035231340ce803d15be516c137838e80df00640258adf007a2dcc3c186d104e2006402582290436517c0c380ed188d001e1cf803d0032012c228822921ba181c242806f01da463c0038893200101be01e80190096114411490dd01da0ffc003807708f206549d6899c8033033400c8c41073e310407b806f17222d0453a808b21ba075a045c2811882318c0ad93d70c3a505a037c03d04d2022c63190dd185a028c53a4019819a00f430380e7048209a45a08ce703be09dc89d8c2d0f121e5c86e83a70cb6201c631853b0926315c30e866f0606174c23480190852003486d828b00de048a073cb9100f6039c0df80cd007a2ba4a2d826f01a2060c76840e794ea00f44fd82710b0a181c3e980e718824eb403c810b21ba30b2073c03d13f616143e98b9116e61df482c807b1682443c0e38c62819b114401e409b8cfe00f604d803d019a4c2408440cd8226039c09b80ef01ee040c14280cc8207044c0d5403d84e6044c073813701de03dc01e810305120424066c3c5019900f6089813701ce03bc088809b007a0432089c09b090a026c1ff80150449039e04d80e7009604da073c0e7013611cc086d0dd0211039e04d848b021a026c83980f3022604241d3862f01ce1864912812f020603f43c991370452175415b83a3173e07fa097c113021214c40884113a1ba026e088809b0212071c88b8160821f0a147ea84f10d56152c927409b822604bc066839d021a086c23d864501be188c912879119b21c7c42887e307b6043c04d80e682ef11ec7ea84f10d56152430a416182261894081822904ee060409b939901de03ec0b0909f0219051e0c781771cce051c80e418f9f4238f40af8faa80a716d4029417782964ee20a8c15102ed06160c78190806f0ffc01b417782a629d208cc3ff040901d61ff8074822b05dc08c8681022905de33e86831861027e04f81770502064a0b9c1dd02e5027e0c28665013d06161428287030906ae332817680ff0e140f0807f0969069e36681a3a1920cba0d0c473036d066e14282811311065e7e880c91555064e0a88a7883232e540ea8ba6831f063c340867f0205063e383811a82b70b6c0ad418b815a299c52e91f514d905d660f8175019906260a6816d0d02)) (q (ReplayFast.packedGroup 6 0x1d4025802b006615dc3048047050e2ccc03c80371679014e0e38285002a01d41408a69005600cc304826f0aee01e401b8a70808f19f4519402b80de04741408116801b130401580d5001900ae2428357098207f47e88021092e04b406a8052801b0a341ab81fd0d5a1ddc015800d0d8216fc86d8046801b07f43568377005e1ddc1958107066e0afc2428069100a0cc41ae829f001a0ed2012c0d500ca009404a406580ca07f42428107100a134c97980470b7e1b0419686370c62094405e406583fa1b341ab87050b860dd201bc48100aa019c1848015006e00047e8806480cf0054033406f850e0a1409040658806120432786350c76040426784190542094414a80ab0045018e082805480bf362c1c181450292358a013c0a702f9008e011802680ab00540d3829b0082010c0724041802a01042ec8141018e0552020c041061210a41d380c8808300540d3829a8047008c020405389d20c92020c0411c2a05247884027804e0b7a01cc03901d5012e019816f04de0472024cee9023e3efa023c031266d011635680d901e100e61588764806715ec0f6403196c2049c0968e9a805f06fc00040278b962052010d465000b1d6c0174001802a0004010933d020a0014013927b0a3e00c43488052804f000414a80210002001400586910066035405482f7018a018a002c02700020084082841706320354002804e8063000414a40278002009a017d2811e1d009e00982948017051c88691690d9a02fc175400180420414005800101aa19d2000c0010042041c082800b083e00bc01386710515000601082330196226c082800b082e0a3401790e50062008444d86cd115608cc0528001031a1dda017c0210d9a22ac44d8233020a002c20b828d06ee00bc000801e805f008444d8233019600c2000c6c10002192c1c3811f0071000600086c50b821d7a005c28d0042436c017800b051500be01080d5005e00c427f86cd0cc100c60828107076a18e43198419017900be8c680208053015c038805d00f5008e020814b02be383a010c021002a00a401185d90061008600a8031040a0024010802f007718f400f402f804200c400a90c9001200ec1e04021802a00bc14680b7004100ee01880150c7a0812014c4690041000e02f8002804300540d18015005e00847aa80f500623eac0fe80290d9a05f41ef80471a0900860188015005e05a4864832f0d9a028443381fd02760084095808f1d1900c600a802f024a11f406c86cd02f900be00a80310016059c0178031802a01140258049007605b40768479006213f201dc015008a012410990dd029a00ec86481f508fa0634060404b80961f6406d404b84de0984099404981ea03dc0bc826f15490116011848f01da008c018c1fd219211f2017c28b013500a6010811a80470e44011813f07f20b72011c39107f20a6c03f8236804300a4010802328922e02011c023289200a2011c02921ba00846118b3503be008a014c029029a0084018802f17020734622827f012219f489d87890f2e4d842d58bc9187e012c024402f805200c40178b9501ce12c458280cf008a1b7c02a809926c21df482c85ab111e01bc039819922522dda02ac02f01ce0222022c78926c2022404c402f829a00a4018821d005e015402286e522761b443c48023028603cc403817f00fa316202ac14d005200c40178577043a008c0a180d10f0100fe1aa85c8805f03d4304827f0cfa024489d87890f2e4d842d580550c3a019401f804b00ae2f5401789ce80cb012459f40558cde14ec1cb865a80632a9c57680f5152e14c450d4029872e11a4014806501ea43740a6802100622b6462280910cfa44ec00980930f1201842a3833c806343740a6803115da01dc304857700aa196a018d0770cfa00c2032d0dd08d200845c080e720ee00c604587a0805311a4010802917022ddc23d8065172900a6234814d01ea00a423d803115da182403b85770cb61df43c390990d4e432c0a58b2f004501de0458bdd26c201563be9099008b1a6c53c403188d2053401090e70062015456c403188d2452c13980f505a61824234913b0f12196c2bb8076805311a45678609005244ec3c493610cb603e42bb808a80531a6c532402180424544018814d0042437421f800b0aee03740148aa716ee182403c403180421a0c0054021806219fc018879d08f210fc07b8aa7160a12c401084d080630114558816d172a00c45ba404582da10fc0228aed08de00a413b8a9e808b05b421f80f70c12011423790a910da1ed42b84045808a008a079c26f28bd03be1d383f080ff0464938400780fe001a076c5b70311039e2db818481c3082400340138026001a06ec5b702e5027e2db809e8093012400340038006001a035c06b000d024e0498006813b02740034035806a001a005c00b000d00ae0158006811302240034025804a001a066c3f7000d030e15e8006815b1a64003406d80da001a052c533000d028ea1f800681374edc003401d803a001a04bc0dd000d0236a1c800680fb01f4003408b87ca001a03dd257000d01de379800680e72404003406f8bce001a030c6c7000d017e0d2800680bb16bc00340578b1e001a025c58d000d00fe2c48006807b14dc003401f8ba2001a00dc19b007d006602b8158800f006c00390dd003d001e00d8019080e00f41e5822900be) (q (ReplayFast.packedGroup 5 0x4324005800f001a004400a8001000a0a340124011802a002c069800f801e0044005400f801e002c01582050ca200dc02a800504a2010c31a863b07620a82007c00b001a0054267400d80160034260802b002100360058009001e0894006847d0002006405983d728b50066005800f044a00340048124801f002c00484bd00aa436c06a86ad0d9a00e2005d0c9002a002c00d87a10032003c3568777009248f4058930121b6170c99b401b801e009c005801b082e00b42878419004100b600081c702c60014129828d067e00b2013c6ad0036193c366800f21b600e420e802706ee00bc01f4027801e002c00d80218c9e00040028251051a0ed4013400f88fa006c3d0800f00a1006e00a801b038e474c002828d0282176435686cd21a6035c0a9400b80160054010401b820a006a010c01b0042176435686cd0065008600d80170d5a050436685df262d006e2ec847c8017002c00a801b065e1b34072817c8037006c00a800b2892105c7e8842d0d9a21e40a780df0229006e00a800b289211f435680b91fa21b340109317051a00c42df863d0d81002e00a907720e618a4a24841701de00f400d828b0015006e20b864f000a03f404287a1001e22441a8801a807b1b34000842d01fa038a019c0450bbe00e2013c5a3023e0fea008c03700c5003e0078033082e00541b680012192001414683df00760a5c3668524801f00cc20b80150c9e0db40088013003e0234056803d00020334020945b001e0a740ab8027065d00460008005051a00cc20b8011002a011c0ab848b01ca05f436685c30695011e20b804a802300cc00a8047082e0cbc19c808100020c0c0df82e304b60d74008404b86da0102023c2270001010686484b28067000400a836d000a010400090db0082094420c864f051a0ed42b4801e805b06840ab402b851e001600a80050529008e36686ad00c21e82002c02b000a00b4019853f0446436c06a804f05aa008a019c6970ee500b6348802b805600b40fe8054805b070c01680050d9a0132016c02b000a04d419182930982079c04b402b800a01640b4802b005a00cc0a08fb28067432404380e9100500ae00a80330026001402c908f005600ec3cd4033800a00cc14990c9016900ce8478005006600540154033800a01640b480150f3618f42d1402b80aa02ec0ec80d90095006e3d0833300b5001613981c7002a00148478257044609cc015801b006609b40718138800b09cc00a83c921b6071c0158015000a011c138801a808f0054139809b008e071c04f4047808e09cc02991c902d6145a029c015015e008c0218fd080970d5c1914047802a07f404e8053038e) (ReplayFast.packedGroup 3 0x8015038e00240058057000600141298107000e004c06a80290146436c00680c300710036001800b0a1e00d404187a0801300240058003000a094c083801301aa436c00680170d5a497402e801c801b001c005842d02ae068403681628013002c00180070d2203540114007801a000c10280090016001c348803a800f00340fe800b0006436c08380d501d610b4094805f0026001a006c00b0139000e005800f00ae003400980030145003e00690c90016000412d8223001e1c94015847d01c202ec00980e3003e05f431e84b302ad003e00090c900560cba006d0c9001615b42b28015005e0cbc24c806a8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31208 : (runProg 6 (evenMask 217) (s31208,get4 s31208 0) p31208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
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
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6096 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h92 h94 h96 h103 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31208 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4232 u87 87),(R Z7647 u94 94),(R u1 Z7 1)⟩,⟨Z1153,Z5178,Z1153,Z1153⟩,⟨(R u124 Z2276 124),(R Z5764 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z2945 121),Z6886,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z264,Z4388,Z264,Z264⟩,⟨(R u15 Z1570 15),(R Z5303 u87 87),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u103 Z2429 103),(R Z5989 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u64 Z3272 64),Z7044,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4602,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u117 Z1903 117),(R (R Z5421 u91 91) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2610,Z6394,Z2610,Z2610⟩,⟨Z3674,Z7180,Z3674,Z3674⟩⟩,⟨⟨Z873,(R Z5059 u87 87),Z873,Z873⟩,⟨(R u103 Z2061 103),Z5559,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2760 53),Z6743,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3875,Z7365,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4273 u90 90) u106 106),(R Z7743 u94 94),(R u65 Z34 65)⟩,⟨(R u121 Z1279 121),(R (R Z5206 u87 87) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,(R Z5788 u106 106),Z2342,Z2342⟩,⟨(R u57 Z3014 57),Z6914,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4474 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1712,(R Z5328 u90 90),Z1712,Z1712⟩,⟨Z2463,Z6110,Z2463,Z2463⟩,⟨Z3424,Z7074,Z3424,Z3424⟩⟩,⟨⟨(R u14 Z665 14),Z4633,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1946,(R (R Z5465 u91 91) u106 106),Z1946,Z1946⟩,⟨Z2678,Z6486,Z2678,Z2678⟩,⟨Z3722,Z7202,Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5087 u90 90),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u57 Z2091 57),Z5579,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2808 53),Z6773,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3958,(R Z7444 u94 94),Z3958,Z3958⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4309 u90 90),Z7823,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1447,(R Z5230 u87 87),Z1447,Z1447⟩,⟨Z2359,Z5819,Z2359,Z2359⟩,⟨Z3105,Z6938,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z421 65),Z4506,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u103 Z1796 103),(R (R Z5373 u90 90) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2489,Z6218,Z2489,Z2489⟩,⟨Z3534,Z7112,Z3534,Z3534⟩⟩,⟨⟨(R u15 Z710 15),Z4668,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1973,(R Z5490 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2724 53),Z6586,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3776,Z7261,Z3776,Z3776⟩⟩,⟨⟨(R u117 Z1059 117),Z5110,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2158,Z5675,Z2158,Z2158⟩,⟨Z2878,(R Z6796 u94 94),Z2878,Z2878⟩,⟨Z4157,Z7477,Z4157,Z4157⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4346 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u14 Z1506 14),(R (R Z5276 u87 87) u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5848,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6992 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z517,(R Z4574 u106 106),Z517,Z517⟩,⟨(R u4 Z1837 4),(R Z5395 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2560,Z6326,Z2560,Z2560⟩,⟨Z3589,Z7146,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),Z4702,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u103 Z2024 103),Z5527,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2743 117),Z6704,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3823,Z7303,Z3823,Z3823⟩⟩,⟨⟨Z1105,(R Z5156 u106 106),Z1105,Z1105⟩,⟨Z2224,Z5694,Z2224,Z2224⟩,⟨(R u57 Z2928 57),(R Z6843 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z4190 u87 87) u90 90),Z7554,(R (R Z4190 u87 87) u90 90),(R (R Z4190 u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4240 u87 87),Z7656,(R u65 Z21 65)⟩,⟨Z1205,Z5183,Z1205,Z1205⟩,⟨Z2310,(R Z5769 u106 106),Z2310,Z2310⟩,⟨(R u57 Z2953 57),Z6897,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4398,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1583 96),(R Z5309 u87 87),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2435 103),Z6014,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3333,Z7053,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z653 14),Z4608,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5427 u91 91),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2634,Z6416,Z2634,Z2634⟩,⟨Z3689,Z7185,Z3689,Z3689⟩⟩,⟨⟨Z885,(R Z5072 u87 87),Z885,Z885⟩,⟨(R u103 Z2066 103),Z5564,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2780 117),Z6748,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3879,Z7383,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4286 u90 90),(R Z7755 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1294,(R (R Z5214 u87 87) u91 91),Z1294,Z1294⟩,⟨Z2347,Z5794,Z2347,Z2347⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6920,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4481,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1738,(R Z5334 u90 90),Z1738,Z1738⟩,⟨Z2467,Z6133,Z2467,Z2467⟩,⟨Z3458,Z7079,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z669 14),Z4644,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1952,(R (R Z5471 u91 91) u106 106),Z1952,Z1952⟩,⟨Z2695,(R Z6540 u94 94),Z2695,Z2695⟩,⟨Z3729,Z7221,Z3729,Z3729⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5093 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2123 121),Z5586,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2821 53),Z6780,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4128 u90 90),(R Z7449 u94 94),(R Z4128 u90 90),(R Z4128 u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4314 u91 91),Z7840,(R u4 Z150 4)⟩,⟨Z1470,(R (R Z5248 u87 87) u106 106),Z1470,Z1470⟩,⟨(R u14 Z2363 14),Z5826,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6942,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4553 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u103 Z1803 103),(R (R Z5378 u90 90) u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2498,(R Z6253 u94 94),Z2498,Z2498⟩,⟨Z3543,(R Z7128 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z714 15),Z4676,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z2004 103),(R Z5498 u91 91),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2728 53),Z6610,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3783,Z7283,Z3783,Z3783⟩⟩,⟨⟨Z1076,(R Z5128 u106 106),Z1076,Z1076⟩,⟨Z2162,Z5680,Z2162,Z2162⟩,⟨(R Z2906 u128 128),Z6810,(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z4162,Z7484,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4353 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u14 Z1510 14),(R Z5284 u87 87),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2401,Z5856,Z2401,Z2401⟩,⟨(R u64 Z3218 64),Z7003,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4584 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1853 68),(R Z5399 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2581,Z6342,Z2581,Z2581⟩,⟨Z3595,Z7159,Z3595,Z3595⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4708,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u103 Z2028 103),(R Z5543 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2748 117),Z6718,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3833,Z7323,Z3833,Z3833⟩⟩,⟨⟨Z1121,Z5161,Z1121,Z1121⟩,⟨Z2237,Z5701,Z2237,Z2237⟩,⟨(R u121 Z2932 121),Z6848,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4206 u87 87),Z7574,(R Z4206 u87 87),(R Z4206 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4249 u87 87),Z7685,(R u65 Z26 65)⟩,⟨(R u96 Z1223 96),Z5192,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2320,(R Z5775 u106 106),Z2320,Z2320⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6905,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z334,Z4405,Z334,Z334⟩,⟨(R u96 Z1640 96),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u103 Z2444 103),(R Z6064 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3351,Z7060,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z657 14),Z4617,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1924,(R Z5445 u91 91),Z1924,Z1924⟩,⟨Z2649,Z6442,Z2649,Z2649⟩,⟨Z3707,Z7193,Z3707,Z3707⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5078 u90 90) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2071,Z5568,Z2071,Z2071⟩,⟨(R u117 Z2784 117),Z6755,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3883,Z7392,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4292 u90 90),(R Z7760 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1312 u28 28),(R (R Z5220 u87 87) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2351,Z5801,Z2351,Z2351⟩,⟨(R u124 Z3086 124),Z6925,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4488,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1762 u106 106),(R Z5339 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2472,Z6154,Z2472,Z2472⟩,⟨Z3467,(R Z7085 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u14 Z675 14),Z4650,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1963,(R Z5479 u91 91),Z1963,Z1963⟩,⟨(R u124 Z2703 124),(R Z6550 u94 94),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3737,Z7234,Z3737,Z3737⟩⟩,⟨⟨(R u4 Z982 4),(R Z5098 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2131 u106 106),(R Z5666 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2843 117),Z6785,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z4136,Z7456,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4329 u91 91) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1485,(R Z5252 u87 87),Z1485,Z1485⟩,⟨(R u14 Z2367 14),Z5833,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6950,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4560 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u4 Z1822 4),(R Z5384 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2505 u128 128),Z6294,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3566,(R Z7133 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z718 15),Z4686,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z2009 103),(R Z5504 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2735 53),Z6634,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3789,Z7294,Z3789,Z3789⟩⟩,⟨⟨Z1090,Z5132,Z1090,Z1090⟩,⟨Z2196,Z5685,Z2196,Z2196⟩,⟨(R Z2910 u128 128),Z6821,(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨Z4169,Z7493,Z4169,Z4169⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4362 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u14 Z1520 14),(R Z5291 u87 87),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u15 Z2408 15),Z5864,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3257,Z7027,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z564 4),(R Z4588 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1860 68),(R Z5406 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2599,(R Z6362 u94 94),Z2599,Z2599⟩,⟨Z3632,Z7167,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),Z4718,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2052 u39 39),(R Z5547 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2752 117),Z6728,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3840,Z7339,Z3840,Z3840⟩⟩,⟨⟨(R Z1126 u94 94),Z5166,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2241,(R Z5754 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2936 121),Z6854,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4217 u87 87),Z7597,(R Z4217 u87 87),(R Z4217 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4258 u90 90),(R Z7736 u94 94),(R u65 Z30 65)⟩,⟨Z1235,(R (R Z5200 u87 87) u90 90),Z1235,Z1235⟩,⟨Z2328,(R Z5781 u106 106),Z2328,Z2328⟩,⟨(R u57 Z3010 57),Z6910,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4416,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u1 Z1663 1),(R (R Z5321 u90 90) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6086,Z2459,Z2459⟩,⟨Z3357,Z7065,Z3357,Z3357⟩⟩,⟨⟨(R u14 Z661 14),Z4625,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1933,(R Z5449 u91 91),Z1933,Z1933⟩,⟨Z2665,Z6458,Z2665,Z2665⟩,⟨Z3713,Z7197,Z3713,Z3713⟩⟩,⟨⟨Z917,(R Z5082 u90 90),Z917,Z917⟩,⟨Z2082,Z5573,Z2082,Z2082⟩,⟨(R u117 Z2788 117),Z6766,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z3906 u87 87),Z7428,(R Z3906 u87 87),(R Z3906 u87 87)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4298 u90 90),Z7782,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1358,(R Z5226 u87 87),Z1358,Z1358⟩,⟨(R u14 Z2355 14),Z5812,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6933,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4494,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1787 u39 39),(R Z5356 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2482,(R Z6196 u94 94),Z2482,Z2482⟩,⟨Z3500,Z7103,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z706 15),Z4656,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1968,(R Z5484 u91 91),Z1968,Z1968⟩,⟨(R Z2715 u84 84),(R Z6564 u94 94),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3753,(R Z7251 u94 94),Z3753,Z3753⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5105 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2151,(R Z5671 u106 106),Z2151,Z2151⟩,⟨Z2865,Z6790,Z2865,Z2865⟩,⟨(R Z4149 u106 106),Z7470,(R Z4149 u106 106),(R Z4149 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4340 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1497 u94 94),(R (R Z5269 u87 87) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2382,Z5842,Z2382,Z2382⟩,⟨(R u64 Z3174 64),(R Z6972 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4566 u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u4 Z1831 4),(R Z5390 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6312 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3574,Z7139,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z722 15),Z4692,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z2013 103),Z5523,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2739 117),Z6666,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3803,Z7299,Z3803,Z3803⟩⟩,⟨⟨Z1099,(R Z5149 u106 106),Z1099,Z1099⟩,⟨Z2212,Z5689,Z2212,Z2212⟩,⟨(R u57 Z2918 57),Z6827,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z4182,(R Z7522 u94 94),Z4182,Z4182⟩⟩⟩,⟨⟨⟨Z228,(R Z4368 u91 91),Z228,Z228⟩,⟨Z1566,(R Z5297 u87 87),Z1566,Z1566⟩,⟨(R u15 Z2417 15),Z5958,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3261 u128 128),Z7037,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4596,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1865,(R Z5413 u90 90),Z1865,Z1865⟩,⟨Z2606,Z6372,Z2606,Z2606⟩,⟨Z3644,Z7175,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),Z4730,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2057 103),Z5554,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2756 53),(R Z6738 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3866,(R Z7357 u94 94),Z3866,Z3866⟩⟩,⟨⟨Z1135,Z5172,Z1135,Z1135⟩,⟨(R Z2266 u60 60),(R Z5760 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z2940 121),Z6875,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4224 u87 87),(R Z7643 u94 94),(R Z4224 u87 87),(R Z4224 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4233 u87 87),(R Z7648 u94 94),(R u1 Z17 1)⟩,⟨Z1155,Z5179,Z1155,Z1155⟩,⟨(R u124 Z2285 124),(R Z5766 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z2946,Z6888,Z2946,Z2946⟩⟩,⟨⟨Z270,Z4392,Z270,Z270⟩,⟨Z1571,(R Z5305 u87 87),Z1571,Z1571⟩,⟨Z2430,(R Z5990 u94 94),Z2430,Z2430⟩,⟨(R u64 Z3278 64),Z7045,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4604,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u117 Z1905 117),(R Z5423 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2611,(R Z6410 u94 94),Z2611,Z2611⟩,⟨Z3675,Z7181,Z3675,Z3675⟩⟩,⟨⟨Z875,(R Z5061 u87 87),Z875,Z875⟩,⟨(R u103 Z2062 103),Z5560,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2761 53),Z6744,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3876,Z7366,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4274 u90 90) u106 106),(R Z7744 u94 94),Z35⟩,⟨(R u121 Z1280 121),(R (R Z5207 u87 87) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,Z5789,Z2344,Z2344⟩,⟨(R u57 Z3015 57),Z6915,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4476 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1729,(R (R Z5330 u90 90) u106 106),Z1729,Z1729⟩,⟨(R u64 Z2464 64),(R Z6129 u94 94),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3451,Z7076,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z666 14),Z4634,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1948,(R (R Z5466 u91 91) u106 106),Z1948,Z1948⟩,⟨(R Z2692 u60 60),(R Z6534 u94 94),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3725,(R Z7205 u94 94),Z3725,Z3725⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5088 u91 91),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2093 57),Z5580,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2810 53),Z6774,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3971,(R Z7445 u94 94),Z3971,Z3971⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4310 u90 90),Z7827,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1450,(R Z5231 u87 87),Z1450,Z1450⟩,⟨Z2360,Z5821,Z2360,Z2360⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6939,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4508,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u103 Z1797 103),(R (R Z5374 u90 90) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2491,Z6221,Z2491,Z2491⟩,⟨Z3538,Z7114,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z711 15),Z4670,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1974,(R Z5492 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2725 53),Z6596,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3778,Z7262,Z3778,Z3778⟩⟩,⟨⟨(R u117 Z1067 117),Z5111,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2159,Z5676,Z2159,Z2159⟩,⟨(R u64 Z2879 64),Z6803,(R u64 Z2879 64),(R u64 Z2879 64)⟩,⟨Z4158,Z7479,Z4158,Z4158⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4348 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1507,(R Z5277 u87 87),Z1507,Z1507⟩,⟨(R Z2398 u78 78),Z5849,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6995 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4576 u106 106),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u4 Z1838 4),(R Z5396 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2572,Z6330,Z2572,Z2572⟩,⟨Z3591,Z7148,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z731 15),Z4704,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u103 Z2025 103),Z5528,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2744 117),Z6714,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3829,Z7304,Z3829,Z3829⟩⟩,⟨⟨Z1108,Z5157,Z1108,Z1108⟩,⟨Z2228,Z5696,Z2228,Z2228⟩,⟨(R u57 Z2929 57),(R Z6844 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z4194 u87 87) u91 91),Z7558,(R (R Z4194 u87 87) u91 91),(R (R Z4194 u87 87) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4245 u87 87),Z7674,(R u65 Z22 65)⟩,⟨(R Z1207 u32 32),Z5186,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2316,(R Z5770 u106 106),Z2316,Z2316⟩,⟨(R u57 Z2954 57),Z6898,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4400,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5312 u87 87),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u103 Z2438 103),Z6046,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3337,Z7056,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z654 14),Z4613,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5429 u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2635,Z6418,Z2635,Z2635⟩,⟨Z3691,Z7189,Z3691,Z3691⟩⟩,⟨⟨Z887,(R (R Z5073 u90 90) u91 91),Z887,Z887⟩,⟨Z2067,Z5565,Z2067,Z2067⟩,⟨(R u117 Z2781 117),Z6749,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3880,Z7384,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4288 u90 90),(R Z7756 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1305,(R (R Z5215 u87 87) u91 91),Z1305,Z1305⟩,⟨Z2348,Z5795,Z2348,Z2348⟩,⟨(R u121 Z3036 121),(R Z6922 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4482,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1750,(R Z5335 u90 90),Z1750,Z1750⟩,⟨(R u64 Z2468 64),Z6138,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3462,Z7080,Z3462,Z3462⟩⟩,⟨⟨(R u14 Z670 14),Z4645,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1954,(R (R Z5472 u91 91) u106 106),Z1954,Z1954⟩,⟨(R u124 Z2697 124),(R Z6542 u94 94),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3730,(R Z7228 u94 94),Z3730,Z3730⟩⟩,⟨⟨(R u4 Z973 4),(R Z5094 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2125 121),(R Z5663 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2833 117),Z6781,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨(R Z4130 u91 91),(R Z7450 u94 94),(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4316 u91 91),Z7843,(R u4 Z151 4)⟩,⟨Z1471,(R Z5249 u87 87),Z1471,Z1471⟩,⟨(R u14 Z2364 14),Z5827,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6943,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4556 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u103 Z1808 103),(R (R Z5381 u90 90) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2501 u128 128),(R Z6254 u94 94),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3546,(R Z7129 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z715 15),Z4678,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u103 Z2005 103),(R Z5499 u91 91),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2729 53),Z6618,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3784,Z7284,Z3784,Z3784⟩⟩,⟨⟨Z1082,Z5129,Z1082,Z1082⟩,⟨Z2189,Z5681,Z2189,Z2189⟩,⟨(R Z2907 u128 128),Z6815,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨Z4164,Z7486,Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4354 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u14 Z1517 14),(R Z5286 u87 87),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2402,Z5858,Z2402,Z2402⟩,⟨(R u64 Z3220 64),Z7005,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4585 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1854 68),(R Z5401 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2582,Z6350,Z2582,Z2582⟩,⟨Z3596,Z7160,Z3596,Z3596⟩⟩,⟨⟨(R u96 Z804 96),Z4713,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z2029 103),(R Z5544 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2749 117),(R Z6721 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3835,(R Z7333 u94 94),Z3835,Z3835⟩⟩,⟨⟨(R Z1123 u94 94),Z5163,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2238,Z5704,Z2238,Z2238⟩,⟨(R u121 Z2933 121),Z6850,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4208 u87 87),(R Z7588 u94 94),(R Z4208 u87 87),(R Z4208 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4250 u87 87),(R Z7733 u94 94),(R u65 Z27 65)⟩,⟨Z1224,(R (R (R Z5193 u87 87) u90 90) u91 91),Z1224,Z1224⟩,⟨Z2321,(R Z5777 u106 106),Z2321,Z2321⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6907 u94 94),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4406,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R (R Z5318 u90 90) u91 91),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R Z2450 u79 79),Z6066,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z658 14),Z4620,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1925,(R Z5446 u91 91),Z1925,Z1925⟩,⟨Z2660,(R Z6453 u94 94),Z2660,Z2660⟩,⟨Z3708,Z7194,Z3708,Z3708⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5079 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2072,Z5570,Z2072,Z2072⟩,⟨(R u117 Z2785 117),Z6760,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3884,(R Z7401 u94 94),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4293 u90 90),(R Z7763 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1313,(R (R Z5221 u87 87) u91 91),Z1313,Z1313⟩,⟨(R u14 Z2352 14),Z5803,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6926,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4489,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1763 u106 106),(R (R Z5353 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2473 64),Z6162,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3488,Z7087,Z3488,Z3488⟩⟩,⟨⟨(R u14 Z676 14),Z4652,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1964,(R Z5480 u91 91),Z1964,Z1964⟩,⟨Z2704,(R Z6552 u94 94),Z2704,Z2704⟩,⟨Z3738,Z7235,Z3738,Z3738⟩⟩,⟨⟨(R u4 Z986 4),(R Z5100 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2145,(R Z5667 u106 106),Z2145,Z2145⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6787,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z4141,Z7457,Z4141,Z4141⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4332 u91 91) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1487,(R Z5254 u87 87),Z1487,Z1487⟩,⟨(R u14 Z2368 14),Z5834,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3158,Z6956,Z3158,Z3158⟩⟩,⟨⟨Z464,(R Z4562 u106 106),Z464,Z464⟩,⟨(R u4 Z1825 4),(R Z5386 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2506 u128 128),Z6298,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3568,(R Z7134 u94 94),Z3568,Z3568⟩⟩,⟨⟨(R u15 Z719 15),Z4688,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z2010 103),(R Z5505 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2736 53),Z6640,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3792,Z7295,Z3792,Z3792⟩⟩,⟨⟨Z1093,Z5134,Z1093,Z1093⟩,⟨Z2198,Z5686,Z2198,Z2198⟩,⟨(R Z2911 u128 128),Z6823,(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨Z4170,Z7499,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4364 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1553,(R Z5292 u87 87),Z1553,Z1553⟩,⟨(R u15 Z2411 15),Z5865,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3258 u128 128),Z7028,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z599,Z4589,Z599,Z599⟩,⟨(R u68 Z1862 68),(R Z5407 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2600,(R Z6364 u94 94),Z2600,Z2600⟩,⟨Z3633,Z7168,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),Z4719,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2053 u39 39),(R Z5549 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2753,Z6732,Z2753,Z2753⟩,⟨Z3841,Z7341,Z3841,Z3841⟩⟩,⟨⟨(R Z1127 u94 94),Z5167,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,(R Z5755 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2937 121),Z6859,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4218 u87 87),Z7599,(R Z4218 u87 87),(R Z4218 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4260 u90 90),(R Z7737 u94 94),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),(R (R Z5201 u87 87) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2330,(R Z5782 u106 106),Z2330,Z2330⟩,⟨(R u57 Z3011 57),Z6911,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4418,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u65 Z1689 65),(R (R Z5323 u90 90) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2460 64),Z6096,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3359,Z7070,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z662 14),Z4626,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1937,(R Z5450 u91 91),Z1937,Z1937⟩,⟨Z2666,Z6462,Z2666,Z2666⟩,⟨Z3716,Z7198,Z3716,Z3716⟩⟩,⟨⟨Z926,(R Z5083 u90 90),Z926,Z926⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨(R u117 Z2789 117),Z6767,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z3914 u91 91),Z7430,(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4305 u90 90),Z7787,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1363 u28 28),(R Z5227 u87 87),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2356,Z5813,Z2356,Z2356⟩,⟨(R u124 (R u92 Z3094 92) 124),Z6934,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4496,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1788 u39 39),(R Z5357 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2484,Z6202,Z2484,Z2484⟩,⟨Z3527,(R Z7108 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z707 15),Z4658,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1970,(R Z5486 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2721 53),Z6570,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3756,(R Z7253 u94 94),Z3756,Z3756⟩⟩,⟨⟨(R u53 Z1032 53),Z5107,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2154,Z5672,Z2154,Z2154⟩,⟨Z2869,Z6791,Z2869,Z2869⟩,⟨(R Z4150 u106 106),Z7471,(R Z4150 u106 106),(R Z4150 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4342 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1498 u94 94),(R (R Z5270 u87 87) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2388,Z5843,Z2388,Z2388⟩,⟨Z3183,Z6973,Z3183,Z3183⟩⟩,⟨⟨(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R Z4569 u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R u4 Z1833 4),(R Z5391 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6314,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,Z7141,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z723 15),Z4693,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z2014 103),Z5524,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2740 117),Z6674,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3805,Z7300,Z3805,Z3805⟩⟩,⟨⟨Z1100,(R Z5150 u106 106),Z1100,Z1100⟩,⟨Z2215,Z5691,Z2215,Z2215⟩,⟨(R u57 Z2921 57),(R Z6839 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z4184,(R Z7528 u94 94),Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u14 Z237 14),Z4374,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u15 Z1567 15),(R Z5299 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2420 15),Z5966,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3263,Z7038,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z615 15),Z4597,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1871,(R Z5414 u90 90),Z1871,Z1871⟩,⟨Z2607,Z6374,Z2607,Z2607⟩,⟨Z3645,Z7176,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),Z4732,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2058 103),Z5555,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2757 53),Z6739,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3868,(R Z7358 u94 94),Z3868,Z3868⟩⟩,⟨⟨Z1137,Z5174,Z1137,Z1137⟩,⟨(R Z2267 u60 60),(R Z5761 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2942 121),Z6878,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4226 u87 87),(R Z7644 u94 94),(R Z4226 u87 87),(R Z4226 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4234 u87 87),(R Z7649 u94 94),(R u1 Z18 1)⟩,⟨Z1182,Z5181,Z1182,Z1182⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5767 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u57 Z2951 57),(R Z6891 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4394,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u15 Z1572 15),(R Z5306 u87 87),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u103 Z2432 103),Z5998,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3317,Z7049,Z3317,Z3317⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4605,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u117 Z1907 117),(R Z5424 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2613,(R Z6412 u94 94),Z2613,Z2613⟩,⟨Z3677,Z7182,Z3677,Z3677⟩⟩,⟨⟨Z879,(R Z5067 u87 87),Z879,Z879⟩,⟨(R u103 Z2064 103),Z5561,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2762 53),Z6745,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3877,Z7367,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4281 u90 90),(R Z7750 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5208 u87 87) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2345,Z5790,Z2345,Z2345⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6917,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z353 4),Z4478,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1734,(R Z5332 u90 90),Z1734,Z1734⟩,⟨Z2465,(R Z6130 u94 94),Z2465,Z2465⟩,⟨Z3454,Z7077,Z3454,Z3454⟩⟩,⟨⟨(R u14 Z667 14),Z4636,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1949,(R (R Z5467 u91 91) u106 106),Z1949,Z1949⟩,⟨Z2693,(R Z6536 u94 94),Z2693,Z2693⟩,⟨Z3726,Z7212,Z3726,Z3726⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5090 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u57 Z2095 57),Z5582,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2817 53),Z6775,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R Z4122 u87 87),(R Z7447 u94 94),(R Z4122 u87 87),(R Z4122 u87 87)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4311 u90 90),Z7833,(R u4 Z148 4)⟩,⟨Z1459,(R Z5233 u87 87),Z1459,Z1459⟩,⟨(R u14 Z2361 14),Z5822,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6940,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4510,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1799,(R (R Z5375 u90 90) u106 106),Z1799,Z1799⟩,⟨Z2493,Z6222,Z2493,Z2493⟩,⟨Z3539,Z7115,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z712 15),Z4672,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1975,(R Z5493 u91 91),Z1975,Z1975⟩,⟨(R u53 Z2726 53),Z6602,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3780,Z7274,Z3780,Z3780⟩⟩,⟨⟨(R u117 Z1069 117),Z5113,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2160,Z5678,Z2160,Z2160⟩,⟨Z2882,(R Z6808 u94 94),Z2882,Z2882⟩,⟨Z4159,Z7480,Z4159,Z4159⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),(R Z4350 u91 91),(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨(R u14 Z1508 14),(R Z5278 u87 87),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5852,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3211,(R Z6997 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4581 u106 106),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u68 Z1848 68),(R Z5397 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2573,Z6334,Z2573,Z2573⟩,⟨Z3593,Z7149,Z3593,Z3593⟩⟩,⟨⟨Z758,Z4705,Z758,Z758⟩,⟨(R u103 Z2026 103),Z5530,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2745 117),Z6715,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3830,(R Z7310 u94 94),Z3830,Z3830⟩⟩,⟨⟨Z1114,Z5158,Z1114,Z1114⟩,⟨Z2234,Z5697,Z2234,Z2234⟩,⟨(R u121 Z2930 121),(R Z6845 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4198 u87 87),Z7561,(R Z4198 u87 87),(R Z4198 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4246 u87 87),Z7675,(R u65 Z24 65)⟩,⟨(R Z1208 u32 32),Z5188,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2318,(R Z5772 u106 106),Z2318,Z2318⟩,⟨(R u57 Z2955 57),Z6901,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z281,Z4402,Z281,Z281⟩,⟨(R u96 (R u92 Z1637 92) 96),(R (R Z5313 u90 90) u91 91),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2439,Z6054,Z2439,Z2439⟩,⟨Z3339,(R Z7058 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u14 Z655 14),Z4614,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u117 Z1914 117),(R Z5430 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2639,Z6430,Z2639,Z2639⟩,⟨Z3692,Z7190,Z3692,Z3692⟩⟩,⟨⟨Z888,(R Z5074 u90 90),Z888,Z888⟩,⟨Z2068,Z5566,Z2068,Z2068⟩,⟨(R u117 Z2782 117),Z6751,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3881,Z7386,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4289 u90 90),(R Z7757 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1310 u28 28),(R (R Z5216 u87 87) u91 91),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2349,Z5798,Z2349,Z2349⟩,⟨(R u121 Z3037 121),Z6923,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4484,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1760 u106 106),(R Z5336 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2470 64),Z6140,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3463,Z7082,Z3463,Z3463⟩⟩,⟨⟨(R u14 Z671 14),Z4646,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1959,(R Z5475 u91 91),Z1959,Z1959⟩,⟨Z2698,(R Z6544 u94 94),Z2698,Z2698⟩,⟨Z3733,Z7229,Z3733,Z3733⟩⟩,⟨⟨(R u4 Z976 4),(R Z5095 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2126 121),(R Z5664 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2834 117),(R Z6783 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨(R Z4132 u91 91),(R Z7451 u94 94),(R Z4132 u91 91),(R Z4132 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4322 u91 91),Z7849,(R u4 Z152 4)⟩,⟨Z1472,(R Z5250 u87 87),Z1472,Z1472⟩,⟨Z2365,Z5828,Z2365,Z2365⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6944,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4557 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1815,(R Z5382 u90 90),Z1815,Z1815⟩,⟨(R Z2503 u128 128),Z6278,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3550,(R Z7131 u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z716 15),Z4679,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z2007 103),(R Z5501 u91 91),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2731 53),Z6622,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3786,Z7287,Z3786,Z3786⟩⟩,⟨⟨Z1087,Z5130,Z1087,Z1087⟩,⟨Z2191,Z5682,Z2191,Z2191⟩,⟨Z2908,(R Z6819 u94 94),Z2908,Z2908⟩,⟨Z4166,(R Z7491 u94 94),Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4356 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1518,(R Z5288 u87 87),Z1518,Z1518⟩,⟨Z2404,Z5859,Z2404,Z2404⟩,⟨(R u64 Z3221 64),Z7006,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4586 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1857 68),(R Z5402 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2583,Z6351,Z2583,Z2583⟩,⟨Z3613,Z7161,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),Z4714,(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z2030,(R Z5545 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2750 117),Z6722,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3837,Z7334,Z3837,Z3837⟩⟩,⟨⟨(R Z1124 u94 94),Z5164,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2239,Z5707,Z2239,Z2239⟩,⟨(R u121 Z2934 121),Z6852,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z4213 u87 87) u106 106),(R Z7589 u94 94),(R (R Z4213 u87 87) u106 106),(R (R Z4213 u87 87) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4252 u87 87),(R Z7734 u94 94),(R u65 Z28 65)⟩,⟨(R u96 Z1228 96),(R (R Z5194 u87 87) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2322,(R Z5778 u106 106),Z2322,Z2322⟩,⟨(R u121 Z2977 121),Z6908,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4408,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5319 u90 90) u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2454,Z6070,Z2454,Z2454⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z659 14),Z4622,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1929,(R Z5447 u91 91),Z1929,Z1929⟩,⟨Z2661,(R Z6454 u94 94),Z2661,Z2661⟩,⟨Z3710,Z7195,Z3710,Z3710⟩⟩,⟨⟨(R Z915 u90 90),(R Z5080 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2073,Z5571,Z2073,Z2073⟩,⟨(R u117 Z2786 117),Z6761,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3885,Z7419,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4294 u90 90),(R Z7764 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1314 u28 28),(R Z5223 u87 87),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2353,Z5807,Z2353,Z2353⟩,⟨(R u124 (R u92 Z3088 92) 124),Z6928,(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4490,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1764 u106 106),(R Z5354 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u64 Z2474 64),Z6178,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3489,(R Z7097 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z677 14),Z4653,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1965,(R Z5481 u91 91),Z1965,Z1965⟩,⟨(R u124 Z2706 124),(R Z6554 u94 94),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3739,Z7236,Z3739,Z3739⟩⟩,⟨⟨(R u4 Z989 4),(R Z5101 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2147,(R Z5668 u106 106),Z2147,Z2147⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6788,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨Z4142,Z7458,Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4334 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1495 u94 94),(R Z5256 u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2376,Z5837,Z2376,Z2376⟩,⟨(R u64 Z3170 64),(R Z6961 u94 94),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4564 u106 106),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u4 Z1827 4),(R Z5388 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6302,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3569,(R Z7135 u94 94),Z3569,Z3569⟩⟩,⟨⟨(R u15 Z720 15),Z4689,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z2011 103),(R Z5508 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2737 117),Z6642,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3799,(R Z7297 u94 94),Z3799,Z3799⟩⟩,⟨⟨Z1097,Z5137,Z1097,Z1097⟩,⟨Z2207,Z5687,Z2207,Z2207⟩,⟨(R u57 Z2914 57),Z6825,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z4172,(R Z7502 u94 94),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4365 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1564,(R Z5294 u87 87),Z1564,Z1564⟩,⟨Z2413,Z5868,Z2413,Z2413⟩,⟨(R Z3259 u128 128),Z7031,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4592,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u68 Z1863 68),(R Z5408 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2601,Z6368,Z2601,Z2601⟩,⟨Z3641,Z7173,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z843 65),Z4720,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2055 u39 39),(R Z5550 u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2754 53),Z6733,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3854,(R Z7353 u94 94),Z3854,Z3854⟩⟩,⟨⟨(R Z1128 u94 94),Z5168,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,(R Z5757 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2938 121),Z6870,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4220 u87 87),Z7601,(R Z4220 u87 87),(R Z4220 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4265 u90 90),(R Z7738 u94 94),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),(R (R Z5202 u87 87) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,(R Z5784 u106 106),Z2334,Z2334⟩,⟨(R u57 Z3012 57),Z6912,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4420,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u65 Z1700 65),(R (R Z5325 u90 90) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6101,Z2461,Z2461⟩,⟨Z3413,(R Z7072 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u14 Z663 14),Z4628,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1942,(R Z5452 u91 91),Z1942,Z1942⟩,⟨Z2667,Z6470,Z2667,Z2667⟩,⟨Z3718,Z7199,Z3718,Z3718⟩⟩,⟨⟨Z935,(R Z5084 u90 90),Z935,Z935⟩,⟨(R u57 Z2086 57),Z5576,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2806,(R Z6769 u94 94),Z2806,Z2806⟩,⟨(R Z3934 u106 106),Z7431,(R Z3934 u106 106),(R Z3934 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4306 u90 90),Z7792,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1364 u28 28),(R Z5228 u87 87),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u14 Z2357 14),Z5816,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z6936 u94 94),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4497,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1789,(R Z5359 u90 90),Z1789,Z1789⟩,⟨Z2485,Z6206,Z2485,Z2485⟩,⟨Z3530,Z7109,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z708 15),Z4660,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1971,(R Z5487 u91 91),Z1971,Z1971⟩,⟨(R u53 Z2722 53),Z6576,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3763,(R Z7254 u94 94),Z3763,Z3763⟩⟩,⟨⟨(R u53 Z1038 53),Z5108,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2156,Z5673,Z2156,Z2156⟩,⟨(R u64 Z2876 64),Z6793,(R u64 Z2876 64),(R u64 Z2876 64)⟩,⟨Z4154,Z7474,Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4344 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1499,(R (R Z5273 u87 87) u106 106),Z1499,Z1499⟩,⟨(R Z2395 u106 106),Z5845,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3205 u128 128),Z6978,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z493,(R Z4570 u106 106),Z493,Z493⟩,⟨(R u4 Z1834 4),(R Z5392 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6318,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,Z7142,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z724 15),Z4694,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u103 Z2020 103),Z5525,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2741 117),Z6678,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3806,Z7301,Z3806,Z3806⟩⟩,⟨⟨Z1101,(R Z5151 u106 106),Z1101,Z1101⟩,⟨Z2220,Z5692,Z2220,Z2220⟩,⟨(R u57 Z2922 57),(R Z6840 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z4186,Z7535,Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u14 Z243 14),(R Z4382 u106 106),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1568,(R Z5301 u87 87),Z1568,Z1568⟩,⟨(R Z2422 u39 39),Z5970,(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨(R u64 Z3266 64),Z7040,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z644,Z4598,Z644,Z644⟩,⟨(R u53 Z1879 53),(R Z5417 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2608,Z6378,Z2608,Z2608⟩,⟨Z3647,(R Z7178 u94 94),Z3647,Z3647⟩⟩,⟨⟨Z859,(R (R Z5057 u87 87) u90 90),Z859,Z859⟩,⟨(R u103 Z2059 103),Z5557,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2758 53),Z6740,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3873,(R Z7359 u94 94),Z3873,Z3873⟩⟩,⟨⟨Z1146,Z5176,Z1146,Z1146⟩,⟨Z2273,(R Z5762 u106 106),Z2273,Z2273⟩,⟨(R u121 Z2943 121),Z6884,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4228 u87 87),(R Z7645 u94 94),(R Z4228 u87 87),(R Z4228 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4238 u87 87),(R Z7650 u94 94),(R u65 Z20 65)⟩,⟨Z1186,Z5182,Z1186,Z1186⟩,⟨Z2295,(R Z5768 u106 106),Z2295,Z2295⟩,⟨(R u57 Z2952 57),Z6892,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4396,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u15 Z1573 15),(R Z5308 u87 87),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2433,Z6000,Z2433,Z2433⟩,⟨Z3331,Z7050,Z3331,Z3331⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4606,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5426 u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2623,Z6414,Z2623,Z2623⟩,⟨Z3679,Z7184,Z3679,Z3679⟩⟩,⟨⟨Z882,(R Z5069 u87 87),Z882,Z882⟩,⟨(R u103 Z2065 103),Z5562,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2763 53),Z6746,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3878,Z7379,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4282 u90 90),(R Z7754 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1293,(R (R Z5210 u87 87) u91 91),Z1293,Z1293⟩,⟨Z2346,Z5792,Z2346,Z2346⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6919,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4480,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1736,(R Z5333 u90 90),Z1736,Z1736⟩,⟨(R u64 Z2466 64),(R Z6132 u94 94),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3456,Z7078,Z3456,Z3456⟩⟩,⟨⟨(R u14 Z668 14),Z4642,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1950,(R (R Z5469 u91 91) u106 106),Z1950,Z1950⟩,⟨(R u124 Z2694 124),(R Z6538 u94 94),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3727,Z7219,Z3727,Z3727⟩⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R Z5092 u91 91) u106 106),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u121 Z2121 121),Z5583,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2819 53),Z6776,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4126 u90 90),(R Z7448 u94 94),(R Z4126 u90 90),(R Z4126 u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4312 u90 90),Z7838,(R u4 Z149 4)⟩,⟨Z1469,(R Z5234 u87 87),Z1469,Z1469⟩,⟨Z2362,Z5824,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6941,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4512,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u103 Z1802 103),(R (R Z5376 u90 90) u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2495,Z6234,Z2495,Z2495⟩,⟨Z3540,Z7116,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z713 15),Z4674,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1976,(R Z5495 u91 91),Z1976,Z1976⟩,⟨(R u53 Z2727 53),Z6606,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3782,Z7281,Z3782,Z3782⟩⟩,⟨⟨(R Z1070 u87 87),Z5114,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2161,Z5679,Z2161,Z2161⟩,⟨Z2904,Z6809,Z2904,Z2904⟩,⟨Z4160,Z7483,Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4352 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1509,(R Z5281 u87 87),Z1509,Z1509⟩,⟨(R (R Z2400 u78 78) u106 106),Z5853,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3216 64),(R Z6998 u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4582 u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u68 Z1851 68),(R Z5398 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2576,Z6337,Z2576,Z2576⟩,⟨Z3594,Z7158,Z3594,Z3594⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4706,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u103 Z2027 103),Z5531,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2747 117),Z6716,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3832,Z7317,Z3832,Z3832⟩⟩,⟨⟨Z1118,Z5159,Z1118,Z1118⟩,⟨Z2236,Z5698,Z2236,Z2236⟩,⟨(R u121 Z2931 121),(R Z6846 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4200 u87 87),(R Z7568 u94 94),(R Z4200 u87 87),(R Z4200 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4248 u87 87),Z7683,(R u65 Z25 65)⟩,⟨(R u96 Z1222 96),Z5189,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2319,(R Z5773 u106 106),Z2319,Z2319⟩,⟨(R u57 Z2956 57),Z6902,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4404,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R (R Z5315 u90 90) u91 91),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u103 Z2441 103),(R Z6062 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3341,Z7059,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z656 14),Z4616,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u117 Z1917 117),(R (R Z5444 u91 91) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2648,Z6436,Z2648,Z2648⟩,⟨Z3696,(R Z7192 u94 94),Z3696,Z3696⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5076 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2070,Z5567,Z2070,Z2070⟩,⟨(R u117 Z2783 117),(R Z6754 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3882,Z7388,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4290 u90 90),(R Z7759 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1311 u28 28),(R (R Z5218 u87 87) u91 91),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2350,Z5800,Z2350,Z2350⟩,⟨(R u121 Z3039 121),Z6924,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4486,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1761,(R Z5338 u90 90),Z1761,Z1761⟩,⟨(R u64 Z2471 64),Z6150,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3465,Z7083,Z3465,Z3465⟩⟩,⟨⟨(R u14 Z672 14),Z4648,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1961,(R Z5477 u91 91),Z1961,Z1961⟩,⟨(R u124 Z2700 124),(R Z6546 u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3735,Z7232,Z3735,Z3735⟩⟩,⟨⟨(R u4 Z980 4),(R Z5096 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2128 121),(R Z5665 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6784,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z4134,Z7455,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4324 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1473,(R Z5251 u87 87),Z1473,Z1473⟩,⟨(R u14 Z2366 14),Z5830,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6946,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4558 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1818,(R Z5383 u90 90),Z1818,Z1818⟩,⟨(R Z2504 u128 128),Z6286,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3563,(R Z7132 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z717 15),Z4685,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u103 Z2008 103),(R Z5502 u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2732 53),Z6630,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3787,Z7290,Z3787,Z3787⟩⟩,⟨⟨Z1088,Z5131,Z1088,Z1088⟩,⟨Z2194,Z5683,Z2194,Z2194⟩,⟨(R Z2909 u128 128),Z6820,(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨Z4168,Z7492,Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4361 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u14 Z1519 14),(R Z5290 u87 87),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u15 Z2405 15),Z5862,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3237,Z7018,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z561 4),(R Z4587 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1859 68),(R Z5404 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2585,Z6354,Z2585,Z2585⟩,⟨Z3620,Z7164,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),Z4716,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2044,(R Z5546 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2751 117),Z6727,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3839,Z7337,Z3839,Z3839⟩⟩,⟨⟨Z1125,Z5165,Z1125,Z1125⟩,⟨Z2240,(R Z5753 u106 106),Z2240,Z2240⟩,⟨(R u121 Z2935 121),Z6853,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z4214 u87 87) u106 106),(R Z7593 u94 94),(R (R Z4214 u87 87) u106 106),(R (R Z4214 u87 87) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4254 u90 90) u91 91),(R Z7735 u94 94),(R u65 Z29 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R (R Z5198 u87 87) u90 90) u106 106),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2325,(R Z5779 u106 106),Z2325,Z2325⟩,⟨Z2999,Z6909,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z340 4),Z4414,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1659,(R (R Z5320 u90 90) u91 91),Z1659,Z1659⟩,⟨(R u64 Z2457 64),Z6076,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3355,Z7064,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z660 14),Z4624,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1931,(R Z5448 u91 91),Z1931,Z1931⟩,⟨Z2663,(R Z6456 u94 94),Z2663,Z2663⟩,⟨Z3712,Z7196,Z3712,Z3712⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5081 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2076,Z5572,Z2076,Z2076⟩,⟨(R u117 Z2787 117),Z6764,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3886,(R Z7424 u94 94),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4296 u90 90),(R Z7766 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1352,(R (R Z5225 u87 87) u106 106),Z1352,Z1352⟩,⟨Z2354,Z5810,Z2354,Z2354⟩,⟨(R u124 Z3092 124),Z6929,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4493,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1765,(R Z5355 u90 90),Z1765,Z1765⟩,⟨Z2481,(R Z6194 u94 94),Z2481,Z2481⟩,⟨Z3498,Z7098,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z678 14),Z4654,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1966,(R Z5482 u91 91),Z1966,Z1966⟩,⟨(R u124 Z2709 124),(R Z6562 u94 94),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3741,(R Z7248 u94 94),Z3741,Z3741⟩⟩,⟨⟨Z1023,Z5103,Z1023,Z1023⟩,⟨Z2149,(R Z5670 u106 106),Z2149,Z2149⟩,⟨Z2859,Z6789,Z2859,Z2859⟩,⟨Z4144,Z7459,Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4338 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1496 u94 94),(R Z5257 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2377,Z5839,Z2377,Z2377⟩,⟨(R u64 Z3171 64),Z6967,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4565 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u4 Z1828 4),(R Z5389 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6310 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3570,Z7137,Z3570,Z3570⟩⟩,⟨⟨(R u15 Z721 15),Z4690,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u103 Z2012 103),(R Z5522 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2738 117),Z6654,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3801,Z7298,Z3801,Z3801⟩⟩,⟨⟨Z1098,(R Z5148 u106 106),Z1098,Z1098⟩,⟨Z2210,Z5688,Z2210,Z2210⟩,⟨(R u57 Z2917 57),Z6826,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z4174,Z7509,Z4174,Z4174⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4366 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u15 Z1565 15),(R Z5296 u87 87),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2414 15),Z5871,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3260 u128 128),Z7034,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4594,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u68 Z1864 68),(R Z5411 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2602,Z6370,Z2602,Z2602⟩,⟨Z3642,Z7174,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),Z4729,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2056,Z5552,Z2056,Z2056⟩,⟨(R u53 Z2755 53),Z6736,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3861,(R Z7356 u94 94),Z3861,Z3861⟩⟩,⟨⟨Z1134,Z5171,Z1134,Z1134⟩,⟨Z2264,(R Z5759 u106 106),Z2264,Z2264⟩,⟨(R u121 Z2939 121),Z6872,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4222 u87 87),Z7606,(R Z4222 u87 87),(R Z4222 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4266 u90 90),(R Z7739 u94 94),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R (R Z5204 u87 87) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R Z5785 u106 106),Z2336,Z2336⟩,⟨(R u57 Z3013 57),Z6913,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4473 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1706,(R (R Z5326 u90 90) u91 91),Z1706,Z1706⟩,⟨(R u64 Z2462 64),Z6106,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3422,Z7073,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z664 14),Z4629,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1945,(R Z5453 u91 91),Z1945,Z1945⟩,⟨Z2672,Z6474,Z2672,Z2672⟩,⟨Z3719,Z7200,Z3719,Z3719⟩⟩,⟨⟨Z940,(R Z5086 u90 90),Z940,Z940⟩,⟨(R u57 Z2089 57),Z5577,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2807 53),Z6770,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3942,Z7432,Z3942,Z3942⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4308 u90 90),Z7812,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1367,(R Z5229 u87 87),Z1367,Z1367⟩,⟨(R u14 Z2358 14),Z5818,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6937,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4505,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1790 u39 39),(R Z5362 u90 90),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2487,Z6214,Z2487,Z2487⟩,⟨Z3531,Z7110,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z709 15),Z4666,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1972,(R Z5489 u91 91),Z1972,Z1972⟩,⟨(R u53 Z2723 53),Z6582,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3775,Z7259,Z3775,Z3775⟩⟩,⟨⟨(R u117 Z1058 117),Z5109,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2157,Z5674,Z2157,Z2157⟩,⟨(R u64 Z2877 64),Z6794,(R u64 Z2877 64),(R u64 Z2877 64)⟩,⟨Z4156,Z7475,Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4345 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1505,(R (R Z5275 u87 87) u106 106),Z1505,Z1505⟩,⟨(R (R Z2396 u78 78) u106 106),Z5846,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6979,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4573 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u4 Z1836 4),(R Z5393 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6322,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3579,Z7143,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z725 15),Z4701,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u103 Z2021 103),Z5526,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2742 117),Z6690,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3809,Z7302,Z3809,Z3809⟩⟩,⟨⟨Z1102,(R Z5153 u106 106),Z1102,Z1102⟩,⟨Z2222,Z5693,Z2222,Z2222⟩,⟨(R u57 Z2927 57),(R Z6842 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z4188,Z7541,Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z4384 u106 106),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u15 Z1569 15),(R Z5302 u87 87),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2428,Z5981,Z2428,Z2428⟩,⟨(R u64 Z3267 64),(R Z7043 u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z645,Z4601,Z645,Z645⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5419 u91 91),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2609,Z6382,Z2609,Z2609⟩,⟨Z3671,Z7179,Z3671,Z3671⟩⟩,⟨⟨Z864,(R (R Z5058 u87 87) u91 91),Z864,Z864⟩,⟨(R u103 Z2060 103),Z5558,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2759 53),Z6742,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3874,Z7364,Z3874,Z3874⟩⟩,⟨⟨Z1151,Z5177,Z1151,Z1151⟩,⟨(R u124 Z2274 124),(R Z5763 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z2944 121),Z6885,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4230 u87 87),(R Z7646 u94 94),(R Z4230 u87 87),(R Z4230 u87 87)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31208 ok31208)
