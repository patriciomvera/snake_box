import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s16839 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 117661569302606) (lf 155659) (lf 155659)) (node (lf 11879686313) (lf 7969930296323065118788) (lf 11879686313) (lf 11879686313)) (lf 8120901719) (lf 3260681)) (node (node (lf 10805715087) (lf 15571116136) (lf 10805715087) (lf 10805715087)) (lf 1548349) (lf 1013430876934635680) (lf 3490135)) (node (node (lf 2214780943) (lf 103364025614356) (lf 2214780943) (lf 2214780943)) (lf 127007486189767) (lf 1663147) (lf 112161863598126)) (node (node (lf 11879653543) (lf 96768029491236) (lf 11879653543) (lf 11879653543)) (lf 52232104501263) (lf 8523817079) (lf 102266124582956))) (node (node (node (lf 1646737) (lf 124803965763596) (lf 1646737) (lf 1646737)) (node (lf 33538661720085) (lf 14764720220) (lf 33538661720085) (lf 33538661720085)) (lf 1117012018962432152) (lf 3227941)) (node (node (lf 14161191059) (lf 5903633721598635327502) (lf 14161191059) (lf 14161191059)) (lf 516155) (lf 9003074085041039229124) (lf 3424615)) (node (node (lf 10551960982613844508694) (lf 6936723451720333836310) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 5973286981) (lf 7449927759) (lf 125356808634426)) (node (node (lf 12550791339) (lf 103365233573926) (lf 12550791339) (lf 12550791339)) (lf 53331750412365) (lf 1144050661371723990) (lf 112161863598126))) (node (node (node (lf 13624369291) (lf 1022431475628900388) (lf 13624369291) (lf 13624369291)) (lf 4228177943) (lf 16980386013) (lf 3227961)) (node (node (lf 14362542231) (lf 7010591488410552565774) (lf 14362542231) (lf 14362542231)) (lf 12819243169) (lf 1908841) (lf 3408249)) (node (node (lf 10773132750418941878306) (lf 10067099670) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 5302231115) (lf 811091) (lf 136353267253326)) (node (node (lf 8707709976289488486564) (lf 120958090969136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430134467) (lf 1024123) (lf 8486421107193269551156))) (node (node (node (lf 113259362508938) (lf 12617474108) (lf 113259362508938) (lf 113259362508938)) (lf 1531963) (lf 53332690051105) (lf 3457357)) (node (node (lf 14563877015) (lf 127552879132686) (lf 14563877015) (lf 14563877015)) (lf 6778626117) (lf 892971) (lf 3441023)) (node (node (lf 1035923583082487970) (lf 792721501656055840) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 121509793849485) (lf 8389599349) (lf 1884262)) (node (node (lf 131403519221927) (lf 108864268189756) (lf 131403519221927) (lf 131403519221927)) (lf 48934106488855) (lf 14093884496544902529086) (lf 117660227125306)))) (node (node (node (node (lf 1597579) (lf 125358687682646) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 8560262135479863541828) (lf 3959857203) (lf 3959857203)) (lf 8120901657) (lf 3244301)) (node (node (lf 11879456909) (lf 87970325725196) (lf 11879456909) (lf 11879456909)) (lf 68723570810925) (lf 811043) (lf 3318163)) (node (node (lf 6375612431) (lf 891794096388620308) (lf 6375612431) (lf 6375612431)) (lf 127008023109831) (lf 7315693645) (lf 112162266251316)) (node (node (lf 12416524453) (lf 103365099356196) (lf 12416524453) (lf 12416524453)) (lf 114912858300559) (lf 8523800679) (lf 123156845821996))) (node (node (node (lf 109962438312080) (lf 1022399588717477908) (lf 109962438312080) (lf 109962438312080)) (lf 103916265447589) (lf 14832722075) (lf 3457327)) (node (node (lf 12013756563) (lf 5903651735997144842254) (lf 12013756563) (lf 12013756563)) (lf 1040447) (lf 108203214782563847118798918) (lf 3457387)) (node (node (lf 1297089471455625232) (lf 7010591492808599076886) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 7047159881) (lf 7449731119) (lf 138550948364346)) (node (node (lf 33538393350181) (lf 11140841510) (lf 33538393350181) (lf 33538393350181)) (lf 123709085573321) (lf 13872496543863466164280) (lf 117659421818926))) (node (node (node (lf 112711552835723) (lf 1022413883576811558) (lf 112711552835723) (lf 112711552835723)) (lf 1515577) (lf 53332690001999) (lf 3391803)) (node (node (lf 2214797335) (lf 8117423154432903200782) (lf 2214797335) (lf 2214797335)) (lf 104466222612656) (lf 136904835916005) (lf 3506553)) (node (node (lf 125905424130211) (lf 90170288537626) (lf 125905424130211) (lf 125905424130211)) (lf 13758980235) (lf 2023669) (lf 125358687682646)) (node (node (lf 8707709976289488437388) (lf 103366441533496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5973368853) (lf 14020088513050675347548) (lf 117659824472116))) (node (node (node (lf 1187857) (lf 15235317828) (lf 1187857) (lf 1187857)) (lf 94905178115550791936065562) (lf 53332555800609) (lf 3490127)) (node (node (lf 12416458905) (lf 84672327663636) (lf 12416458905) (lf 12416458905)) (lf 125907840344261) (lf 811051) (lf 95669054717996)) (node (node (lf 1384489) (lf 103364830920736) (lf 1384489) (lf 1384489)) (lf 130306155323533) (lf 1024117) (lf 2064508)) (node (node (lf 105015105872015) (lf 12617236540) (lf 105015105872015) (lf 105015105872015)) (lf 103367511432038389123694614) (lf 17114775790) (lf 139650460008506)))) (node (node (node (node (lf 106663500726410) (lf 125359358771296) (lf 106663500726410) (lf 106663500726410)) (node (lf 12148170899) (lf 972886377472131142) (lf 12148170899) (lf 12148170899)) (lf 123709622509721) (lf 3195157)) (node (node (lf 14027202705) (lf 101164465455116) (lf 14027202705) (lf 14027202705)) (lf 16980091067) (lf 1859747) (lf 3514795)) (node (node (lf 6375563287) (lf 9932881940) (lf 6375563287) (lf 6375563287)) (lf 1035945575865450695) (lf 7315497005) (lf 125356405981236)) (node (node (lf 15637881001) (lf 11006623780) (lf 15637881001) (lf 15637881001)) (lf 113813078204559) (lf 974951) (lf 7527082325669036064814))) (node (node (node (lf 9597722763) (lf 82470016630806) (lf 9597722763) (lf 9597722763)) (lf 9002839869819446395028) (lf 120960373571738) (lf 3375413)) (node (node (lf 98966248267922) (lf 7010483402019495477262) (lf 98966248267922) (lf 98966248267922)) (lf 17114325167) (lf 131407277777063) (lf 3359091)) (node (node (lf 1335331) (lf 103364159832086) (lf 1335331) (lf 1335331)) (lf 15638012103) (lf 17114718415) (lf 123158993305676)) (node (node (lf 90673421238059478307651620) (lf 101166881374256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1008921229322191048) (lf 136905641107641) (lf 139649654702126))) (node (node (node (lf 112161729912970) (lf 15235072038) (lf 112161729912970) (lf 112161729912970)) (lf 11511308765289616048152) (lf 6510338127) (lf 3244349)) (node (node (lf 3825410069) (lf 7674728318260832927758) (lf 3825410069) (lf 3825410069)) (lf 103366442483872) (lf 1117020816129425608) (lf 3391869)) (node (node (lf 125906229502117) (lf 103364428267546) (lf 125906229502117) (lf 125906229502117)) (lf 1663171) (lf 2023651) (lf 139652339056726)) (node (node (lf 34637904994319) (lf 107764488110136) (lf 34637904994319) (lf 34637904994319)) (lf 7852466197) (lf 114852565098911132447113276) (lf 126455917625396))) (node (node (node (lf 5435957263) (lf 1044959922079203408) (lf 5435957263) (lf 5435957263)) (lf 103916399583387) (lf 123709890961617) (lf 3391829)) (node (node (lf 1269787) (lf 7010501419716539875348) (lf 1269787) (lf 1269787)) (lf 125358017388738) (lf 1941731) (lf 113261241024556)) (node (node (lf 7046766631) (lf 936836689732173856) (lf 7046766631) (lf 7046766631)) (lf 8707800064226900869260) (lf 958517) (lf 139654889193596)) (node (node (lf 8781505959783715618958) (lf 8117504245614475083838) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1108004270019068102) (lf 140204243271870) (lf 113263388508236)))) (node (node (node (node (lf 598057) (lf 1022395190134030348) (lf 598057) (lf 598057)) (node (lf 1482805) (lf 118761215164496) (lf 1482805) (lf 1482805)) (lf 136904298930329) (lf 3326229)) (node (node (lf 1812111379) (lf 114358605185036) (lf 1812111379) (lf 1812111379)) (lf 16980091053) (lf 107598678076773038304280612) (lf 3457381)) (node (node (lf 4228046863) (lf 7010483406417541988374) (lf 4228046863) (lf 4228046863)) (lf 5436416071) (lf 16980484301) (lf 138550545711156)) (node (node (lf 11745468587) (lf 6936804525309719674918) (lf 11745468587) (lf 11745468587)) (lf 1071971074416656526) (lf 16712130775) (lf 8264979110216524578862))) (node (node (node (lf 10403045515) (lf 1044959918857977888) (lf 10403045515) (lf 10403045515)) (lf 4228325415) (lf 8389402717) (lf 3424567)) (node (node (lf 12080840853) (lf 90169483231246) (lf 12080840853) (lf 12080840853)) (lf 12819341489) (lf 9076870068535266394278) (lf 3506547)) (node (node (lf 11476983971) (lf 114359276273686) (lf 11476983971) (lf 11476983971)) (lf 14564335817) (lf 958563) (lf 139651667968076)) (node (node (lf 130304007577765) (lf 936845485825196080) (lf 130304007577765) (lf 130304007577765)) (lf 1008921229187940496) (lf 1121531563521802424) (lf 9297996781644673400884))) (node (node (node (lf 9961593105863934074890) (lf 12348842040) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 136901614280873) (lf 8523604055) (lf 3293509)) (node (node (lf 5973155865) (lf 114358739402766) (lf 5973155865) (lf 5973155865)) (lf 14161584323) (lf 1117020815994978472) (lf 3506557)) (node (node (lf 1026919682631073957) (lf 114359544709146) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 51132727140365) (lf 1859763) (lf 126459138850916)) (node (node (lf 97318524510375) (lf 127555697705016) (lf 97318524510375) (lf 97318524510375)) (lf 12544308436063285182484) (lf 139104597278908) (lf 9372080995515052818484))) (node (node (node (lf 3288604689) (lf 15235481688) (lf 3288604689) (lf 3288604689)) (lf 855787295844221082) (lf 123709823844560) (lf 3359063)) (node (node (lf 2214813719) (lf 7010591491709087449108) (lf 2214813719) (lf 2214813719)) (lf 12027664488512367419458) (lf 1958091) (lf 1409068)) (node (node (lf 3825606697) (lf 10738188320) (lf 3825606697) (lf 3825606697)) (lf 1695823) (lf 16980549861) (lf 9371756731943835041836)) (node (node (lf 1369121227708629008) (lf 12751454270) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 1108004270018969750) (lf 3383707) (lf 8412724216084984234060))))) (node (node (node (node (node (lf 286731) (lf 138552290541646) (lf 286731) (lf 286731)) (node (lf 11879686289) (lf 936856480941473860) (lf 11879686289) (lf 11879686289)) (lf 6510288969) (lf 3293449)) (node (node (lf 11879456911) (lf 78074720927756) (lf 11879456911) (lf 11879456911)) (lf 33539064504365) (lf 827491) (lf 3227993)) (node (node (lf 4228128791) (lf 855765299369590804) (lf 4228128791) (lf 4228128791)) (lf 127008023060679) (lf 1071986468854513834) (lf 113261375242286)) (node (node (lf 12416524455) (lf 7010591500505180471332) (lf 12416524455) (lf 12416524455)) (lf 100949364644900102929465414) (lf 8121147495) (lf 9371783753541599313964))) (node (node (node (lf 1384601) (lf 15234859020) (lf 1384601) (lf 1384601)) (node (lf 93091568025198314593337380) (lf 15570108510) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9150593986187843141784) (lf 3260709)) (node (node (lf 10403111059) (lf 6936651389728249266190) (lf 10403111059) (lf 10403111059)) (lf 8523341883) (lf 9003074085041039229092) (lf 3457383)) (node (node (lf 10551960982613844508686) (lf 91269531746326) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 7047028805) (lf 7449927727) (lf 126456320278586)) (node (node (lf 12550758563) (lf 104464745218086) (lf 12550758563) (lf 12550758563)) (lf 101553310987325458780586000) (lf 2039929) (lf 8265069182209072152622))) (node (node (node (lf 7453250302387237781643) (lf 972867686110003236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11437512784544570687526) (lf 16980353229) (lf 3277113)) (node (node (lf 14362534034) (lf 101164599672846) (lf 14362534034) (lf 14362534034)) (lf 12685090977) (lf 66527500755045) (lf 3424633)) (node (node (lf 10773348927599102173218) (lf 7010483408616565243930) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 13893214411) (lf 811059) (lf 138552290541646)) (node (node (lf 8707655931444491223180) (lf 11811930160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14430134419) (lf 1040507) (lf 113261777895476))) (node (node (node (lf 927837190414786698) (lf 1022431477373730878) (lf 927837190414786698) (lf 927837190414786698)) (lf 34638710399003) (lf 53332690018385) (lf 3490125)) (node (node (lf 10805780629) (lf 7010438369321756573716) (lf 10805780629) (lf 10805780629)) (lf 11953940561512800755778) (lf 909411) (lf 3473791)) (node (node (lf 126455112851618) (lf 96767761055776) (lf 126455112851618) (lf 126455112851618)) (lf 121510062301381) (lf 991349) (lf 138553901154406)) (node (node (lf 105015240155279) (lf 114361826410556) (lf 105015240155279) (lf 105015240155279)) (lf 103367511432038939215151174) (lf 14093884496544902398014) (lf 9371954898024021098554)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 118760409858116) (lf 483379) (lf 483379)) (lf 103972048137830297584074776) (lf 3260685)) (node (node (lf 14026940557) (lf 90169349013516) (lf 14026940557) (lf 14026940557)) (lf 1423171021246464044) (lf 1876195) (lf 3375457)) (node (node (lf 6375858209) (lf 936830092662407188) (lf 6375858209) (lf 6375858209)) (lf 963883583378350274) (lf 7315693613) (lf 113261777895476)) (node (node (lf 15637749925) (lf 855774095462613028) (lf 15637749925) (lf 15637749925)) (lf 131405666967751) (lf 8523800663) (lf 138550008840236))) (node (node (node (lf 1138699) (lf 1022431474555158548) (lf 1138699) (lf 1138699)) (lf 6936804533563976614036) (lf 14765670602) (lf 3522863)) (node (node (lf 14161240211) (lf 7010456380421731205134) (lf 14161240211) (lf 14161240211)) (lf 8523341871) (lf 108203214782563847118798886) (lf 3539307)) (node (node (lf 15100813465) (lf 101165136543766) (lf 15100813465) (lf 15100813465)) (lf 13490512069) (lf 17114718439) (lf 139650460008506)) (node (node (lf 26941055082509) (lf 127554489745446) (lf 26941055082509) (lf 26941055082509)) (lf 123709085573265) (lf 13872496543863466033208) (lf 9371954891426951331886))) (node (node (node (lf 112711552868493) (lf 1022424878693253158) (lf 112711552868493) (lf 112711552868493)) (lf 8120639541) (lf 69825498701911) (lf 3440955)) (node (node (lf 3825410071) (lf 855762000834707470) (lf 3825410071) (lf 3825410071)) (lf 104466222612640) (lf 128108608659657) (lf 3187075)) (node (node (lf 99517413499043) (lf 91269800181786) (lf 99517413499043) (lf 99517413499043)) (lf 13893198019) (lf 2007267) (lf 126458199326806)) (node (node (lf 1433647) (lf 8117423177522647384120) (lf 1433647) (lf 1433647)) (lf 6241804309) (lf 14020088513050675347516) (lf 9150548929844295155764))) (node (node (node (lf 1140973581) (lf 1022431477910601798) (lf 1140973581) (lf 1140973581)) (lf 94905178124557991190806554) (lf 53332287299617) (lf 3244369)) (node (node (lf 14563942553) (lf 6789122476433113088020) (lf 14563942553) (lf 14563942553)) (lf 112163609419970) (lf 614443) (lf 98967589650476)) (node (node (lf 2751782949) (lf 855771896439357472) (lf 2751782949) (lf 2751782949)) (lf 121509793800333) (lf 8389566517) (lf 2080894)) (node (node (lf 7010555477762724118670) (lf 127555966140476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 119311441748119) (lf 140204243271870) (lf 9372080998813587701818)))) (node (node (node (node (lf 204817) (lf 139653010145376) (lf 204817) (lf 204817)) (node (lf 12550824099) (lf 13288325190) (lf 12550824099) (lf 12550824099)) (lf 136903762043081) (lf 3227925)) (node (node (lf 7674638256168252850316) (lf 103363488743436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103916399665325) (lf 1876069) (lf 3375461)) (node (node (lf 4228079631) (lf 5903651740395191353366) (lf 4228079631) (lf 4228079631)) (lf 1035945575865442498) (lf 16980484325) (lf 126455917625396)) (node (node (lf 3154485291) (lf 6789194543922755797030) (lf 3154485291) (lf 3154485291)) (lf 131405532684431) (lf 974935) (lf 98967723868206))) (node (node (node (lf 10403029131) (lf 1022431474957811738) (lf 10403029131) (lf 10403029131)) (lf 9002857884217955877012) (lf 14094516378) (lf 3424565)) (node (node (lf 10201768082) (lf 720654012013346830) (lf 10201768082) (lf 10201768082)) (lf 140200551866543) (lf 135805324288199) (lf 3391859)) (node (node (lf 2617548835) (lf 855766398881218582) (lf 2617548835) (lf 2617548835)) (lf 14027399365) (lf 17114718383) (lf 125358016593996)) (node (node (lf 97318390292645) (lf 103365904662576) (lf 97318390292645) (lf 97318390292645)) (lf 941365585509941392) (lf 136904835801273) (lf 7600896326860307644468))) (node (node (node (lf 112161729937549) (lf 1044959919931719728) (lf 112161729937549) (lf 112161729937549)) (lf 12416622761) (lf 8523620447) (lf 3277117)) (node (node (lf 5972893717) (lf 882783598598979598) (lf 5972893717) (lf 5972893717)) (lf 1597507) (lf 1117020816129425576) (lf 3416479)) (node (node (lf 810742502202319010) (lf 855768597904474138) (lf 810742502202319010) (lf 810742502202319010)) (lf 1663115) (lf 2023635) (lf 1835104)) (node (node (lf 34637770711055) (lf 118759604551736) (lf 34637770711055) (lf 34637770711055)) (lf 6241689621) (lf 139104127525053) (lf 9371981916323250487348))) (node (node (node (lf 2214731789) (lf 13959454800) (lf 2214731789) (lf 2214731789)) (lf 105015911276699) (lf 123709890961569) (lf 3424597)) (node (node (lf 12550627475) (lf 90169885884436) (lf 12550627475) (lf 12550627475)) (lf 125358017413317) (lf 1941707) (lf 117659287601196)) (node (node (lf 3288670245) (lf 114359947362336) (lf 3288670245) (lf 3288670245)) (lf 8707854109071898132620) (lf 16980582645) (lf 7527055302971760164908)) (node (node (lf 8781505959233624260750) (lf 972881979425620030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 972895731106496662) (lf 3416479) (lf 9298086866831360507980)))) (node (node (node (node (lf 1188989886728962064) (lf 1022399588180606988) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 33538930286629) (lf 13959413840) (lf 33538930286629) (lf 33538930286629)) (lf 1117015867454570696) (lf 3490079)) (node (node (lf 10134659219) (lf 7010429358823966933006) (lf 10134659219) (lf 10134659219)) (lf 1135011022429913260) (lf 107598678076771388835266596) (lf 3506533)) (node (node (lf 6375530511) (lf 720658410059857942) (lf 6375530511) (lf 6375530511)) (lf 5973286983) (lf 16980484269) (lf 139650057355316)) (node (node (lf 12550774955) (lf 8560118003799113007142) (lf 12550774955) (lf 12550774955)) (lf 1071971074416623758) (lf 17114783975) (lf 102266258800686))) (node (node (node (lf 11476787339) (lf 10738229280) (lf 11476787339) (lf 11476787339)) (lf 4228325399) (lf 68725987057741) (lf 3473719)) (node (node (lf 712727) (lf 7010510423617259749390) (lf 712727) (lf 712727)) (lf 12819341473) (lf 8781695141208057757862) (lf 3539315)) (node (node (lf 8338730055520019054755) (lf 972859989193064470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15638077641) (lf 974947) (lf 125358150811726)) (node (node (lf 103915728511117) (lf 114361021104176) (lf 103915728511117) (lf 103915728511117)) (lf 1728595) (lf 9187586568371679461560) (lf 9371783757939645825076))) (node (node (node (lf 113811198713999) (lf 1022431477239513148) (lf 113811198713999) (lf 113811198713999)) (lf 16711622825) (lf 8523604047) (lf 3162439)) (node (node (lf 10268893333) (lf 972855591146553358) (lf 10268893333) (lf 10268893333)) (lf 13624729795) (lf 909421) (lf 3359103)) (node (node (lf 1368103) (lf 10335535130) (lf 1368103) (lf 1368103)) (lf 100344827939109294114947140) (lf 1728691) (lf 1867876)) (node (node (lf 97318524510351) (lf 855787289602146364) (lf 97318524510351) (lf 97318524510351)) (lf 12544308438262711091220) (lf 139104060407996) (lf 8265060181606887161914))) (node (node (node (lf 5436088337) (lf 14764761180) (lf 5436088337) (lf 5436088337)) (lf 855787295844155546) (lf 123709823844512) (lf 3408215)) (node (node (lf 2214813711) (lf 7969822183543728963604) (lf 2214813711) (lf 2214813711)) (lf 12027736546106405347394) (lf 1958059) (lf 136350985551916)) (node (node (lf 7046832169) (lf 127554087092256) (lf 7046832169) (lf 7046832169)) (lf 52232238784583) (lf 16980549813) (lf 7527109346167288709164)) (node (node (lf 11879702701) (lf 127556100358206) (lf 11879702701) (lf 11879702701)) (lf 1108003719927611542) (lf 3178761) (lf 9371972922318135263308))))) (node (node (node (node (node (lf 1204363) (lf 9298276019115222040654) (lf 1204363) (lf 1204363)) (node (lf 797232803100295312) (lf 8560226106682844512324) (lf 797232803100295312) (lf 797232803100295312)) (lf 8120967257) (lf 3326217)) (node (node (lf 14026940559) (lf 82472767504396) (lf 14026940559) (lf 14026940559)) (lf 68723570860085) (lf 843875) (lf 3277145)) (node (node (lf 6375612439) (lf 104463537258516) (lf 6375612439) (lf 6375612439)) (lf 118211393151171) (lf 1941613) (lf 1425454)) (node (node (lf 15637749927) (lf 101166076067876) (lf 15637749927) (lf 15637749927)) (lf 100949364644900102929465358) (lf 8121147479) (lf 112161729380396))) (node (node (node (lf 1646745) (lf 1022431474152505358) (lf 1646745) (lf 1646745)) (lf 93091568025198314593337364) (lf 1117015867454455960) (lf 3309861)) (node (node (lf 12013723795) (lf 675618015739559950) (lf 12013723795) (lf 12013723795)) (lf 516143) (lf 9003074083391570215076) (lf 3539303)) (node (node (lf 10551960982613844475918) (lf 96767089967126) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 5973352521) (lf 8523735119) (lf 1523770)) (node (node (lf 12550758539) (lf 114360350015526) (lf 12550758539) (lf 12550758539)) (lf 12396644407632502259728) (lf 66527500640313) (lf 113261375242286))) (node (node (node (lf 1206988890464952330) (lf 1044959919126413348) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 11437512784544570687510) (lf 139103322218701) (lf 3309881)) (node (node (lf 1253401) (lf 846754801579950094) (lf 1253401) (lf 1253401)) (lf 12685025441) (lf 66527500738633) (lf 3449251)) (node (node (lf 10773348927599370633253) (lf 720660609083113498) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 13758980291) (lf 679987) (lf 139651802185806)) (node (node (lf 8707709976289488486540) (lf 127555160834096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1728707) (lf 1007675) (lf 9298086853637220974644))) (node (node (node (lf 113261375783055) (lf 1022431477776384068) (lf 113261375783055) (lf 113261375783055)) (lf 94905178124558541550665770) (lf 53332690018337) (lf 3440975)) (node (node (lf 12416393365) (lf 675621314274443284) (lf 12416393365) (lf 12416393365)) (lf 112713432342723) (lf 909387) (lf 3506559)) (node (node (lf 126455515512999) (lf 7969822190140798730272) (lf 126455515512999) (lf 126455515512999)) (lf 114912724033677) (lf 8121131061) (lf 139653412798566)) (node (node (lf 131404458762415) (lf 118759872987196) (lf 131404458762415) (lf 131404458762415)) (lf 103367511432038939215151126) (lf 14093884496544365527102) (lf 125356808634426)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (node (lf 12550840499) (lf 13154107460) (lf 12550840499) (lf 12550840499)) (lf 123709622509769) (lf 3293453)) (node (node (lf 11879587985) (lf 91268860657676) (lf 11879587985) (lf 11879587985)) (lf 12685107381) (lf 1892579) (lf 3408225)) (node (node (lf 1812127759) (lf 118757188632596) (lf 1812127759) (lf 1812127759)) (lf 1035941177416278210) (lf 8389501005) (lf 117659824472116)) (node (node (lf 12416589993) (lf 104464611000356) (lf 12416589993) (lf 12416589993)) (lf 114912858267791) (lf 1040503) (lf 9372080991117006307372))) (node (node (node (lf 1006739467) (lf 15234924564) (lf 1006739467) (lf 1006739467)) (lf 9002857885867424759972) (lf 14765670554) (lf 3211569)) (node (node (lf 1220629) (lf 693632414249074702) (lf 1220629) (lf 1220629)) (lf 12819325103) (lf 108203214782563297027211302) (lf 3285391)) (node (node (lf 15100813457) (lf 7010609507207108591638) (lf 15100813457) (lf 15100813457)) (lf 14027399367) (lf 16040911055) (lf 113263388508236)) (node (node (lf 33538393350157) (lf 7010591507102250238000) (lf 33538393350157) (lf 33538393350157)) (lf 123709085556937) (lf 136905775456441) (lf 126455514972206))) (node (node (node (lf 94567664820362) (lf 1022431475763118118) (lf 94567664820362) (lf 94567664820362)) (lf 8120639529) (lf 6510338135) (lf 3473723)) (node (node (lf 5972893719) (lf 104463134605326) (lf 5972893719) (lf 5972893719)) (lf 104466222547104) (lf 136904835915977) (lf 3219847)) (node (node (lf 125905692565667) (lf 96767358402586) (lf 125905692565667) (lf 125905692565667)) (lf 1695947) (lf 2007251) (lf 1753174)) (node (node (lf 34637904994343) (lf 855785090578890808) (lf 34637904994343) (lf 34637904994343)) (lf 6241853461) (lf 14020088513050675216444) (lf 123157382692916))) (node (node (node (lf 2214731791) (lf 1044959921408114758) (lf 2214731791) (lf 2214731791)) (lf 105016045559963) (lf 12986944728738600517712) (lf 3342673)) (node (node (lf 14564139161) (lf 7969714097152671875092) (lf 14564139161) (lf 14564139161)) (lf 1026932878649893058) (lf 109412288176133264657432618) (lf 102266124582956)) (node (node (lf 3288670247) (lf 104464342564896) (lf 3288670247) (lf 3288670247)) (lf 8707854109071898132676) (lf 958565) (lf 138555109113976)) (node (node (lf 8781505959783715651750) (lf 107764890763326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311441649815) (lf 17114775742) (lf 7896134317226884448332)))) (node (node (node (node (lf 598033) (lf 138553901154406) (lf 598033) (lf 598033)) (node (lf 12550824083) (lf 972891875030270032) (lf 12550824083) (lf 12550824083)) (lf 136903762043033) (lf 3277077)) (node (node (lf 1204243) (lf 855760901323079692) (lf 1204243) (lf 1204243)) (lf 12685058221) (lf 57731139018789) (lf 3391845)) (node (node (lf 6375563279) (lf 7010456384819777716246) (lf 6375563279) (lf 6375563279)) (lf 1646665) (lf 15906676941) (lf 1474612)) (node (node (lf 3959791659) (lf 8560081975002093977638) (lf 3959791659) (lf 3959791659)) (lf 1071971074416656582) (lf 17114800375) (lf 9371756733043346669614))) (node (node (node (lf 11476770955) (lf 1022407286104293408) (lf 11476770955) (lf 11476770955)) (lf 9002857885867424645268) (lf 1810525) (lf 3473717)) (node (node (lf 98966248267922) (lf 87970459942926) (lf 98966248267922) (lf 98966248267922)) (lf 139650796044462) (lf 128108608413863) (lf 3424627)) (node (node (lf 11208532131) (lf 104463671476246) (lf 11208532131) (lf 11208532131)) (lf 14564270277) (lf 16040714415) (lf 126457528238156)) (node (node (lf 97318390292621) (lf 104465416306736) (lf 97318390292621) (lf 97318390292621)) (lf 1008921229322190992) (lf 1121531563521933528) (lf 8264979113515059462196))) (node (node (node (lf 1171471) (lf 15235153968) (lf 1171471) (lf 1171471)) (lf 12416622745) (lf 69825364418639) (lf 3350935)) (node (node (lf 3825475609) (lf 107761669537806) (lf 3825475609) (lf 3825475609)) (lf 4765294659) (lf 1049465172316979368) (lf 3441021)) (node (node (lf 1026915284316102818) (lf 104463939911706) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1679437) (lf 2023603) (lf 136354475212896)) (node (node (lf 91277957943850287122169894) (lf 120958627840056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12544308438262711205956) (lf 139104597410012) (lf 138550545711156))) (node (node (node (lf 3288473613) (lf 990910671921840216) (lf 3288473613) (lf 3288473613)) (lf 105015911211163) (lf 123709890896033) (lf 3473749)) (node (node (lf 12550627467) (lf 7010555462912068419604) (lf 12550627467) (lf 12550627467)) (lf 1630279) (lf 1941675) (lf 125355869110316)) (node (node (lf 3825541157) (lf 118757993938976) (lf 3825541157) (lf 3825541157)) (lf 8707854107422429315212) (lf 16712114405) (lf 9371729710346070769708)) (node (node (lf 1450033) (lf 118760007204926) (lf 1450033) (lf 1450033)) (lf 1108004270019068054) (lf 3514795) (lf 117661435084876)))) (node (node (node (node (lf 1253521) (lf 1022401787203895308) (lf 1253521) (lf 1253521)) (node (lf 33538930286613) (lf 120960775323736) (lf 33538930286613) (lf 33538930286613)) (lf 1008925627905540248) (lf 3522847)) (node (node (lf 10403094675) (lf 666610816484802574) (lf 10403094675) (lf 10403094675)) (lf 1564735) (lf 134705812644005) (lf 3359079)) (node (node (lf 6375858199) (lf 87970996813846) (lf 6375858199) (lf 6375858199)) (lf 7047028807) (lf 15906480301) (lf 112162668904506)) (node (node (lf 11611234443) (lf 101166210285606) (lf 11611234443) (lf 11611234443)) (lf 1071970524325265550) (lf 17114783959) (lf 9297996778346138517550))) (node (node (node (lf 13624270987) (lf 15235022880) (lf 13624270987) (lf 13624270987)) (lf 3825524759) (lf 8389369933) (lf 3522871)) (node (node (lf 10201784466) (lf 91268994875406) (lf 10201784466) (lf 10201784466)) (lf 12819308721) (lf 9076843046387410583718) (lf 3252619)) (node (node (lf 1351717) (lf 118757322850326) (lf 1351717) (lf 1351717)) (lf 15638143177) (lf 974931) (lf 126457662455886)) (node (node (lf 130303739076749) (lf 972874282844225584) (lf 130303739076749) (lf 130303739076749)) (lf 712787) (lf 1121531562716496056) (lf 8265060178308352278580))) (node (node (node (lf 113811198697611) (lf 12617277500) (lf 113811198697611) (lf 113811198697611)) (lf 16711622809) (lf 1843297) (lf 3342663)) (node (node (lf 10805780631) (lf 118756785979406) (lf 10805780631) (lf 10805780631)) (lf 8338874188302428700867) (lf 893027) (lf 3383707)) (node (node (lf 6912598055) (lf 90170691190816) (lf 6912598055) (lf 6912598055)) (lf 100344827939107644646129676) (lf 1108019663920054450) (lf 138553766936676)) (node (node (lf 105015240155303) (lf 104466221613116) (lf 105015240155303) (lf 105015240155303)) (lf 1761367) (lf 1139544861982818492) (lf 112162668904506))) (node (node (node (lf 5436219409) (lf 15235514460) (lf 5436219409) (lf 5436219409)) (lf 846779546229620890) (lf 123709823778976) (lf 3424599)) (node (node (lf 4228128795) (lf 101165002326036) (lf 4228128795) (lf 4228128795)) (lf 118210990497987) (lf 1859787) (lf 138550008840236)) (node (node (lf 7046897705) (lf 7010510435711887654948) (lf 7046897705) (lf 7046897705)) (lf 44535523106831) (lf 16443547829) (lf 7600896322462261133356)) (node (node (lf 11879702697) (lf 7674737355146901635140) (lf 11879702697) (lf 11879702697)) (lf 1777753) (lf 3211529) (lf 9298194953222417596492))))) (node (node (node (node (node (lf 1335435) (lf 123159664394326) (lf 1335435) (lf 1335435)) (node (lf 434227) (lf 114362363281476) (lf 434227) (lf 434227)) (lf 8120901705) (lf 3195149)) (node (node (lf 10805715085) (lf 84671790792716) (lf 10805715085) (lf 10805715085)) (lf 68723570860077) (lf 811075) (lf 3342681)) (node (node (lf 4228128783) (lf 107762072190996) (lf 4228128783) (lf 4228128783)) (lf 127008023044291) (lf 8389501029) (lf 102266661453876)) (node (node (lf 11879653541) (lf 7010609514903689986084) (lf 11879653541) (lf 11879653541)) (lf 100949364644899552838074382) (lf 991351) (lf 9371864818334892130348))) (node (node (node (lf 1646761) (lf 15234875406) (lf 1646761) (lf 1646761)) (lf 101716973740197) (lf 14832787611) (lf 3440941)) (node (node (lf 14161207443) (lf 82472901722126) (lf 14161207443) (lf 14161207443)) (lf 8523341871) (lf 57731273252903) (lf 3359083)) (node (node (lf 1318945) (lf 6936804516513626652694) (lf 1318945) (lf 1318945)) (lf 7047094345) (lf 8523735087) (lf 136351925076026)) (node (node (lf 1417261) (lf 118758396592166) (lf 1417261) (lf 1417261)) (lf 123709085573325) (lf 13872496543863466164312) (lf 9150512897748741242926))) (node (node (node (lf 1207006482650996746) (lf 15235055652) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 11437512784544167936022) (lf 138553499295948) (lf 3359035)) (node (node (lf 1677910037) (lf 103363622961166) (lf 1677910037) (lf 1677910037)) (lf 12416589985) (lf 66527500738601) (lf 3473785)) (node (node (lf 95119098552483) (lf 87971265249306) (lf 95119098552483) (lf 95119098552483)) (lf 1679563) (lf 111830139851395718072385586) (lf 123159664394326)) (node (node (lf 8707709974640019669132) (lf 7010609525898806263864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1728659) (lf 2072701) (lf 9371873829932193398836))) (node (node (node (lf 113261375774858) (lf 1044959921273897028) (lf 113261375774858) (lf 113261375774858)) (lf 94905178124558541550665754) (lf 53332689952801) (lf 3457359)) (node (node (lf 14563877013) (lf 82473304375316) (lf 14563877013) (lf 14563877013)) (lf 125907840311491) (lf 909355) (lf 3539327)) (node (node (lf 126455515504802) (lf 101165807632416) (lf 126455515504802) (lf 126455515504802)) (lf 121510062301325) (lf 8389566565) (lf 2031736)) (node (node (lf 131403519221903) (lf 120958896275516) (lf 131403519221903) (lf 131403519221903)) (lf 103367511405016791359471638) (lf 115457101795695841518534718) (lf 138550948364346)))) (node (node (node (node (lf 1597603) (lf 139652339056726) (lf 1597603) (lf 1597603)) (node (lf 12148170915) (lf 114362497499206) (lf 12148170915) (lf 12148170915)) (lf 136904298930391) (lf 3244303)) (node (node (lf 14027071633) (lf 96766418878476) (lf 14027071633) (lf 14027071633)) (lf 12685107373) (lf 1859779) (lf 3490145)) (node (node (lf 4228079639) (lf 120956211920916) (lf 4228079639) (lf 4228079639)) (lf 1035945575462789314) (lf 8389500973) (lf 123157382692916)) (node (node (lf 15637815465) (lf 107763145932836) (lf 15637815465) (lf 15637815465)) (lf 131405666967695) (lf 7986798679) (lf 6862999539014284247086))) (node (node (node (lf 1812045835) (lf 1022431474689376278) (lf 1812045835) (lf 1812045835)) (lf 9002857885867424759956) (lf 14765605018) (lf 3309873)) (node (node (lf 1243022086067363858) (lf 84671925010446) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 17114325179) (lf 131407277777095) (lf 3482023)) (node (node (lf 123156108083344) (lf 846759199626461206) (lf 123156108083344) (lf 123156108083344)) (lf 14564270279) (lf 16040911023) (lf 117661435084876)) (node (node (lf 33538124849165) (lf 8560118009296671146032) (lf 33538124849165) (lf 33538124849165)) (lf 123709085556881) (lf 136905775325369) (lf 138550143057966))) (node (node (node (lf 112159850864778) (lf 1044959919260631078) (lf 112159850864778) (lf 112159850864778)) (lf 8120639513) (lf 69825498701903) (lf 3522875)) (node (node (lf 2214797333) (lf 7305793436785970806798) (lf 2214797333) (lf 2214797333)) (lf 104465954111648) (lf 136904835899593) (lf 3375485)) (node (node (lf 125906229469349) (lf 101165404979226) (lf 125906229469349) (lf 125906229469349)) (lf 13893197963) (lf 2007219) (lf 138552827412566)) (node (node (lf 26941189316623) (lf 104465953177656) (lf 26941189316623) (lf 26941189316623)) (lf 5973254165) (lf 14020088513050138345532) (lf 125356405981236))) (node (node (node (lf 3288473615) (lf 15235334214) (lf 3288473615) (lf 3288473615)) (lf 103916399648923) (lf 12986944728738600517664) (lf 3375445)) (node (node (lf 7969822190145161576596) (lf 87970862596116) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 125357748953282) (lf 1958125) (lf 112161729380396)) (node (node (lf 3825541159) (lf 107762877497376) (lf 3825541159) (lf 3825541159)) (lf 8117504253868195217548) (lf 7852564533) (lf 139654620758136)) (node (node (lf 8781505959783715651726) (lf 8117459209618201296958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 135804250415255) (lf 17114710206) (lf 8486430127586663841868)))) (node (node (node (node (lf 598041) (lf 139654889193596) (lf 598041) (lf 598041)) (node (lf 837768498751226002) (lf 8560262142076933308496) (lf 837768498751226002) (lf 837768498751226002)) (lf 136904298930377) (lf 3293461)) (node (node (lf 1543675923) (lf 104463000387596) (lf 1543675923) (lf 1543675923)) (lf 16980091061) (lf 107598678076773038304280644) (lf 3424613)) (node (node (lf 6375858203) (lf 84672461881366) (lf 6375858203) (lf 6375858203)) (lf 4899528773) (lf 15906676909) (lf 136351522422836)) (node (node (lf 3959808043) (lf 96768163708966) (lf 3959808043) (lf 3959808043)) (lf 936862535504150670) (lf 16712130791) (lf 7600896323561772761134))) (node (node (node (lf 13624254603) (lf 1022420480244023328) (lf 13624254603) (lf 13624254603)) (lf 3825623063) (lf 6510321741) (lf 3408183)) (node (node (lf 12080816274) (lf 7010501416418004992014) (lf 12080816274) (lf 12080816274)) (lf 12819341497) (lf 9076870068535266394310) (lf 3473779)) (node (node (lf 12013838499) (lf 882787996645490710) (lf 12013838499) (lf 12013838499)) (lf 15638012101) (lf 1144045712428351662) (lf 1671244)) (node (node (lf 97318390243469) (lf 107763951239216) (lf 97318390243469) (lf 97318390243469)) (lf 1008921229322158224) (lf 1121531563521933496) (lf 102266661453876))) (node (node (node (lf 5301985295) (lf 1022431476971077688) (lf 5301985295) (lf 5301985295)) (lf 16711622837) (lf 6376054863) (lf 3547567)) (node (node (lf 5972959257) (lf 108861181181966) (lf 5972959257) (lf 5972959257)) (lf 13356277955) (lf 1117020816129196200) (lf 3473789)) (node (node (lf 1026919682362613922) (lf 107762474844186) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 44535388872717) (lf 1859795) (lf 138553498501216)) (node (node (lf 91277957943849737030778894) (lf 12348801080) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12544308438262711205908) (lf 139104597409980) (lf 139650057355316))) (node (node (node (lf 5435957261) (lf 14496325720) (lf 5435957261) (lf 5435957261)) (lf 855787295844221098) (lf 123709622460577) (lf 3490133)) (node (node (lf 102264984453258) (lf 96766955749396) (lf 102264984453258) (lf 102264984453258)) (lf 56630687948871) (lf 1958115) (lf 126455380754476)) (node (node (lf 7046766629) (lf 120957017227296) (lf 7046766629) (lf 7046766629)) (lf 8707854109071898083468) (lf 16712114357) (lf 98967589650476)) (node (node (lf 11215841098488869093392) (lf 120959030493246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9076770979996205891734) (lf 3547567) (lf 9298122895628379537484)))) (node (node (node (node (lf 1384593) (lf 1022405085738827788) (lf 1384593) (lf 1384593)) (node (lf 31339638464533) (lf 14496284760) (lf 31339638464533) (lf 31339638464533)) (lf 1117015867454570648) (lf 3244321)) (node (node (lf 12013707411) (lf 81373390077966) (lf 12013707411) (lf 12013707411)) (lf 4228341807) (lf 128108474179749) (lf 3408231)) (node (node (lf 6375858191) (lf 90170020102166) (lf 6375858191) (lf 6375858191)) (lf 5436416069) (lf 8523735143) (lf 117660227125306)) (node (node (lf 11745452195) (lf 7010609516003201613862) (lf 11745452195) (lf 11745452195)) (lf 1712209) (lf 16577781975) (lf 9371783754641110941742))) (node (node (node (lf 11476885643) (lf 1022408385884373028) (lf 11476885643) (lf 11476885643)) (lf 3422871575) (lf 15101305037) (lf 3211577)) (node (node (lf 117657945956498) (lf 96766553096206) (lf 117657945956498) (lf 117657945956498)) (lf 12819308705) (lf 9076870067985174806694) (lf 3375481)) (node (node (lf 55528894341157) (lf 990874387702579222) (lf 55528894341157) (lf 55528894341157)) (lf 1663051) (lf 974899) (lf 1687630)) (node (node (lf 6936768500368374268044) (lf 118759067680816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1761491) (lf 1121530463204868280) (lf 8412634130898297126964))) (node (node (node (lf 95667176464522) (lf 15235252284) (lf 95667176464522) (lf 95667176464522)) (lf 1116994424494424216) (lf 53332690051161) (lf 3440973)) (node (node (lf 12416393367) (lf 9530228750) (lf 12416393367) (lf 12416393367)) (lf 1613893) (lf 1007725) (lf 3408255)) (node (node (lf 95668787273890) (lf 91270202834976) (lf 95668787273890) (lf 95668787273890)) (lf 114912724082829) (lf 2007157) (lf 139653278580836)) (node (node (lf 97318524477583) (lf 107764756545596) (lf 97318524477583) (lf 97318524477583)) (lf 52232775720983) (lf 14093884496544902529118) (lf 113262180548666))) (node (node (node (lf 9731956877) (lf 1859678) (lf 9731956877) (lf 9731956877)) (lf 855786745484361882) (lf 123709555343520) (lf 3473751)) (node (node (lf 6375612443) (lf 7010609506107596963860) (lf 6375612443) (lf 6375612443)) (lf 118211393167559) (lf 1859755) (lf 139649520484396)) (node (node (lf 11342766245) (lf 7010555471708161441828) (lf 11342766245) (lf 11342766245)) (lf 52232238784527) (lf 2023543) (lf 7896044227642150830124)) (node (node (lf 11879702673) (lf 891820484667686980) (lf 11879702673) (lf 11879702673)) (lf 6510288983) (lf 3227913) (lf 138552156323916))))))
set_option maxRecDepth 524288 in
private def p16839 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1af64eb85a5143d1aee16b830e8d7314c42f446b78802169a318c56f0c6107562e181d48d5f170452e44df89be296a250c48b09411ab62c78aca876b0a8c1da43838a420e0a354c55312f91a762428ae88d2b0a7c54a468f8b861a3a24bc483092d12a624284a88bc7170c2f146718da619c2348c6d30d29181636e86048cf31b7434e46578dba19e2311c6ad0c45182e356860a8c271af4309463d8cae18f230ec6570c391a0634886808cef1a4433b46638d22198a30dc6910c351a5e35786a88d131b1436146338d8a18ca339c6c50ce51a1e36286968cab1954343466d8caa19b232ec6550cb918be344862e8c4b1a2431245478d76151a358c6b90a8d1aae35b85468c0b1ac42a344ed8d5613b200dc6050035180e301801a8bfb17f400d45fb8bf6006a559c5c3156509962e2826484d7171413542678b8a099a134c5c504d117262e085c88ba317042e845cf8b82173a2f3c5c30bcd126624184988937120c24d490b891e242a560c533158107860c081e094df05fc53741bb811206ea353c48b0d4d29f60bf8a7c8277124409d42dd891e0b7225fc48d097d128e24584a2897b123425e44bb891a12ea25cc48d097112de24684b6894b122c25241a9835a06a4445403d80be00ec01e8502938b27144df85a51361289e1e083c3002119a64b489e308d627921c2c5c30a4a0e142f38a270cd12bd62a585510b692bce01e80608363142c09f81b095bf23340e789a2894315d451f84a08b7f16641fa854d0b7116f62de85490b7d242e197833505b9242620b8ade8c8f242c44e837d1211178636786dd0c8e1782578ca290d2512ae24285230b220574255497d8a9a0fac2dc48b792fa073c45b463189061a4c31884990446130412485b68b9717042e545cd8b821732333c6af0ccd1a662e28197053e099231ac6990d5e18d2313c6970d8a189a577c6310445296652c854695db125444046a182d6213a332c6a10d8a1992575c6af0d312ba628f84a88bff1af42ff801a95b70e9456d801a95cf1a5c36286d48d9b2b8436685b895bf106401446cd81d22b7a359c6d30d66151a308c6cd0c212b963bc82850f05187e30f81288c731b1431c46b58d8a1ad42a346838d7a1a0a571c6a30c99181e366860695c303ac56fc08d00510f5e33783d695b72b6c2ff4add8d062b6e35e866a8c431af43104ad9810a00a256bc0ed00512b562a9842a954b14cc5524ad38b3614ac2f54ad18b8a0a8c3474acd8b262b3255fcabf0bd519f6362867c8c9f195c32746a38d5e1a8a54cc4ed1532193254bc5c505462a5a2f0c5c504160a84132453f8b86178429f8264959f29543674a9b890a2a6a566c0bb048d2b2e17b84a895930d0c1b64ac7866e00a2258c4b100352b1630f86418d7a1902561c05711bd1916344864495830acc2f74abf8aaa09da354c6a909d92af62208abd09e6176a55ec4410bb22aee2a6842a954716742f446d18ab6084c10a8aa3086517ce2f986d095730684156827a955b2ab433e45f18aaa17c2528c0f506a6294455b45e58b86179255bc1a501ea09f255ac021004a04ba559c5250bc91a3e2c685e28beb17d43474601803618041284ab18146030a20fc3ff07c9106e20d8025083d0fe62ce82af0bd90fce1fc855307e52abe29385c30b1a0a9c2f04aad8d8a1b821a7c34f06960042555c5c30b9218ac554c5c30b12147c2f044ad890a12b2553c48d0a5a0c242cf84be954b0acc2f546a7830a05fc2514161891a12440b045f98bf21a9c2764041808203cc551c35100210d161a4834500212a7654e86e09543123c24880108cc31abc3304445888a14642ed4a7b8a3a29ea54fc5c30bc12a2e24585790a26128a36dc48b0a2e29ea315ca8b0db517de2fb862a953b1b143504a9b85ee12b2544c6a30d5e19fa0eac5e71512075254cc6af0d512a5e1058264952b065c105826a9527038405e4a91877a0f8a547c3bf0855177e2e185de951b0efc1fd4a8b8dba1b3a314c6af0c512a2631486af0dc502fe0338065000a007405f4a6f82be14bc53746018c8612c6356860083c312c40f08160846b05fc09a8156845708ac2a78234950f06040ee815e837706ec0264a85877e10b2050c0a1013e1572541c20d04ed2a062bb80b894ff15542ad83f094fb04d40aa42db85b60d0c1854a7b8336140a058c09d016129e604e8a7781ca02c253ac1990a3a0d1c2814a73866200a2538c04d009e14740e04a6f82fe04d40b14a6d83ba1b2e0c081648cb71b2c32d4a6b8b2a299a534c3ad0051299e29982b10bd5299628985790bad298e12d825d005129862e1858d0552179a52fc33b0051297652d85d10d9e17e432386b104ca13a42a34a5b89ba13842a3826514b31ad4362864a94af14d41ce4a558dba191a1dac5c3041616341358a350bc10ec61d880210769294e28d8a4894a3156c2194a4f8a02068c0d284d389a610ca526c3050021292e0cd828f04f528ce241856f0a1628ca524c2990bad291e1068232948b122c2504a43868e10c2520c257045d28fe19a85b4947b28a434541218176048251dc3bf14730d342154a37869a10ca51ac6df0c931b4c3244a33827e126a518c3a108d928be1a68a2d877e10ca515c2d7065615d41774a298dba1b6a513c5f50dc9289621b83d489a70f141e38010870711241a082f707051346268802709a5) (q (ReplayFast.packedGroup 6 0x58a62dc13502a5316610981a304ed2ce625f8b39096d315e252818b1489315628a82e70949314e28e81c698a303d40d24c4f811e02441664c4d811202441b84c4b81022cba3d1c45b08a61e8a217c347087e10ba368c55b0da12df65be86e09893116c2ef46ad890a1ab2623c2070b261812622c59d0bd9310e1848bbd186e0fec25f8a93030a3106005815e987f15cc58640df81be030233cc6790d9d30f61578ba28da310cc1a986d098770efc1f84c398296291a61bc3090b3e0fc230fc5ff0c3d30d628b81c4966f0d1c2154a0d941a2cdc50f4b338c9e1b9c54f462d80ea07dc02286070c5912a62d38b33095110b6078842c8c672a7c2738264844b18cc34486b5044a0f242d54c338882176251fc2f3066e28fa618c2070c0930be14b85d8985b065413246e9832a1ba2615c1c1038e080c0274ac9874e2b22614c35105d9309e0c584d482430aa40904c258aaa08b2523c20d148d308e0798a47948e08b407280b29843054428b81c0983f1a443604c1d94522a7a60dc56b050a172a60cc3bf0ab92e3628b8b8c982f10e431ec5690b91091e255815d0d4a18f41234c15843e05025e4c30f06160b6c5e440a7814e02942ae4c13806201fc026804f17e2017c5d5c3430a6a2eaa608c0f716fe017a5cfc4d5173e13621bbc37709e60dba607c213034609f2606c0e30165302e0748081158d0e6e2be84a4872f0e5c1cd4c0988d6287a211c0230845301e04883b8980b0d9c1dc4c0381160eda600c4ef09f20dca5d5c51d17552ffe0518a9297fb0c742ff493d81762f2c49e45dd8af617725fdc191067a16cc26c46ab8d461aaa5fcc49f05dd2fde054855c8c1b04dc0ab449d893a055a00cc17f02bd005e24f84d8802b005c00a80190282189430b860d000302bc000804497eb02740594bf38066013a02cc02d00b12fc6018807f00c114fe2e28bef0d2e1934371853e97df14ec2a18a35953e28d41324bed830e055a5f5c569087217325f4c49f05e52f9e1df83f48ce319c43604be589b62a7a5f1c6050d7d2f8628785690b952a7659585cc8d3b16245548a9d0d392f7e2aa855b07e91aee19586ba97bb1a243704133826605025edc1b702a92f661548bd78b1a18aa5eac3bd0e992f4e07380b897a303ac20e8021025d2f3e10a827c979b021c0294bcb81ba0302032c08100c92f262968502978f01fc0294bc5877a2e52590c56916412f0e27d85ea9023142424d47898f9a204409f878896d716042f142b385662daa5e0c5070c5509161038244977f13ec13f4bb78ae22eda0eac52703a92ef6296859f061212da5ddc33d09b12ee609f856f09312ede2b687ce976b0aa43474bb3851e2d7255fc2af05222dbc55f85d6976315ec14b85d6975f0a1438a4bad833207ba5d5c1990a05088e09f8222971714345c5449b85c2126a137c26f0ab913b602b834103ae17dc276462b8b9218ac2f14b99881e2e625b6c5ed0bde15545b64ba98b3e1572345c52d0d152e9e28a8ba58afa29125a0c57516812e1e2b5850f170d2e8e2ca85ec97430abc14685ef09f62a0a5cfc597097d2e7628f8b850dc229825cdc59717212dfe1568b7e973316645c84b978b2a2e425cac0bb172710041f24b7784162dda5c8c57704ae16e25c7c0bb05ee0fa25c6c15109452e2e287878497132a742554b87851217425c2c4850b221ad25c1c2a10fd12e0611b86b4834b069413d4b7f83422d3a5bec6890b552dee30286ce96f305744d1441f8176164c1de841e96ef081c3db4a418aee29025bac50103892dce07080c096e3007c011812e957f13bc27a8abe96df15242a785eb16db13ec13b4b6b8a66068455f4b69841a08ba5b3c0dd01792d9630885fc96c7054428b84a496c314541774b5f877a0f525aec19b04ed2d6e106855c96b31b7c2f985c896af141c2b385c896ab066c5a74b53806a01325a8c35105e2283257dc34715f52d062cb8b408d170c241ca446f8d1611ba5a7c28d15052d362cd8b4b8a5617a2593c2ad164d2ab612b85b68d1b2ab41f2468b8d1a1a2c2f98a291693172426d85de968f130417a84b69683132425b84bd09de14bc3538b4102bd2d161fe85a6968718ac2e546d98cee1b625a0c13509452cfe16b830a967b172c56782668ceb14241ff856d077a10dc17083d506b6198433a4b3b81f224d259cc18502bd2cde1e78910966b144c2bc85d4966719e435f44a1899e1282598c51505d22912597c03900bd2cb62b98ae9067a16e2595c5f30d812ca6051862f81be02f2301c62f0c052c9e0d08276964b085c00380f6964704fc31840678072019a511c4c30dbb142436e46bd8d7a288a590c50f0ba1289617083ff077a15b4512497d8b32008c20a85bd12fa16e258fc03900c12c761d3834307292c6e2ca85e8963307fc0fe8028962f0ff42de4b1585622c4e29985ee892f125c1ea86770d352c4621d8b0f8a1a1722586c51908861752585c59d14cd0e0e1d0838296130a445324b0789a2130c5114b05869a11042154b03810a0192580c5190bad2bfe2988aa295fb023c0974afb887e10aa57cc4f90bd12bde45a8103114d2ba62b985b69597063c26a4a95840608040144a5d814602f252dc563080a169a0fcc6030c5e07e21e1c3f307e20f0c05e497d8aea135236ec2e1092d1b4e0c784d68d8b165435c46c3810601921cbc4f9072d) (ReplayFast.packedGroup 6 0x345619a82f2918b0ef44624d13887a1ce2688c4011a1f1adc683cd0707a90eb61b983ad06e9340e10585691a05343619484b099d315a42e083bd19d1342e274854304c9340e1de8d029a13103c2cc8be69a0f130416f8a449a0b165c25b45bb8a9e15542dd4d038b261aba680c501038533fe5c687e4844b161c1124cfd8e6e33ee629874c844b081c1124cf98b3a30ea674c48519f1028605080b68d6f158c35b43d98ac633a21cdc39b05be0f62251c53507290f662b184a30462130405683d88d6f161435b4671804a008c26c43d98ce20f6267cc58f0d6933d62608b8c844b158c1124b93866a0baa1a1c34319e924be004800d01ed23162c28b92875b0eb4177469796c62e3419b82ea8a23144434b48a3918a24bc08488a2918b041408088c481cb03945fa4cf783360834149827c99eb0e9c1cc4cf3834209ea368ca4f0da209f2678c553086533be01a804e985730ac01981c699db02240294ceb89de13e41b64ce1866a0bba66fccdf19c20baa336c01b0cda0e8a674c585080216aa183c3070021339e013842083db07b40f58535163d2846508837296732ce427c82dc98af328c522833118ad19c633885a699cb29fc671ca9307f5315e62b84d71489338666f8027066e054c251427f949e1b4413f4cdf894a315c0a944ad8d4612b266ec6290c75336e4c681af112d30962a48c2481bf068454140db81be030406d822e8933141c2b3849886a70d4c0084a7b878a0d442154a69868e29ea1d7c3af14d117862f085ca99b3066c0e04cd58b2a17aa669c4c309550c2e198830a8247149c22d80570246179a629c3bf15f52fb628e8c5317da07125a1cb43153d30b61048283185916a612585870b5113b629484ec972b164c5ca4b9d8b862e72599c58d166533162be8cd28e8f15a43a3412188b20482123c591048d2fbe2718bee978b164c5e2497d804a25f2648c20b19a9322e0688c9085f70c8c17d4c5b8656316a59ec351167905ae0b58c8a981706446054c1582ea305224ec45317690d260c5849c80870d2402142278312089a00bc18b002d32a60c28ca8826705ac099484f89e2213a356c5210d590166035805897b7061c5ed46958b8a1a5203fc07f1989324e0188c9299af038c5fa4c638656318a031c07f00c531e619a8c7896c715f45b14b3f86562cfa537c13514dd2cce1518b33152d33560ca82a304c924f6108893c99a705445b1836b18a528d626d84e1146933460eb84eb070d333e19e842495af063456b4ccd830e054a665c18f09b133260458052998f0ce42104cc580622fc429a805e819b03342ff4ba582a62e940aa4cc38aea128a660c4f307312fa619b8be8997302245084cb581160d9c5f94bd189de13ec0e04a49831e29225b0c091031e08125afc08f077124f61078010803304d400c475789a61d5607980108e8f10f45af473186820d6a354c54d0aa616e21c7c3f30b321aa41f841f1865a0c320f5c1f109f607aa090c38f02411876106828d14810e3e30e86e714c10dbe65a8cb917a210d43ab87310e8e1d54215854d0aa60f141b780e90b710dbe55a8b71025e0e3c047836e8e8f32d45b0874719722f44200893c96c332d421a8cb9151d0dbe1b78b6106e532fe1b783730a2a318a65ecaa114560b5c2ae8cbb8426004265cc757068e1cc25e8cbd1086a2a3a658c347151d048e6588122996f037452e4cb588721da2659c081163d32c630d86e4967b002400683c501ee10c250ac087142300cc02648db89be2cf2021c049033a010a398c43d0e611aee46d8a1506fa2842342ca2915a112c6258868508150b6e1cb86bb19460b6c2968398995f01ec30f4bf781562fda656c02d00d6011a655c32f0051214e045885283930cec28b84d8837f06fc27a81c8995312d40b14ca7866e0bba633c15318ce055a652c087009d328e16b832b05d53286018807f009d327e0c58a72993b14c42f74c9b806629c264cc09d14bd181e05080b28003181c0004c97803a00842124a81816a2a040504c958b32165c1874227844e055a62dc2d70d760c2c29684b8806b00d401b850297f30cdc5fc417f82fe316a3aec7210e220a143ae42fb85aa129c17d4c9380fe01321c7c08700510e261c4838f0a050b6616c82f087270e441c9850283b7076c0f385029923026410f80ae991f008c01284b509ad005e19b8016991b003c0ab4a5f81ce02ca524c09114bd21c6199836305d51a7e28d854b14911a46348869e90cf00e4550484f89fe213a412c06d1049213e0e38c850389211610e80d1015d18463088867063e21c2350c84f0d422112645c2210265322603f803100bd190e25885a50c860942643c02f00893216245849117d9219606d809b0165214e1b3804e909f05dc0b8883e8c230c9c19188648bfb17fc2fe86090003184400040638062018a424c84910a605b4427484982f605c44244c7f98fe2202641c09d016d31fe63f87669903122c2488c7098ff122c2468c7d8ec2130c3ad4c7b8316070a24bc50905c2125a43cc869079e21e263cc48b091e0bba63bc0e501710d96199808b06ca0ee2602c08b180931d630181f698e708d40f64c718312055a637c09d00662a82636c48b091a31ae012802309a92e362be8b8c98d313bc27a81ee98cf145c5224c65865e1082631c2d705dd31861a6839898bf029c0614c5d8306))) (q (q (ReplayFast.packedGroup 6 0x1acc43983d7015a1b041ec82490ed215ec14b8bb1045e13bc2aa85e8927b061c168487388da1d3241dc29715791e56295859b0972299c00c478b833a1dc2398c44d1729177628c85dc861315f420285630d660c2234ac5790a26343a33cc873195e20ea276c57b185d11b62fa846d086a347a26dc4db16ad11b62fa8b4d0ac619e42768753080a10ec2fa859d14ce171c1058d350ec21c1438a80f108da0a7c34a875b1a66193437c86a319e913b62fa859d14ce19e46298aff188a2d3414e85c50ec21cdc38284ed0e7d19e62fa86790ed11a665a687628cf3167453385a30cf22a8c5a684ef0d3215e462b46998e0a1d8439b86910eb519fe170867e8d17130c5118c1f14b5136e26184da8d0b0efc1a68a3b186e11c434545dd852e177233fc3a10e6119e61df8443166d17d60ce876a8a2300741d944e7853e1e5226dcb2b14b511b65ab867919a510ee2c3824b050a2a742d5442d86b60e7c23f43b584161a62184c6050d8219bc6838a5a85db167c18442d785ae0bb2135c5250a2106760ce846d0ed10896246852f14e9067634282a30b0e082c2b0867f033a0894377850d087618ac2fa844f069a1bc2112c5610546161c10583470872138c2fa83bb09c2136c69283b4833b158434282a30b0e082c1358435033a1cdc286862b0bea113c1a6873e833b09ac21a8561044a0a8c2c385a3041610b42738b8d0afa05445b18d41198a315419b86d3033a354c49e8ba88beb138c1dd85c90d9e10cc5148a551469139e2c382a30ac209ac21a8ad10d0a082c6a9875b080a141c2d3862b155613042278761177a1cfa216cbaf0f1509ae2b086850546161c10585f508762c4427186cf077628a452a8a9f09ce10b413545f58ac21a14151858704162c1c2fa84050872138c56883bd0b4e1cbc2608a3b171a1cb4399844f178117d61a3868508ba17d4547874c960f1e2c14285610d0a0a8c2c3820b0e120d1c21c84e3077610aa568c6c10d7e17cc5148be4946b2a7c0788d2c8d0b11b46a3467f850e1e2a2d4c5650b5111b611284e914ca28d43a984050d0a15ec2ec843508da1d4c15185a30e7e35243ad84530cfe2c1c3b046858ea610142b185870e2a092c2d586bf08a61a122fac753080a158c2c385a3041617141ee844b077a106c5e28ad088db0a8c2278ab30dca17d423683a10e6d28d61128abc94631be414187148f17161c2b085ca8c672cd43e7453f889e28c2184c30907f5089614085630546161c105853f0ea6101431986890b4e13043c58225052a2ccc51a8a2f177a03c4133864f0dce2aa43b04a358f160a042b18a351a992cce2b18a350b0e0a8c5998a9f0a4a200a112c78b0ac60a041128a350e312cce36f864919221bf229fc2810ac628d43c5853e946b161c2e5478b85020a5c11287148a7f3534140853f044a1c6229fcc5305020a541518587041628d43ff878b032a2ccc29f851f100619fc40a45cb84160a8c51a85cb19f22d0a6a3c7530ed2351c1518d489aa72f542714cc7803e007412f4255887e2bec663847b0a9a156c12a4cc788f6331c23e4d4d854635320d9c1b30372140a6a8c2d1150e0b2a355c4850d5612aa6a7c43d0e6d351e2c385630546351a347c2a90d1d3126513834518920042697c515068a34bc0084c35833630d26a6c68f0e9d352e2cf83f49a931a3c3a64d4787ba33f421e850d155618ac3b0845b1a8b19fc39f4d118afa344212ac25501ce08ba697c2e706d934462b18d10848b092c12246878d0e2a8a5a1ca35168533e636784e714aa2a5a62bc59d077e2a8c5a684f918ae28b46978cf89a87065c5f14ba9891a2ea26a0c15116c60dac0df4abb9576175269fccf702a215f4611469199a61a445114cf1869a33c435c4bef814a030a276c19709d92f8e1328acf959e1742271cbe309ba138c5f785c89a7b146c2ed4bc58dc221dc35a468f978a116433e868e89db143424284ec9a7700741024c23841a308a5bdc48316f62d5a69cc30505b930761538c1c9a1f10042b18d0e984307ec6104ba9877e2ea2274c34708862aec580422584960a8c10585810b8a18cc27482248c730654599424382ba192c31c82429a6f0b844f64d31801603da667c0e1199d2f1622c8bc48cff0efc6988a2e895b12b433f4d35877e10cc69a8a8495c71a5457184aa9a6b0d1c22344ed82ba13b2610c199184134ce0ca828717c22b3c13245118682144267accf50955288e2b18a229a63167c1848c371a5f2ffc1fd4d2d89ce09aa695c18502c934a612589ce97c7170435986b50dbe1b545f246278ac60ef45f141b18c4e06c2688c3bd1a21349e0198ca49a1f181433786bf1a1d0ee619683b89a4b03c421943d78ac60ef4200860507ad348e27d81c497cb2f942e44c49860e0b9c16e435394f60d4c2154b478a4a31221f1c58508020ef433e868907c62d1c35b4be1850e2f82690c43d161d1a3e370868e9a3f2a3c27c8aa28937142424d468789f228b229fc525068214fa24dc24905c2158c343867309361b7409e85a5045602b41ed45478b86151a685c5c50c92342a60ec527153d243663b890c97df307436746338c9618ca2a3c4e90a8e1ad432786338dc218ca274c4e917dd3476463810912d1346e4f289df1a330f3c4804d1793d2231c08d89309a17342c3594c318b0e30c225bc52b096d2f8e2c28be30d6d) (ReplayFast.packedGroup 6 0x15243588b4d01ca1c8c34887dc898714a402b845119a112a6374840909510d7617686e90a920d743d48aa5095303943f0435d85da1ba433a854906ba1d4c53384c707c612a43d6435d85da1ba433a857b0a9a2c2c3d78b4d0f5a130c1ae8afb0f41136e07287e6898f0bb4374857b0a92299c07285eb0f3912a62958aa289371cc417644978b0a0bdc29084a884eb09d452744098bd60bb21f1c5830872136a1edc48715d61b1c202843714b614f424b4387868e1e321aec5e3090d0bb6176876a843314ac10c435b8a9a152435b42ed85520d6c1f186750a0e0e1c2a684530ea62bec2af82ed06ba28e421a8aab0e690d76176835b070e1534229875315f6116c22c87ed09361fba176c35b070e1534229875315f6116c396835b070e1534229875315f611642bb82ed0e5d0d6e37483e30cea141c1c3845308b616042af82e1087a122436b86d50d9e2bac33086730d1228a424384c5098e0f6c1548a9f09ca0d741ad807715b50f6e20485ab01a20f6a1f1c3870cea1d1c2a686e908b611642bb857b05520f8c36c4747870e1534229875315f6116c22c85770af61fcc3fb82ed0ffa0aa424d46d9901a200c176881487c70f8c55442ed977a30dc3428ccf05d9126e3748675098616042af854d0a92126a34ec2e109121b643a344a9898612a22f1cae7091115f65148aae89371a7455482f50dc20fc43448b4487c72bc4511439b880a1d4a1c3c8110f8215ec3f3839b16fe0e1a1cdc57b0dd21f0440887e70b02178c1558b7f0f5d0e1e408857b0f5e0a3429386e10d121b8c333839b10221ba43ca87530b0219d42bd855f0a921ffc1f1849b10060f642d5834100ae20341fe838705ea1f521f1c6e315d61b8451188150d0a14b41f1880c873715ec374867510860b841aa84350afa1a3c1cd8b51151d210e37488110f2a1d4c2bd87ff8ffe1a3c629880c902319d437485810552157c283862b087a1e543a98cfd0dd216042f186e10d1219f433a855f0b86120c1de88c517020f623eec7dd18a61f823eac54d0a920fc23e0c19d0dd11efe14386f88f2b15ec33a8bb50dbe17cc3b487918a0e305a3c6c43f06d9172e14385ca8eb302245f943d5877a0ffc1ea44ad8a9a152467183f087d312b41f4474b8b86082c52c8a968bc3065414385e08e63152435c470181220eca374c5770ecd1b762c685ca8d830cc40c584d88d6f14b462146b1855e2f0c5a74699851a09e22f5c2af051a2dba299c5330bd519d62be875a87430e841a0867488df10e42b484050b0211ba34ac53107291a061ca867f865e0c3a33cc45b1565196646f81011281177e2c085de8c4f0d1c51641d9830204e40ec815e8c4b199c1c345e9884e1572053c0c1017a166405345dd937e23dc1e789b68b9b25bc4ba83cf11dd144607180b0885b0ff41e7842c893312645738b5689db2a2c0bf84b889bb0a5461044b78ada2042244c5691a41121e2b686dc88db142c5dc4227826e089a0a1c25302850ed6284867e8487082c12183b48887110422185d51576152457c444389de13cc56a85e88877065c54c83b487af10f468143cb89f210aa1d6c5ed0bde152427785d68613065c37442e38b3612da12ac3470a32110c55d4143831608aa072c58704161714236814301ca0954439830904960b8c384843d0e310b8e0ce814301ca09542e2820b0b0e11b4439830904961c6c5a683bd086a158c59a8b1505c61c4438986910e090b8e2c3820b0b8a1efc3e082e30f210c2620083bd0ac6168c184439b8e9e10f4397425588da158c2c385a30416171412a87530836101443b839b077a1ac43408730873709543a984050b4611b420d8877028603942b1858704161714386824b0b56274c36086b30796243212ac0e508da158c2c385a30416171467d83bd08020954125830987b21b04359885910ee03b4673825e84ab039438a414f85061e32072c19d028603940a7843508da158c2c3820b0b8a098412a843d0e5e2cf41de8b4d162a1cd438086ab053e130c69987330d2e1bba12ac143086a13b43b4414f886a344c276877081cb050c21a846d0ac6161c105826106aa053c21c8753068e2cf42fa842f15f603c41dd8553078e17a42f684ef053a33f420080f700660eb4072828111b5053e0a184350bba1da2072c51515f6156c21783470b460954072812b025a053c0a883af142103962be839b01ca08ca171c4c30d55093e0128510828711b45ea8142843315242f4414382860f5c2fa85630416171410c86d5170a1a54200843b146908665d785cc8287158c2c385c504160f5c5bd85c70bea11b42d18219049e1d4c20d84050612121426e8487091221d42e484470daa0d54339868907aa296c2d582df0646130412682e30cb218940a18843174e1e543ac43098ac617145bd86b50daa172428283090eb5093e1eb846d0ac6161c105845d0c4e121426e85c90daa19cc344887b0d2a10041ec86b710ee0f54127824d08e611c419186788d2b17d42368b4d0e95189e2b185c516f61ad435986050daa1b0433785c90a0a1d34688875a87af11b42d183d70c4e0f5c24285f50d320f5c220887a8c4f1d4c20d840510ed0f5e10585630b8a161c35986c110e60f6412583d70faa171410585870bea158c35986270d820f641258a750d2a1c4253ac4c3146b2d343e843d78b8a082c2c385f50ac6)) (q (ReplayFast.packedGroup 6 0x113e227853e8c070a14301436189e613e41b080351949203e24585750ab920362cb84c90aea16da0ffc1ff14c6202e2b98ae90b721f741654809912a06bc4c5451f852e1c5224bc51f092d201e631807e8ffb022c1d9468d88b202ec34687fc900702241024801881e166461d47ff8a3e1ff622c8a6082d705ac11086230c2a038a35fc893035626222d4c5a90fce1afa3fbc5570aa6153462f47ef95ee0464083891c81630274058474b84121d2a2a0c55b0a81068e2b387ee807f00fc0d141b1832a06c23fac0dd025d090e14f824281c7031c07140998132211216ac31705a91f0610687c085f3020c17c43c1878234e23f9c21916d11fc610c8b5a845b08641164233843208ca117c219045d0d2610c83488fdf17045bd47ed801e2ce206dc21901b509ae2e1826a8fd7086461147e78aca30c23eec33d031e2b82071c097015d02c607180b116fe03da08fc1870591042e085896d12f2047c45a410b821627e408388de8217042c08488cc8eab0a2438d46038be619241048c1b09c20992200c401161d07de0b6860303ed01fe1d38b1d072e01fc60041a383461d52118c21904611f662e9866889af008400f84d68fab27bc464837d13e106ee07381ba83d707ec5d681eb14de2f423e0c219052608b23d7c55b1a7200423d0c02915ae063c2db40918122292456b85b68f3b2f3467682cc8f2b13bc27d81c68f1b2d3426a474b8ad60a146a14735985a04fc52a86308db326cc44781af1301088e2b78222812b025446888d306f6233a357c57314a51a66170843d0d311aae10c8aac8b9716342e54699970e2b9c51946078b1a1d2a29fc53f147a116a2f1c115021a246a2c8c8b302222282236c0d511f510c62ce8be68703143c34c41b188da0a0c0d84267841215c421e850d050a2b3c13342d786560b5a0fbc1cf03ed06ee5e982190c0d05862c886aa812b0254501837d13fd02561c0837f13f901a627e8557086500c6071812e802701cc009803110360414410403180e6004c03688190bc601cc009881d01fe2082009c73500f601a421886d9037600c40b0885b109a004c04a883305f203f443140958922122c5ed884118de20ac0b581a71971004e03d843109221cd42458bdb10821b640b0884d00622a8404a81bb0026188c30a86af105e090411e8863057a215a357c85b0d5e20ac11080ae886301b44138431196a1b1a218c03109fa155c429843085f3078c02f42d585aa0be239ac07910a91a76041869c8db301ec412462d90d231e443486d90e6906b60b681ad039e18b23a3c60b00891cd657a8c7e811f023c398c0eb025d1ba6043812e8db3122c2478ca68d8f13f42ab842a8d6f009405946af81362a82353c081025d05860c081df02c11a760f18b2e837700c40dd45e78aa2122c246854b0bce16da34cc19517c519d638d8771050a1caa0a7c6750fd6053c3ec466782ba199a253c4a7110112c6246849118b90f861f084b0894f2144253886e8d2322044348495108d139e27387ba8d17123424584d08d0b1bfc39582870ee10f6e2b683da8ceb2b9414482870f7519ce43c882c8cb7196c17c4667907e12544254665908e21540d588228c53122c2468021003e13522f5c18702a9179e2dc833d1595178e05188668bc30cf426a45df86722b622d3c4ef1981162628b84c9198516161cd85aa87070e0c33286ac8aef23641c08a0e8a87286c509837d11bd131e1a684c688b714942ef445188a21c942a1845b0b0a15dc22c880c8aef160c2bb458588b6205c407844d1026160e1488abc88b7116c3b5457d8b061a2a2bdc291164d116e2bd845b0ed20efc582873e8a8711443b585430afa0aa42b4845b18a61cfc39b86851a9e143455587608afb1dac2bdc4530ea515de22c8453100d150e22885428a8f116422d88008a871dac22c874c8a831554672453d8a3a2b22228c725055e11421e2caa1043215741e28c390021114629e8c4515a615041bc845108ae202c403827f162617b42f78ba300ce1ea42a4855309de1d9c0ae82a500ae2bec45d87f502ca1a4435388088a83327439f453d8a7a115c64e87de8a7b31143f041238556048a29dc20d0d310ed621b83b48a732b3466e81d68a43063410244e58546340a0d2c05f165e069226dc0fb1195131e298839c89870cb418744a98b1611642f3435b8b1e0d6a24dc3bd0b16151a24bc5890bcd112628785e08487164412144098a8214e429d85430d5d04a65628128880315f436743e589122b9c25b43e3843200640af818304590f660c5815486bb0864523435b8a422a6a17ac0b719062f3a176c2931a7d0b8e019801085330a6469e4237897e1b0425c421986b60b8c176854d04322bec37487530cea15ec2af8549046e1ae43a14237889a08da10cc21909360bd210cc21905d90bd637482e3080219d42bd855f0fe21a7417a435b8cea1ba4171840106b6157c1ae87530d3a125c176854d15f6086439a435d889208da1adc55f0cea1ba4171837905da15ec2a4840116960bd211bc3bd0b0a10042e0879108722dec36a867d0d120f9411b83d885eb205424b880285c71ba433a84c70ea610243c886d50d12157c1cd85870b4e130407286d70cce18a41f184a906ba072c17685490d621c8c29582e309720a9417a815b06b6130c3ef44098dd215ec20484da898f19d4374835d05da) (ReplayFast.packedGroup 6 0x6ce09a81e1066e127c53e81b3068a30a20b0c24b0ecd04fe07d85e281cf008c69d40598ae61abc02c828105220a5c10b813f03fe29ac2ca8ae9165a130414f85c504460a74121848b0a26203458684430d72039c2ae83bb06121cdc0b082a70ae20824132864b0ec217145c242a78e261c341c1870e82c31c2c39e87030ae20582121c573042e07fc2ca813f0b722ba4596878d0046110c20e4223974607fe02c82910e4a0164148829716ee04fc10b82810d5e17140ff87d70eee1f24151819519220ef4325864f0dce088c3e8880d176e1f3c241860684470ef45c284970ada112c31984410f9907fe10b874d0ed6164c3578059050204fc148829716ee0ef42b882a31a161b7c0ff87ff0ec107fe2c98571077a0a8c26f85c50ae6165c4068ae9098207fc37a84830c0a2c3434984870f0907fe151857304461d6a09fc21700b20a5c14086af04920adc09f85d3053e090c28f85710ed61be43a68195077a181c24184850eb607fc3b0424394d62b4c3b082430e0909a61de8593171d098e17b86b30cf62a420ffc573099213b45a08a450a5a2cfa09fc059056e092410b829705220a0435785730baa2cd427785050a32335413483bb0aa60a9c13181ff0e561c1c38f86ed0e42170c2b8813f040e162c24186050c610a9e02c82970d5e2cd42b985d50a3209a416c8553056e13bc66a8505042e0a4414082a70ebe1c8438887490416126a153cd370e3a1c2411186ee84d315cc2ea84f3085507fe151820b0ebe1bfc38d82e103fd098e39c82a30e39096e4a0823b13ad085e10b851f00b1085e02c828104c630fc14f825b0ae6085c10481950b321cdc3ad813f0a1612dc52a869b04d2198c07883b5145e1cfa14fc05905221c92131c59900b215cc3a9840f0b720b0c220847a830b0614014425b8d5e1be210bc59900b20a5c14886af0ae6122c28984a1161a085a0b0c20702c1085e60c80e79036337c17584a480b31abc07380590dd61abc53280590dea120c2b985d9042e039c2eb84f1086a2c042b7826305c20a7c379825b077a0f54623866e853f166460c8a3f0142241c4ef821d04422744113898e84b7016410b86af14ca1bd42e185c504621dfc3c183a10b2a1ae43be405980b2096c14f82a70ae62c0439b8725027e30b43268aeb096d0a9e0738714853f15cc58087370462170c130825b0906039c02c82630e2a15bc09f8451040e163425b86930d3628a43028663092e0ef41da87611a8a1d32131c5730bb211043a9425b94ca1d6a111c20905061cd210bc57316021cda107c3ab075200a20b5c90313b6262c404816a82ab302450d412982520942073c2570ae6175c2788a650bb21abc08f8155045e039c5cd85bd07b2062c26a800b0d6d05562aa820f07b22ba2073c11f14be06ec073800b0b320554405802708e6107208fc257184a08ac0dd8b9080b315cc2eb84f1023e016412b8c25045606ec2dc41ff844618d451940598ae61764220805883630aa43bc416b84421baa02cc6af054e28c402c4137835e125437a4059826e096c08f829d0ae62c04357879d1312224c4f5817702d6301c1d883b906720cb4199831506f2072c2de89e513c2277c163896900e6035c5fe801b0c1e197402c82fb118e077c4d0416b826e27ac14e857316021abc3ce8893023e2624153825b0bae13bc66a8a6513c606c44ef8d1502d61e220d8c357092a0a8c3fd416b8ae6175c2ec85bd058e1f6209bc2a704c2096c2b985d709de0a7466a8a6516021abc0c7816b180e13542cb81ff0d9a1e3c5fd81370cd20a7a0b5c29d02d616b455a82ca82d70a7412d833706760cf426082a70ae6175c27885d90f1e0b1c0d8816b0ab617a4131811f053a15cc58086af0f3a13d4443895712b206bc1ab877282d7096c14e85730bae13c40128a810d5e063c153811f16021e742ae816b000e002c10b41b1854e098412d81f5053a15cc58086af0f3a19a44f1889313be0d5c0d842178ae6175c153826109e603dc219416b899a098410b8163014a02a427a879904c605ac4434799866e0cf468d47759a3227920b5c263035e252c474816b122d13d64c4826312910a9e12d829d0ae6175c27a84f3054e1c9462c82770aaa156c10a81ff0f320cc419b82dd0ee91e6662c85b512161dd66288010854f1c9411882a70e09139e0e9870484bb008412e43b9989e301c12ec0270409096e2b985d9088215cc2eb829d160213bc66a82cd059209741dc823109e2029c279812f010231a412d84e705561e8a273c8df023225021dcc29d157a04bc0408c690f0d096e1cc839d189e0ee209bc2610eea139a08fc29d14ca1abc09b815904b6047a09bca650d5e0a7412b82c90596061c0aa800b026e3034117477b88ce119450c477585060a8c3ba429f8ef61f8c14f87aa8ef70a8c1538798836329942b98b010ef61ef43ed81b10ff11e1e15282a105521e7a3bdc6af0ee61dec15482308ee71abc151829f0ee5129609b84a48a17142c59144ed8b2e132427647738f0e29ac3b9481b801a003c10b4819804e008c20e4775853e1dd22b5c56b050a1b7224dc5710935205e4c389c7043e23fa40ac20f02a9202e0aa8253127916162b185848f1f202c1644231957e1daa0c8c18b032208c23a5c29f0e95139e27382a3054e1e3a409c18d031206fa408c22d041e057a29fc0971089)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4433286f4896712cc26841ab912e26340d589b48a732f2c321437f8a5208ec25b411383360bd2083c6cd06fd03f6089810701fa22ba029cbcd00a633b466382ce8a2f023410244eb899206fc26f86db02ad009e4d1853912690096012802704bd00f642781bf0332017c275803c827304e40af44b58b3212d2065c56f019512de120899c847308e425b892d047a267a1c5c5170d7e22220e9c38b0a6d07360e689b5132e074c45f451f8a72268a26bc8f5135a087c4bf44b5884e0fd211cc4b7047608e449043ff89fa147a1bbca4d072d0d0e1bb8ceb0a7a0d0a194c5490a9a0fd2191c5a51a190c861948321142e0c8c50043c187fe12d426b4329864a0ca206bc3c101ae259434fc0d101aa23b2194c31f064e2822190c3210652281220ac32507462b742da4413882a104c0144337866e23c410d88f8827304d409c45038d3e140a257c4af0a6d16d6192840a8a370c840fbc06f03ed140e0cd851b0992137c281441d81da1072297c32d16bd133e2ba84cf1661133629781ee860314b418084cd1a090f9e14a8a950aed0d6e48485b4847f0ef417b858f0dae1b54351867d19d21ab41ad823f09822c5c1f3458982a21622381c5550b711bce4f2893107be27a2377c0e7059d082626082088dcf16bc16746d9843208bc2aa85b68a3f13cc27c834719dd043e087851f12d506b635b8943023a244a016c02d03591b360b78179132d1afe28b806b11690ffe1988c8f03090e0e31682df0705054e0c48152844710141ff87ca82ab0554366419984460664639415582aa1afa366c15512e9043e28f810e8d67078c15a44db8d6603f426d46b392a6041c456451f8d66147a35fc97908c625ca057c0d3015d1ade08881171231044e4a388b5022625b2359c0fd01f224ca1ddc3bb11391186230875285e70bcc1788027191900d604580351991090e121822e821f2514087891a85071ca438c82830df91abe39287bf0ed11a6e15287048d2b0aa45c1468d8ee21d5437f46818e2a1da41428724876b03641da4663972215545204469850e18c2144c28705121c1a227c7290f161db221bc437080a113a230c46112ee28742328a2088c311844bc8469143d118622f846112e90146331876e806f324c0288cc9006e0e6233dc7670bea1c92331c0e50e55193604283b6839f229c0e789228c4f18b4191831710d915962c08565093a092c5be430d8c9a0c3402c84471a3d0c3632683f915fe16642098627169a24bc5ff830c87030e043318be28cd31bfc38d87390d321d7a331c5070de919660038d308c9b0a043b5864d0ea6193e5f586cf14521272326c0590ed1079e0f386c28c9708ec47e41d1822a22c20e6cadf039a074445e46438c86192c0878113114d192e4578119122d190e4668935021a2552030c061027d177e2ef8542861b0c345464605823622fa2a1c6050a86196231dc991043e2442221c3bf14850f06067844286970d2c1e0442d879a10b2048c339012118d64da894d022e270a319c26d059d18c637d819d0dd90cbe197830c8b23123c24684fd09ee1a0229ecca10a7a324a1b4c36900f601e44dc436992c201f44b8409381261642139c273056901360c38624806b0da401a804c8c4b08ac0ac4139800e04e4538460f94962d4c13d45ad8b5a251c48e811112f118360428b2e8b5b16b407c80ff128115de12b82d08a87042408288a6853f0a7c2bb85428c0f0abc1478b6c8c0b24744bc811b11690f2e2f685ef0aa60f2a300c07500ee26ea2f1c5ed0bb317bc2aa8bbe8ba711c41d845ad922e04144ad459198f600a2176c2ed184e1f022b9c8a312d111ae316861f08d60c5c435451780da01cc44144eb8a2e13aa2b8c28f052a2c920ffc2a503fd15be06380d1125515b628e81c48a73090411e89ce8a5324d449182391255148610e89ce8a3314644a3891d021e25b228cc5190a3f255408189168a3303f459d42a7938223dc1e989b6827f04fc15388af0202245a153c0fb054d144e04187a0816b02d45408005009a0dd2285caf30865108e21184f486db13c427e836c86eb13c427e8374845708bc40a822a870f0cd41c34505804e1412210c021003a1082282c023084113d6076825e8847009c21144ed81aa1802275c00702ad071e27884ff038d137e2798b74899313bc69144b7924e271c1208998894b13cc680449598ce183424a44a182d205940b8449b861e1a52235c07b08d5125e07c8103020a254a24ac4910ab911ae18f861e88cf119c23589bc890f1fbc466896d020224d20aac77b02a911b606880d313a50ed60be83b48887035c23643d980f601b446c43d58222270a16ec30705b9016e02d80928197032c47343bb8212040447243b983d200621dac3290c850e862ba8a44870713c427e837082e30e0c0b8817b02da266a0b8c383132605c44d7438382de05f40bc899486ff26740b689b0868b04d45434337843a08844c142fb81c232aa175c18102bd0b662c5868c82c3058438a42b7842a1502153c0f901fe229209fc2a7027e1642153c8a91226046c4a2429f8a860dfc1bd88d683531b640d486be852f03943b341ff82ba115c17b81fe84870a841068555054a0aa43828a670e55022604485208447066410bc48b0a2e140a104cb89155d07fe02b8529159a14e431d84eb0c49035e06980d701b223aa0f0c36b17e5) (ReplayFast.packedGroup 6 0x91201bcb8b0182105c20784710b8e10d401b85950d8a2e8c533829d00b60a042bb868080b715a42e886d50cfa016c39187df01161f8202dc30904160e0201bc5c7086a093c14d82d1059a298c14e82b5016e099c29a803700b5099e2e3829b086a09144f4424f801219fc2bb825705020b3c14e82b50496063405381c30c721be2122c547014d03be2c3824481831104077801d08fe16b4678843f0d0e093c060420f855e178a077c47f041e10fc077420f88fe00741d483ab19e2327457f8b4d162a0abc5978009061e131a00ec01d0ed106b65978542801324bc004419196b22d1a09bcab10a85029e3a88d030e55007621f8435003a09643b5863d0d9e28a40c8401d803a11fc21a8b9910020cb468483bf041e093c1d987fd0e02007c0428259014e297405e855f0aea10cc00585c902ae1b3c09b84a5145219a433c81ad0e59083e68483bf186e043c51b40ef849e03ba0c8c767033a11445da410f81462974317897c81df043c52e8542803b10fc00e876b00ab1d343478766803b11fc00e874d077a11642c5873704b20e7c15480bb01de070c127873f09520b640608341070a1b8c48d80550cc204fc2168bf5077503be39b83a907560d3453186a9146e03c455880ef050a1c541338724803b1d441de85690e7209642e08593017606443a2824f08ae0d04060893b1062083c38d801d040e239435a865f0859083e12b8b9b0b7a1d94260826e83231d4439c83a907560d3453186a9146e2ac407782850cea1cac15083d6821f021458f40ef87520eac5318285125e16f40e08b91173632541d5810f01de0644107410f925e2fd404e8c6b021e1a5c52b82b50ddd0a162de8285190603bc52480358c660b42009c013006906ce00981b2823f004c08f436180260d820ddc01303750dc60098c18814f004c053436d802617a2050c01301410d9e0098baa86a3004c534434380261fc219ec0130711076e00981da8673004c5fb430d80260e4a176c01318250a260098bc8850f004c2ae42858b7a0a345bf8b9b05a20bb45b0426f81162a2435642698f2e03943d342598a1a1cda004c009001e0d44269424b869a128a11fc28d0fe5023e2a2808e835b1cec38586990de102de14486ed050a1baa030cab1090d007643280b9016e320c00e8005078e28dc030410f80723042064c10f019206b424b8914831b1f843c08723031a1f7a0e8c7c50496201207ec0fd047e09640e8894284b303fc08488aa847f136c4b54233869a294410987ae83e7004c213826e838f070c2f286df0ed217cc5c585ce8387149439f41c18a9e1c0a0c6c23f164104de14e80fc81b70e9c1a140d9815215c2067cbef01b5032e12480ca819303fc35b40b5889a107a049c0d90d3d024610683c4811f163c1f4408b88ae09a2044c7230dee0a1c3b14013802631fc009868a80d311dc04740138d8e19cc009847300d203ac2a8854b0b6e18a409740698b6618b416f848b0eb6095c64086908027022c2f386730dea0cf4045848b0922024c2ac801304662f6c278854b0ce603b431682df0aa213f4034809106e101a6049854b09e2175c22386730116152c0768551082e144a009c4f10ce6022c0c680ed0c5a0b7c27e801300d231341b68339005101a60458c85012619cc2d9808919da01a2044c6730116024c64285b3096207ec05a4013811619cc07685510a96004c04480910116063431682df09fa13c462684f709fe0e0c10284b1057a324c0f940898ce616cc2788093011632142a585d70c5a0b7c2ac848b057a2ecc42f86910eb901a6316848b10be22044118137108d004e04984f10a9619cc2eb801308e2111a009c0690116321404984f10a9619cc2eb85b309620af435080890aae111c00986730b6618b416f8611091a123c22e840f0cfe11ac06780c916e620a2044c4f709fe2f1c0f9808880d3022c0498c85038e1d6403440b59102129c42f882d0442211a045c09305a2095c33980ed061a18b416f81c306da0dd4045809309e2154427f8c81038202d433981c3061a18b416f836d06ea0ce412c841d1805096633985b309622124246848f08ba103c33f8627107a033c41641c381260b4404984ff09e20c3412c8367038a19cc2d981c2894f18b416f848b091a1f3c3e886670f25096633982590a7a1564049822d0aa2122c246854b0db616da12cc53d061a0e0c339848d092203b42d9825918ba1b5c366804b0ec232ac253453d81260b4464086730b661b5a20eca3b0839070e36681c2867b18b443e83d31059033e00980cf0c3d024e04986c6861b18b4245875b05c21cda049c673012632640344229881e0c32049c2290ce6024c23885510a9616dc339830d0916123440c85e0812708a42a8854b0b6e08a42f38673091612342f08093061a2062049c6730c5231b4034833d081e164421f84410d7e2fcc04945138a2620f443f8109104d070e27f84f1038618b416f848b0a7908a633985b304521b5e245875b0c5a2bb44234557838e18b424586d6845318b416f85510aae122c2a5818904521252366c62d05be13c42488189174919ce2a585510b721b3431682df0ce51bd612b8bd28db7062c2f046d7906a20dc40f813710711b3612b8c76812711c423984ff0ab2122c278848d0c52135458f819101260a6a35fc4fd0922123c351c0f50ead199615f82768a7b)) (q (ReplayFast.packedGroup 6 0x1ee052804713ca24041e6807a820b011c00686f280c709344e482c7005e05b40bd8173134227ac09a8988808f011c031407782da05cc4d083b91311011e023845d001a24c40528901018e03ac23b847313c627a44f38d1702220474040895113ba312c1768cb30d3a07a44498379005e268403b835907a605b433689df06320c9c4f089eb1816327c4e489890352000a06cc00d1a2d011e0068931008e003439880811a2d034e08e89dc80f3003403c8930814b018c66b800d126201e44a84063801a24c4023c969020a27a200dc07300c6224a006c00d12d227a468e80ff12a22ca406c400d808e27a465b8951001a224c1768115118d00360068bcb07ba279400d89e3064a27a42318901196e254468d80d300ee045c4ee82bf1392066411681b30646262400b89ea81370e344f0401b803606d423a826f1795006e06e8afc801b2dcc04580dd15fa27a45b983ed13c2278c1bd8319196e0fac1f783dd01ba2a4c432800d014a24040bc82c1005e01f40be89df05aa197415f89c90136034400d417d866a3384407842482f327a44a8811713b9026e4e4816f02f205f40ba81b3134226cc4f589890136277a0daccb712a101ee03d89e6836727240ba81b3131101ee060875280f304444f4406380f601e403689e31366231c6508c930a3a0d7c0da833d03b6018a0d9c9c902de05e40be89a1136627ac0d9800d17f108b648089c902ea2d94645421186f20df465988c6813b0844116409b8656061c04d809d1882077c0ee864286571f743ba430f831e2b1a184c4730e610bde48188e30236226a16fc9cd023623020ffc0c706360f82071c62f05a1023e0ff80bb08ae0bdc04740158762174c16c400382ea087c2fe80e3002a1854001874685b311d4060426380b201420c8c3bd090a163c131408b81160fe43b582d90ed2022c62982df0b02158c208840d07fa09640c88a3b145e10d423985c90daa1b3c3448a290b5630741248705163200d20c8c2590b02158c39f8d4f03210b7e207876685b3022c14884410bb613cc547408b881e022a167c2ad16fe07ec0f582ed00b9036e40380da84cb082c13242cd88ce26e2153c2a913f10a7615682c11896132426f839881ef0efc2cc880e815302a465d80f6852f149c254422384462872141c967129e03fc4eb424b865a300a058c0dd0147219405e8211045d00be0518963005e249405880a312c600bc49289c3023622fc08e89b5057e26c462581e9047a265a09ac135195106662cc85b914560e3a017c0dd196e253401789c3022a1a9c45f405d837e132426f8198808f026c606402f859a092c4df805d124a00bc5ff894c805f011c017826f81e22a12125c05d124a0a0c01783cd138100be01789bf08e60b32017c3fd018200bc1ee804780ba2f2c492402f80ba24941fe80c101ba29741fe80c108ea09bc125894d111e00bc30089bb07fa117447b80d30c6a0aec15f89b31362026430a86190c16195464380470b6a06a414b89c484df25344e182ed022a22fa125c29d00bb0b3402e80b187aa253202ec26f00ba312c659824b05da32cc1c880b1136e0cac02e82a7197e328a153c0b1136e017422e8473138626fc30289c319ae23dc4dd82ed189632cc44783790c020a9c1aa8ca304950a9e19283df018e19b420a824d023a26c415f89b481630b7c66b85dd08e60a9a02ec47708ea270c4df89c1079a23dc08d8111117e25346258cb300ba02c2166c0a312c50a7643289248147028c492810513850a5e1aa835717d226da051c9c3021203fc45f894d014618bc01c8127006a03da142c40509d90a0e43288f684df22fc08d89c284cf10fc0974247825a04ac0144095812a191c1e786ba827f22f411e88a6826f091c14182c104de099c09b813e84cf2a8c343852b04cd04fe09f87f708650a0e27c8b1a84df0ac434e8cf10d85091e14b824684cf043c2a14247857a0ae415882af05822d3453682470e45093e060847a848f06040ae879a8303257c4d480ff0212252c06c88bc8193060406442458b8a10ea0f9c58116d62f7452d41d78b06071e02c81ad0cf5043635282470bee04340eb41ad835a016414b41ad957e1c92064c019102102de1578c9c80ab02dc1414037806e015401b80c101921084282876b041e2e8458a860709ea081401a418d830607b206cc2cb0d3a0b42064c03701171d9c072872480b706b42d64037818200dc61e8419082e103c02d808a814f0aa415287b081171dac3a683fd0116149c382408b877a0b6202dc2ad163209fc16686e7059e16c40f94037818200dc5a68419082e103c21a808b07ce171c3b586af00b500de0608419082e00dc58c8a95081e10d434d85c70d5e1c94681874c806f10fc01b408b8b8e1dac392874d0d02139202dc72509ca1d3201bc5c70182106420b840f001219fc01b83e70d02103c238843500b61654533870504b21c543a5872480b72dcc34a808b069a0e5c125839505da0ad427784fb038a1b9c16785b100b60322045c4350ad20964053824517ad016e06c836c806f03042e380091726103c21a8b8b006e022c0e3829d00b60ac43628b1b09de0e842d9818d0612082c2b48be280b7171c06081c70116103c004867f08e20ad4125805a838f0b3416782570535022e1408577016d016e14e80c1081e171c21a805b038e029a02dc435053a) (ReplayFast.packedGroup 6 0x2b4c3658b790e45015e10e81270b1a127422986df0dca17cc30d80c91346021411e815d179604943918aa700ae1eca064c1f502b607542708c168133013c10e80d10e0a026c04682c10192033404c801905d62634005813102ea2d9c49a853f0c2a185c3118645182a09440d3819d029d026610e80d1134602140b7815d196e2f2c5b38955000a026402f8617119a1914128819d0fa62a9c02b87c6819b2b4c3658085188a2f2a064c09b058a0b1c16080b1819202c404240a9858a0b1c36c87dd0cc5026e162808d058e0b0404d80a9019a034c5b3800500be267427388c281a70b0416382c5013602a406684b71255033617586cb18b22b4c3c340a9858a006c04d82c5058e02a405880cc815307ec04d804f058e02a41108985012e33344ce800b04822d9c49540a9858e0b1405480cd925609044ce81df0232230a04dc04f058a0b1c160823b0d3607ec031821d0152026c11f8c5915720acc6668a150362247c0d7888481370b1c162869b009e018c10e809b14ce155411782a10f6d026e031804f043a026c16382c5048502a665b8bcb01622ae4585809b85520a843dd404f809e011c04687f4812f00640fd817e809f0b04027890480f3299402c8235018d013e47382c70c95011e095809b008e023416382c1009e2e8c03c8517121207045d987870172023448485bd061e045a03cc2c1009e2e8c02c812b013602e402382c5011a0b1c1008187031e16f420780a5019a006c34d80af02d61c3422c868c809f026c162804f040201e404b404f809e026c02382c5058e0b041238517053202a420683351796034c0818c5916ba156c10a8352820704ac04d80b9008e0b043c3890513ee0f4c4f640d395a62db436581028153013c16083cb009e011c28b829901360b1416080a918b2034a054c247009e11e419683330256011c28b811501360b0417580a914fe0f0c5d9854918ce0412054c2c1058a013c5e58a7b02222d745258c51015104563ee8a4908f101e62c182c1058a2db462c809b011a0b1c0668ccd00f1013e027809b058a2af406941058256026c05c8047058a0b1c1608787015e036438b4097957a029203bc6810035013e082847308ea026c02382c5011a0b0462c81a505d6045404b813502da153c10a8b6707ea316c02785a7148a01dc0c3849480ef0b14160847518b211cc0828115012e04d40b68215009e0d3c0468047034a0e6427d827b0b4e04ac03b8267185501de16082c5011a160c5b6809b058e033403c404f8b0604d416082c5022a11cc23a8105012e05b410a8b6707ea011c62c8b6d011a04ac04d80b918a210fc027807702d2006a03bc2c50582316404b8135020a011c175811508e611d40b6821516ce0fd462d854f04c204ac04d80b9058e0804633845100ed05b602382c505823164175808d034a0a1c5d9827904ee32dc27d8501065212e41cc825d0621025e04b81358aaa04d204bc2c1058a11cc08a83f11796011c62c82eb058e025a0b4cccd0d361a342a3816a826b0b04162808d16da316404d82c717663334066858300f301e400d41158ab604d2082c2c5058204142ad8115026b109c13c411d94a6145a082c18f048e02340958a73061e026c02382c5058204142658205022a31645258bb302be055c2aa8215097e1e543f682e2822b011c046810505822b4c095830f08e6026c05c811c820b02340c7812b14e60c3c239809b0172011c16282c1020a04545e58cb714fe09e408ec787022f24144fa83cf13d9045608280470d9602340c7812b14e611d416282c1040a134408881a51496066c1cb85370852085a088c047058e0b043c38026810b021449a4105808e1b2c04d82c5058e0b046228b6d075a2f2c081c681047103664e789f50b4a27ea069c6810019033650a860e818f02bc38b40b384f208545b340af866e205a052c0550035026e02382c5058e0b0405880c9012f1c1429482a50a3d021611e89a280f7113c2348684808f0b1400d82c103f601ec162804701be1aba023c07b03f607f409582c5058e2994023407b858a2af4031807b0fba07ec16282c70582015462c8b2715720acc66681c1142a01e203dc1fb03fa0b1404682c70582018c02a8c59164e2ae41598ccd0a9e155450a835b00f31a3403c86eb0df60aa469440798552336a03bc9d70d7a18ec38b4063858a006a023c22b0166002c2f5809c8037011c006801b12d1003606c82ed008e224c03a89b3001a24c44f482c101a5011e06c806308ba011c4f289e908c6278c03b83150636026c3264077808e279403189e908c6278c042845f13ce11944b4800d0de6117449880a51202031c68d833306c621c403b864d19460b4c2fd83790cb6278203bc33302d206cc074802880c7011c4f2800d126202944808097018e218442e810507a20f2403189e1063601dc3098683019a02bc20582070b521f9c126817715dd01de02389e500c627840528901079a279c00689310cd601e44b480f912a215cc08189dd0d3a00bc03b81ff01820e6a03cc04713ca029448083cd13ce01e44f184750ea501e603c8951008e279403189e1063608441d24063808e27940528901020a0f344f38d1b001a24c4651835506c60dac4f18893064a01ec4f4811112a2018c304866b195a0e8c46383791965018e02389e5001a24c40528901018e1a0c06680630815))) (q (q (ReplayFast.packedGroup 6 0x231411d8584807300b40eb875300461c541cd8564805b06b4118826280432bfc298834d19e200240108c610986131a011c0590ecd007e00182c3025a0afc016869b0d2a013415f82c3000603a467981a10072007c011825e805b0b0c00d82bf025a000c01e8c59009a1c5404b8905044226340a98189008e00b2026cc5901be083438281a507c6073201ec0e900060b0c09682bf007a095c33d404785da07ac3828139039900f6023803d05da07ac38281cd030604e201ec05d037e13244098705003200f40e640478e2a01e40238059088a06240298051035618c2023c01b00f2299405c8159120a08844c6403999e606840f64033839a1c12017cc53005d00c636a86e1169100be1a6843f0a2a10bc57d8ac900fe0e9c1b98a7b006602ac17482891a5e0b6c0cf8c88805b3164275401f803e0632011c003057e31640af816303422ae42668cb301020c0401440158ece114435e400f802a066c016800f0046021c64d8d27005e31645aa804f18e2133c531402f802a066c016800f0046021c64d82bf0b7a062c66b86a9055a006465b8d2705da069c1ff806b08561ba40f08cb5018a2834017804d00ae00c408d83251271008e13d827d057e0702007c6d1002a021c0cd8c9b001e008c0a386e9002a349c04383ff01362bea007c0f3001d00c60178107009a00c44eb89a9019607da018c06f0236239c0e7846d18e9003e00a80870336326c01c8d27009e335c11f82ad00320bb401681a709d201a4007814d00d61ba455a875306de0314177801b008e30146588031044501ae09583af087e11e2034c0150066349c043819b193600e402783ff19ae08fc156801905da00b40d381570022026c1738a7b15f632d43748753018a011e0178057008e286c4d488df064a07da02bca0b134e237450c831f03ed011e23189a5140e146c46c403981d20afc0c48b5504bd00b600a8087033600b45288a70805b1b4400a8d2701d61ba4043830914f601a40de802d070e00a2016c1470081005601c8015033615b428184df186a06fc36880f3152600b421580990136106420b8147048e177c23e402d8da200b401c8015033615b461a81bf1a2a109c023847305a2204c2d78bfb0b621252023c19b037e30d426f85030ada026201cc047002a015c01c82d080af06fc62c8b5516ba13ac0c585ba8073066c00a81c104fa015c01c81bf0b7a062c130802d164e04ac14e812d0a22312c5638a7308a2025439f4057807200540cd84c9186a06fc2de81c1031609f4016829d196e08d40ab85bf001e0c2c55a8b9e8073005401c85bd008f06fc61a819b008e089c3324047808e093c2304047833615b428180c1088d00e60df818b0676066c2b68503008e091c5af402d802a15dc67b801519ae187200ac01500721fcc0cd80570aaa09f466b82d0802b066c02b855504fa00e4050819b00ae155413e8b2700720b4462585530ada137c264802d002a0e74035852e805b066c02b855504fa00e41688cb7037e30d411a8b27189600bc01680cb013e05c42a9856d0a06137c0d380750856111c23982f3064207e200ac19b0ada137c00a842a813f066c02b855504fa2c9c01c82d1189606fc61a8235027a071428184c103161b040e4809f086a0e5c017829f005a074424c873a805b006c448899d005a230a04fc0570aa6137c2154057813e044c02b40a18a220b4204fc4df19ee06fc0a58343013729443ab842714f5015e0df8c35099200e43f98235046e134404d805713b1026e01c87f302c1015e63e87668073066c61a81bf044e09dc13e8b29057e2c9c02b8039198e016a02bc1bf186a1324281819b0ada026c409822704ee09f402b8b290b42027c16b8d1507e5027e04d81bf186a1324281819b0ada204c113827704fa015c2d08b27057e2ca42a1805b00ce331c1a5814b0081015e1138b2700320afc11b859f008e03b45dd8c650975011e12780468073086419c85430072015a010cb2f00ce1834010849a8137132415785f116b9026609e86d101e629442238a7b085600442a68553029602841df80990e9e1d241f2872e81331d4c22683bf088e29ec17887f7017624fc47283d3126d025e53c8a77013e09e2048c7f3011b087438a40858052094c11f407d85be24a203dc2bf150501d603e8075113101e614d80a480d7015421540638416065c291815d09560434571405785260242020c0410d45015623882d8809f0b2400182ca807b137c01e404d827e230a023c44708c100c6487821d13a9009e12d89f88007011c0468031000500361bf80268007013c16282c70582026c026823f18b2015400689cf0ade24d401381d905d6077c04b827b03f623344c68a15112e336c035800280ab32dc059404d8136011c04682c1156a1cc4026805700aa0e6c4fa4057858a299402c8cca80ab015c0fd82c500aa02a40524055809a011c55a805703f60b043698ad300f2018a026c08d008e04bc06e873100ae07ec0fe809b058a0b1c16085bd01b201345328055045e018c2aa853300f301ec3934055858a0b1c160871700aa02bc04b8238809b013411580c680af026c0278047058a023416382c100ae299402c812f16e21cc406e811d043219c406c80790e2e148411c405781360b1c16089cf058a006c382809b009e011c16282c705820264058821d0f6a1ee410e80570f76) (ReplayFast.packedGroup 6 0x227c3f9821d199a005c0058a9311b9011e023838a8033002c6664017876a238424f83cf11a9000602c8003116a0354022802b030e0ae400d81a703f6080c0db838b1106006445e816f002e235c17d88dd10ca227c10e85fd0002101c028401780b200ac0fd8019117a05bc0db888300060e2c0d388b501aa0ae400d8055113e0874000863f0bfa094418e83170b46238400b88d480ab2194022c003008a080c0fd805a808b00ac0c3804500aa000c2a1405581060812022c00303c6150a015c05500b2000c015895d0572019400d402b80b20ae400d802b0436015438a4035856a0794009402b8056078c45c8109132100ae01580e7006a22e4041869d00be252400280f9017a247a01ac101123e297407d89488057016415c801b057a000c0d3820100c609843e0802b006a011406a806d00c201a404688f280d32194080891e80c3006c10d81750516194432086210bfe0944034814502660c542d184c50262124c26c8d511355011600d88b904360a2c328862100d204cc0988d51117900d600d895d04360a2c328862100d204cc0988d5112bd00ae03182bd0f82098410181fb034e016415c801b026e000c34e805f00c200d4015804500ca2574039888a808b01144ae894901fe2642022c21b0516194432986210c1604cc022888c80d3086c0ba814080cb086c38a405585720152031c1fb026e0ad202ac137023e0152030c1e31911016615e800312ce275c14181090d3a230a02ac67b06ba1fac04e82bd0a75014e4b38975076a25ea028c63f04a101363d487ad03221e9201bc127006d00fe3438b4d021d0036157800c806b07745438c0f056900ce3f98714804b00843a6402380421d34012876b00421d345cc80230e4a01a43a9849d0dbe1924648803300b1008e01080230e9900963928599172e29ac114801b0d561c1434d81bb023e13045a681430bc20544031807480472e643a98057093a009c36f875b0be61e42010c0210ed6015c01180250e4a15ac38a803f041600841ee80270eb6159c01a8367044a0ef42a38b9d0ec100fe392856b0e2a0a8c1058023007e1c1426e804d0416162c1de8d4f034501362b4858b0e660ef421e84e2807f0094392856b0e2a008c01081cb006b095c14a803e8047015c01187250ad2172c37c4025804219ea011c0210dfe014c3928be10042008c37f86cf14aa1c940ca82651706008602b80210e0a0ac40068753089a29ac1ee8725054202ec3b3856100a2112438a86f9052a033c499402183960f740108b4d004900ce2b486dc803b00743a9402789ba16245c6870504121d82006cb130796311464e800d08e6009c08540258e7e1d843a6807b0e09003664e803315a6311402a80c10bda2e8c012800d125e0c4c0018659053e059c0e682688067013403280c0802b0abc006c0350492003458a859b0b2a154c13080610bde13e42158473006634ac00a403380c2000c64e85d9162a019c0194061993a176458a80670b3a018201ac5d9162a155464e859d1562019c243803504ee0b0c4e788c3023224aa01ac4fb0bdd009629c80fc801b1d4c1078077051a0abc2ce8ab100f2009458a800c804b16542ce8423198e009464e83b702a9003603b859d156201e4157859b001a00d203cc2af0b362dc41618ac100f10036365800c80f70574291808e80f305940064077855e2db2011c0230d0901d6011808880df008c346406b80461a02034c0230d5d01760118d3480b3008c37e405780461da2029c0230ee1013e5f881e70991009e05f8026809b2c0c032848080431ae42cd8020807f0ad4027402780ce146200fc011144e0b7200ec08b007e014c218801d1a12093c15d82c3004d0076045801d188a093c00f804e803b2af400e803f0116093c0298cd7057e2f7c1178076807f007404583bf150a10cc22080c106c2000c01f84df0d5e006a01fcc53003a0efc51b8a85086a1104219833f0d0e13e404580c100061a5414080590a020aec0f787250ed21dac0e18259009a1c1200ec08b07f2160c01f8a8504fe1b4415d801c807f022c127803f01e6022c5b38056807f03cc2c183f904c2022c00e8c0d00a6000c096812b1a120fcc01f801f0e2a00541988185193e0174136827103da312c34d870505ee135c03e821f116d017604583f90b06007402983f304c2015468480f317be007c00a8331077e0fd42bf8c53024e10d407a80f1164e013c625870504ea01741bb876b02461d043a1872d0ac6100201fc23f010a0a3417e803f00f501765ef83bf07ea0fcc684824700ba12cc00a405d829200541e0813a804f1d9c2fa8451004d01660408cb30a15015e53d8a3b077e352c1f981f108f1014e65b8bff049d0146301863701dd01362048244808f06dc0c38802807b165c25e4039859a2582016cb6701c5008e12a8737007215e40168023008e1d4c01e8050808f00e42bc875b05c2142424182190e2a153c2a6802d0b862c1422081c30e7e0a641a086f914661a4c2fc819503261c942bd8704807300e458481c6807300e4026804680a310dc39f404d809a00b401c80230882294c2ea86f909e61cfc3ad8725032a2a3c241826b0e9a1b8c22a845a809b00e41488c33008f008c016873f086e1d4a01cc02d004600e441d8753007b16043ad857d07b61d842608bbd0e9a112c512866f0cee28a432b86c916d6)) (q (ReplayFast.packedGroup 5 0x287a000c009000e015c00284390ad21144000876b0b1a00c433e80b50e99000602b80050002193c001c0070ed500062cc83bf0686001c02b8005087215a4001800100162f643b5400b84b2015a001c057000a10e42b4806f0b1a0aa4315850f0df100061408599077e0d0c003819b00060bd400080a700210006003800d0a3a0d440d38599077e001429b8a2f001629440798bb306e212b40008cbd05fe0c140e98cd90992003c02083690096051c53184d50826035c250832103f200e2008c0070502000c0068599077e0d0c0cd851d06a2069c002845d0a5a00445d9827d06e22adc00080f319b2132411a804b0026051c2098015197a0c0c257824b19d6298c0148171064212d406280dd00720da40fc40158b3200b41fb4013860e0d2401e401186a20a04296804f000e000c0068599077e0d0c0cd82f5068e015c002843908ba08541098bed0092012c0088307003e0b941b2836b14c6110c13989030faa272c10e87c2801b0d4407b82150426002c29b804f189203d4021400b842a16641df854114a232f41194009800e015c00284390ad21fa434a8453093a163436f862b0be6143c2838beb0f021f94013806a800f001c3b3800b17460abc3628595007e0efc2188b4d07f60024197400b97460abc012400781ca1c94002845d0736168c13080b708a20fe420d8015055e015c2b485c114ce2b4c35889f3054a01341038792800b001c382800500160984228876b055a0a9a003c00704c2002e00e8024800f00743a6800700161d4c02b80131a9e00143b5801d08a2149c0068752802710fc01780da801b03c402b8ab10176048401b893e8017114400381cb00ce2b0c39f4007800a1dac15582970dbe17cc3a9842f0e6e122402b4005803a1d34010800d0ea5000e14782ce80030114015813705720af4000869d03c60be43618007000a00ec359886501861fcc13e8ccd03720c3415b400180060ae400d8059008a002c09b82bd0002219415a809111dd000615c801b00b2002c00080ad043a04dc15c82bd00660ad2000c00102120154488400b8056011415c82bd03f6002c0708a9301460062005c04510ca0004001800b11de0424488400b800601144328059057200040fd81e5001600ac0c382bd0c4a0d1400989750212287a009c01b043a21940498013002e05bc0c04017843a005c20384030251005e142861e8027014c24f85cc801701b4038838b002625ca000c02b008a061c02c82b9003604dc15e8003116a000400582ad10ca189444f821d008e237400b838b006a0f62023c0e101461c52005c059005601140018001030e0ae400d8137057a011c43282b50c4a) (ReplayFast.packedGroup 2 0xc0008057000a193c5d7800101ca1d9c13080228003001422e800708a2015c21c856900021d9c1cd800900161fa434a8bd70aca07cc28785070f6e130467f87808017001422e80570ece0e6c50f8c9700060aa423789f900ba049c1568bff00b50026002845d00021d9c1cd841b08a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16839 : (runProg 6 (evenMask 217) (s16839,get4 s16839 0) p16839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h91 h96 h106 h109 h111 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u2 := (R (R (R (R Z4033 u14 14) u56 56) u78 78) u120 120)
  have u66 := (R (R (R (R Z4034 u14 14) u56 56) u78 78) u120 120)
  have u3 := (R (R (R (R Z4035 u14 14) u56 56) u78 78) u120 120)
  have u67 := (R (R (R (R Z4036 u14 14) u56 56) u78 78) u120 120)
  have u27 := (R (R (R (R (R Z4809 u14 14) u56 56) u78 78) u91 91) u120 120)
  have u42 := (R (R (R (R (R Z4864 u14 14) u56 56) u78 78) u106 106) u120 120)
  have good : Claims4 f s16839 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5721 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z1219 96),Z7803,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u42 Z2245 42),Z3355⟩,⟨⟨(R u68 Z365 68),(R (R Z6710 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1500,(R Z2506 u128 128),Z3722⟩,⟨⟨(R u15 Z710 15),(R (R Z7136 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,Z1797,(R u117 Z2751 117),(R (R Z4772 u14 14) u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7511 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1995,(R u57 Z3000 57),(R (R Z5111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6018 u111 111),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1305,(R (R (R Z7850 u64 64) u111 111) u128 128),Z1305,Z1305⟩,(R Z2292 u106 106),Z3491⟩,⟨⟨(R u65 Z422 65),Z6902,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u27 (R u15 Z1565 15) 27),Z2607,Z3787⟩,⟨⟨(R u15 Z728 15),Z7217,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u4 Z1833 4),(R u53 Z2818 53),(R (R Z4820 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7596 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2032,(R Z3050 u91 91),(R (R Z5254 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6378,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u27 Z1358 27),(R u109 Z2377 109),Z3583⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z6983,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,(R u96 Z1640 96),Z2666,Z3859⟩,⟨⟨(R Z885 u2 2),(R (R (R Z7291 u64 64) u111 111) u128 128),(R Z885 u2 2),(R Z885 u2 2)⟩,(R u53 Z1874 53),(R u57 Z2926 57),(R (R Z4856 u14 14) u78 78)⟩,⟨⟨Z1124,(R (R Z7684 u64 64) u128 128),Z1124,Z1124⟩,(R u121 Z2123 121),(R u57 (R u53 Z3110 53) 57),Z5358⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z6567 u64 64) u128 128),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,Z1447,Z2458,Z3675⟩,⟨⟨(R u68 Z581 68),(R (R Z7036 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u42 Z1729 42),(R u53 Z2725 53),Z3883⟩,⟨⟨(R Z966 u67 67),(R Z7431 u111 111),(R Z966 u67 67),(R Z966 u67 67)⟩,Z1959,(R u57 Z2947 57),(R (R (R (R Z4894 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1162,(R (R Z7753 u64 64) u128 128),Z1162,Z1162⟩,Z2198,(R Z3233 u64 64),(R (R Z5555 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5803 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),Z7810,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u42 Z2258 42),Z3375⟩,⟨⟨(R u68 Z372 68),(R (R Z6792 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1518,(R u57 (R u53 Z2525 53) 57),Z3756⟩,⟨⟨(R u15 Z714 15),(R Z7155 u111 111),(R u15 Z714 15),(R u15 Z714 15)⟩,Z1808,(R u53 Z2759 53),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7530 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2007,(R u57 Z3010 57),(R (R Z5174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6102,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,Z1325,(R u109 Z2330 109),Z3540⟩,⟨⟨(R u65 Z430 65),Z6917,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u27 (R u15 Z1572 15) 27),Z2634,Z3806⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z7239,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u4 Z1838 4),(R u53 Z2822 53),(R (R Z4824 u14 14) u78 78)⟩,⟨⟨Z1087,(R (R (R Z7631 u64 64) u111 111) u128 128),Z1087,Z1087⟩,Z2061,(R Z3074 u64 64),(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨Z264,Z6402,Z264,Z264⟩,Z1394,Z2406,Z3591⟩,⟨⟨(R u4 Z551 4),Z7005,(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R u96 Z1654 96) u128 128),Z2694,Z3863⟩,⟨⟨Z894,(R (R Z7319 u64 64) u128 128),Z894,Z894⟩,(R u117 Z1907 117),(R u121 Z2930 121),(R (R Z4870 u14 14) u78 78)⟩,⟨⟨Z1128,(R (R Z7696 u64 64) u128 128),Z1128,Z1128⟩,(R u42 Z2140 42),(R Z3179 u64 64),(R (R Z5386 u56 56) u120 120)⟩⟩,⟨⟨⟨Z334,(R (R Z6626 u64 64) u128 128),Z334,Z334⟩,Z1472,Z2467,Z3686⟩,⟨⟨(R u68 Z589 68),(R (R Z7067 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1750,(R u53 Z2732 53),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z970,(R (R Z7452 u64 64) u128 128),Z970,Z970⟩,Z1966,(R u57 (R u42 Z2952 42) 57),(R (R (R (R Z4899 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1172,(R (R (R Z7767 u64 64) u111 111) u128 128),Z1172,Z1172⟩,Z2215,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z5583 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5839 u56 56) u120 120),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u121 Z1271 121),(R Z7824 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2275,Z3413⟩,⟨⟨(R u68 Z379 68),(R (R Z6838 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u96 Z1530 96),(R u121 (R u117 Z2551 117) 121),Z3763⟩,⟨⟨(R u15 Z718 15),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u15 Z718 15),(R u15 Z718 15)⟩,(R Z1816 u67 67),(R u53 Z2763 53),(R (R Z4793 u14 14) u78 78)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2016,(R u57 (R u27 Z3014 27) 57),Z5196⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6221 u111 111),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1338,(R (R u109 Z2346 109) u125 125),Z3563⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6937,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R u96 Z1588 96),Z2646,Z3833⟩,⟨⟨Z811,(R (R Z7256 u64 64) u128 128),Z811,Z811⟩,(R u68 Z1854 68),(R u117 Z2846 117),(R (R Z4842 u14 14) u78 78)⟩,⟨⟨Z1098,(R (R Z7642 u64 64) u128 128),Z1098,Z1098⟩,(R Z2077 u120 120),Z3094,(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z6446 u64 64) u128 128),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,(R Z1420 u32 32),(R u15 Z2410 15),Z3601⟩,⟨⟨(R u4 Z560 4),Z7010,(R u4 Z560 4),(R u4 Z560 4)⟩,(R (R u96 Z1658 96) u128 128),(R Z2713 u120 120),Z3874⟩,⟨⟨Z908,(R (R Z7361 u64 64) u128 128),Z908,Z908⟩,(R u117 (R u109 Z1914 109) 117),(R u121 Z2936 121),(R (R Z4875 u14 14) u78 78)⟩,⟨⟨Z1137,(R (R Z7711 u64 64) u128 128),Z1137,Z1137⟩,(R u42 Z2152 42),Z3183,(R (R Z5408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6666,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1481,Z2491,Z3708⟩,⟨⟨Z599,Z7086,Z599,Z599⟩,(R (R Z1763 u66 66) u106 106),(R u117 Z2738 117),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u4 Z980 4),(R Z7476 u111 111),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1973,(R u57 (R u42 Z2956 42) 57),(R (R Z4903 u14 14) u78 78)⟩,⟨⟨Z1180,Z7783,Z1180,Z1180⟩,(R Z2236 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z5659 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z5954,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1288,(R (R Z7836 u64 64) u128 128),Z1288,Z1288⟩,Z2287,Z3420⟩,⟨⟨(R u1 Z392 1),(R (R Z6873 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1541 96),Z2582,Z3780⟩,⟨⟨(R u15 Z722 15),Z7193,(R u15 Z722 15),(R u15 Z722 15)⟩,(R u4 Z1825 4),(R u117 Z2787 117),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨(R u117 Z1053 117),Z7578,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2027 u111 111),(R u121 Z3028 121),Z5228⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6342,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u27 Z1346 27),(R u42 Z2360 42),Z3575⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z6958 u64 64) u128 128),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,(R u96 Z1634 96),Z2661,Z3840⟩,⟨⟨(R u65 Z849 65),(R (R Z7282 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u68 Z1862 68),(R u57 Z2916 57),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨Z1115,(R Z7675 u111 111),Z1115,Z1115⟩,(R Z2082 u120 120),(R Z3101 u128 128),Z5338⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R Z6529 u64 64) u128 128),(R Z304 u3 3),(R Z304 u3 3)⟩,Z1435,(R u15 Z2420 15),Z3639⟩,⟨⟨(R u4 Z566 4),(R (R Z7026 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u65 Z1694 65),(R Z2718 u120 120),Z3878⟩,⟨⟨(R Z916 u66 66),(R (R Z7387 u64 64) u128 128),(R Z916 u66 66),(R Z916 u66 66)⟩,Z1939,(R u121 Z2943 121),(R (R Z4889 u14 14) u78 78)⟩,⟨⟨Z1156,(R (R Z7732 u64 64) u128 128),Z1156,Z1156⟩,(R u42 Z2160 42),(R (R Z3207 u125 125) u128 128),Z5417⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z6686 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R Z1496 u125 125),(R (R Z2501 u111 111) u128 128),Z3716⟩,⟨⟨(R u15 Z706 15),Z7119,(R u15 Z706 15),(R u15 Z706 15)⟩,(R Z1787 u3 3),(R u117 Z2744 117),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1977,(R u121 Z2977 121),Z5087⟩,⟨⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z7795 u64 64) u111 111) u128 128),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R Z2240 u111 111),Z3341,Z5687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5748 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1222 96),(R Z7805 u111 111),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u42 Z2253 42),Z3357⟩,⟨⟨(R u68 Z366 68),(R (R Z6730 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1505,(R u57 (R u53 Z2512 53) 57),Z3727⟩,⟨⟨(R u15 Z711 15),(R Z7142 u111 111),(R u15 Z711 15),(R u15 Z711 15)⟩,Z1799,(R (R u117 Z2752 117) u125 125),(R (R Z4773 u14 14) u78 78)⟩,⟨⟨(R u68 Z1004 68),Z7513,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1998,(R u57 Z3001 57),Z5114⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6026 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1310,(R (R (R Z7852 u64 64) u111 111) u128 128),Z1310,Z1310⟩,Z2293,Z3493⟩,⟨⟨(R u65 Z424 65),Z6907,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u27 Z1566 27),Z2608,Z3789⟩,⟨⟨(R u15 Z729 15),(R (R Z7226 u64 64) u128 128),(R u15 Z729 15),(R u15 Z729 15)⟩,(R u4 Z1834 4),(R u53 Z2819 53),(R (R Z4821 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7604 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2052,Z3052,Z5261⟩⟩,⟨⟨⟨Z225,Z6381,Z225,Z225⟩,(R u27 Z1363 27),(R u109 Z2382 109),Z3585⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R (R Z6991 u64 64) u128 128),(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,(R u96 Z1644 96),Z2668,Z3860⟩,⟨⟨(R Z888 u2 2),Z7298,(R Z888 u2 2),(R Z888 u2 2)⟩,(R u117 Z1900 117),(R u57 Z2927 57),(R (R Z4857 u14 14) u78 78)⟩,⟨⟨Z1125,(R (R (R Z7686 u64 64) u111 111) u128 128),Z1125,Z1125⟩,(R u121 Z2125 121),(R u57 (R u53 Z3116 53) 57),(R (R Z5369 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z6578,(R Z330 u67 67),(R Z330 u67 67)⟩,Z1450,Z2459,Z3677⟩,⟨⟨(R u68 Z583 68),Z7044,(R u68 Z583 68),(R u68 Z583 68)⟩,(R Z1735 u2 2),(R u53 Z2726 53),Z3884⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z7433 u64 64) u128 128),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z1961,(R u57 (R u42 Z2949 42) 57),(R (R Z4896 u14 14) u78 78)⟩,⟨⟨Z1163,(R (R Z7758 u64 64) u128 128),Z1163,Z1163⟩,Z2210,(R Z3234 u64 64),Z5571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5807 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z7811 u64 64) u128 128),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2267,Z3376⟩,⟨⟨(R u68 Z373 68),(R (R Z6805 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1521 u14 14) u32 32),(R u121 (R u117 Z2538 117) 121),Z3758⟩,⟨⟨(R u15 Z715 15),(R Z7160 u111 111),(R u15 Z715 15),(R u15 Z715 15)⟩,(R Z1813 u67 67),(R u53 Z2760 53),(R (R Z4788 u14 14) u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z7536 u111 111),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2009,(R u57 Z3011 57),(R (R Z5188 u56 56) u120 120)⟩⟩,⟨⟨⟨Z175,Z6146,Z175,Z175⟩,Z1335,(R (R (R u109 Z2342 109) u111 111) u125 125),Z3543⟩,⟨⟨(R u65 Z431 65),Z6923,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u15 Z1573 15),Z2635,Z3809⟩,⟨⟨(R u96 Z803 96),(R (R Z7247 u64 64) u128 128),(R u96 Z803 96),(R u96 Z803 96)⟩,(R u68 Z1848 68),(R u117 Z2843 117),(R (R Z4825 u14 14) u78 78)⟩,⟨⟨Z1088,(R (R Z7632 u64 64) u128 128),Z1088,Z1088⟩,Z2065,(R Z3075 u64 64),Z5297⟩⟩,⟨⟨⟨Z270,Z6418,Z270,Z270⟩,(R u27 Z1398 27),Z2407,Z3593⟩,⟨⟨(R u4 Z554 4),(R Z7006 u111 111),(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R u96 Z1655 96) u128 128),Z2695,Z3866⟩,⟨⟨Z895,(R (R Z7331 u64 64) u128 128),Z895,Z895⟩,(R u117 Z1909 117),(R u121 Z2932 121),(R (R Z4871 u14 14) u78 78)⟩,⟨⟨Z1129,Z7701,Z1129,Z1129⟩,(R u42 Z2143 42),(R Z3180 u64 64),Z5387⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6630,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1473,Z2472,Z3691⟩,⟨⟨(R u68 Z590 68),Z7071,(R u68 Z590 68),(R u68 Z590 68)⟩,(R (R Z1760 u66 66) u106 106),(R u53 Z2735 53),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z7458 u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1968,(R u57 Z2953 57),(R (R (R (R Z4900 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1176,(R (R Z7768 u64 64) u128 128),Z1176,Z1176⟩,Z2219,(R (R Z3259 u125 125) u128 128),Z5586⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5849 u56 56) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2276,Z3415⟩,⟨⟨Z384,(R (R Z6847 u64 64) u128 128),Z384,Z384⟩,Z1531,Z2560,Z3775⟩,⟨⟨(R u15 Z719 15),Z7173,(R u15 Z719 15),(R u15 Z719 15)⟩,(R Z1817 u67 67),(R u117 Z2784 117),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨(R u53 Z1027 53),Z7567,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2022,(R u57 (R u27 Z3015 27) 57),(R (R Z5204 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6270,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1339,(R (R (R u109 Z2347 109) u111 111) u125 125),Z3566⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R Z6943 u111 111),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,Z1594,Z2647,Z3835⟩,⟨⟨(R u1 Z814 1),(R Z7262 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u68 Z1857 68),(R u117 Z2847 117),(R (R Z4843 u14 14) u78 78)⟩,⟨⟨Z1103,(R (R Z7651 u64 64) u128 128),Z1103,Z1103⟩,(R Z2079 u120 120),Z3098,Z5329⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6486,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,(R u96 Z1431 96),(R u15 Z2411 15),Z3602⟩,⟨⟨(R u4 Z561 4),(R Z7013 u111 111),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1659,(R Z2714 u120 120),Z3875⟩,⟨⟨(R Z911 u66 66),(R Z7367 u111 111),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u117 (R u109 Z1917 109) 117),(R u121 Z2937 121),(R (R (R (R Z4885 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1146,(R (R Z7726 u64 64) u128 128),Z1146,Z1146⟩,(R u42 Z2154 42),Z3204,Z5411⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z6669 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1485,Z2493,Z3710⟩,⟨⟨(R u109 Z644 109),(R (R Z7094 u64 64) u128 128),(R u109 Z644 109),(R u109 Z644 109)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2740 117),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u4 Z982 4),(R (R Z7478 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1974,(R u121 Z2973 121),Z5061⟩,⟨⟨Z1181,(R Z7788 u111 111),Z1181,Z1181⟩,(R Z2237 u111 111),Z3331,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5962,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1299,(R (R (R Z7841 u64 64) u111 111) u128 128),Z1299,Z1299⟩,(R Z2289 u106 106),Z3465⟩,⟨⟨(R u65 Z415 65),Z6892,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1551 u78 78),Z2585,Z3782⟩,⟨⟨(R u15 Z723 15),(R Z7199 u111 111),(R u15 Z723 15),(R u15 Z723 15)⟩,(R u4 Z1827 4),(R u117 Z2788 117),(R (R Z4798 u14 14) u78 78)⟩,⟨⟨(R u117 Z1058 117),Z7586,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2028 u111 111),(R u121 Z3036 121),(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z6345 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u27 Z1347 27),Z2362,Z3577⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z6962,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,(R u96 Z1635 96),Z2662,Z3841⟩,⟨⟨Z859,(R Z7284 u111 111),Z859,Z859⟩,(R u68 Z1863 68),(R u57 Z2920 57),(R (R Z4853 u14 14) u78 78)⟩,⟨⟨Z1116,(R (R Z7677 u64 64) u128 128),Z1116,Z1116⟩,Z2083,Z3102,Z5339⟩⟩,⟨⟨⟨Z317,Z6546,Z317,Z317⟩,(R u96 Z1438 96),(R u15 Z2421 15),Z3642⟩,⟨⟨(R u68 Z574 68),(R Z7028 u111 111),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u65 Z1698 65),(R u53 Z2721 53),Z3880⟩,⟨⟨Z917,(R (R (R Z7396 u64 64) u111 111) u128 128),Z917,Z917⟩,Z1945,(R u121 Z2944 121),(R (R (R (R Z4890 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1158,(R Z7738 u111 111),Z1158,Z1158⟩,(R u42 Z2162 42),(R (R Z3208 u125 125) u128 128),Z5525⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z6697 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R Z1497 u125 125),(R (R Z2503 u111 111) u128 128),Z3718⟩,⟨⟨(R u15 Z707 15),Z7123,(R u15 Z707 15),(R u15 Z707 15)⟩,(R Z1788 u3 3),(R u117 Z2745 117),(R (R Z4765 u14 14) u78 78)⟩,⟨⟨(R u4 Z989 4),(R (R Z7488 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1982,(R u121 Z2979 121),Z5103⟩,⟨⟨(R u96 Z1210 96),(R (R Z7796 u64 64) u128 128),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R Z2241 u111 111),Z3351,Z5697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1231 u120 120),Z7806,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u42 Z2254 42),Z3359⟩,⟨⟨(R u68 Z367 68),(R (R Z6763 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1507,(R u57 (R u53 Z2518 53) 57),Z3729⟩,⟨⟨(R u15 Z712 15),(R (R Z7144 u64 64) u128 128),(R u15 Z712 15),(R u15 Z712 15)⟩,Z1802,Z2753,(R (R (R (R Z4780 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7521 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2001,(R u57 Z3002 57),(R (R Z5134 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6078,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1311,(R Z2294 u106 106),Z3495⟩,⟨⟨(R u65 Z427 65),(R Z6914 u111 111),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u27 (R u15 Z1570 15) 27),Z2611,Z3792⟩,⟨⟨(R u15 Z730 15),(R (R Z7237 u64 64) u128 128),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u4 Z1836 4),(R u53 Z2820 53),(R (R (R (R Z4822 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7622 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2055 u56 56),Z3072,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6394,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,(R u27 Z1364 27),Z2388,Z3586⟩,⟨⟨Z546,(R Z6998 u111 111),Z546,Z546⟩,(R u96 Z1646 96),Z2680,Z3861⟩,⟨⟨(R Z890 u2 2),(R Z7304 u111 111),(R Z890 u2 2),(R Z890 u2 2)⟩,(R u117 Z1903 117),(R u57 Z2928 57),(R (R Z4858 u14 14) u78 78)⟩,⟨⟨Z1126,(R (R Z7687 u64 64) u128 128),Z1126,Z1126⟩,(R u121 (R u109 Z2126 109) 121),(R u57 (R u53 Z3123 53) 57),Z5371⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z6606,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,Z1469,Z2461,Z3683⟩,⟨⟨(R u68 Z586 68),(R Z7050 u111 111),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1739,(R u53 Z2728 53),Z3885⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z7439,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z1963,(R u57 Z2950 57),(R (R Z4897 u14 14) u78 78)⟩,⟨⟨Z1164,(R (R Z7762 u64 64) u128 128),Z1164,Z1164⟩,Z2212,(R Z3235 u64 64),(R (R Z5573 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5812 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2273,Z3378⟩,⟨⟨(R u68 Z377 68),(R (R Z6817 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u96 Z1527 96),(R u121 (R u117 Z2544 117) 121),Z3759⟩,⟨⟨(R u15 Z716 15),(R (R Z7166 u64 64) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,(R Z1814 u67 67),(R u53 Z2761 53),(R (R Z4790 u14 14) u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7538 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2010,(R u57 (R u27 Z3012 27) 57),Z5192⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z6166 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1336,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3546⟩,⟨⟨Z440,(R Z6929 u111 111),Z440,Z440⟩,(R u96 Z1581 96),Z2639,Z3823⟩,⟨⟨(R u96 Z804 96),Z7248,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u68 Z1851 68),(R u117 Z2844 117),(R (R Z4838 u14 14) u78 78)⟩,⟨⟨Z1090,Z7634,Z1090,Z1090⟩,Z2067,Z3087,(R (R Z5303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6426,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,(R u27 Z1403 27),(R u15 Z2408 15),Z3594⟩,⟨⟨(R u4 Z555 4),(R (R Z7008 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R u96 Z1656 96) u128 128),Z2700,Z3868⟩,⟨⟨Z897,(R (R Z7342 u64 64) u128 128),Z897,Z897⟩,(R u117 (R u109 Z1911 109) 117),(R u121 Z2933 121),(R (R (R (R Z4872 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1134,(R Z7702 u111 111),Z1134,Z1134⟩,(R u42 Z2149 42),(R Z3181 u64 64),(R (R Z5399 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6646,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1476,(R Z2475 u64 64),Z3696⟩,⟨⟨(R u68 Z592 68),Z7077,(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z1761 u66 66),(R u53 Z2736 53),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u4 Z976 4),(R (R Z7460 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1971,(R u57 (R u42 Z2954 42) 57),(R (R Z4901 u14 14) u78 78)⟩,⟨⟨Z1177,(R (R Z7775 u64 64) u128 128),Z1177,Z1177⟩,Z2224,(R (R (R Z3260 u111 111) u125 125) u128 128),Z5654⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5864 u56 56) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1280 121),(R Z7834 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2278,Z3417⟩,⟨⟨Z387,(R Z6853 u111 111),Z387,Z387⟩,(R u96 Z1537 96),Z2576,Z3776⟩,⟨⟨(R u15 Z720 15),Z7179,(R u15 Z720 15),(R u15 Z720 15)⟩,Z1818,(R u117 Z2785 117),(R (R (R (R Z4795 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u53 Z1032 53),Z7576,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2024 u111 111),(R u121 Z3026 121),Z5207⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6294,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1340,Z2348,Z3568⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z6945 u64 64) u128 128),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,(R (R Z1605 u79 79) u91 91),Z2649,Z3837⟩,⟨⟨(R u65 Z840 65),(R (R Z7264 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u68 Z1859 68),(R u117 Z2848 117),(R (R Z4844 u14 14) u78 78)⟩,⟨⟨Z1105,(R (R Z7659 u64 64) u128 128),Z1105,Z1105⟩,(R Z2080 u120 120),(R Z3099 u128 128),Z5333⟩⟩,⟨⟨⟨Z281,(R (R Z6490 u64 64) u128 128),Z281,Z281⟩,(R u96 Z1432 96),Z2418,Z3613⟩,⟨⟨(R u4 Z563 4),(R (R Z7015 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u1 Z1663 1),(R Z2715 u120 120),Z3876⟩,⟨⟨(R Z913 u66 66),(R (R Z7369 u64 64) u128 128),(R Z913 u66 66),(R Z913 u66 66)⟩,Z1924,(R u121 Z2938 121),(R (R Z4886 u14 14) u78 78)⟩,⟨⟨Z1151,(R (R Z7729 u64 64) u128 128),Z1151,Z1151⟩,(R u42 Z2157 42),(R (R Z3205 u125 125) u128 128),(R (R Z5413 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6673,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1487,Z2495,Z3712⟩,⟨⟨(R u109 Z645 109),Z7109,(R u109 Z645 109),(R u109 Z645 109)⟩,Z1765,(R u117 Z2741 117),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨(R u4 Z984 4),(R (R Z7482 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1975,(R u121 Z2974 121),Z5072⟩,⟨⟨Z1182,(R (R Z7790 u64 64) u128 128),Z1182,Z1182⟩,(R Z2238 u111 111),Z3337,(R (R Z5676 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z5966,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1300,(R (R Z7845 u64 64) u128 128),Z1300,Z1300⟩,(R Z2290 u106 106),Z3467⟩,⟨⟨(R u65 Z418 65),(R Z6898 u111 111),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1553,Z2601,Z3784⟩,⟨⟨(R u15 Z724 15),(R (R Z7201 u64 64) u128 128),(R u15 Z724 15),(R u15 Z724 15)⟩,(R u4 Z1828 4),(R u117 Z2789 117),(R (R Z4814 u14 14) u78 78)⟩,⟨⟨(R u117 Z1059 117),(R (R Z7587 u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2029 u111 111),(R u121 Z3037 121),Z5233⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z6346 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u27 Z1349 27),(R u42 Z2365 42),Z3579⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R Z6970 u64 64) u128 128),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,(R u96 Z1637 96),Z2663,Z3854⟩,⟨⟨Z864,(R (R Z7286 u64 64) u128 128),Z864,Z864⟩,(R u68 Z1864 68),(R u57 Z2921 57),(R (R Z4854 u14 14) u78 78)⟩,⟨⟨Z1121,(R Z7679 u111 111),Z1121,Z1121⟩,(R u57 (R u42 Z2086 42) 57),(R Z3103 u128 128),Z5356⟩⟩,⟨⟨⟨Z323,(R (R Z6565 u64 64) u128 128),Z323,Z323⟩,(R u96 Z1439 96),Z2454,Z3651⟩,⟨⟨(R u68 Z577 68),(R (R Z7030 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1706,(R u53 Z2722 53),Z3881⟩,⟨⟨(R u27 Z935 27),(R (R Z7410 u64 64) u128 128),(R u27 Z935 27),(R u27 Z935 27)⟩,Z1949,(R (R u121 Z2945 121) u125 125),(R (R Z4892 u14 14) u78 78)⟩,⟨⟨Z1160,(R (R Z7740 u64 64) u128 128),Z1160,Z1160⟩,Z2189,(R Z3209 u125 125),(R (R Z5528 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z6698 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1498 u125 125),(R (R Z2504 u111 111) u128 128),Z3719⟩,⟨⟨(R u15 Z708 15),(R (R Z7127 u64 64) u128 128),(R u15 Z708 15),(R u15 Z708 15)⟩,Z1793,(R u117 Z2747 117),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u4 Z990 4),Z7492,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1984,(R u121 Z2981 121),Z5104⟩,⟨⟨(R u96 Z1213 96),Z7797,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2242,Z3352,Z5700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5798 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z7807 u64 64) u128 128),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u42 Z2256 42),Z3373⟩,⟨⟨(R u68 Z371 68),(R (R Z6778 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1509,(R u57 (R u53 Z2524 53) 57),Z3732⟩,⟨⟨(R u15 Z713 15),(R (R Z7151 u64 64) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,Z1805,(R u53 Z2758 53),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨(R u68 Z1008 68),Z7522,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2003,(R u57 (R u27 Z3003 27) 57),Z5137⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z6098 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1316,(R u109 Z2328 109),Z3530⟩,⟨⟨(R u65 Z428 65),(R (R Z6916 u64 64) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u27 Z1571 27),Z2623,Z3801⟩,⟨⟨Z758,Z7238,Z758,Z758⟩,(R u4 Z1837 4),(R u53 Z2821 53),(R (R Z4823 u14 14) u78 78)⟩,⟨⟨Z1076,(R (R Z7626 u64 64) u128 128),Z1076,Z1076⟩,Z2058,(R Z3073 u64 64),Z5265⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z6398 u64 64) u128 128),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,(R u27 Z1367 27),(R (R Z2400 u78 78) u106 106),Z3589⟩,⟨⟨(R u4 Z548 4),(R (R Z7000 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u96 Z1649 96),Z2681,Z3862⟩,⟨⟨Z891,(R (R Z7306 u64 64) u128 128),Z891,Z891⟩,(R u117 (R u109 Z1905 109) 117),(R u57 Z2929 57),(R (R Z4869 u14 14) u78 78)⟩,⟨⟨Z1127,Z7688,Z1127,Z1127⟩,(R u121 (R u109 Z2128 109) 121),Z3158,Z5372⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),Z6622,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,Z1470,Z2463,Z3684⟩,⟨⟨(R u68 Z587 68),(R (R Z7052 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1744,(R u53 Z2729 53),Z3886⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z7443 u64 64) u128 128),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z1965,(R u57 Z2951 57),(R (R (R (R Z4898 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1165,(R (R Z7765 u64 64) u128 128),Z1165,Z1165⟩,Z2213,Z3237,(R (R Z5582 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5813 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1270 121),(R (R Z7822 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2274,Z3385⟩,⟨⟨(R u68 Z378 68),(R (R Z6828 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u96 Z1528 96),(R u121 (R u117 Z2550 117) 121),Z3762⟩,⟨⟨(R u15 Z717 15),(R (R Z7169 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,(R Z1815 u67 67),(R u53 Z2762 53),(R (R Z4792 u14 14) u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7545 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2013,(R u57 Z3013 57),Z5194⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6210,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1337,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3550⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z6931 u64 64) u128 128),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,(R u96 Z1583 96),Z2645,Z3830⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z7254 u111 111),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,(R u68 Z1853 68),(R u117 Z2845 117),(R (R Z4840 u14 14) u78 78)⟩,⟨⟨Z1093,Z7641,Z1093,Z1093⟩,Z2071,Z3088,(R (R Z5308 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6442,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,(R u27 Z1404 27),Z2409,Z3596⟩,⟨⟨(R u4 Z557 4),Z7009,(R u4 Z557 4),(R u4 Z557 4)⟩,(R (R u96 Z1657 96) u128 128),Z2706,Z3873⟩,⟨⟨Z905,(R (R Z7352 u64 64) u128 128),Z905,Z905⟩,(R u117 Z1913 117),(R u121 Z2934 121),(R (R Z4874 u14 14) u78 78)⟩,⟨⟨Z1135,(R (R Z7704 u64 64) u128 128),Z1135,Z1135⟩,(R u42 Z2151 42),(R Z3182 u64 64),(R (R Z5404 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z6650 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1479,(R Z2477 u64 64),Z3707⟩,⟨⟨Z595,(R (R Z7081 u64 64) u128 128),Z595,Z595⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2737 117),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z7467 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1972,(R u57 Z2955 57),(R (R Z4902 u14 14) u78 78)⟩,⟨⟨Z1179,Z7778,Z1179,Z1179⟩,Z2225,(R (R (R Z3261 u111 111) u125 125) u128 128),Z5658⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z5871 u56 56) u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1282 u91 91),Z7835,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2285,Z3418⟩,⟨⟨(R u1 Z389 1),(R (R Z6855 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 Z1539 96),Z2581,Z3778⟩,⟨⟨(R u15 Z721 15),(R (R Z7187 u64 64) u128 128),(R u15 Z721 15),(R u15 Z721 15)⟩,(R u4 Z1822 4),(R u117 Z2786 117),(R (R Z4796 u14 14) u78 78)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7577 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2025 u111 111),(R u121 Z3027 121),Z5224⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6310,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u27 Z1344 27),(R u42 Z2359 42),Z3574⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z6950,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,(R u96 Z1633 96),Z2660,Z3839⟩,⟨⟨(R u65 Z845 65),(R Z7269 u111 111),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u68 Z1860 68),(R Z2857 u120 120),(R (R (R (R Z4845 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1114,(R (R Z7666 u64 64) u128 128),Z1114,Z1114⟩,(R Z2081 u120 120),(R Z3100 u128 128),(R (R Z5336 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u15 Z301 15),Z6510,(R u15 Z301 15),(R u15 Z301 15)⟩,(R u96 Z1433 96),(R u15 Z2419 15),Z3620⟩,⟨⟨(R u4 Z564 4),(R (R Z7021 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u65 Z1689 65),(R Z2717 u120 120),Z3877⟩,⟨⟨(R Z914 u66 66),(R (R Z7376 u64 64) u128 128),(R Z914 u66 66),(R Z914 u66 66)⟩,Z1937,(R u121 Z2942 121),(R (R Z4887 u14 14) u78 78)⟩,⟨⟨Z1155,(R (R (R Z7731 u64 64) u111 111) u128 128),Z1155,Z1155⟩,(R u42 Z2159 42),(R (R Z3206 u125 125) u128 128),(R (R Z5414 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z6685 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1495 u125 125),Z2498,Z3713⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z7117 u64 64) u128 128),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1782,(R u117 Z2742 117),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R Z7485 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1976,(R u121 Z2976 121),(R (R Z5084 u56 56) u120 120)⟩,⟨⟨(R Z1203 u32 32),(R (R Z7793 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2239,Z3339,Z5678⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z5970,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1302,(R (R (R Z7847 u64 64) u111 111) u128 128),Z1302,Z1302⟩,(R Z2291 u106 106),Z3471⟩,⟨⟨(R u65 Z421 65),(R (R Z6900 u64 64) u128 128),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u27 Z1564 27),Z2602,Z3786⟩,⟨⟨(R u15 Z725 15),(R (R Z7214 u64 64) u128 128),(R u15 Z725 15),(R u15 Z725 15)⟩,(R u4 Z1831 4),(R u53 Z2817 53),(R (R Z4817 u14 14) u78 78)⟩,⟨⟨(R u117 Z1062 117),Z7588,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2030,(R u121 Z3039 121),Z5234⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6350,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u27 Z1355 27),(R u109 Z2376 109),Z3582⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z6981 u64 64) u128 128),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,(R u96 Z1638 96),Z2665,Z3858⟩,⟨⟨Z882,(R Z7287 u111 111),Z882,Z882⟩,Z1871,(R u57 Z2922 57),(R (R (R (R Z4855 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1123,(R (R Z7681 u64 64) u128 128),Z1123,Z1123⟩,(R u121 (R u109 Z2121 109) 121),(R Z3104 u128 128),Z5357⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z6566 u64 64) u128 128),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,(R Z1444 u91 91),Z2455,Z3674⟩,⟨⟨(R u68 Z580 68),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1712,(R u53 Z2723 53),Z3882⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R Z7422 u64 64) u128 128),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z1954,Z2946,(R (R Z4893 u14 14) u78 78)⟩,⟨⟨Z1161,(R (R Z7747 u64 64) u128 128),Z1161,Z1161⟩,Z2196,(R Z3232 u64 64),(R (R Z5538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1499 u125 125),(R (R Z2505 u111 111) u128 128),Z3721⟩,⟨⟨(R u15 Z709 15),Z7128,(R u15 Z709 15),(R u15 Z709 15)⟩,Z1796,(R u117 Z2748 117),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R u68 Z999 68),Z7503,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1986,Z2999,Z5106⟩,⟨⟨(R u96 Z1216 96),(R Z7800 u111 111),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u42 Z2243 42),Z3353,(R (R Z5703 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16839 ok16839)
