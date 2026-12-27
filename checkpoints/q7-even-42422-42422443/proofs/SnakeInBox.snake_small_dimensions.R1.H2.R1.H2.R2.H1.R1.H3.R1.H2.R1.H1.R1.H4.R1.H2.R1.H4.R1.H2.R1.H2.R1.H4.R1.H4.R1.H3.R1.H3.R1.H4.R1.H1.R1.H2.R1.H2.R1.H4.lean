import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s26740 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 138550008840236) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 1130500274231050272) (lf 5973352521) (lf 5973352521)) (lf 9150634525732254580904)) (node (node (lf 1646745) (lf 86864505847815) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945487) (lf 1130517868296405052) (lf 122609573945487) (lf 122609573945487)) (lf 130857454665904)) (node (node (lf 10134659219) (lf 927847085414924352) (lf 10134659219) (lf 10134659219)) (node (lf 1581209) (lf 9372081016405773746266) (lf 1581209) (lf 1581209)) (node (lf 122610110882003) (lf 8117243010447808053262) (lf 122610110882003) (lf 122610110882003)) (lf 16712114393)) (node (node (lf 120958896734348) (lf 1144040758115811430) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953575583) (lf 990869989991612430) (lf 12953575583) (lf 12953575583)) (node (lf 69825364353055) (lf 8191345248612301635616) (lf 69825364353055) (lf 69825364353055)) (lf 3277077))) (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 13690830894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214723) (lf 1130525562998865952) (lf 5302214723) (lf 5302214723)) (lf 2056431)) (node (node (lf 9887797121270329483268) (lf 11543830572) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 35737416605737) (lf 117660629778496) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513254010252492816) (lf 1044959920871243838) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2007251)) (node (node (lf 84023517438318590189256710) (lf 13691314252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550600218) (lf 1130481581190922252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900403601495359512) (lf 7305766415188206534670) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8389369917)) (node (node (lf 34636696870927) (lf 6862999530218191224862) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115691421873) (lf 1130512368053829652) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144036915261587614) (lf 8191210149419573297200) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3211553))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 11879653541) (lf 9297996781644673400884) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1044959919126413348) (lf 44535388872717) (lf 44535388872717)) (lf 1941733)) (node (node (lf 113810124972175) (lf 1105966) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482931) (lf 126457528238156) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 1130524466037358662) (lf 14698602707) (lf 14698602707)) (lf 7852564533)) (node (node (lf 10268893333) (lf 1135024762902249558) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311925) (lf 1130512367516958732) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825608357357961242) (lf 8191075027137100775446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8523849793)) (node (node (lf 105014031999119) (lf 9371909846634584522782) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953832472922519257092) (lf 1022424877619511318) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108474179749) (lf 8191237178713918963774) (lf 128108474179749) (lf 128108474179749)) (lf 3506479))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 9371972909123995729972) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1130507971886301232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1958119)) (node (node (lf 5436088337) (lf 864793391962521658) (lf 5436088337) (lf 5436088337)) (node (lf 12685058197) (lf 9298194954321929224270) (lf 12685058197) (lf 12685058197)) (node (lf 990910679371776148) (lf 1044959923018727518) (lf 990910679371776148) (lf 990910679371776148)) (lf 7986798679)) (node (node (lf 10404369013426501148690) (lf 16643981319) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16980091053) (lf 1130491476929937422) (lf 16980091053) (lf 16980091053)) (node (lf 1810651) (lf 990879885126008858) (lf 1810651) (lf 1810651)) (lf 3326217)) (node (node (lf 1297071879269580816) (lf 7084387488397454164012) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 127007486189767) (lf 124807320944666) (lf 127007486189767) (lf 127007486189767)) (lf 66527500755045) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 9371981911925203976236) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027399367) (lf 1130507970812559392) (lf 14027399367) (lf 14027399367)) (lf 909387)) (node (node (lf 1006739467) (lf 927828393717252126) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 126456320278586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 1022438074309378108) (lf 131405532684431) (lf 131405532684431)) (lf 958547)) (node (node (lf 1220629) (lf 12886007872) (lf 1220629) (lf 1220629)) (node (lf 12953493673) (lf 136354877866086) (lf 12953493673) (lf 12953493673)) (node (lf 135804653084887) (lf 855761998686928910) (lf 135804653084887) (lf 135804653084887)) (lf 1024123)) (node (node (lf 18144022454287) (lf 1144052852743716988) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325179) (lf 1130525561790906382) (lf 17114325179) (lf 17114325179)) (node (lf 122610245099679) (lf 8191210142822503530532) (lf 122610245099679) (lf 122610245099679)) (lf 3211543))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 15301640238) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698520779) (lf 1022420480512458788) (lf 14698520779) (lf 14698520779)) (lf 1859755)) (node (node (lf 11611021453) (lf 1144008872278605868) (lf 11611021453) (lf 11611021453)) (node (lf 106114751766697) (lf 126456722931776) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448521) (lf 1130517868833275972) (lf 14027448521) (lf 14027448521)) (lf 2023635)) (node (node (lf 10671546515) (lf 1035940073541779532) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261234) (lf 1022405085738827788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384921) (lf 8191345238716696985614) (lf 14564384921) (lf 14564384921)) (lf 1139548161054572732)) (node (node (lf 52228882882575) (lf 102265185058846) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953559217) (lf 1022438071625023508) (lf 12953559217) (lf 12953559217)) (node (lf 843875) (lf 8117423179721670639676) (lf 843875) (lf 843875)) (lf 3178789))) (node (node (node (lf 581639) (lf 3506539) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 9371810779537410097204) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 1022421580158320678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980484325)) (node (node (lf 927820697673220230) (lf 138547525812270) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1532083) (lf 9298185946023162839116) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 1022435876628267088) (lf 14698569875) (lf 14698569875)) (lf 16712114357)) (node (node (lf 10805780629) (lf 1135026961925505114) (lf 10805780629) (lf 10805780629)) (node (lf 12953559227) (lf 1130522263121756172) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350227) (lf 8191147084731138834454) (lf 122610379350227) (lf 122610379350227)) (lf 3195139)) (node (node (lf 855771900802154638) (lf 126454441230366) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15369543875) (lf 1022435872735952918) (lf 15369543875) (lf 15369543875)) (node (lf 9003074083391570215076) (lf 8560289153779092930622) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873))) (node (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 9372080995515052818484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 1130522265537675312) (lf 44535523106831) (lf 44535523106831)) (lf 16040911055)) (node (node (lf 11879456911) (lf 963872580610506759) (lf 11879456911) (lf 11879456911)) (node (lf 1466519) (lf 9371927891819419615318) (lf 1466519) (lf 1466519)) (node (lf 1098999269854576788) (lf 8191102043237306908684) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2040055)) (node (node (lf 14832378005) (lf 16912449543) (lf 14832378005) (lf 14832378005)) (node (lf 35738356244511) (lf 1022413881966198798) (lf 35738356244511) (lf 35738356244511)) (node (lf 2072797) (lf 990895278289027098) (lf 2072797) (lf 2072797)) (lf 3260685)) (node (node (lf 106113677910169) (lf 9371783753541599313964) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 124808529051674) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257893) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1144013269854748718) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1130512368859136032) (lf 14564270277) (lf 14564270277)) (lf 614443)) (node (node (lf 11476770955) (lf 810742499986800684) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743847) (lf 8486529196882861523002) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781587041621250719886) (lf 1130531062436134972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 974899)) (node (node (lf 1243022086067363844) (lf 1116998269630611520) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16711590041) (lf 139654620758136) (lf 16711590041) (lf 16711590041)) (node (lf 9076798002144061571270) (lf 7010483402019495477262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072827)) (node (node (lf 34636831121431) (lf 6862963501421172195358) (lf 34636831121431) (lf 34636831121431)) (node (lf 1581121) (lf 1022405086275698708) (lf 1581121) (lf 1581121)) (node (lf 140202699579599) (lf 7231970444888118886438) (lf 140202699579599) (lf 140202699579599)) (lf 3326231))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 1035953265466703918) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 1022425978070679588) (lf 13893197963) (lf 13893197963)) (lf 9224444023323630321834)) (node (node (lf 1171471) (lf 105557411610631) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 8486529200181396406336) (lf 11879686289) (lf 11879686289)) (node (lf 941365585509941392) (lf 1022439174357893188) (lf 941365585509941392) (lf 941365585509941392)) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 963883579015348302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 1022413881831981068) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 720658405899059222) (lf 16711884953) (lf 16711884953)) (lf 8523604031)) (node (node (lf 86441664369572614550765582) (lf 9371810767442782191646) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 869299194305052832) (lf 137998775828502) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1859747) (lf 8560172059089269456956) (lf 1859747) (lf 1859747)) (lf 3211559))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 117659824472116) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1130517866820010022) (lf 114912724033677) (lf 114912724033677)) (lf 16980484269)) (node (node (lf 1140973581) (lf 837768495797583924) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 9371909873022863589454) (lf 12550824083) (lf 12550824083)) (node (lf 14161584277) (lf 1130525566220091472) (lf 14161584277) (lf 14161584277)) (lf 2007269)) (node (node (lf 14563942553) (lf 15301640197) (lf 14563942553) (lf 14563942553)) (node (lf 12685107373) (lf 1044959917515800588) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051466) (lf 8191210135125922136086) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3514795)) (node (node (lf 8191210140627843072142) (lf 8486529181489698734110) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 1130525562327777302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 8560226107782356140102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522869))) (node (node (node (lf 1187973) (lf 3359103) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 9298023806540972556346) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 1130525564072607792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906709713)) (node (node (lf 14026940557) (lf 1135009369605242938) (lf 14026940557) (lf 14026940557)) (node (lf 1368215) (lf 139652339056726) (lf 1368215) (lf 1368215)) (node (lf 65427317923927) (lf 8191210129628363997196) (lf 65427317923927) (lf 65427317923927)) (lf 16577781975)) (node (node (lf 12684796045) (lf 17046683655) (lf 12684796045) (lf 12684796045)) (node (lf 69823350956063) (lf 882783598934523918) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451415) (lf 999920069864292378) (lf 69825364451415) (lf 69825364451415)) (lf 3211535)) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 124809334456346) (lf 1646665) (lf 1646665)) (lf 136904835915977) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1144016568389681198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 1130522264463933472) (lf 15638143177) (lf 15638143177)) (lf 2056429)) (node (node (lf 909820592747806859) (lf 918828887084204039) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 91277957943849737030778894) (lf 9372080998813587701818) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 1130517868430622782) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586)) (node (node (lf 1482901) (lf 1144019866924613639) (lf 1482901) (lf 1482901)) (node (lf 1531963) (lf 9372081021903331885156) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 8191147080333092323342) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 52231030448159) (lf 837756396002197534) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738221944865) (lf 1022420479438716948) (lf 35738221944865) (lf 35738221944865)) (node (lf 1144036915530088654) (lf 8191246172719034187814) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3277083))) (node (node (node (lf 1155205) (lf 3408231) (lf 1155205) (lf 1155205)) (node (lf 11342766245) (lf 7084387492795500675124) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688581) (lf 1130522264732368932) (lf 51132458688581) (lf 51132458688581)) (lf 7315693613)) (node (node (lf 81605370723237347941498886) (lf 117653515911175) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 9372081002112122585152) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 1130517868967493702) (lf 1761491) (lf 1761491)) (lf 8121131109)) (node (node (lf 5972893719) (lf 1144027563976278094) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504365) (lf 1130507969470382092) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398278171) (lf 999881586956779542) (lf 51133398278171) (lf 51133398278171)) (lf 1148555360443547838)) (node (node (lf 122606352326807) (lf 113260301500446) (lf 122606352326807) (lf 122606352326807)) (node (lf 13624729795) (lf 1022408384944848918) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 8117540273311982485564) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440941))) (node (node (node (lf 204817) (lf 3506547) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 138550545711156) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 1044959919260631078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449927727)) (node (node (lf 2214731789) (lf 1135006071204577332) (lf 2214731789) (lf 2214731789)) (node (lf 11363716799950764785700) (lf 136353267253326) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14832672917) (lf 1130525566756962392) (lf 14832672917) (lf 14832672917)) (lf 8121147495)) (node (node (lf 50031738707987) (lf 15436128358) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980123837) (lf 1130485979371716622) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605901) (lf 8191345243114743496726) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 1297054836638023696) (lf 7084360466799689891884) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 98530627489893313900199942) (lf 124805575901210) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 8191345279398627213400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473723))) (node (node (node (lf 1253521) (lf 3473791) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 8043708259921224646714) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945547) (lf 1022424880169648188) (lf 122609573945547) (lf 122609573945547)) (lf 130857723298000)) (node (node (lf 1204243) (lf 1144016568389681159) (lf 1204243) (lf 1204243)) (node (lf 1581237) (lf 136354072559706) (lf 1581237) (lf 1581237)) (node (lf 47834326425623) (lf 675618011176157198) (lf 47834326425623) (lf 47834326425623)) (lf 8121147497)) (node (node (lf 103364831641740) (lf 1135032459349426276) (lf 103364831641740) (lf 103364831641740)) (node (lf 69823216607263) (lf 1022431474152505358) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364451359) (lf 8117414157129253093408) (lf 69825364451359) (lf 69825364451359)) (lf 3326223)) (node (node (lf 11476983971) (lf 117659287601196) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 1022407286104293408) (lf 7047028807) (lf 7047028807)) (lf 136904835899593) (lf 3440975))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 139649520484396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 1022420480244023328) (lf 7047094345) (lf 7047094345)) (lf 893027)) (node (node (lf 1646761) (lf 86870478667806) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 119859250413626) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439695047) (lf 1022435875286089788) (lf 122609439695047) (lf 122609439695047)) (lf 129757943038128)) (node (node (lf 12013723795) (lf 963875882433953856) (lf 12013723795) (lf 12013723795)) (node (lf 2040001) (lf 136354743648356) (lf 2040001) (lf 2040001)) (node (lf 119311441748167) (lf 8191029986742780477454) (lf 119311441748167) (lf 119311441748167)) (lf 16712016089)) (node (node (lf 990895282853150860) (lf 1144040757645852679) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 17114341567) (lf 1022438071222370318) (lf 17114341567) (lf 17114341567)) (node (lf 12913148743045081579550) (lf 8191147092427720228900) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3293461))) (node (node (node (lf 1204363) (lf 3195229) (lf 1204363) (lf 1204363)) (node (lf 10847144904496058220550) (lf 1035941170838618158) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107553867) (lf 1044959918857977888) (lf 6107553867) (lf 6107553867)) (lf 1958091)) (node (node (lf 11610988683) (lf 1026915279751708679) (lf 11610988683) (lf 11610988683)) (node (lf 91880723694654925561987088) (lf 9371909865326282195008) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1513254010118275088) (lf 1022425980218163268) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2007219)) (node (node (lf 10256777027746147745798) (lf 1026932874152804428) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 1022398488668962828) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1549304248486395928) (lf 7674701296663068655630) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 114852565098911132447113276)) (node (node (lf 52228882915343) (lf 98966650126366) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575601) (lf 1022431474555158548) (lf 12953575601) (lf 12953575601)) (node (lf 9371950412022486253726) (lf 8191345257408394657840) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244321))) (node (node (node (lf 122887) (lf 3359083) (lf 122887) (lf 122887)) (node (lf 1384613) (lf 9371783757939645825076) (lf 1384613) (lf 1384613)) (node (lf 51132727140365) (lf 1022413883576811558) (lf 51132727140365) (lf 51132727140365)) (lf 2072813)) (node (node (lf 113810124955787) (lf 126450682675207) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550840499) (lf 136353133035596) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1022439174492110918) (lf 14430134467) (lf 14430134467)) (lf 16980582645)) (node (node (lf 10805780631) (lf 1144031961552699399) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311917) (lf 1022431474018287628) (lf 68723839311917) (lf 68723839311917)) (node (lf 104576584825608357357895706) (lf 8191093041535610290198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8523817025)) (node (node (lf 122606218043535) (lf 119857371365406) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940559313576148996) (lf 1022425977131155478) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229124) (lf 8191246185913173721150) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522863))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 33538393350157) (lf 9298194940028278063156) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1022424879364341808) (lf 1695823) (lf 1695823)) (lf 2089199)) (node (node (lf 5436219409) (lf 864793387331960839) (lf 5436219409) (lf 5436219409)) (node (lf 12148056213) (lf 9372081009808703979598) (lf 12148056213) (lf 12148056213)) (node (lf 1098999269854691476) (lf 1130531064717836382) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 17114800375)) (node (node (lf 10404369013426501148682) (lf 16644104312) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9298023808194401697964) (lf 1022407284896333838) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 14832853197) (lf 999887084514967578) (lf 14832853197) (lf 14832853197)) (lf 3178765)) (node (node (lf 10805829785) (lf 7600896322462261133356) (lf 10805829785) (lf 10805829785)) (node (lf 127008023060679) (lf 138001460477978) (lf 127008023060679) (lf 127008023060679)) (lf 57731273498665) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3473751) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 9372062976718496792620) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 1022424878290599968) (lf 14564270279) (lf 14564270279)) (lf 909355)) (node (node (lf 1812045835) (lf 10604306462) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 136351925076026) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491791) (lf 1022439173821022268) (lf 131406606491791) (lf 131406606491791)) (lf 958515)) (node (node (lf 10182836929063844724740) (lf 1026926277083037760) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953493657) (lf 138553901154406) (lf 12953493657) (lf 12953493657)) (node (lf 122610110881943) (lf 990869989521309710) (lf 122610110881943) (lf 122610110881943)) (lf 1040507)) (node (node (lf 34636831121435) (lf 1144052852273938439) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866527) (lf 1044959917650018318) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612367) (lf 8191246171619522560036) (lf 140202699612367) (lf 140202699612367)) (lf 3227927))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 16643981358) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 1130506871569350692) (lf 13758980235) (lf 13758980235)) (lf 2056395)) (node (node (lf 13758505101) (lf 1144008872412823596) (lf 13758505101) (lf 13758505101)) (node (lf 11879686313) (lf 136352327729216) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 1022435875822960708) (lf 14027448465) (lf 14027448465)) (lf 2056419)) (node (node (lf 118208171532435) (lf 1135019265344110668) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126004373065261226) (lf 1130491476795719692) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 136903762043081) (lf 8191093040436098662420) (lf 136903762043081) (lf 136903762043081)) (lf 1139548160517701820)) (node (node (lf 52231030431767) (lf 9297996769550045495326) (lf 52231030431767) (lf 52231030431767)) (node (lf 12953559201) (lf 1022439171136667668) (lf 12953559201) (lf 12953559201)) (node (lf 1876195) (lf 8191210156016643063868) (lf 1876195) (lf 1876195)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3539307) (lf 1171591) (lf 1171591)) (node (lf 1908905) (lf 112162266251316) (lf 1908905) (lf 1908905)) (node (lf 121510062301387) (lf 1022424878693253158) (lf 121510062301387) (lf 121510062301387)) (lf 15906676941)) (node (node (lf 927828394321764486) (lf 139646903238702) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466531) (lf 8043744299713359953998) (lf 1466531) (lf 1466531)) (node (lf 14832836819) (lf 1130522267685158992) (lf 14832836819) (lf 14832836819)) (lf 16980549861)) (node (node (lf 1253525) (lf 1144034161046044762) (lf 1253525) (lf 1253525)) (node (lf 103916399665325) (lf 1022438071088152588) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245066955) (lf 8117414151631694954518) (lf 122610245066955) (lf 122610245066955)) (lf 3260675)) (node (node (lf 999887088878010510) (lf 136350046027806) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13758963909) (lf 1130522263792844822) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 8191291225207982391364) (lf 1892455) (lf 1892455)) (lf 3375413))) (node (node (node (lf 1253511) (lf 3473789) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 7896071256936496496698) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784527) (lf 1022438073504071728) (lf 52232238784527) (lf 52232238784527)) (lf 17114718415)) (node (node (lf 14026940559) (lf 12482723845) (lf 14026940559) (lf 14026940559)) (node (lf 1564839) (lf 125358687682646) (lf 1564839) (lf 1564839)) (node (lf 1761367) (lf 8191147079233580695564) (lf 1761367) (lf 1761367)) (lf 17114783975)) (node (node (lf 12684894349) (lf 16912539772) (lf 12684894349) (lf 12684894349)) (node (lf 69823350956091) (lf 846754801915494414) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353229) (lf 999902477677985818) (lf 16980353229) (lf 16980353229)) (lf 3293453)) (node (node (lf 12953329817) (lf 105564659515436) (lf 12953329817) (lf 12953329817)) (node (lf 8486466154191170060422) (lf 138002668584986) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16712016103) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 864793387331960878) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 1022431475360464928) (lf 15638012101) (lf 15638012101)) (lf 109412288176133264657432618)) (node (node (lf 13624254603) (lf 837764092583575559) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 9298185936127558189114) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 1022424880303865918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 811091)) (node (node (lf 12147925139) (lf 1135012668140126272) (lf 12147925139) (lf 12147925139)) (node (lf 16711688361) (lf 139654889193596) (lf 16711688361) (lf 16711688361)) (node (lf 9076798002144061571222) (lf 8191075022739054264334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089211)) (node (node (lf 52229017165847) (lf 94568603549726) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738356260897) (lf 1022407285298987028) (lf 35738356260897) (lf 35738356260897)) (node (lf 122609976598687) (lf 8191201136722760400934) (lf 122609976598687) (lf 122609976598687)) (lf 3162395))) (node (node (node (lf 172037) (lf 3506533) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 1144039658134208558) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 1130512369127571492) (lf 14698504387) (lf 14698504387)) (lf 1941613)) (node (node (lf 43433863667727) (lf 105562176487470) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953460905) (lf 9371972915721065496640) (lf 12953460905) (lf 12953460905)) (node (lf 1728595) (lf 1130525565414785092) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 1253401) (lf 13825531982) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 1130500272888872972) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117012018962432152) (lf 846759197344481302) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 115457101795695841518534718)) (node (node (lf 86441664369572064459407374) (lf 112160789856286) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4765294659) (lf 1022405086409916438) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 8117459208518689669180) (lf 1876069) (lf 1876069)) (lf 3227943))) (node (node (node (lf 139271) (lf 3391859) (lf 139271) (lf 139271)) (node (lf 11611234467) (lf 119858847760436) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 1022435873809694758) (lf 121510062301325) (lf 121510062301325)) (lf 15906480301)) (node (node (lf 2214731791) (lf 864790093561856052) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 119860592590926) (lf 1482805) (lf 1482805)) (node (lf 14832836805) (lf 1044959922079203408) (lf 14832836805) (lf 14832836805)) (lf 16443547829)) (node (node (lf 1777817) (lf 15301910628) (lf 1777817) (lf 1777817)) (node (lf 16980091067) (lf 1022398488803180558) (lf 16980091067) (lf 16980091067)) (node (lf 1126020867820241098) (lf 8191237156723686408214) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3547567)) (node (node (lf 1318945) (lf 11543101484) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1044959918186889238) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 8560262136579375169606) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3383707) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 9371810782835944980538) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 1044959919931719728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15906709681)) (node (node (lf 11879587985) (lf 1135009369000722439) (lf 11879587985) (lf 11879587985)) (node (lf 2023575) (lf 9372081014206750490710) (lf 2023575) (lf 2023575)) (node (lf 52232775720983) (lf 8191237151226128269324) (lf 52232775720983) (lf 52232775720983)) (lf 2023655)) (node (node (lf 14832279693) (lf 17046757502) (lf 14832279693) (lf 14832279693)) (node (lf 34638576082975) (lf 1022424877082640398) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909938719) (lf 8191102054232423186464) (lf 52232909938719) (lf 52232909938719)) (lf 3244303)) (node (node (lf 11208532131) (lf 8412643133699505373228) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 124809468690458) (lf 4899528773) (lf 4899528773)) (lf 16712016101) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855876) (lf 12885426222) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 1022438072430329888) (lf 1663051) (lf 1663051)) (lf 1941707)) (node (node (lf 1155085) (lf 918828891043889196) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 112163071557696) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 1130522266477199422) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023669)) (node (node (lf 1237015) (lf 1144019867529101376) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 9372081023002843512934) (lf 34638710399003) (lf 34638710399003)) (node (lf 1549287205854838808) (lf 7010609502809062080526) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 8389566573)) (node (node (lf 17044242358287) (lf 864777994169073694) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362575921) (lf 1022421578950361108) (lf 4362575921) (lf 4362575921)) (node (lf 1004422578034032798) (lf 8191291208715307974694) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408159))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (node (lf 11879653543) (lf 7600896326860307644468) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 1022438072698765348) (lf 42336231399437) (lf 42336231399437)) (lf 8389501005)) (node (node (lf 81605370723245044590043142) (lf 117656804573230) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3959857203) (lf 117661435084876) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 1022435875957178438) (lf 1794259) (lf 1794259)) (lf 8121131061)) (node (node (lf 2214797333) (lf 1144027564110495822) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 1022424876948422668) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909905995) (lf 6936696430122569564182) (lf 52232909905995) (lf 52232909905995)) (lf 1148555359906676926)) (node (node (lf 105014166282383) (lf 9371873817837565493278) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161600707) (lf 1022413882503069718) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 8191327249606954909756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 139650057355316) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1022420481317765168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735119)) (node (node (lf 3288473613) (lf 1144013270325116980) (lf 3288473613) (lf 3288473613)) (node (lf 11363716799950764785684) (lf 138552290541646) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443482261) (lf 1044959922616074328) (lf 16443482261) (lf 16443482261)) (lf 8121147479)) (node (node (lf 50031738707979) (lf 15436144742) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 124804099424270) (lf 12685058221) (lf 12685058221)) (node (lf 191321265094732) (lf 8560289131788860375062) (lf 191321265094732) (lf 191321265094732)) (lf 3227913)) (node (node (lf 1297071879269629976) (lf 7600869300864496861228) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 98531217785703672605851654) (lf 124805710135322) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9076870068535266394278) (lf 3506491))) (node (node (node (lf 1384593) (lf 3506559) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 113262180548666) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 1022425979681292348) (lf 114912858300559) (lf 114912858300559)) (lf 130857723297968)) (node (node (lf 1543675923) (lf 1144016568994218042) (lf 1543675923) (lf 1543675923)) (node (lf 1482905) (lf 138553095848026) (lf 1482905) (lf 1482905)) (node (lf 52232641372183) (lf 5903633721598635327502) (lf 52232641372183) (lf 52232641372183)) (lf 8121032793)) (node (node (lf 120957017686156) (lf 1144039658604183652) (lf 120957017686156) (lf 120957017686156)) (node (lf 12953575611) (lf 1130517865209397262) (lf 12953575611) (lf 12953575611)) (node (lf 69825364418639) (lf 8191201133424225517600) (lf 69825364418639) (lf 69825364418639)) (lf 3178773)) (node (node (lf 8338730055520019054755) (lf 119858310889516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 1130493677161185312) (lf 5436416069) (lf 5436416069)) (lf 136904835899561) (lf 3457359))))) (node (node (node (node (node (lf 548869) (lf 3260753) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 9371972904725949218860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1130506871300915232) (lf 7047159881) (lf 7047159881)) (lf 893003)) (node (node (lf 7379454317793767374980) (lf 837756396002066439) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 9298140900131284402234) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 113813078204559) (lf 1130522266342981692) (lf 113813078204559) (lf 113813078204559)) (lf 974965)) (node (node (lf 14161207443) (lf 981890280943468608) (lf 14161207443) (lf 14161207443)) (node (lf 2039977) (lf 138553766936676) (lf 2039977) (lf 2039977)) (node (lf 119311441748119) (lf 720654007852548110) (lf 119311441748119) (lf 119311441748119)) (lf 1121531563521933528)) (node (node (lf 1302559) (lf 1144040758250029158) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 1130524462279262222) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245099727) (lf 7010609514903689986084) (lf 122610245099727) (lf 122610245099727)) (lf 3326229))) (node (node (node (lf 1335435) (lf 3342685) (lf 1335435) (lf 1335435)) (node (lf 10847144907794660253702) (lf 14362001454) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893214411) (lf 1022408385884373028) (lf 13893214411) (lf 13893214411)) (lf 1958059)) (node (node (lf 13758472331) (lf 1135001673023848492) (lf 13758472331) (lf 13758472331)) (node (lf 11215908654132681310224) (lf 119859653066816) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448525) (lf 1130512371275055172) (lf 14027448525) (lf 14027448525)) (lf 2056439)) (node (node (lf 10256777031044749778950) (lf 1026932871938015239) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 94905178124557991190806554) (lf 1022399588180606988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 8191210130727875624974) (lf 14564384969) (lf 14564384969)) (lf 1139548161054703836)) (node (node (lf 52231030431771) (lf 9297969747952281223198) (lf 52231030431771) (lf 52231030431771)) (node (lf 12953575585) (lf 1022435872601735188) (lf 12953575585) (lf 12953575585)) (node (lf 1859683) (lf 7231979464182001549372) (lf 1859683) (lf 1859683)) (lf 3277089))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 15637749925) (lf 105565196386356) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 1022420480646676518) (lf 51132458639373) (lf 51132458639373)) (lf 1941709)) (node (node (lf 711647915559436422) (lf 126452897726510) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170915) (lf 138552156323916) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1130525565549002822) (lf 14430134419) (lf 14430134419)) (lf 16712114405)) (node (node (lf 1253527) (lf 1144031962157006934) (lf 1253527) (lf 1253527)) (node (lf 68723570810925) (lf 1130517865075179532) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584816600607743361050) (lf 8191102048734865047574) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8389599297)) (node (node (lf 122608365592727) (lf 9371927861033094037534) (lf 122608365592727) (lf 122608365592727)) (node (lf 11953940561512800755716) (lf 1022431474689376278) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041039229092) (lf 8191291221909447508030) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211569))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 9371981916323250487348) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139655) (lf 1022425978875985968) (lf 44535523139655) (lf 44535523139655)) (lf 1958095)) (node (node (lf 9731956877) (lf 864793392096739386) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 119861129461846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070428668052) (lf 8191029985643268849676) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16712130791)) (node (node (lf 10805747853) (lf 16912449541) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 1130493675953225742) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 999890383049900058) (lf 16980353243) (lf 16980353243)) (lf 3195149)) (node (node (lf 10805829777) (lf 102266124582956) (lf 10805829777) (lf 10805829777)) (node (lf 127008023109831) (lf 124807723647002) (lf 127008023109831) (lf 127008023109831)) (lf 13282196222757367775272) (lf 3227973)))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 9372080991117006307372) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 1130511269347491872) (lf 15638012103) (lf 15638012103)) (lf 811083)) (node (node (lf 1812062219) (lf 1035914784774340638) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 138550948364346) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 1130525564877914172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1007735)) (node (node (lf 1243006692703223812) (lf 1026926277217255488) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711688373) (lf 139653412798566) (lf 16711688373) (lf 16711688373)) (node (lf 119311441649815) (lf 999877188910268430) (lf 119311441649815) (lf 119311441649815)) (lf 1007707)) (node (node (lf 52229017165851) (lf 1144052852877934716) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 1022399588717477908) (lf 17114325151) (lf 17114325151)) (node (lf 122610245034143) (lf 8191327236412815376420) (lf 122610245034143) (lf 122610245034143)) (lf 3277079))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 16912449582) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 1022421580024102948) (lf 13893198019) (lf 13893198019)) (lf 2056363)) (node (node (lf 13758734477) (lf 102263507337262) (lf 13758734477) (lf 13758734477)) (node (lf 106114751766673) (lf 138551351017536) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432137) (lf 1130522266879852612) (lf 14027432137) (lf 14027432137)) (lf 2056403)) (node (node (lf 14429642899) (lf 1144026464464650316) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450858) (lf 1022407284762116108) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 136903762043033) (lf 8560136008302017871892) (lf 136903762043033) (lf 136903762043033)) (lf 9335178535360133824700)) (node (node (lf 52231030431759) (lf 9371783745845017919518) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557105825) (lf 1044959918052671508) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892579) (lf 8560145037491505184828) (lf 1892579) (lf 1892579)) (lf 3260709))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 8043708256622689763380) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 1022425978204897318) (lf 114912724082829) (lf 114912724082829)) (lf 15906676909)) (node (node (lf 927828394254614662) (lf 139646432821255) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466515) (lf 117661569302606) (lf 1466515) (lf 1466515)) (node (lf 14564352149) (lf 1022438075651555408) (lf 14564352149) (lf 14564352149)) (lf 2072821)) (node (node (lf 14563877013) (lf 1144034160575987719) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 1022439170599796748) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 8191201127926667378710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326211)) (node (node (lf 999903581619609750) (lf 138549069316126) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 15369576645) (lf 1022438071759241238) (lf 15369576645) (lf 15369576645)) (node (lf 57731273252903) (lf 8191345268403510935620) (lf 57731273252903) (lf 57731273252903)) (lf 3424565))) (node (node (node (lf 1384583) (lf 3506557) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 8043645209526441345082) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104534087) (lf 1130524464560963632) (lf 52232104534087) (lf 52232104534087)) (lf 16040927409)) (node (node (lf 10805715085) (lf 12483338298) (lf 10805715085) (lf 10805715085)) (node (lf 1564823) (lf 136353804124246) (lf 1564823) (lf 1564823)) (node (lf 52232775721043) (lf 8191201122429109239820) (lf 52232775721043) (lf 52232775721043)) (lf 17114783959)) (node (node (lf 14832377997) (lf 17046683653) (lf 14832377997) (lf 14832377997)) (node (lf 35738356146207) (lf 1022420479036063758) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826911) (lf 999903577189629978) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 12953329809) (lf 9298023798844391161900) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489772093574) (lf 124809065988122) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15638257865) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 12482723886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 1130517866417356832) (lf 14564335817) (lf 14564335817)) (lf 1958125)) (node (node (lf 11476787339) (lf 837764097751072812) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 9298194943326812946490) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125265038) (lf 1022425979815510078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 811059)) (node (node (lf 1220755) (lf 1135012668274344000) (lf 1220755) (lf 1220755)) (node (lf 16711688345) (lf 9150621013826612281444) (lf 16711688345) (lf 16711688345)) (node (lf 9076770979996205891734) (lf 8191102044336818536462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056411)) (node (node (lf 34636831121423) (lf 9297933719155262193694) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356162593) (lf 1022408384810631188) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699579551) (lf 8191210143922015158310) (lf 140202699579551) (lf 140202699579551)) (lf 3195163))) (node (node (node (lf 303109) (lf 3539301) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 1144050653250650158) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1022431475628900388) (lf 14698504331) (lf 14698504331)) (lf 8389501029)) (node (node (lf 81604190059559036492267526) (lf 112159246352430) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460881) (lf 9298194946625347829824) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 1044959921273897028) (lf 6107619411) (lf 6107619411)) (lf 9224480056518695862450)) (node (node (lf 1677910037) (lf 1035941173053407310) (lf 1677910037) (lf 1677910037)) (node (lf 35738222026797) (lf 1022420478901846028) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 855766396733440022) (lf 1794139) (lf 1794139)) (lf 1148555360443678942)) (node (node (lf 88521357582479) (lf 7896134291938117009438) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 1130491477466808342) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971973) (lf 8117504244514963456060) (lf 59930430971973) (lf 59930430971973)) (lf 3309863))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 12550774955) (lf 125356405981236) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 1022438072832983078) (lf 121509793800333) (lf 121509793800333)) (lf 8523735143)) (node (node (lf 3288473615) (lf 12080685108) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834789) (lf 9298140911126400680014) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832836757) (lf 1130524467245318232) (lf 14832836757) (lf 14832836757)) (lf 2007221)) (node (node (lf 32437673615371) (lf 15301927012) (lf 32437673615371) (lf 32437673615371)) (node (lf 12953559221) (lf 1130484879860072462) (lf 12953559221) (lf 12953559221)) (node (lf 1126021967331868874) (lf 8191246163922941165590) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3383707)) (node (node (lf 35736342749201) (lf 1144008871808188460) (lf 35736342749201) (lf 35736342749201)) (node (lf 56630687899719) (lf 124805307432986) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 8560262142076933308496) (lf 128108608413863) (lf 128108608413863)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3408255) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 112162668904506) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 1022421581634715708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 15906513073)) (node (node (lf 14027071633) (lf 1135009369739460666) (lf 14027071633) (lf 14027071633)) (node (lf 12819161239) (lf 125358956118106) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 8191291194421656813580) (lf 48934106488855) (lf 48934106488855)) (lf 2023639)) (node (node (lf 14832607381) (lf 1035953267547095140) (lf 14832607381) (lf 14832607381)) (node (lf 69823216705583) (lf 1130511268139532302) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 6936768493214165762080) (lf 69825364451407) (lf 69825364451407)) (lf 3260687)) (node (node (lf 11476967587) (lf 8486430109994477797420) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 138003608223770) (lf 5436416071) (lf 5436416071)) (lf 15638241481) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1135012667535654958) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1130524463487221792) (lf 5302231115) (lf 5302231115)) (lf 1941675)) (node (node (lf 9887652990688889487364) (lf 963864887317676076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 113262583201856) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396576851988690042896) (lf 1022439173955239998) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056437)) (node (node (lf 47830836387863) (lf 927853682484691020) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558541550665770) (lf 9372081032898448162936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1549304248486510616) (lf 7674692289463813898254) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8389566557)) (node (node (lf 34636696870935) (lf 10603577374) (lf 34636696870935) (lf 34636696870935)) (node (lf 4362575905) (lf 1022424877485293588) (lf 4362575905) (lf 4362575905)) (node (lf 1144036915530088606) (lf 8191327237512327004198) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3490079))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (node (lf 1384615) (lf 102266661453876) (lf 1384615) (lf 1384615)) (node (lf 51132458688525) (lf 1022439172210409508) (lf 51132458688525) (lf 51132458688525)) (lf 8389500973)) (node (node (lf 81605370723245044522893318) (lf 119852807602183) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3959840803) (lf 119860458373196) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 1130522267014070342) (lf 1728707) (lf 1728707)) (lf 8389566565)) (node (node (lf 5972893717) (lf 14362402902) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 1130511268005314572) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909840411) (lf 7010483406417541988374) (lf 52232909840411) (lf 52232909840411)) (lf 9408965512754617893054)) (node (node (lf 122606352326799) (lf 8043744273325080887326) (lf 122606352326799) (lf 122606352326799)) (node (lf 8338874188302428700867) (lf 1022420479572934678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 8560262131081817030716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522861))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1130506872374657072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735087)) (node (node (lf 5435957261) (lf 1144013269854748679) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 139651802185806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443285653) (lf 1022439175968505948) (lf 16443285653) (lf 16443285653)) (lf 8523800679)) (node (node (lf 10404224882845061103626) (lf 16643981317) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139100905971885) (lf 137998238957582) (lf 139100905971885) (lf 139100905971885)) (node (lf 191323345494092) (lf 846764694902669338) (lf 191323345494092) (lf 191323345494092)) (lf 3260681)) (node (node (lf 1297071879269629968) (lf 98967589650476) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98531217821732469624815622) (lf 124806381305882) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9076870067985174806694) (lf 3522875))) (node (node (node (lf 1646737) (lf 3539327) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 8412643141396086767674) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 1130512370738184252) (lf 122609573945543) (lf 122609573945543)) (lf 1071986469257216176)) (node (node (lf 1812111379) (lf 918839886025949248) (lf 1812111379) (lf 1812111379)) (node (lf 2039989) (lf 139652607492186) (lf 2039989) (lf 2039989)) (node (lf 103367511432038939215151174) (lf 6936651389728249266190) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130793)) (node (node (lf 120958896832660) (lf 1144039658738401380) (lf 120958896832660) (lf 120958896832660)) (node (lf 106115691405471) (lf 1022435872199081998) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232641437727) (lf 8560136014899087638560) (lf 52232641437727) (lf 52232641437727)) (lf 3195157)) (node (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 1022408385615937568) (lf 5973286981) (lf 5973286981)) (lf 16712016073) (lf 3490127))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 9298194935630231552044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1022421579755667488) (lf 13490512069) (lf 13490512069)) (lf 892971)) (node (node (lf 1138699) (lf 864777998933950494) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 125356808634426) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439662223) (lf 990895278759051324) (lf 122609439662223) (lf 122609439662223)) (lf 958563)) (node (node (lf 945853788350218387) (lf 12885991488) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2039961) (lf 139653278580836) (lf 2039961) (lf 2039961)) (node (lf 122610110881991) (lf 846754799297970190) (lf 122610110881991) (lf 122610110881991)) (lf 2056315)) (node (node (lf 18144022454295) (lf 1135043454465704056) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819325087) (lf 1022439170734014478) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612375) (lf 8191201135623248773156) (lf 140202699612375) (lf 140202699612375)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 14630469678) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 1022413883442593828) (lf 13758980291) (lf 13758980291)) (lf 1859787)) (node (node (lf 112711552835723) (lf 1135001673158066220) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215908654132547092496) (lf 125357211287616) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858316945) (lf 1022431477776384068) (lf 114912858316945) (lf 114912858316945)) (lf 2023651)) (node (node (lf 10671562903) (lf 1035940071326973957) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029098) (lf 124803965206540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885015) (lf 8191246159524894654478) (lf 16711885015) (lf 16711885015)) (lf 1139548161054703804)) (node (node (lf 34636696838159) (lf 7084387480700872769566) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115691323553) (lf 1130522263658627092) (lf 106115691323553) (lf 106115691323553)) (node (lf 827491) (lf 7674701321951836094524) (lf 827491) (lf 827491)) (lf 3326241))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 1450153) (lf 9298023803242437673012) (lf 1450153) (lf 1450153)) (node (lf 100344827885064449117683724) (lf 1130506871703568422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1941677)) (node (node (lf 7600770206283894702214) (lf 138547391594542) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 139651667968076) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1044959921408114758) (lf 14698569923) (lf 14698569923)) (lf 2040053)) (node (node (lf 14563877015) (lf 14630838362) (lf 14563877015) (lf 14563877015)) (node (lf 106115557187757) (lf 1022435872064864268) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825607806998102042) (lf 6936768487716607623190) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162371)) (node (node (lf 122608365592719) (lf 125354929586206) (lf 122608365592719) (lf 122608365592719)) (node (lf 13758931139) (lf 1130517865746268182) (lf 13758931139) (lf 13758931139)) (node (lf 8707908163813707907236) (lf 8191327250706466537534) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260721))) (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 9372062981116543303732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 1022431476434206768) (lf 52232238784583) (lf 52232238784583)) (lf 17114718439)) (node (node (lf 10805715087) (lf 927843786880041018) (lf 10805715087) (lf 10805715087)) (node (lf 1564851) (lf 9298140915524447191126) (lf 1564851) (lf 1564851)) (node (lf 1098999269451923604) (lf 8191093036038052151308) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16712130775)) (node (node (lf 12684894357) (lf 16912523388) (lf 12684894357) (lf 12684894357)) (node (lf 35738356244527) (lf 1022408384407977998) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810637) (lf 855787287454646298) (lf 1810637) (lf 1810637)) (lf 3244301)) (node (node (lf 12953329823) (lf 9297996777246626889772) (lf 12953329823) (lf 12953329823)) (node (lf 7896134315035445444742) (lf 124807857881114) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13282196222757233557544) (lf 3260741)))) (node (node (node (node (lf 286739) (lf 3211609) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 12080021550) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 1022425977802244128) (lf 14027399365) (lf 14027399365)) (lf 811051)) (node (node (lf 9597722763) (lf 1144001175226662919) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 139650460008506) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 1044959920737026108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 974947)) (node (node (lf 10182836929063844724740) (lf 1035933476472012864) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711590057) (lf 138555109113976) (lf 16711590057) (lf 16711590057)) (node (lf 122609976533143) (lf 6936696425724523053070) (lf 122609976533143) (lf 122609976533143)) (lf 1007675)) (node (node (lf 18144022421519) (lf 6641602572536254922782) (lf 18144022421519) (lf 18144022421519)) (node (lf 1144019871287689374) (lf 124804502077460) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 140202699612319) (lf 8191147093527231856678) (lf 140202699612319) (lf 140202699612319)) (lf 3293463))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 17046683694) (lf 3288670247) (lf 3288670247)) (node (lf 14698537163) (lf 1022424878559035428) (lf 14698537163) (lf 14698537163)) (lf 1663147)) (node (node (lf 7527046280383705464964) (lf 105562042269742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 139650862661696) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 1022438074846249028) (lf 14027432081) (lf 14027432081)) (lf 1859795)) (node (node (lf 14429708439) (lf 1144026464598868044) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078634) (lf 1022408384273760268) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885001) (lf 8191210134026410508308) (lf 16711885001) (lf 16711885001)) (lf 2089087)) (node (node (lf 86441664369572614550798350) (lf 105563719991326) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953460897) (lf 124804636295190) (lf 12953460897) (lf 12953460897)) (node (lf 1859779) (lf 7305793462074738245692) (lf 1859779) (lf 1859779)) (lf 3309861))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 9298086853637220974644) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 1022431475763118118) (lf 121510062301381) (lf 121510062301381)) (lf 16980484301)) (node (node (lf 1187857) (lf 139647037456430) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9298122896727891165262) (lf 12550824099) (lf 12550824099)) (node (lf 14832787653) (lf 1022439175163199568) (lf 14832787653) (lf 14832787653)) (lf 16980549813)) (node (node (lf 1319065) (lf 1144034161180262490) (lf 1319065) (lf 1319065)) (node (lf 139100906021045) (lf 1130525561656688652) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126021967399051474) (lf 8560136009401529499670) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3416479)) (node (node (lf 999903581619609742) (lf 139648580960286) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 15369609413) (lf 1022439171270885398) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 7969930297422576746566) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473717))) (node (node (node (lf 1646727) (lf 3539325) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 105565599039546) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104501263) (lf 1022439173015715888) (lf 52232104501263) (lf 52232104501263)) (lf 16040730801)) (node (node (lf 11879456909) (lf 12483354682) (lf 11879456909) (lf 11879456909)) (node (lf 2023615) (lf 138552827412566) (lf 2023615) (lf 2023615)) (node (lf 52232775721031) (lf 7231979437793722482700) (lf 52232775721031) (lf 52232775721031)) (lf 2089207)) (node (node (lf 14832607393) (lf 17046741118) (lf 14832607393) (lf 14832607393)) (node (lf 69823350956079) (lf 1130506870092955662) (lf 69823350956079) (lf 69823350956079)) (node (lf 52232909938767) (lf 999907975236206618) (lf 52232909938767) (lf 52232909938767)) (lf 3162383)) (node (node (lf 864779649745617040) (lf 9371810775139363586092) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8486466157489704943750) (lf 138003205521434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15638257833) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1135009369000722478) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1022435873407041568) (lf 15638077641) (lf 15638077641)) (lf 1941731)) (node (node (lf 13624270987) (lf 864785695515344940) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9372062984415078187066) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 1022431477373730878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 679987)) (node (node (lf 1253525) (lf 1144019867394883648) (lf 1253525) (lf 1253525)) (node (lf 1116998272785121432) (lf 9298194966416557129828) (lf 1116998272785121432) (lf 1116998272785121432)) (node (lf 9076798001593970114710) (lf 6936768483318561112078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 52229017165839) (lf 9371720695450234617886) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592289) (lf 1022413882368851988) (lf 4362592289) (lf 4362592289)) (node (lf 140202699514015) (lf 8191237165519779430438) (lf 140202699514015) (lf 140202699514015)) (lf 3244315))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 1144052852273938478) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 1022435873675477028) (lf 1679437) (lf 1679437)) (lf 7315693645)) (node (node (lf 81605370651179753903570950) (lf 113258757996590) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 864788446778294416) (lf 9371981922920320254016) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6107586579) (lf 1022431477910601798) (lf 6107586579) (lf 6107586579)) (lf 8389599349)) (node (node (lf 2214797335) (lf 1135020364855738446) (lf 2214797335) (lf 2214797335)) (node (lf 68723839311931) (lf 1022421578413490188) (lf 68723839311931) (lf 68723839311931)) (node (lf 52233044189211) (lf 990874387567820822) (lf 52233044189211) (lf 52233044189211)) (lf 1148555360443678910)) (node (node (lf 105014166282391) (lf 8043708244528061857822) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624713411) (lf 1022407285433204758) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 8191291220809935880252) (lf 57731139018789) (lf 57731139018789)) (lf 3375405))) (node (node (node (lf 598023) (lf 3473779) (lf 598023) (lf 598023)) (node (lf 11611234443) (lf 136351522422836) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 1022439172344627238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449927759)) (node (node (lf 5435957263) (lf 12080701492) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 9371927887421373104206) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564237461) (lf 1022439175700070488) (lf 14564237461) (lf 14564237461)) (lf 8523817079)) (node (node (lf 50031738740763) (lf 15435874309) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 1022399588314824718) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 8191291199919214952470) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 10625612834976808763408) (lf 6862999537914772619308) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56630687948871) (lf 137999446966298) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 8191345275000580702288) (lf 131407143297191) (lf 131407143297191)) (lf 3440955))) (node (node (node (lf 1646725) (lf 3441023) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 9298077849736501100602) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300615) (lf 1130507972691607612) (lf 114912858300615) (lf 114912858300615)) (lf 15638077617)) (node (node (lf 14027202705) (lf 1144016568860000314) (lf 14027202705) (lf 14027202705)) (node (lf 1107989973884518550) (lf 126458467762266) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 65426915254295) (lf 8191345237617185357836) (lf 65426915254295) (lf 65426915254295)) (lf 2039929)) (node (node (lf 14832607373) (lf 1035953267681312868) (lf 14832607373) (lf 14832607373)) (node (lf 69823216705567) (lf 1022425976594284558) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909873183) (lf 7010609512704666730528) (lf 52232909873183) (lf 52232909873183)) (lf 3293455)) (node (node (lf 12013838499) (lf 9298086849239174463532) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 127558583386138) (lf 5973286983) (lf 5973286983)) (lf 15638241449) (lf 3440973)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 1144019866924613678) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107537483) (lf 1022439171941974048) (lf 6107537483) (lf 6107537483)) (lf 1958115)) (node (node (lf 9887797105876965343236) (lf 11543814188) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622121) (lf 9371873836529263165504) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513254010252525584) (lf 1130525565012131902) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2007267)) (node (node (lf 10256524826167014998022) (lf 13691297868) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 94905178124558541550665754) (lf 1022395190134030348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495359512) (lf 8117414147233648443406) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8389501021)) (node (node (lf 52228882915351) (lf 1144001175226794014) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362477601) (lf 1022425976996937748) (lf 4362477601) (lf 4362477601)) (node (lf 1144036915530023070) (lf 8191201142220318539824) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178785))) (node (node (node (lf 1613957) (lf 3178857) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 8412553066105004310580) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 1130525563267301412) (lf 51132727140421) (lf 51132727140421)) (lf 7315497005)) (node (node (lf 87420906365067) (lf 1089582) (lf 87420906365067) (lf 87420906365067)) (node (lf 3959840787) (lf 125358016593996) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 1022438074980466758) (lf 1728659) (lf 1728659)) (lf 8389566517)) (node (node (lf 5972959257) (lf 1035945571099918422) (lf 5972959257) (lf 5972959257)) (node (lf 35738221977645) (lf 1022425976460066828) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825608357357961290) (lf 8117288050842128351254) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8523849849)) (node (node (lf 122608365609119) (lf 117658348077086) (lf 122608365609119) (lf 122608365609119)) (node (lf 1613893) (lf 1130506870629826582) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 8191345264005464424508) (lf 134705812644037) (lf 134705812644037)) (lf 3457327))) (node (node (node (lf 335897) (lf 3449251) (lf 335897) (lf 335897)) (node (lf 33538393350181) (lf 9298185932829023305780) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1022421580829409328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449731119)) (node (node (lf 3288604689) (lf 1144013270459334708) (lf 3288604689) (lf 3288604689)) (node (lf 12685058213) (lf 9298185947122674466894) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269854691524) (lf 1044959922884509788) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8523800663)) (node (node (lf 10404368998033136959498) (lf 16644087928) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16980091061) (lf 1022405085873045518) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 855771894291628058) (lf 14832853197) (lf 14832853197)) (lf 3293449)) (node (node (lf 10625612834976808763408) (lf 9371756731943835041836) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98531217821735768226848774) (lf 124807186710554) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1908841) (lf 3350935))) (node (node (node (lf 1384601) (lf 125353251864583) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 9298086856935755857978) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 1022431477239513148) (lf 114912858267791) (lf 114912858267791)) (lf 130857723101360)) (node (node (lf 1812127763) (lf 918839886160166976) (lf 1812127763) (lf 1812127763)) (node (lf 1581225) (lf 8486529214475047567450) (lf 1581225) (lf 1581225)) (node (lf 103367511432038389123694614) (lf 7010438366023221690382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16712114409)) (node (node (lf 120958896832652) (lf 1135033558995271782) (lf 120958896832652) (lf 120958896832652)) (node (lf 140200686117051) (lf 1130522263255973902) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364418591) (lf 8191210140623480274976) (lf 69825364418591) (lf 69825364418591)) (lf 3227925)) (node (node (lf 55528357437477) (lf 136350985551916) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028805) (lf 1022413883174158368) (lf 7047028805) (lf 7047028805)) (lf 16712016041) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p26740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x214704804d1292263447a897f0a2a195436e89410ae212d417e873311b221dc15d8c618d82215642f88550d312bce38a87130d5a1a9416f82170056007c04280f50956298c1f482ed0a2a291c2cc8a4095cf21744084ae390c21dba567c1d9156b204454ac85d0f45298e630839f181129065208c20948f1c543898a4716022b8c2b78af2948f291c5678ae6948f15c42bd8ad494830e7c63848c98d920c547518c91060e2322503c0650eb2218c3be810c93cf1c5c1b18a07156a2a544f38a6293db1b7432a85150a2615b41e987331c56173a4f3c3331d49232618185ff0bd63a9c17e86770bbe169c38386ad0d4a18ac310871713ce0214704804d009623d44bf88c9122a236428a84910caa1b741b7825106660aec4a08937063a397441e87d893cf16cc38b80cf056203cc0748363043627b453889e71482080419f8c2a93db1c5c1b18c7713da291c19c8ea498ef1c5c1b18a0106d61c4c38b8335180a32046428c2b16de31dc09f8401006a07fc021838f00ca06143ad885d0f460762753c5b30e261c5c54c898d060e021473c82b11572283419a82fd06c6086c5348ea5840230aa74cc8630ec93a4e074808499231c0c364490582a2234607980848d930c5475186210cf619e474c824701ee1b244b3896b01091b2638986c90606225e483874112dd1b2635e863501ee091c74c85a7010a225418186c8912b1c4c3eec74112e51b2631086ab0d4a38342ed8247010a14ee487871312361b7432a8715120a1c5c472870711660dd412882fd11a60cec15d831d0fb21f5c3ee884f10be1f84423885510fa184c34c853b0e650c5675186ab0d4a188438b869d0d920c5474985f30cf619e42e185c5048e03dc01f80851c1a007c02885db1d4e3a9444a88e5121e324419e833b112e084446948958c421aac35285db00a21c4c38b889519221d044c2489586860d0419b889504222342752c6210d561a942ed80510e2e25fc47a89151d4a3242753c247061a0abc1094ea5866a0ccc453821111b132466488c470b9a31f2751c6a50c421a742fe86791d4310543824e9f81ea021274ec0a905090c5674c85f306293a6e1a08337147d3a66352869d02a61c1218acb050e260c545834e9798ba0e7c60243158e820c545534e9592a6255404246c98d923a4e582871306063a067408b069d230bf41b14e8f8a461d76032875d10253a1e743875a9d1b100409f85231d17128c744c8111d0f21744014e8585620212741c97b12fa0212740c741154d1b2635586210e2e1a742f986c90cf617141d4827306c539fe3898717071d39f607580849cf7054c0424acf8aea2b3a364c6ab0d9217cc16f85c49cf30ad415980849ceb093c19e832089d30c8473a854689c3138435084e89cef397c2a986310992131c12b8253005937961a88de49ceb1f743f088209ce71c4436685690e4939c607981ee9013217c40447fd90561ff2737c153048e39b607b80849cd71f843ee483d909e20f23fac6130fea1f62734c29d052d399e1f285d89ccb37f44324e638c3218541c68dda9c071c3c1b481571cc60c7c3088e029cc70da46f04e6181d2031a72fc6270d5e154a72ec3d70b9d396e12383169cb31c5c164837b065d395e25284909cab104c0424e53885212ec2af85529c5b1c5c6ee832d1bbe0b3c1688e2c9ca31e7c3c9c8610f25393e3d28e4d8eba01926eec7170c5e096412d8ddc9c7b0d2471e47558eaa1eda725c6450cf1392642386129c8f198c39a4e358c8e10bc71a4e458e2e153c359832e9c87194c0568284902f21cc40b4e418d9a38fe2b487288e77198c39d4e3d8e2e0b241c383289c7712f425f802c9c73092415b4e378dea04bc17b4e358cca18c2719c431085a00b22e9c5a90ba538c63768734908716b42d88228903f1d5442186128ea31d4440f4e2f90ce2062716c435086600b2213c42b084e00b23a7c74f103138ae71588768f8716bc2d8802c8ea71d4c3e14e2b90be20ea714c2510529211642286128feb213c42344498a7e112440b88730fe920fe3f5883e9c4f205c43988649c4b213c3df4e23819a032c011807902611d76426875c9c430ed41f44e1f807a08e40f98216821704ec07e810b03b638763be8e1b90c61e820b1c4c10a9d05860b1800b02c13866003800902b9142616183268a03140428486b49c2f00ec0a580849c2b16b42eb86309c2707cc10a43b980a20ee421283e69c2311e42584e0f8b5616bc1e8448389060ee41f34e0d809e08f40424e0b90c61f12704c051081a0212703c16502d60b923d5c8630f551fae43087ea9c0b1c242a08543063e205c345875510ca1c8a2a0c7090fa61f6c3aa875110ca207c2a085430d12181439141af86e602cc0d74e038d2e1512700c25506590c4e1898315010937fe20b80848c07180c39188650eaa1f4c428831d0c1e1a62301c6030c0e1a6418e885510be1f5a6fec8730fa51d3e3a788749bcf169c36086391bcd37ee2d585c29bf31bd435a4269853609a26fbc11902f937d620887049be7055c19245858e2a13042c2842f0a9937c638a84c10b0a10bc2aa4def842237b62d583cf0b9137ae43a87d590ce1f526f4c2bb0639379e10085bc9bcb09541954de38ede21843ff484590ce21126f0c70d02ae0c82438c87310e1377e2a986b3065937762a984c7099200b26edc6ef0e79) (q (ReplayFast.packedGroup 6 0x1a945bd80d30e0e332c283850d03a11c1e09f83fd03be2ad429041599d46118c36485eb062a21dc223851d0b460fa401386210cfe0564352c0e90191056675186c90bfe21dc22386210cfe0c5428e85a308c617ac1f683e9004e1df441b8a411d460c542d386c910ee111c310867f0a3a168c2ff84630bd60fb41f480270efa20dc07084eb0bbe1c5438987170dee2b3c283850f0d4a1d044b88a8f15fa1c1c5e58bef026e05640ec8a9502411c1e0708401027e2252352c7130e0e1ab43528717155e2aa453789ed16430dd450d4acf8bfe14ec09781ca94831c4c4d788d18e82273a41bc83708d606345ae4837906e2e245ae850f030e2d6241bc18f03122ec42878bf48efb118c29d88370efa06147308c2117ae2d84287819b176920de35686a50ada11ac46885130a76051441b48d1920a14b441bce9316c11df627586f70e0614ec60c8c210802143c5da80450272148440688610f0e048407f8bd68b470c543648877088e1474310867f0bfe3a8c41b88d10efa168a50bc80d102321843c345a38b46119c23484630e2a1c4c4f080e90b322e222d1c53b0dee332c60a89e1027e0fdc23187150e26033c0748b7b08de33442d1818503b21e8c42e88110a451df675186c90bfe1884223867f062a21dc28e86a5106e234429d85df0d5a1bdc2758515028a021406782b101de03a43be8ccb182a0fdc09f8521102221743d18931888e3a8c36485ff0c4219fc18a88770a3a14ec60a81e103b20e5c0c28e7f19311df635e86350b66169c38383f508d22dfc5b08b21027e00c42908811101e217443188030efa128c21b844308822e142dc8b75105e0f4442f84d9005621a45aa82150e46044416b8b6491a317ac29384630e2629043a08aa107ae2aa241bc46311a2149c41b48d1888e32e418a86c910ee1474310867f0d7a18d42ff85df0b66169c75187070d5a1a9437b8cbd080214ec60880e1027e234427585150a420514408880f010a217443182b101de200c3be8b41094600c42208437088616e46528cc1105e0f4442f84d9005621a45d082150e46044416b8c3291a3118c41b4895959e148241bc7150e26285a29dc14f11a11476310867f0d7a18d42f585df0b4e1c4c38386ad0d4a18ac34e804d00960144248853b06621c0c1d48515112a147432b89030dc2397441b8873105a21942dc8723077e155c26f485390ce214c34c4903928a1d0448148958e2624ec3a089008a771af431a85eb0b4e1c4c38b87030606225429d88fb0e82239229dc3370a752256356804d00a21a9428a862b009618842488c81190a2dbc63e8bbf08d213d44984447862a21dc35e86350d9217ac2ff85a71d46111c4f08895060614ea600c33b067a22424f0c3070109276651c89e10676276251cc33d068a28e25fdc1d9152b2a543c54ba781be078259ec0370fef31c4086880f0f8b218c3be451d930a1d0448744479d460c5436488770e0619dc24c85eb0bfe177c03480cf01e203d407584ab095e1bdc34e86bd0c6a16cc2d386ad0c5a1c5c3e285570e42138c26f8109077e0f4471085b9005620bc418885f109e1fdc3e7844718022cac60282e1042e2fec1418ba6888f042439087170dee30343a08447153629d41868b3d1495111e38a855915a6147420e8446981b1c54389876595fa1564563451d8eca31a409f8b330a391d96084862d0e2e1d9409f8c8505c2085c1418c39174f09844ee89e5167b0aec16d4765806207843d087a310c621743b288110a3a2dfc642808905c2027410b82611871147638a87130a3a148c27583f7142d1f16356869d0f8a335426f8c6d183a04fc710839f19820fdc2918b339022217453147c58e2a1c4c3e28b4916662cac09f839f03c21e8c42e881118e214742918b3d09d60fdc7108a178b32285a3e2c5b30d5a18b434e8031174e30045b080890f8a0efc272817502320a14602821b04c60e6c5fd809d04661d9470582a68f8b300401886bd0c6a16cc2d387070c5a30342dc83d1105e00ac42f88690e460cc4131839b050a027410a876517f6218c11987c5054d2e9e35e86350b4e1c54389870718ba16e4417885f10d21c8c1ce8ba718ee07843d1885d1022147429184eb07ee16641f68a17942e331263bc331195a13640bc4ba7827e04ec65684d9174d3176356862d0e2e1a741df84e502ea04641428c5d18ee04fc6348c8504c6277470dc33b13c932464ef833b13d131de01881e10f421e8c431885d0eca20446388b7f18d2022404e8263190931c61fe852298bb0e7474b4af39d321d62531c7a303c1291e07d812094832b7457883d71619285e3898a17143b287456e856f15e128762b885751599285e38a871313cf2bf44a4cad30af62b9247acaaf154a15c455048d996262bec2b88aee9193386c3b2487790ee0c0c389871711922a6450b836f14e12326464837506d62872464ca3706ce2ae243bc3030d9217ac2ff83151d462324183887691932ab431088c90cfe12ac07a88d90d921c0c2f585ff0bbe0c542d985a70e2a1c4c38386ad0d4a1c5c53188f505fa0bb410d89e7129229042cc89ed153229a451b8a0d06660a7462e49498d5a1a942b68513148d23d646c87171d21236636487030c42232433f85eb0bfe0c542d98ea30c5a0c1c556887701e20a14579828290ef1c0c2d387150e261c1c35686a50e2e) (ReplayFast.packedGroup 6 0x25ec47e8351119601c401e8075056e22a4100829d184d23f63148039007a30a414382011151019e03388ad85fa2352423c2511bd120de2f586e50a39019e03385a38fee259a033c0bb00ce1ba44b7807300e2391c35681bf03dd019e01f831500ce254a14ac5cb043a0a6c14a40678dd2259c16980bb00ce168c1b187be8b47112c2d187f78e82241a2e5c5eb0cc219ea2d1c6350d7e1c2401d8039122e232c4548341049a0a7410082670f7a1f8443787230aae05ea225c3890d59019e4b38067106e112c2d188ad115e0dd447045a38c6a169c35f8709007200fc3a088af11c2197419d825105760c743e987d910e6213c4168865108e1fdc2de444b8176259c03388370dd2112c3568917119623dc1a0836711f9112e4b38067106e1afc3848365089622bc470833b0b95112e1b280bb12ce019c41b86e9068223f472383410c6a169c35f87090896177c2dd89391059112e3df866300e200ec01c80770b4619e4137844a91fb1afc38488cb11ee172e12882bb063a11de3e988730f960b62033c9670c6a169c37486bf0e1200e401f80bb00ce1ab423b8917115e19746f288e10676094415d8375063a1f4c3ec8873109e219442387230c26155c20d845f11fa10f421c8cee88ef1ba435685cb1bca2a541a087090e82168c14d86ad007e232c47b836708ee09bc4ac8dac952b17ac3a089808ff7213c3fd45cb86821ba43568de50e82232c47b85cb06ce168c2ef8502915b0dbc1b588ac8b970d0431a85a70e1200fc46588f706ce172c281826f12b316dc6d2406780ce17ac4ac80670bbe0d944b386350b4e1afc3848039007e2bcc4578659106e238419d825105762a5418e4af392ce20dc1a083650c6a1afc384803b007205ec2ab872310ca24e643987d312720aec476493991da22fc128831c8f7f00ec01c81788a0718d42d386bf0e1200e401f88f7159e232c12882bb063a106c3e98873105a21942dc87230aae10e422f892c80cf019c374850288ef23dc4c088cb04a20aec18e86610bb2147470a87d90cf211dc10e884f12721efc32f82948a070bac28e895880cf0d944b386350b4e1afc3848039007e019c41b850311c222bc19d825105760c7432c8a958fa61f64439884f105a219442385b90fef1c8c30985570872106c22f88fc8a07168c1b289670c6a169c374870900e200ec01c807701760d04281826f0e822ce42e5c039007e2b3c20d86310cca19bc49c845b1655140e374803b007200bc01f86f71afa36c4696813b05da0b9c6a780fb0fee36f438086b50996060a033c5b7106e241c03a8067002e172c11486e912ce006401f807701760d045798d91152a17343828daf05ce0fac28186b495e7168c1b28071007600e403b826f15e62ce672386630cf2112e31884790962112c0bd4af3868218d42d38709007200fc57986230cca19bc22d8741159e24e4595c41d12592bce1a086350b4e1c24318841b0e822b3e47b88cb04a20aec18e86590fe92a5635085cb0072019c00c803d007e01dc1438d910c4a173433c8daf0e020bb41f583e908fa144a3dcc2010f71290625d84e6906f00e401e883693db0b64418c831109e1f3a3dcc6c10b4e18e414e824d067e16ec133882f10be1ee24d3c6250cfd266e71287d8926308b462c487795e6019241dc06515e6028241bc25506a20a1a364c48908fe19e2356c6630e6d168e01c803d0cf61894141451d8cc2176a24fc5951c8d0c562d58314888f20ec42f87f8862b1b142f985c282b3213c41840bb817600ec01f86c90d5a1a74092c70309c902ee36483151d46188443b84470cfe14740ac84471d461b242ff86210cfe0c5443b851d0a76168c60a81250b6602ec0c285ff0e06278406780ef01d2127c5958b610ffe02243b7c04310c21dbc05b40bb8b46049475186c90bfe1884223867f062a21dc28e853b0e261c5c41b874101760e3c60440bb8bfe14ec60a87130e2e1c0c60c840113362d8406b84a10ffe21843b78a8f00860da41b380ba906f3a8c310867f0a761c4c73f8c09155e1c5c5378377135d168e36487030b46049475186c90bfe1884223867f062a21dc28e85b30e261c5c41b89e1019e03bc0748931093e1ffc4028861109a1dbc3d289a716922dfc0218089016e06140ca838f1935269e09f81e092631884223867f1d460c5436485ff10ee147409285a313c203a407780cf0e261c5c6658b4516f604fc021808912621e7c430876f016e06140ca838f1931127e250849f08020fd41fd8437197a32b41da83d083bf12840ef8805109a1e9241bc39d072e20dc4cdc0e913c11d6e42e875b00c920de41b89e0912b201c0ec87df0f4d20de38b82b1133620dc7488c80906f010c44a883703122f8a4cdc2b10e2e3a445b7489581de033c021883719362ce420080890942378c05b48378562033c38b82fd05d6086c1b18c47190a30ac1168401027e00d43c3c4a10efb3a1c032470793360dd44d341258b460492352c1450109168e18a86c910ee111c28e86210cfe3a8c0acc2b5062504962318ea30d9217fc31084470cfe0c5443b851d0a7617ac2d183e9004e056460a81251cc22fac5bd8189148104962f58e21195217fc29d8c1507da13ac1f4802b004e1bdc0c286a5045231440238527199604fc1fe8521101a21843c382ed024a2f1a352c185182a13ac37b8c99072e))) (q (q (ReplayFast.packedGroup 6 0x12ec60a8bcb079e1064299814d09cd31b60b384e098d312e426f4c5d87a2137a628c3c10fd20192623c6490d961c922e1c5f90b8530e643a8e2f16b930ce16a85ba98570d341964c1d9832150a5e5c64b179530667138722982b12ec2af83cf09bd30460918c0d90221d32602c6491ce52fbe2af855097d7192c3688bcb879e37ea5e3c0eb0195193e3278726977f19ac5c4456b8c9e15ac3924b5d896a1564523c41f0a7d28e6120821a855b108c29f42a9855a0aa404249818c6a1c8a47ec2510649202637187f98cd61cd227ec7f9101213f2439c0e90195123e311848e90cf0ed41f5483b806220ea431c7151ced13a638784e888931c3422448618e2e3802301c7090c05217e0258b5c8b8716ac2e1485d81c23a3242dc6e11cb9216638b8dde90af1c3c6f948518e162602427c3431471213638a88fc908f1c3c4234841808a291a24fc713093d1eee32387ba8a77091c29d482b8e1e39d2402c04d1c450c8638783208b73169c2dc45cf8b52173a102c0350409081e01a8206840700d410143c1806e0f021e1c03707850276018809c813f00c404f40a180620282091c045024504860228120823f011408f410f8066043a05ac043016902e602180b8816f010c05b40bd808602f2110c0470441088e0238222843f011c10f4111806604421e2c037078908960238224821b00cc08643db80920f6a1eec04907b90f6602483d887bf01241ef45d18b5217423b0c8730ec11d2e426874a8fcf21343f347ad909a1eb23b4c84d0ed11f1e42687c68eeb21343ba47ef909a20123f2c84d0fdd1f8642e87e48f6721743d9478b90ba1e2a3bfc85d0efd1f463f087d08f7b1f843de479d90561e72417c84f1c911f3642f87cc9053217c41747df8fbe20a2412c7df10491fa63ef87e8902b1f7c40a48078fbe201a3f9c7df0fe5209e41388408f93209c3e447b5904e1ed23d7c8270f5d1d2643187489047218c41147e390c61f8a3cac8630f291d1e43087468d33216c34c484b90b21a62424c8570d311d8642886988c27212c309475f9092184a032c76100c91d663af80648eaf1d64032474d8eae0192008c74d00211d2e3a580108e931d2400848198af20ddc0ab831f0d2e1c2c19086110d22182c399887510ce20642a3431d8e1e0c72192c70f06490c7e387831e86471c3c19147238e121c8a399c70b0e65150e38685428a8f1c342a3453f8e1a14fa2a2c70d0a8916ee2d385ba8b7b169c2de49598c8e25622d1c7130b451ab638986ac8a3b16b428e490b894a242a456c645115902ee38880ba976b1c5c6f2473b8e261cea5d8c7111c7d2e863898e4697131c4c7184b858e2239025bfc0511c41058e38a81628a131c5c284448380a2120a5bdc2391c2508a6027822887d701441f543ef80a20fba1f4c05107d10f9e02883e687db01441f647398e261ce239bc7130e6d1cd638987348e7b1c4c39e4b758e26376a10ac03d0429154638a85508a9f1c542a7432f8e2e0cba2aac7150aa9153638a854c8aa71c542a947298e221ca20fdc5b103f50ef62d783bc8193012c06440cd809603322eec5ad0bb904c602681308197012c06540c580960312063c04b018d02be01c80ae8b8b16ac2e245db8b5a176a2ecc5ad0bb1084e01e8212843700f410d4217807a085a10cc03d04310f4601f83d0864f1c5c19343298e2e0ca2195c71706550cb638b832c8b8f16ac2e345c98b561722396c7110e591cae388872a8e4f1c4439347258e221c925a0c04b16812a163848a84959f1c245674b6f8e2a394a470c03d11c10c56320831496cb1c5472f4843809e210a5b0c03f1c1d1d1e3a3801096bb031404a8b59812e18c21ddc3eb0b5e0eec35a4b558d6a041c5a444c3898613140164b498c522d2259ec13d16792d2631380990f852d06075847b16812d1634f86a70e092d0604b80c6950b1c343878a8496731b142f98704965718e4100826696030b241c38e3695e72bec2bc89cc959f1c343858b00952b1b9c33285ad0bd6399a4c0c6590dba1cca4bdc5a70b522c5a4acc2b10fa523de18388f692972b6c2bd8aee8b871b146fa85c292732b6c2ba8afa925b10c4061809892471b1c26786b492171994212849291fb1b1c25d86b491ef0c1404248e180da007c10b48db9a4a37142348dc2915f013402782f6915b1994252867e906f1b1c29787048fa71994255867e8f9f19942fe84a90cf1019e18180668f770abc14447558eaa1f4a2d2c5ad106d168e37186ac8a071f3c225c84f0f75019e456844b00ce259c01f83150176140c35f86a70e12242c45788e10c6a0cec2d1872310ca21cc3e9884706ca0dd435689168b471abc34f803b007e155c2734503917e259c1a0844b00ce1a9c2d6803f062a00f405d85a30d5a1d044c088f706ce30b4649897b0b6e140a2d1c9670e82019c01c844b12ce236c31385a50b5a00fc18a80bb0b4605bc72f845f11fa18ec31a892291fb0d941a0870911fa0e3449c48fd9302252c496841f159d236e30f86af0c521a7c038803b007200f401f8075050e0adc092867a8b47259c225803f062a254c1b2863506821afc384803b007205ec2ab872310ca21cc3e9884711d9112e46d80bb00ce1a9c22585a3122d236e03386a712ce02ec47e82fd08961d0446d493980e601c40f748fd92ce019c353803f062a02ec22587410682) (ReplayFast.packedGroup 6 0x393400283d89f5312c47d3c64508bd38760ec8e1d021937fe07b8dfe9f4b08a401280c89f47023405a4fa18ca21a7c1b087269f3f2e542e68b9e9f3b13d45e94f9b872a0e4c62d4eb181a63ac27cac6291f293e6617e8f429f2f034c5bc4f95850e3e0c1424f93826a3e4607d811e9f1f1a9c35881bb036a0bda7c0cf7d196a0fec66949319f0224c46204e9385ae3a4a7c6c13f02762e927c5c0e51f13023c0624f8781b23e16045809c9f0716ac2d88ebc9f0308d41188c249eff00dc01a8c2e9efb100c1ff8ca69ef7118c7a34f7981b203845a14ed78f8a3b5a7bbc2e31e853dd67ba8c73045e31627bac2370462310a7a8c40b1ea13dce5cf84f517193d9e06c808b1ecd2cf607e8b3c98e320bc3ec83228ebb1d746384f7180f601e418b4f6f851a2e2a7b6c08101060c5a7b5c5371799285e0908a170a353da606c808b030e3d9e04e88c9919207627b2c79f1022047a7b1c5ab0b5a092c3008081062d3d0e2d585b11e853d866fe87ca9ebf16dc6054f5d826e04827adc049008a2f0a7acc6a70d5e16b42d785150a2611f41f44f578182124a7aac5ab0b62091410b4f538902031a5b0c56b16c13d462d685af0a0e0faa7a7c0f10cfd113e2278f4d881e0f427a5c2ab049619ea1e2c0650fd20f127a4c153010a091c12182829e8f03c42584ea18d4e1a7c20b8ea09e8b15ec4dc4acd8b022b327a1c243042d25263978a1d1291335e6618cd709ea2f3a7a0c23b04513cfe34f87249e7b0f5c6634f3b8cd6165c5ba4daf8da636ba79cc57115013cde3ae851a9e6b07cc109456b8d9a15aa799c5c9048a37ea798c653050d3cbe6768d8704c2367a796c0ef01ee116a795c2430435172e2d285cb1e5208ec78f4f298cc217ac33c4e3389ca11542714c19897238ca341cb5d0ab23062340c6830c2a1a0242dc5a910b53c9e3618bb09e4b050c09845498d6615246ee832e94c71d6c5314e378dd238da791c3bf0b7138de38b8e369d8b094c12b8ec49bdb1b446f64f2184820ada78fc0f7056d3c762f486610cf13c6e3318b88909320bc4244f1988260f42724c1571c913c5e38986ef05821ad278ac24f06393c4e1e78314990b1acc7828c85065935f63298d7c9e2310a421983d09797159c1e78bcb09c2139c20c8f0f897214ca2fdc0f503dd17e6325845708be37ec07885fb0bf20212786c4bb0ac2332a785c3cf09cd36be3268dae9e1317fc03380849e0f066c76044618526087a081c10502061ad222cc4610c36116244ac0e1112a126a782c2cf04b20cb2774c3f30766043477483c0844317341104f038c9a1712780c811023e3bfe0c280c49dfb053c0738e5496670e740f0406380c6017c02d8b330a353bee38184190c0217243818ef98c82180224ac7f30f21123e24784949aab01240228d549def199c39e4ef587821fa43b64ef380fe14ca778c0790a653bbe25d85610a9d2fbe2148bee8d371a6c35484e29ddb1854311845c9dd7159c2714ee98fd21e12773c1510a651dbe046876e9dcb0fe43ad4ee3827a03ec27a81229dc314cc36386e50d693b7e0728edd811e0322757c0e51d5d3b6e075847f01913b6607d810c9daf043c005809c9dab0bcc17486b49da703f40864ed1812a0322767c7891d9b1f140864ecb8a6e1e5a3c1c7af0f053b060448ec09d933a643b84ec78e7e2ab273ac10f1cea0482762c2c700593b0e04480b89d8302dc76087708f2f03fc0af81210f161e5a760ce99013d3afe045809d02be1e4c3b140c7811e03940634ebd8482085a75dc6d502323ae61728eb78486085275ac1bf1d6703cc74b4eb1831e04dc75480ff0ee61e2c0904e55807e39523c3c40101c21e1a757c08f015d3ab62b88af49d57052c17083169d53023405b4ea78f16047a752c22f04493a8e2008cd29d2f053c0f74827845a1df23acccbb18a6173466d45e78eb2209c2f347df8fbe1e4214bc251052d219e20388669d2707c41014e91816e02345d74e8d84ea08524eccbad05ae31024ebc0e9056d213e4ec884f066e0d044eb4e878e2e0b246fc4e7f81ce032a73bc669044e177273ac7c50f11399e1bc8e618cba1cca72fc19b1a210d3e367834f05861c9c30e832c9cbb08d4726437b85920dec1944e5385920e241944e4f8ed21e02724c2bb06660c7a723c25506a20c9a720c6ef07121cda71fc2511bc138de16486b49c671b5435a4e3185920dec1934e2b8cd21bc41f285d89c4f080436085ba9c4718441924e218d221cca656c33b108d0d1e1a38cac90af0dcc12888569c271b4c35a4e0f81b20282705c1570645380610082d89bb70e2416486ef1bb61cda6fac21105c937ce1a68da488eb108c32f84749bdf38cc3184de98166107414c87538ea6184a6f2c6f10d69377e306853e9b5b1afc31e8dac9bb718941974dbd811e00b26d8c6e50bb9306631d8c189b5f08442e24dad868a1c8a6d2c2c30651364636a811909c935f63688dee9a9f02cc32f82969a5b393c0eb4cef8c5e0a123e8c4230166197c239469985b21f4434c4cd580fa07ba665c6d50232138a662c4e309c21b441e84cc186a2218265ec2110c9a172265cc335049e0c82656c255064d32a621485630aa5329616186b48efb1df424e4c9b812a0332284c2550a11326612c8c8584b638ea640c653015a11720fbc1f7042531f61a48e2c98ef0ed41f3455f8abe)) (q (ReplayFast.packedGroup 6 0xb0c61550998dca176284bc41d105d34a60cd8d28a12b1ecc11150938cbe20ba2eec04f00a21772848c0830451423e1b68d4e9193022c06c88c8a11b03f4087505b8b52416a845c36704a20c8242dc83d10b542262d48657105d3eae26086b49b5f195c40f46d386b61b4c65e8daf042237d47d5841304fe02a470b5087825e0732842c2cd0059420e2a286118c220c82840ceaf02f518363068854a0b71b8442a42c5858a416a410c70f1036208442a8e6b0c1e0c9283fc15709d141f6051817ea0b7094c82d507b82ae108c2745079884a11726fac6d31be941de30d867ca0eb01fc03c82b6a0e703bc05750718c7e20ba284c247056d0d2e1a58508a0df1aa42aa506d8c2a188c22b506b960241a611e8228a0cf188c2aa5065809a012c0e84e459c8a18bc2a84f338b923ccc10945d3907a174a831c2c9070e0cba830c2af20bf191c33f4753820204c22ddc65f053a09343a944c98c6a1af42dd44c7898e153c2a884c9086a00b2263c4c70866153282ec429015a194c22f505b841607ea82cc2c31981415e2198435005a044c0be475388461d4c6a74c718e1e31c2798c33f053a09345954295852a169275ec6531e623af41424c1d883e156460e4f158e1619741288375105e1f6440e83250d2e1512784c2bb06723c5223bc6c108ed37a632f8de8907316a441c400982760022362c5fd1e1117e636285f8a0ab04dc7ec45079ea2141a766c13d1d9931461f98c50800b01240024e1d827638725e5c6d117951e1e09f8786877701441dd4449883e112281bc0d1206d2fee07f8bfa844b08c4112500f81ae403a006c0d900193b8609b8ee09e733ce45414f0781a23c1a77dc24b1df5157e368855e821700cc085472b8c861caa010c40f00413a7e0268e9ea023035c8084fbf81ae3efa1edc3ff07b5384e2d58e129f6704e47d94e93845a3a4a7b4c1371ed13e960748fa49e97191c7a5505382760432760c0d11d813bf61258efc844308c41104eb5874a3ad2763c7431d8d411e2409046a083103482045c1848a1702828c1511f993f560a08fd49f2b185c7ca485b8cae216a78ec6411e3939de3798e769d8703447614e8d84823a3260ac6d11829210609a8840893f1bb424f4ed181d23b42814c38d1e753bde3758ef6997b1b4c65e4c77880e31da05dc61901752dfe2038b7e96f700f45bd42c7858e40a23e8c5770fa11cae1b0872aa09f1b8c5d041e383ca078c042504d8aea150a825c359176141260f982289cf7091c73d5021866640821f6c40908fa0fb226ec4d109ba1ad2823c1c3178d411602281390eb5410e11885b703e208122e2c6c50b892d6607480c91da22d62820c5d507d140fe332867d207b186c24945c18b82085a81dc0fd027a043281cc6470cf940de2228ec0854f0e7c1535035873e07827d1c1891f4540ce30a8625050140c60848182804300fc0788451010a00841e8502f854e1f1e3e387a4a05b03ac0644dff849237fa815c46307d140a6162802ca04f03dc2585025890203ac25850238cca10943228630a0430aec7da8f6105b53a7e0a18e9e994b1bb43564ae98e2e329256bc64512162b46074885e938b16bc2d686af0d4e14444e0c40907d126ee56889c1137615bc4e24ad195ae2b442bb8ae895af15f42b98ad6a03f0d645c2501d95c6204405b800b023d3bc603e8ef08d1b1a3c34686129be70e1c6f9501b8e521b0c3678a56a03313042c3854ca02f191412486771caa115a80ac58f0e713b3e07d8ece9db304d476c45219c9a204c290401d811200726f6c64b1bd908961498224803b034404f4015803a00540a6841501092326464809ea027102c0425011811a3efa807c1a11f7d403637d85229ea7070c7a9500b881211fc1f350099c9a1e940ec42258b9a0892803c18503b13b860c381d88a0f102c0a885071dc13f2620a8fc89deb110477a8ff8851312bc1e8427f84fe18741444ee19dc20faa7e4c15101ea3f22802c123200712541ee4de39bc61282800c40d07d53ffe20c85329ffb3d940eb4ecd8a3e3b344074e138582384a7fdc45109613fe606e8441013d3fde045809e9feb1db440384a29fe704ec0c98fd89fe314dc4e14fef939e273439f89ca97f704dc0c38bfb02413fb612580849fd715847f4c4bb0aa53f9e24080ca9f23106420a86809d9f04d47678f909fcb166c2ce866b1fc71bbc39b4fe18be6190433d4fdf820604c27eec1531c193f6e2d185329fb303ec70e4fd7876613ec1ec4fd58202070409842ef85de0b9c35a47e3848a3822006ce990fc600327e9c4bb0a9d3f463358b749f9f092c18b4fcd882a14ca006c4450782003404f4fcb80923b927e4c015003a02127e3c0130036021276bce991dad214e20a80f509610ede1db83d09073214c41c85d298a301241d98c509f8b092c3004fc3957e2bd42ac8b049f8304ec76940918122024c3184009806607843d087a30f8a1d6c004810c9e6b08e479a4fbf88d202da7dec19b1d51281e0198a069f7700cc09e8401140d0f6e1d985cd07b53ee636687289f6f0fcc1d983d907821f8c3f64fb586660d9c4234bbf8b222efa242c485091218c27d9c4f502411136078844d012602ba55ac1d9156a146a7d8c1470a1604c27d7c7b504453eb609b80ff030e2fec08f4cd582a233547734207845a07c41034fab8496090c2e240058fca) (ReplayFast.packedGroup 6 0x148a0e8c1d320ca091c0e88d2f1d5614bc70b41d182a6371407081d320ca06141238033027607643cf87a315c61d740e8887f0832102c6e48dc31f9608d41188d891b2a0b7c1398f3490ff3f1c06441d1a0ca061469281d110fe236c205850d010a00641f3487f816e02248a182b68ebb1e943f7879f15c6054c6e28185048e118c3ae8d25091e02dc2058089010a00e4678475d88c61c046e083fb094100be0e99065030a091c33a86771b923b146e386fb005e171e0a28f22805f074c832802f081e37042e38d2f1d561ba441b45c7967a35b2017cdc9080a04fc042803f007a00bc01c8dc10b8e362467885b710fe08d406c875c9d8b19dc6e48675048e105473d8e17007e00f401780391a5e37042e38d8919e204ec2db83ff10fe08d406c90088a0b3b14282514384f233c2282c397073a36ac1c8839f1b4214141af82fd0e7643368668b0f0e822c42282c24722860c5c2828cf104f203bc15b49238d861c92380c411007e012c0748e7a8a0b036404d86e91a5e327c64e81d31ada05ec7d68d5105d2248c38086b50206141409849238dee327c64e8dc7167a248c6e05143993e32747558d6d0dd205d40b88cf101b23eb46a882e9057e137425c86c70a4e137a791c1d303993b161cb81451aa201e41cf8da1048e0e746d58391056e097413c8cf11ed235b25c2c3531709157e21284a508ad14065f785ab0abe140460a464d8c9a15946ee4df5823232f636a82e4855b12d42b782ac84d318e421284a520f21994791809b04d10f2643b8f8684230d6c08c8cbd042237d41e48ec4a28303ec503513d883e20ba88ec33b066e29226efc2ab1bbd403e046900ea16f190485b50b38dbe44726f2c7151bc93bf632290b29c4f18a4831485980963bf2326c56506a60cb4351913d10b10846326835b023232f410882871bea0f2405182c693db18e4713820113d938ae322867a8de315a439545d98bd22faa1f1c6410bd21bc43308e2b0cf619e42ec82b507c612c289fc4150961442e157910aa02f191433c90170cfd430e252848ca1570e1486146498c9242aa885ce430c4a442a184c355061144ee1aa82af042244ea89ec61b0e5944ee056827ea17f1bb41c290be9ceb03ec73a513984a20c721f2c6f107c9423e2b2908ea26f0ed41e84e238faa38bc71151358cca124285bc661216d44ce08c83cf1796054c2704f238cfa115c2ef8f22a0bb0f3c82e4def8cca37ba50bc139142d388e7118546a263079c0be50978c76425a897c5a70c6e44aa896c2af21dd44ae387865d04a220ba3a7d11f0aea1d3a218ceaf20e610c424951298ac2423a893ce6b10fa1f6c3a884b50ae21ccc3048546a24b13ac3cb5123893219fa890c6431ce50f961f2851690171994405511f8cb615d4399511d8cb615ec39946318c36188c33d427784da09dc318511b8bda1bc433083e30bb110ae052842b08b9446605985811a4911d60598474a22f095415b511584a239926f2c5ad1bc9444e3328ad686130abc721862506114446323867aa21719141ab82af0612442c33d510f850a418433d84171e8d399618e8e650e4543be33090eea21b25cc39f896aa0df162c217906f21810c2632382af0cf6418420b8308a2170abc2b180ad1c8641743dd85c184a61702884c563218d0c2618583091cf20214257867ea20f1cfc57e5105809a012c0e44de589823792418c5e10c7220c27a5c56521f1377e12190331e952b4e0ab8ad283bb21a44328855102e377a0edc1db00b20772725c1fd04d5202e2528e4a8ba7174c4055101a2022a32877c64121dd440e20b84b0a2031cfc54750ff83ce439a838c70f049e107483850fd977e2a72850c373108d1bce37990a090630804713883105b93d8615d824f04020c8c7b082dca1f7130474346cf83ce0e041d8435986b21b3c5d850f986b23ee287bc2bb06723c241008476a1eb190c87847298aca1b3c1af8728a1e7055c387885710421f5c3068546a1e31b3c1af87269a3736ac6bb81971a3543be2f4867aa127108c84950ed85920ca2875c6ef21d31cdc39c866b0b35439e1ab82af0761439637786aca1c718941424dfb8c8237ea870c647050936be2d48daea1bf15c44df50dd86920dea86dc1570a8238fa7d2c23b1f49421637783830d5938fe1b98e3e8fbf0b246604651859642121aec6cf0ca20d7439345838fbe160a86cc42f0b1a1542847c58902c540662c38f1a8f6f38948474753a032188c5c4474790e21eda15fc1410ea50af615f82bd0e8e1ea41014ae58afe2b9286bcfb5145d435633290d3894a19f27a2c65d14592b36566857f1e892b3656689be8e9f1d3c15650d1895e3832867c36f14290cfe8678a59067e2802867c34106862772866c3911d8e1d1458950cb86d643261b38a2ea18f02b40bf50c584760ada56bcad7115942b62c790aca1871bb42c38738a183162c3fc50158dde0e3480a50bf8b2a1ce285ec69f0e4d2e262c38b88a1770e347f150b98dde0e343564e4986d2392285bc5e90cf942d61b48320a0f319142529078a1671294212845aa163108c0ab83690aee13a2857c4a5084a3202856c38d16e942ae01f803d0b9142a620e9088933f0d9c4cf44c5825a131408350a79d5e05e2852c1451cb5428e31386b4a14319a42ec509f858e1ad2307c60f0d2a0c7284ec42f0aa1426e0c388c89857)))) (q (q (ReplayFast.packedGroup 6 0x5541088a5703d2272c515837304cd07a60aa821114ae079c14f836521cd05564ff908506922a2c588915702aa1564561871d0aae2c4431e834915160cf41848f0903d10c261a48a8b049e1f64735887d04d22b64211865b0d1a447a134c44b02b219141a48a8b049e07441348b0282ab2c441a48a8b067a049c3a88155209a2b641848609083e2b0c456829b14560dd441587d90a8238942b682970162242a184c63d067a093c2a285430d121a5c3988e6482ab28ac588863d06922a2c19e824f0e1e19741ba830906b21a2c35f86bd2272295c58187d902aa20bc20f8ac286b30cf41ba83090cba18f4127870f0e46399443588650d2220bc438853d0e650c2634986870d1e1a54301421184220d64561841f0c7615641568b1122c6049c3a88349151615143498f15145508461a48a8b14560c24561841f055a08445888b03225e21ac2f7435986922a2c19b833d06762aac4ff830914ad0ab61a48a8b055a0cdc19e8aab06ba27fa156c559083e049c3a8834915160ab44e5815706b10ab62ac863b06922a2c1c28559024e1d4435f86bd14ae2c0c21082ad15d9108638986ed0972384a1c2c72310ca37f41c28697096a2bb42ca86ed0e7228ac1b29138870b156420f81270ea214fc2b6838515da1bb41c68738870b049c3a882ad855a40a456c421192c6257c108435d86ba272c2ac81270ea20e1456c82ad217e2bb21c2c3851e750d7620f81270ea20d2454581570de22c3c2ac8359a15a150c576856d0aee1bb43fc8ad88613258c4af8308857b16b42d58600853f28ac133c349151632b4735887d06ae258c4af908516220a7c31d82af04ce2b0c58488ad22161b7456c911f15f10a7e1ab908516220d245458cad1cd621f443787d90d7e0cec39182af053e1b3c4e5429f8aae0a7c56c90af1586156457c84bb0b0a10bc576854d0dbe42aa14fc65d06922a2c12883570e1e258c4af85812126456c57c868f2216174c56142678c6a18f4581912d13fd0556588834915161c3c15e885106b2055414f86850d0e1a2c38d831d0fb239ac6be8ded17d6112c41e882f10fa27fc0fe85df0bd21ccc1338b090536173c456846d15b10d66588874115560d24545833d227627fa15ec65d14550a7e588874115560d24545913b13fe18f414f83591cc90a7e2ab913282ab0d248ab8a8a824f055458781271556422c3ed834915160d7452b8fb5145505560938aab06922a2c3ed833710a21c64845864704ba1f04419870f12c625844ae90cd0cc6419c37790b91456183c190831d13963ed48a282b902ae055452b829b053e1b4c870867b16062b642ef86350992197c15e84210ebd21461a48a8b04a228aa2f7c6370d7a15462ac8722824f28ac3ed8349151642145888375024e2be41ac88fd1762458c4ff4359869217bc545412786922a2c8428b1106ea1974128887b0fb621b4387812713fe3c245d88a570d161a5434883590e662c3c2b6863d067a1d7c391841b0aae1542093c3491516049c2f7c2bb03d30be452b4127855e191c1a48a8b210a2c441ba865d04a221ec3ed91390662049c58488510ada12ec2aa862f0c4610bc214910e824f0abc3239085162221ec4b1895f0cc243bc33d8b030bda17bc8a48aed21661b7c56c873312b215b42bf80851396049c0f48381039945261a48a8b0e1e37c42608ad92292169c31b841d0ebd458e1a48a8b02ae272c87fc38121fd422e4ff8a2b0fb60d2454583350f82093c7da8367053a422c52b914521ea43328a2c34915161bbc85c89cb02ae353c8708ad8869345141a4837aa2c3091410a434986924512849d11f0d1e424a167c2cf04b20cba8afc567229545165558ddb170a4332826c42320993c6e2b68f1b2289457632e836f0e653eae38a8faa9763093c784831d14ae0cc419e86d517622c3a8adc3770b021cca855c56d1cce28aa833d1591fc742e44e54ef78d7e0cec15d8365158618ec77b87230aae12ec2a9862322ae3f8c5884ef79dee455c5884ef790d21c3c1b28a2b06ce2aac77b837313953bde2c790ab20ce3bdc57684b320b62c228acc3731455455e1ba8a2aa2ab129c7ab51538b361cd2861c425218538be3878e2ea2a30db42dd514f896a055c2a34e2f8aee1e6e0ab8423228e1f6440e88570d2e151a0d7c157084606bc3cd8e2f0faa151c34b88fca04f19e4813867aa29b03a48624e29843a38a20efc13f01c2077a8a5c80b20f222b485780ef1c7121161268844a29332a4561514784a2424a8a2c57315d920864108546a287124456888ac9c43191c819867e8ba71c2c32d841d105e1f6443c8e21063913fe2e984fea1c3430457c50ad8ae62d7283ac58b20c9419e856858f20cd419621785549c530a6c714504b870a1ab27f6c67f082e180279ad0751ce13c8e07380c49d8b0e9c33f4e9d855e17cc3404dc58cc61b8c2e14dc388160faa6e0c42f0b1615326c4c357055e390a59ec2af21c1236e26f816909c9170e32085f31fc22ce42e18e6f0cf121fe3238e9c8ebb149c2cd45c7882e3fb2282c6c3209507463208425079e12942b38456822312e42938512816b022405a402f873e0e5c1ce81d3072236846d58505005e03a40e7402f830a091c0178dc501c207446e3813f080207643d087a30f8a2b9c43f8d2f02220b4c2e3813f03b21e8c573875d062d21fe755875d8dee) (q (ReplayFast.packedGroup 6 0xc1c36248a98c521ac419688a907220f9431486b1069a265c197906305da2a5c038806915152a5e1c8825d0b7e053c2d5861712ba092c7b185fd0d8a3a0c46f87b9119d265e1a68f4304ba18a43588b2917f209845ff850901d2389c5af832f17aa0bb45d9819b139d22a61c883e50c3e18a4358861714ca0d441a688ab1152389c197899705da2a2c6118bb317aa3d8c0cd83070b0a2d7c07580e90cfd2a2e35386af0d621aac34f816716aa299e0738e9694cb1ac4314832c8a7b389429e4a61975e2d6c0c78bd494af2f645ee8261164d290611d8842945716ac55c8a0d14d22a6419a87e3185101fe03d807f03dd282e0a186ce905720ac54c4a0998d630ec1308b4a93ff16b42d882b30451278630f86170cfd114622883d0939716ac2d8803d04823a1410a49878b5a16bc28683ea92c330942db8c4a92bb187c30b867a87cb177c30f861707ca19ea144c03f051117be2ab8b650ec90a262d585af081e0a2447b43e592ba16ac2d6829b12c2261c17c82af07ca17bc58389e10bc22a244e58a0893c3282c54b89cb868a1a424c3c60912c3257430b896300ce25824b1c3030fbb1f7448d49618bbe214630f861710a219e24aec5df0c3e16ac30b85ad163226344c48b1b0bc22c7433c867b10a30c1475080f713c121167af8bf8906705945a442ab8c52185c14182ab108520ae3f18a0d067230a23fec61721791f8e58c82011419174637085d08423189c30b82108f831ac466042d985760cec16c47b78e5629223cdc6170d3e05ac0b6872c8eab01dc03786a70d5e1ac4355869f02d22d52395c20118811ca60b684568e3708fc42146f18d4e1abc35886ab0d3e06dc5aa46eb822a05c45a442738b5616c413986d384820852367c1b703dd1a4615d86c1049e0804595850305b11a3661d85b7195d1a16357869f0ccf104427143c998162cec5f280d902760f2231cc00b20a5184623180ca8c1f2da40cb8bfe8c173dbc62c4609a19a2aba2ffcec7024d17be17f83030c2e18a430f8e31075219ec33f85dd882e0af21f2ca6714c2178453241e38c3a189433d40179c7a0f9400b81e28ba7096c83145bf81e61422260c4151cf90f961c38bb5070e0c0c1648b01047a0cbc1f2861d0b950f961678228805700ac11383e88653185481e42558972130200cc7430e82261a00bc07300e200e400b8019007e01dc5808387047a0b240978329065e08a41f2861d0c4a18bc12a83ab0a1237cc0b78317152a3ea42a290410cf90f960388013084216fa0f1cb01070e08f437a82c9115e04bc6f98f6d1ee20cbc1f281e304b616fe06481c88b7b149c38245bb8ca237e22c2c5fd0bfe02122b2c66500a2012c2128e568aab199c37585dc8a97199430d84790cf1151e2058415091915162f590988a8718f442244c3807a1f8a1f2c12f0b260e1c83182cf04b641ac26183e48a7b093473444c18d8e3a1a239c745024d11b6374884c8843164c0e6438580a2404a1aecfb50eaa3cc21acc6111c090d261b48577035e108c12881572162151c1cc87b710390c960c48d24855b15c425a91271c460c9443a860b0e650a7e20483ea843b0aec35f8e6483d31b7c2bf873283631b5438a8627086a427a0aac71521461552093c15515f20d2454582ad13960d640938b0f0aca1cac62389ff160618e40d881e905761b0478482010fb21f5c0ac87cd0b7a0b741df81090d9a29020f4c15515f2049c587856514ae0d7c80d41b186620ce480d412782aa2be42b0812682c71b743994127855a272c1ac815515f2049c3ce83491516258c4af829f085210bc5618ad903d2295c36a8163145610cc21a82c706b618ec217870f04a202cc066835d1bd2087416284c720ae00b42b6854b03a6044c083811b03610d765c0872116d507a60aa8af9053e10bc56c86230836186c15689cb06b2049c3fe8349151607a44ff824f1e121f647e98e250ada28ac059865f1a9e11cc14d912283d30d24545833b0d7e0aec0aa8af9053e10a4561863b085e2b6421a86230836186c15689cb06b21c3c09387fd12c6257c0f48b8915da15f43778735145603342a582510166211c32f83091cca11cc3ec9097093210fc2d38b710cf216fc581429f82aa3fa457c41e983d20a7c555435986924564545430996ca1c542a78553085e10cc21a85a10ca21bbc35a416393fe18f41a48a8b067a093c15689cb02aa2be40b184bb0611058e0aa8af906922a2c4b1895f098216140b18ca90aa62b642b68587158610cc21a8b11058e0ddc6f285d30b522c22184c15515f22d942a78553085e3c5c2d042ad82aa2be41568a5706121ca4587430986120ab452b81e905f22aaa184c155202a2be2156c15515f20ab45558309202a2c42184c15515f20d24545872f06d607a45878565211e1cac86c8aed13fe09a456c42ad82aa2be41a48a8b1e962c3c8948aed16de15847e98ef721b2163c56c8b11053e27fc134cf091bd642ca0aac15522422c3a133c2511a9e266c6f04211814a117a0aac155155607a47f1834915160554555836902ae07a41568ac3066e1c3c09387511e36099c2ab871d0e3e08444ff824f19721f641348ad921621a4c2dd8a2a84cf055c19b85411c0508461a48a8b02aa2aac0ab81e9055a2b0c38781270ea2155c38f90af15b2108c2bb85470d261e6c51541e98e3243320aac3491516) (ReplayFast.packedGroup 6 0x3446538b73009637fa54bcca707ea328a534c3f10fc60fe44c38ca294af0fc41a88f80949304045154a4382d631e2394c6270c2e1ca47574a378556097404e4a358776328a519c0f917ca03f407f8b9d178200ec515c04d169128466588a0d8e7a1cc63988020940b034c06f8b68906700ec41949ff8c3e185c4ff871b0cf527be01d86ea93d3063c5ad49d593aa277e0c3818916ad27665dd8101172d27565d9819b16bd2636571879f03ad258e5dc8bd30b9a2f0a407c7590a46203c3e2810f1f3e2eb248dc845196d20ae4158c0e922f118c5bf48df848e189c35786170d3e117427180ef1c2d232e465840508063322465cea319b522ae1fc83f719b5113e2d585af089d211666985cd189d20ae5fe85cd18451f8e1ff840519551f0665185b718611ede4228c2287370e6c1ce8bfe8f0f0e7463a472b83763a5a2f7c7bd04d5148620c835087cb092c2ee435184920af2010d12100410b8630b861f0cf10aae2d585b10da5049659d8443194d00860108aaf024a092c353861f0c521ac42d586170b5a0c0c17c86010bba0c1c7a1807d081a10647bf82e10bde38c41558521185231fc6418c7b009219fc38d83af0746311417b8c03045a1e1c231846908ce2db464581c301950b8630f8617075219fa155c2f914d23d0c31485ab0bde38c4415412580420f9417082ab15720be43f18125191d0aae1f2862905560d4417c87e3191e38c42904351855600841f285ab156627bc1a88f430f6d0aae358872b19820aaa395c6290c2e0be415787e31e860a02155c2ab06a30bf430442ab87ca2fdc1f2802114e644746478f43123618a430b8351184605ac155435187ca0b845d6802106a226c43958ecf17a51cae01089170b5a2adc48d83e50c4e18a42d885af025e04a4551802d0146026406183ef1e7a2a7a1a8c18b030e32841768bd285c300841f285ab06a20b847a18c410fc62acc524820113de1cac1a887e300420f941708f43188216ac5598a4904021f044f747e38c3e185c1d4867a8e570d441708f43004218a430b891b02e20aae141885105550d4601083e50c521ac42d58c8f06a23d0c620832d0e5617bc55c911d14e51cae29087e314d114862908c908bdf18a430b82af050114861a2833d14850d461f28c8f004218a430b82f905c62ae4620835116a20a1c13289ee86a3246c01d86290d6216c42d7832d14e60cf44f78113014600b2092cf4313b229a2010c521004226341a8861f0c2e04944cb80ef1e9d049601082fd14d23e641a8839107ca187c30b812513b2232c647412580420bf4534835107ca05c431486b1191e0cb41998a9880430d441c883e50c521ac4092872b05fa008445585ef13c222a4647832d06820cdc52145ef895a17bc0b98cde9157187c30b867b007203bc4b188f680430f941a881250e560bf4182814b00720e4435785ab0b5e1a7c2fe870302e6137c01083d113c203bc45485851c12012c46f8565068224ec63f8c7b08d22db2395c3910e5604647b1472b8c3e185c39582470cf51cae0a583910c521ac47558317191e0cdc395832d11f51cae01c86290d620cb439580a302261f0a092c1250a430e4430443078b5616b41258520824b04941a883910d5e16ac2d7869f060a0c1c01089e1115222ac20987031c660f42092c3510722187c30b81251156232e454867a91570d441f2861f0d6216ac30b85b10d3e323c1a08337068622ac1728e8d0cf522ae3588a431982277a454c0ef04f21422092c24b0d5e16ac2d6869f024a180420c84e4824b1abc34f812490b72cd463c844118fd1cae19b834313d11486209860086a30e441a8860885570f9435386290d62185c7a18f630a420a1c14182ab048e396c7558145175a0bdc5e9838f030a3b3a290c3630e5628aa1a8c35107220f942d586171f320c1417e83070a42216c12e836314560d0c6478c290bfa265c741820111bd216e1f283511f320c1417e8521072218a430b88a90506216c455898d10a1216e17e83e50d4e187c31386af0c2e16b438189970cee0134025805111be261446788fb092214547da893b128a216c3ec48ab86a20e4417e86170c523e641f283050a4222a4141896310a3185c033885091530bf41f2861711560d8c50689970e57213c64745218722187c31486170a421cac1418363141a213c62d867f073e03d4601472b872216ac07982b106c627545028a0d13be27a41b382510c6a1af4427821d2042155c8184521819e01f437b83910d4e1ac435585ad0d3e09741b18a2b0686323c6148b350e0600d41308c8318b603cc07480f718062db463f8843027e010c2008c45045a14843c384eb08d20eec63d43518c521ac44548351019e1cac7cc88cb065e0bb45088a57073e3eb45dd4a1180d201c435386af0d621aac34f80e9169204545aa47658eca2c4a465c3510e563e6446582b11405232e31486170506280a395c3911ee218a4615435187220f941a8825d0a121cac508829d1195284630f85ab0c2e16b4639824b1fd9232e51b874514691cae1c8825d0a120f942d58f9905fa0c1c54b88cb119e28cc50885850e552a5e183830507ca16ac14e8a9718e617f47414a9785fa0f9430b87b9053a237c4cb8c7286a322a41c883e50c521ac430b835111560cbc61582ed1516265c7b14351a0b20d447ca4a8b96a22f4c7b48bf6932f))) (q (q (ReplayFast.packedGroup 6 0x5d40b98c7916760f547c38ea70ecd141e0a68fcc898704043e144a18c2e3cfa05fc627094232c46578be50a6e1abc2a68013173a16ac2d88119017e08646178af514a608044fd40bf89421a7c35784df00262e7408a8119195e2f942618b3b0c4e185c22f8cb10a6e153401d862904ba3e540b38c0b031a036475f894713862af451987c3024a02fc20a8f48898732c42508caf17ca14dc31386af0a9a004c5ce86170d3e05c463c872d0e422bea250ccb100262e742618cab02ea05a40b98be518f2302c59d818d027e128214fc5ad0b5e0a7a261c01309aa2e72250cf6707ab09741e4c26504c630bc1558c628117022c06d809c869708dc7e5401980322442009c34b00263a645f283d516760f2463184a10cee130c65a44a18942302c0098e9917ca0f5459d83c918c60ebc07e87c50a0e043a261c0131d322f941ea8b3b0792318c2508c0b05a63d0c61782d718f20eac261850780b23e1412e85be8793036c1e48f848987128460582d31e8630bc16b8c790756177c283814f17ca0f5459d84c300263a640198e5b0dee17740688b730096179c7d088508bcf053c8a68f8f1ce1177611a8f850402179a283c34b0942302c0a78be507aa2cec07e80130f8a3a642d5805d00c23e143d5810f079231e46318273048e19dc6178cb50402254c55144a197ca0f5459d834b00263a6409d8f870f5609741e48c7918c6091c07b83a9056d0f565f280fd09860d2c00987c50bba302c09d810f05a63d0c61783d50a0e08cc11a8c630cee32d21eac34b0b5a16bc1f8805d07aa118465a8a6907f22f042508ca30f1a0fa43ba846308fe3ef45b943d581e200e465587e307aa0fdc65a81451946092c70445dd8bba318c3948a430f5703f400987c5021e0b4c16b8f43185d1ca60a7834b01e200e400987ab027a04d46558bc1082a383474f8c4b048630bc0b58c7904be3a4a2eec34b007203f400987c5048e1774087813d026a32ac5e084151d3d17762d885ab1d1a30bc16b8a428a0f2f9407e80130f8a302c09d810f05a63d0c61782d718f2141c63183a91151141e605813b17ca00cc06f875b0ee6141c5b98fa3051a0a3c62582eb1925141e0198c0b0276037c5f280390696042435786b10b6216bc025808f005a041c7a98cb1031a0e7c696434b869627821e4c5ab0b6209741308eb7185d0d2e00987ab047a312c2ee8e9907922dcc2838b3b01120d2c605809d04ba0aac3948c2e86970f245b985071676022400987ab047a312c2ee804706963a64019813b146e30bc116875b0f4607640c48be48a0f091c0778507075209e415b45078b6216ac7468c2f047a312c00987ab0f8a31e416b8e9304ba2f9407e810f0276302c1d785be8793004c3d5823d189617743e2804b142230bc2838c0b02760f2401c808f0f8603e43d88c79146b0b5c08747b18c4e185c13c817708ae3aba1e4c033047a312c00987ab0bba2844617822d0696011c2838b3b0f6231e41d48a3504ba0f2251ac0e90a11284612380131d3216ac2d882151d1a097459d8f8517c9141e00987ab047a312c617850716761ca63948c790f63099474947299676004c3d5823d1896177474c816f17ca32bc0928ff68a0f05ac394850718f1177665385ab0b62038c06b80dd01c2318c5b98b3b181605ac746872918f230bc283c25d1d250d2e1f8834a8027004c11ec23d108512865e085ad0b5e0fc41a583d508c232d41fc8ca307d20fac23e847f09d632c45b981a91081118612587030bb90f561f886a70d621aac2d6869f19560fdc7ac8a34869716ac2d68ca708023e0465587031f89087e0da81ee82471cdc010401398961a9c30f812305da324c50882ed19261ec435786b10d5616ac2d685af002604ec09e8c0b1956141c0dc8fb11946008c10f8cb50e06088e20c8fc4843f08947918b7280270bb464987b1006616ac2d883d50942004c65a8a691122087c0f88c2f1e86090c10a82df069631e41118b7301aa034452b42238b5a16bc5f2831b1512173465184870a1e0fba10fc46104462dcc2e681c30196121c651401387aa0bb46498145009a011c3d8824b152e30bc0f88461043e2dcc14581c3018a318c009808f1f8e2cec1f88a990ead2a5e12585ab0b6200f47cc80850bba0fc4653875701ba038c52bcb3b1d1a318a250c5ab0b62016c116822f046230bc6318cb504e63a3433b84a116750f560a2804d00fa0f54116822f185e272c63143d5819e01f41768c93008e1ec42d585ad0eae29a465a8fc51f321c0c6178cab03e210042308ca701d62dca091cc4b008e1ec43c480330d4e1ac435585ad0d3e2f0417b813501f63e4c09184eb14ae318c1178ab9156601f40678a9707761d5c5b98ca3051a0f547524ab9826a03ec09184eb0d4e1ac435585ad0d3e02040a983bb19563b8c6514a978d4e1ac435585ad0d3e01f406780eb07762a5c3ab4ab3830a2acc6058ab7830e2f92559c3a503dd295e0c283a314ae2dcc0748be5030e2aae74b8c0a94af06140c78eb31815224602382310ead130e023804518960bc45e044a1821231e440087a10136185c34f87271666302c0a783af01e612847a18e5b1f2a30bc13282d711221b12250c0f3029e329c358869f05fa0b9452b84c319461c6c250846308d22dcc7c7887295471f8c7be83f901ee0e146514a9f82860e9c3674a9981ba) (ReplayFast.packedGroup 6 0x19dc59841b78b5616bc20983d1086e0f4c0db87670ee6007415284510cee2cc438d80b9011a2c9a38dc28d0e362cba152c5ab0b5e104c1e880b1142106de2d585af08260f4421b83d30162187c31382a5030a3b0445481850f161dfc353861f08a22c9c1d68b25036e06e439e8b370e622d321d6ced901fe2c8c7d98a3a854b0f4c05882a50112023451b8451164d0a9605883d313ee0eb42d585af08260f4421b80b90eee1dc43e48e99013e28dc07a845116623a5c1c882a513fe08bc5974a3b89ae2d1a51bc5ab0b5e104c1e88a118c3e189c454c4911686115431386290d6216ac2d8869f19021e6c0b5816522c222a24fbc5ab0b5e104c1e8861f0c4e18a435885b10d3e19dc4f1868519021e6c0b5816509223a34454c32d05ca31fc5d189db18690eb62d585af08260f4438d83ad189e0a341498c67192e09241d389e30f67189c30b845d01da320415b43ad8cee1ecc38d8c43051e312407a83ac8f6703d414682930cee317c1d6c3a51d2d08962d585af1826103c227845107a22ca421b80310112034404f87670ec62b8c05c82250e362ff4146867717fd08963bf8c23044a305c26b8b911db22ecc1788bfd052622a2112c3f90f661abc34f851909c63ddc5fc8235208a2ecc17682f1180e08945fe412b80260eb40958c1b09a604944f1c5ab0b5e104c3f1c56707a104ae1d6812b00251b3e19e87228257189c1e9861f0162126424880d7008600fc35386290d6216ac30b85b10b5e284434284d302de05a42b08099065a28cc1e8856900de01f4040808308261d5401680f91222097414283af1ce21b3c0c2812b03721cf401087e3011202747648fbe92231ac42d585b1042a3aec48889e3186e3eec178893093c7276c6418c8f046a3eea488cb2317322e4c132891113ee0cec4f14a338162159c3424a118c4e18a435885ab0b621a7c0b6879b02d605941968c891752199c6408eb90b5616c410c89db18750eb631383d30c3e02c424c8491002618a435885ab0b62155c1d68bd50d0a1e6c0b58165065a2f7c5c7866719023aec10c8bd913b70b5c488ca3b149e0cf44ed46678d5e16ac2d7869f0cce0f42342c6270b56185c2d7845d07a201bc3428833822a20ca428c7211805208e285859a875b189c04683d30c3e02c424c849107ea035c1d688231bc63efa411c5570d5e16bc2d584370d3e0f4420884e300de00fc41186eb022a20cc60148238aae1abc31385530c521ac430b869f06620cb4396882314fe055c56a48238ab229e408c833b14990eb62ab86af0c4e154c1e9861f0162126424883f501ae18a4358849b0ffe2b8c808900f075a0cc41968ad314f50eb606b808d09361ffc57188011d32027c7de882310061dfc313861f0162126424883ad10a224446018b35177a31d40768a0a9223155c357869f12222ca40b384e2922305ac60b903b02e22e42428c5570c4e16ac30b85af08220f4422e855b02ae21440b589d511530bb460348518c521ac41968a7a875b126430f861710a20eb460383a10cfd0eb630f8617075a19fa428cc03074a31d23b7c0d70162187c31385ad16fe219c23184930936143c3ff89d50edd1f8e4a48b4c8f5713d450b47758e6e1662394c61f0c2e0d4433f44518b5616bc20784508e4b337465f84fb1799179e1ba80208ba7008435386af0b5a2dfc28b89488b7f333c2348cc28a9b335c2a684ef09e62f0a2a6ccbb09f62f22092cc23182e1a9c34f812488d711ac2378cb687ab102c4c341c589ea2fea092c705017f1bec093401380262e7405f81c509d60494655854d0a1e328c1fb85bf02ea05a40b98be518f2302c59d813f07aa3e1c3b38ae70a3516fe09285d28a9b04942f343ed8d4e1abc1e4c04d00a21452092c125009e312c036806f038a02fc7a88ca30b5a256c29385cd057a32d2092c1c5017e142c5e0854d195e004c5ce803b0232045429287c304220fb4605816502ce20cc59d8f9518f240941e4812513e10fb60e280bf0a162f042758be507da2cec06c8bfa87db071405f850b178204dc2758ab70a9a004c5ce803b022a1f0c5f280ff02421e343ba82110a4a3d44651808f16e640447588f7b194d071605f8013173a16b434f81c5057e2f041f68c4b0e523d446518f771df632d42e687ab0b7e045439247ab817e1ca47a88ca307da312c34f8013173a071415f814d1eee16b477d8cb50b9a2f04037804b00d222342998b73031e0c0c555472580262e740e282bf1782153401d87c3042232bc30b85ad0d3e1c9457b8ac10ab22c2a1f6c013173a071415f8bc1017e16fc1f6472980262e740e282bf0bcf2f042a685d38d5e1a7c26f454d802615345ce45bf80262e745b2854d82d22f946058ab70a990fb6353861f0b3a0bac39b41c5817e004c5ce803b0c4e1abc31485ab0b5a16c434f83ed009a04040e281c30f862f942e98c93013205cc0b880a318f20c6c544811909be08647a88ca305e216b434f8c4b0b9a3bec65a43ed80262e745e08be5029602fc0098b9d007618a435883ed02ca059c0de81bf18f20cb4649831b022a23bc5a443ed817e004c5ce86290d62302c2df817118f20cb41f68fac8bbb012c6de43ed80262e7401d85ad01c2037c0698ca718c62dcc1f6804b038e12046518dff19263e9465a831b1896173454445bf98162cec06c8fac8a9b04dc07f8013173a)) (q (ReplayFast.packedGroup 6 0x185c02586c5093a048c39a8316893b03d40f3861088d702fc20785ad08c62dfc01f8461075703d430f86170cf639ec096c5ad0096013c5bb8b8b16ce17344ad410d893e00840f385fe817f118c05f82e1016b1044394861709a6135c333862708ba03b40a8803f0d4e187c05a85850e6a2fbc026804b0ba62e1a05fc6af0b5616bc34f80bf07a20b8442c810d1dd502fe20982e08173059422e409d97162d1405f8b7c8113004c04e80890171048e353861f0d5e07bc0dc81bf195204b2044c013016202240868122825b14543ba41238b5a118c5bf846b0b7e02c435785ab0b5e1a7c09184e30ace15840b683d10eaa06e4096859a836f1a9c30f83a70e6d04b62d6846316fe1abc353851507da02c401f812d1691048e2d6846316fe11ac05a85be8203334c2348cc6816b1abc30b85ab0b5e10441e8862709a6117435885530246041c0768151007e1a9c30f85b1085600b403680b5020207bc76286ac820305440df85951fb502d62d585ad0b32167c29381e70c021ecc34040898026113c0808b650d5e113c34f84e30112103c23181510b5a2dfc35380b50ada174c28b904f0a6502d6357844f0d3e138c044846308a216b45bf80b5036e060403685ab0b620eac10b835b04290eae357869f09c603d40a881ef009e1a9c358846112620eac0df82f68757010c5e7822519862eac67080d107f20eb218bc5ff004106de357869f09c6057630f861708c20ebc33d40b58d5e1a7c058803f0d4e1ac43558b548113103c07a8451089e01342d585af07a210dc2d6846316fe02c401f86270d5e1ac42a98b490246089400e876315c61e4c26280d10112118c09180b1009a2d2407c81510a66413c01081b7030a1bc405a82f517e632741ba815c85eb118c4a44225967e11bc5a641b7860607ba091c1b9104504060098451016200fc524801309ae16b42318b7f0202153435786a70a2a02c449e88328203135c2d68b7f0d5e1a9c28a844f0c3e189c2a985990b3602f60df8736817316b42318b7f181e11a460985ab0b5e103c1e8843708a22ca400e8767089e05ec573845116520344018840f007e16ac2d884d70232305c1fb80b9176613d482281390456147c10b86f717f20af411a8c22817304540588a2a813b02c4009803f017a027460784070172113c2288100817316ac2d7840707a210dc2d68b7f0162187c3138c1309263d4460b84010ede2f5204ec0130b5616bc04e840f08a20f4421b81b7167e0344044801d0ec62b8c05c8ec1030a03d41128bc30286048c0f783a5192908967838be6836f16ac2d7840f07a204d62d6812b894a2dfa080c0510d4e1abc35886ab0d3e2d2408a84e3130e2d5204ec0b10026187c31386af0b5616b42d7869f013a104c1e8810116fe043409584928203004c04e80b10c4e187c24885ab0b5e104c1e886290d6216c434f89e3021a32043428b9f22c205ac3cd8c311c0e31ec19689da813b02c408681010162187c31386af0c521ac42d585ad036e12446638b9f013a05b43338437015a05ac3cd855317ce31ec1968225026a2b84544833d13e9089656f89f3067a29f209ac0330806035c02185e3093a1df43ff8135027a2b8c5e18cbb1d5206140d188231985027605881b7173e189c30f84910202035c021803f0b5616bc59f808914660f44333806f0106104465d813d0eaa05bc5a48be714ca03e42b48ed312221e0412e8769013906de30f86270d5e16ac2d685af0d3e2dfc203849307a204ae7a88eea820302c430f86270d5e16ac2d685af0d3e32dc5bf840710ce124c1e88f510a1e10dc5e2810d174638cc76c8b430f021da400e40bd8162004c0958225036e02f4080810d82ca05a43424101836e02f431383d30c3e02c424885ad1746040464b810d1236313c1498a22821b0bc45e281a71d9d0406313861f016212442d685b1020204347a0891b0b5a24d4079803f0a761044357869f09c605b43788e96821b187c30b867c8203187c30b83a70cf902f635785ab0b5e1a7c207844f01ea0f4421b80bd003a3b043b1818515c63b0c080810d09c605440f782f502471a9c30f8122821b02f42d585af081e0f4421b801d0ec62b8c7618ec10d4e187c086812386ca0de4091410d8292135c0808451016200fc17a811502322d24036810c85eb0ebc1d28c5e821b1a9c34f8705062d040605e85ab0b5e103c1e88437003a1d8c5718ec31d82061474c80d10062010c05885ad0b620a3c146810120d2182a080c45101ea113c1fc82370eae04cc080810903de0eac0c0410188a200fc086804d169204045ca82f517350436228803f021a135c08a8b49009e314c09c8bb8821b16b42d89069172902f62288b51017a043459843ad826a4502086c0d5081e114401f8b27021a2c940cd8fbd0ee61dfc3c583ac821b2c9c04680d501ea3a7c0a18e0d04862cbc596828d03e202e411087b50eed02f62288b51081e00fc593808d054a02f402c80b70ee61dfc3c583ad164a013429d40bd88a2113c5a580f5007e02f45208b2f0b9a0a4c59b83a714160e9c59382a5011a02c435386af0d621aac2d6869f164a04345a681bf111a39c40a48b54821b14dc27d8796817b1144058803f164e0a9404680bd0ee61dfc3c583ad164a01345a480f90202043459142a581ea06840cd8b37153e2c920dbc3d3036e034406a82a508a2) (ReplayFast.packedGroup 6 0xe4c1768be0813b004c26c844f011210ac04e8f78800b004c050844f075602242d6800501c2037c7bc8c6708aa290448d8ac0800b0284009844f119612741d58005024a022409f828909860a9c1ef875700ca3a644038ff7089e128c5f444c3811204fc00985ad09b211542618b9f0f462b9c3ad851b07ae249a1efc125011204fc1538065100e0f7a261c4630026113c04484d917462e7c2348b53200e031a144c0a10026113c46583ab024a022409f803300ca201c251828887bf004c22784a316850b9631c809e854f00cc01a8031054e2c8a092c50f05e23d6a002c089027e004c2278005024a0a2424d880315ce4032144c089027e004c2278cb700922fa423584d917450496009844f01121ac42d585b10d3e038406f842b1ef232dc633828908aa3a340bb8ba3186a0b9463f82d71495001609f851b101a1fac00280e101be32dc63383df14822112002c51b102604940028cb68757004c1d580a0893b022409f80130142113c2d585ad0b5e334c070849d16fe101c433846307a213ac21b8124893b331c0248089002602842278cd301c204fc46584d9175a00cc3ab87c51f822fda235c0fd140d0eae2d585af080e1f8a153cf7716590a8e726881320190a2627584f509de2f1466781c3057d08ce0c483aa838b013426141258802126c744851a8163062480840a18112004c01f86af0b5616bc34f80b108260f442718ccb022e10dc7aa80a108a202ac2628125057a3824026804b0082013c37b85d3085607146648c3719762df462983f5006a11a441341c590ba2fa465b81c51789028605886af199602847aa80130826185c2d585af07a2189c22e8677184e18a4141823312aa235c10088a0814302c400984130c2e16ac2d783d10c4e1174050804d04670a2418340a1802600fc05884130b5616bc1e886af0d3e138c08b8ccb1eaa185c313845d04660a8c04486770c16127421b85ad1eb2174c433846b186e0984050876b0f920a9a119c233045e4344612446b9eb6147c1308bb708d630c228fcf5b10760fdc5e18f6917cd0a8e04480b10026104c30b85ab0b5e0f44313845d0cee182c3578ccb1eaa127434f84e3022e16b45a38b31165a04fc11982a31eb22c944338045167e11ae1fb851e854719dc5988f55165a08cc044813f0c1601342358b1f13de1c6c59a839904be07843e382a288d7004c07580b984963952058c089002600fc357869f05c2103c22884e3022e02e402680b1019e037c06c8085048e2cc2058c013007e0b8422886af0d3e103c2718115017202c42d785b1009a00b404385ab07a210dc04485ad08d6017c09f8b7d168e3ddc17880bf013e30dc62987590ece07c484a446b85c21abc34f84e3022e045405c8ccb0b5e004c01f804d0b56103c1e884370d5e1a7c271845101121a9c2d68b4901d602fc04285e30456148c23582be8a4716ac0c285231c3e1274804804917ce232459f45239eee1274287900888d7411c28840b180260b84357869f09c6045401f80b9009a11440588b488173004c170840f0d5e1a7c2718ccb0b5616bc1e88451007e18a42d880b9016211ac10c88e10dd63af2235c08901a616b4009840f1eb2219c2f185d31eb6114424e846b16a22d1c5928b3f165a13d411a8f3688d7004c228849d0112034c2d585af081e0f4421b801d0ece11ac3ad40b985c21abc34f84e3022a045c66580890026114420785ad1eb2219c2f180b9007e16ac2df852311c22d222dfc08901b200c42d68013081e3d644338f5b0b5616bc1e8843708a200fc2d8804b01d600b40428087045616fa05ccb47164a2cfc27a8b27030e02e2305c0df01b22cc22dfc5d30b7d178e4558cbb080a331a2e9c13f026e2f222dfce4d0eae1e9474c81d9013e2c940c38b268a4712747ad8b8b16fa2d8c58f8b5716ee101409f823501b2147e27a8f368a1f01240238c4c898b020c0368124893b00d40188b2c88d708ac4218930885703847cb43ab88d222520aec61f0c4e3b7c06281c7091904ce66d8f9d198d049601f86af0b56185c2d7869f07a2138c21581150f85048e5e983f9178502e607f8a16813b023c07280c51dbe012c2d785b1007e00b430f86270d5e1ac42d583d1080e12340e1810681130224009809d16be02e4228844f0246135c0bd412381720494207844f01d6012c357869f08c2138c086c24b1c2d02e602586270b56185c2d782e108261ca405c83d116c214c4269845d01ca1b1205cc5ab0b5e104c1e884370e521bdc5b08c130096187c30b8c17080219fc07488df0d8a11540998b290a46037474540b5925a1f0a04ec013007e16b404e8411016a02e4086852710ce0eaa086c0b901ea10440a89051021a05740f7410d96c2043205fc47f16fd02e617080b589a6135c33384110c3e189c30b85ad08c21ca405a845d0a4e03b44338491091a023c0de80c4813b004c05f86af0b56185c2d7869f013a104c1e88b610172113c07a84e302920c1c25289330d8902e620980b8813b027417040b98c4e1abc2d586170b5e1a7c1e88eeb0ace02e204ec013081e00fc30f8617013902fe01f861f0c2e02fc207846b0246027604e804b0a7619ea091c0bf0d5e113c34f846b09c616b42318b7f02462ddc2d6883307da256c1eb893c8247103c07a84630b5616bc1e886af089e1a7c271814916c216b45bf86a70c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x46c08380f90012033c02f8f5d0a9a091c00a405f8012017402d878f0f121e3440887af0f2a1f943cf805f00c6330c6188c7b0a6e07c40ed8161066a0ccc1014063800a0ecc1ec83db09f619dc670405f800a2fcc7eb8be6803b0e4c0ed4013819e2fc40c380c90236016402e800508c6120423f8725197e04841d9800b8f1a1f941ec400981be038435786b1140a182c633804b011e00e43e180090236002c6358173020d002e06f8a050c16038463380090016012c01c808f0f8603e402c8bdd0026118c240847f18de319429b84fb0b060482009c60b140a033c76e400b830a064c063848118dd00260258039011e1f0c00283bf0d5e1a7c4ec8bbb02123d4c5ee8c6f031a3f043e287a103b6139c0e981770736316a002c089001604ec01980090026001426984d70cce10dc00e84510c16018c050809d0f421e8c02f8b3106962cfa04ec0890026001426b84d3003a1144004860b001604ec333843703c202743e2805f1db22cc4592839505da2cda04ec089001604ec009801d08a2002430581d903c208f41cf809c81430074009800509a6135c09a8666813b018c044800900260074228860b001604ec019800503a616b4621889107f231947a880bf0c1e31ba031c0890026001426b84d3003a1144004860b001604ec333843708c22d44639805f0f4240d202fce990f8a0b9200ec00913c1002e00980050b5a002c4338527060e004c00285ad0016134c26b8b7f0012199c30f861721a5002e009800509a6135c3338437011200245cb80df173e002c5d183f50946201c3d386170c4e117400e81db171e06240c58b5317360394047815c803b004c00284d7011200241cf8b968017004c00284d708a2022426981d302f50026009800509a6135c3338411007e189c30b800908ba03dc33b800b175a00741188fdd1729007604480090026001426b800b1646036401884110c2e134c333862708ba19dc5d680f7086e00fc3808e7b16a601340208051003a2e345cf8767026e3b92005c013000a0024044800b01b2034c3808b1e8017004c002800b011204ec74c87a103c207640c2806309a6135c33384370eda20942ad85350aba1a9c30f805f0e821d1401081270eba1cd202fc013000a185c26984d70cce189c00484a508b9002e30b8013000a134c26b86670c4e002422e85ad01620284005812b167d002e05880a1013a022409d8013000a104430b84d309ae199c313800908ba19dc21b805f003a027c003800b140e08cc7f98123130e2f9a091c5ad024602fc5ab4233800a004c2d68233017e2f9a119cb771ea22e1a058c013000a185c26984d70cce189c004845d0cee10dc0448b5100be2fda050c049011204ec30b8013000a134c26b86670c4e002422e80f7086e104401f83f9013a0eb4503800b013e2c940268e7a813b185c009800509a6135c33386270012117407b8411007e08c404e8fdd165d027600980050c2e134c26b86670c4e002422e8677086e0224707825d0556290449840638026001430b84d309ae199c313800908ba19dc21b808917522d2c66f80630276036465f804907f2027404f8e0f001609745208a07055624c204ec013000a134c30b84d70cce189c004845d0cee337c0318cbf07f202245a580d9175204ec01987671d321dfc7e587a111223b640f082891799018e009800509a600245a5861709ae199c313845d086e10442d68b7f017e3d444c38463170633745e681a91d81017e06c8fc11c9e3fda004c01308a2001404480090e0210aa004c01308a2001426984d70cce10dc04481d300122e8c5c7805f16a60624031877915c6201c3cf81d900c2126c3b78469173d018e04481890026001426b85ad01623aa448b8b9e80bf004c3808004801303bc0098089007e0024025808f0f8603e477f8e1c801303bc0098451000a104401f8e7b011204ec02680510012017c07d8e1d13be27a202fc013000a134c26b8667086e02245e18b57175e0fd41194009811210ac5bc8bc5031e4152002c0130142278c2d685b1000a08ac0048cdb046208a462940098012001400980a1089e232c04485ab0b6216bc04e8237046a017c22a83d1080e085417582f105463d0c74682df1776317c6328f9b09ea018a151cb93185a2edc61880fb03221eaa10ac5ab0b623dd4746893080bf001404e82310012022402f80050456210a02fc05f045616ac2d88b2f12622ee410a825d1ed22f6a02fc05f00b608ac2d585b105e22e5459789311e860854169825d1eea3b5c3d081e105130bc44988273188a0e4c1768c48813b0024002805f00b608ac04485ab0b622eb404e8f43042a0b4c16f825d191e0a245a88ed70f4207841c98ca105da2a2a144c009175a02240508005002602747a182df191e16ac2d885af08aa3a341e88c731eea101c1cc806305e204ca04ec05f00b6022449882eb05e232845e981911fb1002600984d90141001600980a109b200145d280891f1a0eac09280130142113c66480e1119611ac5f640058026028422788cb075612740448005086e02740048125027e0a9c15140098142004c22788cb0756001421b809d0b561364092849d011204fc2d681770ad229940048b8f17320a24001896511d625444ab833b0636178440782eb17350a26092813f1e6e298c7b9839305da2e6a004c13f08d600241d68bdf175e) (q (ReplayFast.packedGroup 6 0x102c272400b964a1a9c35783d300222c8c07d80130ada145c00584fb164e067c4df400b89f615b400283b307a6002459486a70c3e1abc358869f030a002c1128b1f03761cf40aa82f50041004e008800916522d3400e8b1f037a02245a180e31662004c00283bf0d5e1a7c0a884e48027002459480cf002502265a680091652007458f81bd019e3f9a00ec011164600141d98b2500ba035c06a8b43166219dc5a8801d011202742db8b2d04e6060204ec00507861fa43c28ed88113002459480d7168603545988b2300b205bc5938b35054a39d416982d71f062cb200ec0d716860354598867716a200245948b2301f600141d9805900ba0efc357869f09f2139c2ab8b27054a023476c8ee90ef61e043c987e702be0f0c2da844880232c9402e805b019e00141df86270076004427584fb09ea2d345a3801d163e035c06a8b4316621054283867701421bdc5a884d5165e17347d4846307b620fc2f2401d89d600245948149019e189c3578089037a2d0c0b481ef01c6154c59881b70b39004600283b3164a00445a18b2701fe00745a68467033e002a00ec0d7163e038c59880091652052406781bd00270ebc0f7401180122ca401d800507662c9402c805d00222c7c06a8b310cee2d4459380ff054a04843c687910fca20541ee85cd165e013c11d8b491f92146c5a3401180122ca400283b3164a033c59380ff0022002c2318169000a0efc31386af0c2e1a7c22f885309bd00465938185033e3f9c5a6400980ba033c00280d901a600240098f79163e19dc5208b51165e018c59f83b30b9a00445928b2701fe061c00e808907ba12547ae408980c62cfc00283bf0c4e13ec27a8b4d168e120420a84d51f51007600980d900222c9402e8f7901a62c7c0048a41165e19dc5a88063167e17345938187003a00141d9804b019e2c8c04484f5168e105473d4089a006210200ec0050b5616b401e808912e9004600980d90012034c58f8a41165e3de433b8b5100c62cfc2e6804b000a1a9c35786290d6216ac2d68b27002200ec0a0801d166a0cb4544831b166e07047ea90470a222d34260818d04822744044c5b71659007600980d90012034c58f8a41165e3de433b8b5100c62cfc2e680050b5616b41398b2d0b6e00740e083a113a20754558401d964e1a9c30f86290d6216ac2d68b37065e062c54489d103861cf42f38a30802303640098b270012034c58f8a41165e3de433b8b5100c62cfc2e6804b019e00142d585ad003a09cc59685b7002225d404487c3166e062c09489d08023004c06c800901a62c7c5208b2f165a07c40028f790cee2d442db8b2301fa018c59f85cd0766014c02e80370b5616b404382ed166e062c008874b13a21fcc3cc81c307b60f740af856f169900760e981788027002407080cf000a0efc2d585b100723a34009842b0f6230d40478c7f17d200740e280891746325c16b83930316042a00ec0e100262f1400480050b6216ac7468c35013a16dc669842b009600e404787c3077e1ec463f80cf0d5e1ac45f48107030e02c4408879f017e007464b40bf8492023c01c86a70d5e16b42d780c502ba071c8008e09029a144a058c0130856012c01c808f0f8603e402c811e813b03842d880090b563a340098c3508562904627804b0072023c3e180f9000a0efc3d88c7f00b218a4358809d064e02c43d487ad0f0202fc5e281c5146a2e8a05fc059019e3c02058c1f100b6033c2d5869f040e081412e8345067202bc3278a92813b002412380e10b6216ac7468013186a10ac5208c4f03e2012c01c808f0f8603e402c805b019e1abc35880890746275c062815d178a041c12e8185038e385c1028ccf08161ea4664881109e60482009c5b1001216b47a080d3002602c45be809d16ee00140048677171616c42d58e8d16c616dc35385ad0d3e2d9c2e680bf0e0a2c5205fc6770df62e2a058c0d3002602745bb8005001219dc5c585b10b563a345b185b70072033c2d6841501422d9c2e689771cf502860278e7a8017016402e800a813b00240678051053e102400a847d013a033c0048005053e102400a847d01420efc357869f130e05cc27240a180a200141df86af0d3e02744c384de813b00e435386af1cf6144a031c47f0029017e00283bf0f8217344b04013811e033c00980c8802b16b42d789c08027004c0258039011e1f0c07c80090cee16c42d58e8d019e1a9c30f8463090211fc00a805f17a6022439e87311941017e2d880090b563a34047801308c6120423f80cf00be290400286a70c3e18a435885ad17b62f645d78be707b607c404485cd0fe21cf41978be115121ed401083750441017e2d880090b563a3433b808f009600e43e180f90026118c240847f002a1ac434f86a70d5e055452080cf00c6022402f80c4811307040624063800a1abc35885ab0b5a041c5db896302e616dc7b58afe80bf023c02580390f8612040e9812903990056358869f0d4e1abc0aa80091482014c0678005006e18a42d585ad18ae30f45f98bcf198633840f88eff076616dc2e683db13a22bfc3f681c10e920cbc0ad8a908027004c0c281870326031c2408bf280270024047804b00721f0c35786b10236041c0b885b10b563a3407c81730026290402c805d019e00140648463090211fc00a8c57189a0ecc27d800b8016048200ac6af0d62) (ReplayFast.packedGroup 6 0x1cc03888972172019c6ed864706c607bc3df40d58b4a0bac2d1405b857611dc42b403da10a00f201dc56900b600ea02ec6c11c01016e3218569124500ee366803a807b25bc00cc01900b600f43a18953117e049c3218f2721e20d841a988d5113e0d74476403d807a006600c8966807b407c483403986c23c9a00cc0190e32017418687f6803303e406a8019024622fa00cc719007200f4323806700320d5c3dd412391aa227c32e870b049a254c08fc3450c76169c10081231bce04ac6d6886b0896047c417412b887211142f7861282470d1431d882d106a20a440f87bd10d209ac21e8dac823f10ec135411b8cc2151207cc0f90e32019c322891e80331cfc00c410f86ea32b200cc7190031042e35e8682820f1b9407ec5eb0e0903e638c805c81cb15c434140d7808a304203bc24f066a0c7201dc073007600fc03b84e11e1e139a06ac03d007e1b4432085c881a3169c63040bf84c6360a05ac63b183902c60d1819b1a810286689819f19f502766af8e5f1a790256363870480c71bd436a82c11f550176093873f12cd016e3658648805700ac322802b1aaa190402d80951aae011c6a28063005619045bd8d4300ba33942208899124a09842db8d490ce6356a04ac0471a8a018c015864116f6350c02e8ce51aaa102433a8671226e35246ad8d5304c216dc45140638c8e00aa02ec02b0c8e018c6a68d550086340c76f847f1aae03947c4818508c600ac30e80471a8a3abc21b80951a8206ec0f38d511a720cac8a6831b1a920174449409580aa015c44a40639aaa010c6818edf08fe355c0728f89030a118c015805500ae09f4757816b086e22546a0405d8056010c68180471a8a097412f82631a8633945bd864b1d5d016e6a98059880e44da015c05d0086340c02c80eb01d201ec03e80471a8a35545e88bcf090a00ac11485d700b501760218d0300b203a4075807b008e35146aa862503f208a402dc5d50cf901660238d451aaa2f440218d0300b2016c2ea86c880b735540238d4517a2010c6818059179e12140fc848908fe08a411d823f0cf901660648027004a025404b8e1521220fa2010c015143e0da450c401586ee0dc4509400f830e04dc7fe400b801200141df86af0d3e002c0078bb302da0594273401388fa0052007c00b0012033c00283bf0c4e18a435885ab0c2e16c434f801302ca05cc0b88bd518361cb4601832d00423a340078c1308ae035c21f8b5f10a229dc564831b0f6e02fc603400f8012002c00981650b6216ac0108e8d17aa05c460186170d3e05cc3968c1b000a0efc33b87b7001e2d7c4ea808d00b21c842d585ad0b622c5c7a0882a80b3002402c829f002a11f42758ecb183d003e2d885ab1d1a00141df81650cee1edc358862902e20cb460186170d3e05cc39685ad1482003c031882b02262a2452e833b162d00860058013001205945ff80d516be045400740138022002c01c800900b2033c00283bf0d5e1ac42d585b1020e003c0098b9116be03ec06b80d518262ffc20a8e8d0cee02845fc87b717fa00740bb8c0305ae043c3c18206803b00141df86af0d3e139a009c6af001600141df869f02da139a008c005077e1abc34f84e4801f00e42d885af0bb9002e0048005077e1abc34f800b01b6004400788db17fd003e52080210cee004400e829f0012016402e805b019e0014009809d182e2ff44158c0f076613d41ee90050fe2003c7d7409d8cee1a9c3588617029e0ebc74b8b451cb60bdc878838d062d004e00580d10012033c35386b11766004c5ab4089874e39c200ec6a70d5e007428a4075875e39c2008c0110043002c06e80db18ce03445bc8a410012304c06786a70d62004e1d7872b05ed00460678005077e189c20a80110026214c2b38fa880270014009800b01b603445b4806318ca0ecc5dd805d08c6120463784fb07b23edc3f684450f8a31ac76c84d5172d004e0088415001603440678677002601440318b8b02a2033c00285ab048e39ec01e8b630b6e3a52009c021148219dc0098b8b16ee17345b34021948219dc20a81510b5a004c5c5895b000a16ac2d68e7b139625d42db8b62802705441d78f8f03dd004620a800b01b6034400480cf000a0efc2d585ad16be2ffc02580630cee29044158e7b007a1edc4ba400b80162cfc0048b290022004c7a881bd163e035c5a1829f003b10247ac4013802206140058b3f00a22c940048b29019e0014353861f0c4e1abc2d685b10b5e007427585130026102c59183e910821e3c3d78089163e124c06a8b310cee2d4401086f1074e3d0403a803d165e2cb4821825d056d00865a686a70c3e0082044cb4d00122ca4353861f037600865068b36803b1a9c30f86270d621aac2d685af0d3e0a7c1f783bb0926020c4218f8e802716b40058b3f0b5e1a9c357851308160fa40088051007618a408a80b48023002c59f8051164a00245948059000a0efc35785ad0b5e1a7c008803b02d22d2c59384df022a3d4420587c3169a0fac0438537033e4492008c00b167e16b42d78011169a004c14f801d07dd004e0058b3f00222d345918013164900762438b4301ae2c7a009c4eb01f6016476c877b1022048459380cf03362c7c24380ca8023002c59f8b2500b200442758b2301f63b643bd88110242067c5934011800a0efc35386af0d621aac2d6869f0776))) (q (q (ReplayFast.packedGroup 6 0xd42db83ff078908ee027823b010902be7e380ae898712442618195032233e2277ca9b0ab22a92163c3f51ba507ce02782c7005a07cc65e40b7931a02da271c6f70245087e0a180e7043d134e322855e88e311c452d44cf88161434265c1470a65089615d83390449131e20f907e898b343c6ae819b1a75130e69a8d5f031e3422248c4910342062c0ce8cfa892302740c4818719fd02c605080b1030e063468140a1892202c405044919a0a34c40d48d62817b02f439a43c7878e00b2069c0d31a3912160a780f5036d0f7602583dc84f7189c30f849084df09bc13d84848253008c09480c48003011480e80b700021d32086c051081a0432260c0f1081e3fea24ec13f1569040e0818f2481f713d407d8ecc892b12ec83240b1831202c223ec47d13f5121e5128571144d097e12f89cf15e215cc57e447f8bbe04d223ec57113f111c6529857114a1097e12f8ae51385097e2bc90de817f3cbc05f825f04ca33aa05fc0bf19cd11ae13285b713f90446373811084fb2c1c13e8a0288cf28744f341d39a72063c68641bb8376074c889445d886610d4016431d85760ccc18e41b1886606c21a3c6b50523137c1df800483e30e242d140fd83e219fa072c56901ca2c4c2ab8569099e039422e80fd151e0cdc1a388651bfa435c52d822785fa11ca07ec0e50ac22bf4233845d052203f407285610ad22b3c25c86a90966159c2ab8973158e2a3c557863b05f2296c35f833b05761a0c30187230ada15cc50e836510d2273c180905b03ce2c3433481cf0186030417282ff044e39dc042840d0bb5119e07285691625117614880e5099e159c2b485610aae2c4c4b98ac715fa0e7c72c9063155e273c856875110da0d1c1a0834314b6115682c8a02868f2c4c1568b07062a4332148c0e509722bc207ec0e509722bc436d81270dc2039426586a90d4203f458640e585220d1c25c81270e8203941818aa081cb0d1c093856105221d040728303154903961488567068e049c3a080e506062a6a072c5710522158425984cf099615a45678455068e049c35086a90e821c1422e86bf0dbe177c31d80e516ba0cc419d881d103605642338315150e25541cd44679866034222ec303148911561a3803e85230d1c2b08569159e132c25c86a909661a842b38290889f0aec06842918aae049c5778afb158a114420f844f103a1d4441e87050bbe21ec59c85eb12f62c1458586370caa058c2e8875f052228b21a3c5610ad22b3c26784b90d6612cc35085670aae1b5c39f8aef08a23b1c57d8ac5089e107c3a8887b08ba2b6c32d874f06ca11545008347151a111c516445d90f6107c4b58ec70dae1a84332846709563d14399836508d6280422ac63f08ba11545858b050bd237ea235c64721ce0abc33d81eb036d119e8308a010c7e11745858f1d160a3d1422ac5a708a911762d4865508ab1d7c1268a2c88a315c457d444f95f6291c56240d98a4e049a007c0d9001d06fe123824304fd02260df8088889303fc2798120888f0dd4730443d8d2e0c7a1f1c5d907c5058e32a8162887715b43778ba08873242c7c59078847308e4824442b89563d5a213c091015d10262128f2d01d2219c24843ef8e1a44f21f4c1ed03d60f6a1efc5f30cf10b76302853e847f0d3411f426b8d7e039206dc2dd0a0609aa045c0db045e21dc04541c58dc20f5c32b856f084612d427e8470803300640e243dd803213021edc0190b0906c600c81b0870b00641c243d9803216ea184c01906110f4e00c8dc487a300642e143c3803219321ddc0191bdd0eb600c86508757006426342c780320b1a1d3c01918f90e8600c8548873f006464c439b803232121ccc0190bf10e4e00c8b5486c300645a442a980320aa21a9c01911ed0d2e00c853a862f00646ee43138032218a183c0191cf10bd600c8e2c85d7006421342e5803238ea16fc0190f8500b600c802c810b006404242d980320c4a11fca65047d0ab635e8980854f006420a8e6c83bf10040ef400f81fe003a08fc709023d00f615d803c843b0cec10e42a58e12150a151c6df0559099e1b98266835f0dcc0d7429f8da21402144c70d228d00561bc801484fb0ce434842738c7a1b3a131c04d13dd09262129154840f0ce41034241829e01d211fc6d515d108d636a8f1683b312e40ec402b808a00aa119c37321e508c635d883083bb1c340ee42298e1a4542112c6c113d908861bc9118840f1b047b04205806e3142101c56320b907e600c841904922412053c019079e12fc71d8427014e117a0f8c6150c3612420ecc051009a149c373851483ab06540c88d0283a7202c45684a50c8a109433285af0b5a001480083bf09223bf47968f888377006440588ad0492129433284251216123456b80e9081a382435786a7057a14b40a2851282c30b040b041b78032171a0b0c6f5183104860c3812082bf1bd42888515025e167a0aec5cf088e11c20adc57b0b0226f20a0c6c709c504d637386c70b7904ae10086c110d21f3416c41238bfe182207cc0351cb901ce00c8e7a80e3006473740678c8217cc2e2403b80320134352401980320be4483803b0e8a006401fc2fd024d00f635f833b2229006646a803d120e006401d874512bd00ee01d8966803300f401d8019007e0c540388989118e25e448985a300ce191c452835d071223c2038c03d0076) (ReplayFast.packedGroup 6 0x16640c28e3d07020ec424181c302fe118c1c882f90a7a17446dc8d7901a604fc046448382fe05f42ce83810b32072475784df09a502366b48d1f011a35e2234c0cd0626183c2ce444d945e1cfc5164313819a0e9c2278391062605fc38a854d1e1a3fa45b781850ba2186c311844d1d5e109c6dc8d791b6a347c03e81df090611a46d94313862618442d0444f819a0dec22742d9824e199416c9060889f15342b6858d0b321844066817d022e37dc0848303024e150c29184d309be113a2a1c5d10eca151430482bb0dae1aec16d87cb10e2111c2a14611819a183e1c090e68b1b15342c680cd070205fc0be8fe916de045422e84350c1e41cc1d8460f85963fa4317838102fe0ec413a8edf03f60bc40e4460b95f60a8c577460994b217fe5298559149517462ff85d1068a386a2ffca59147a0cf44ee45d194020ce454645c99352273419d89a280072e9c06f902e80034074000874d0ee6000c753453d81e212a414844f79ac606746a044df822e0f2c183444f89a602e42cf41dd8cea0abc0ee442d895212ac70b43f980b242dc43343c786ea23f2129c65309f6390c22f825704a60f1a0dfc2af0c8e1eec14281bf04a6085a1d5c3f91b9d0bfe31e842c85b312a425582d885230c0417f808484433c647a6867c819b03340a0c69f0d5e0a42066cfb901990346387844e819b034417a80cd01a205fc5b78fe90c36188c21a844d20e619fa066c0d1019a0eac12984f70281033606680d10b1a050606680d10282048a066c0cd1fa60342066c5d10b92033430485d1044223440bf84df02f908862b68a01049e2c4c1b58aef0dbe27341c78a2d0c1635dc32e8447031214f443c40cd8c12174406885ff0756009412984f7071e03343078a8f14f626a41108a148c1f183c4e7836b159a36aa307c3691a35182e5778a8d1626273451686df0a2a42d2189c665085e191c18945d181a23f4c068856d0ba2182c4d7858d153a27ac5578a6f15423c345228b2104d1182e4f58a6f155e048c1bb860b1e120b72305caa10dbe39ac43e8e67143517462ff80d10b1a2abc55685d10c071cfc09345ff8c8e03442d0842f0cca0c4a2e8c14101a1153e1ed870489bf0afc1c78f8b0139130625d854d0a9d050625d81410e2a045c0bf8fe90152188c32386c707b6137c260867d16b23b5417781c889ef1c5471a42dd85fa29120eec0f1084d034606881230d8e0e6c71b40d19bee18240688c8703ba17243048c8703ba36e46bc8123072e36a41768d4b0ba21d042ff8af114b612d427b82bb0d7e180a0eecacf15422a945378aaf155a291447a86df096a0aec35f884b03ba1d4416e872281a3182409180d10c1617262e48a8e8c17182c589836b0ba305fc0be809b14b21b1c08b860f158a184450085d1049e43dc31f87d9160a112c72580668c2302a41ed86e90e09183e0568f13140243dc582460b8e82296c3b28f131d02432487b90c7140503465678aa1154a29bc5578aad148a0f1425a86df05763c4c74080d10fae043c50d46099bee17ba302c451162517fe3a08afc8bf33ce454745ef8bde17a4537833b148917be5468a5906662ab22f4c337068228f22f3cd13034e35022f2c0eb227d00d60028035040a30c22f1c665094a450a2eec61f0c2e1ca433c45db8e8a27322a2c54514e91766331905e8baf35646948d708bab2bec0ab89cc8ba329647848a008b9f106420a867c892f199424b43f3800a0ffc1f98cc68b931d0454645c78096014424745c592e6170e3a089088b7f0dac1b789988b7b186c311867e8b771d0455245b986ee29c22dac66520ee12322cfc64521a916161b391388b0710ac30d87d28af70ab431a828910d514566f58446885b18d44fe41d3809614520c9c1511ce102c60d18d10814302c405081d3032610b2090c0ff024100860108c2117ae06946044575845602122afc25d06c511d62bb8474885719942154449827e1122090c1370241056e2ba815a835f15dc0d7429f8e2a0a7a27ec4fd0abd13be38184ee8ac719948614071882a01c202dc33b00b5057632b815c825b01440964021804206340cc8be28043327c0c58bf4802b008400a837306da29ca2afc6270c3e124a2adc593091d15362ce85a1085e3fa223ec47d140515263688f0a8887110c6eb8cf708823732279caeb1d5a2c1a221c44319e610fc67a4443888611146e5420f841e13ca22ec45d1fd1151654185591519144e2a28513031a064c69b45459ac234fc0cf8d80863f1c7439085b9105a37f418f429793360a5a2a1ca2d144e1564510418386ae060a29fc9a5131e0cf44d0453b8d3e1ac435783928a5b27545304523815607940bf451f93d60d14522451b924225ac2ac8946846712d4119451781de01ca063c0c702f5091609b8bcc83ef09140fb451581d201ca289cd71030e3562288c4bb1b81140e6cf8d750326351a22bc6170c4e115a280c6170c4e117a041c0831de513f67a8827a850f185c314828689f7186c67744f98c2a438a27ac24f18e113ce3688f028987213c19f8aac8923264419d8994806700cc09d8d2c877b00b417283bc84f305ec13c817c816f26cc05b89c2813b130c04e40b78ab22732046c08d016d10b60cb8cf887d7123c21683ea81a70384069409d813a124468281a71a6106460c38191032635b2277c1531f9d0f162778aac806b)) (q (ReplayFast.packedGroup 6 0x72c02f826108a605e202fc05f0116143c123815304c2105407b80af03a5017e04587030c3e0e84045850f048e054c0e58f83050e03bc1c286b10c2e218407c869f0e4e1c0c2d585ad0a5e145c11d890d121e15f402f8c8e81f3143c123808b0e06187c30b839101f23c7c33c40f98116143c38181cb1f06185c34f8727048e054c00283bf0d6216ac143886101520e1409283f301f22e4460187b7040a2fe207cc009073a0e5c5cc8c29191e2f7c3c3813b01f20bb43d28ee11779081674d82d714bd00d600580050b5a16bc29382051b86331c7ad8034848b258c4ad41d382f2072e00283bf062617242e9850f01160c4c2d685af0a4e370c19886270b56185c49181cb082a03dc258807103a6125c2b68b650215072e18986171246143c2e481710116149c30f8b650a5e074c27e82630a5a091405b81cb21761662122cc1b048a17522edc415000a0efc3138fa90bca01a44f745d382e214022e4c3130039143e045861f0c2e1c0c33d4361830a34b2189c08b0e060cc431385ab04c2149c2b485670ac2257403880f7227e13cc2b6810b927a25ac4aa894702162482130c08b02971c0c17041139482143a045c141002205cc2e980111eee0a1c31486b1065a0c4c0a586a70c2e1a7c38287270cee08f404585d1022609844b588ef066e0c344844261836e03ac1b0408b800a00dc6418bdf027e2cd46148c5b188a0ff4130804701150c4e35585c9062517560028c1b199a2fc45a58bcd0882426a2bac287000a16ac2ba45c9800a0efc31386170b92116c0088f770ba60a1c2ea8c1317f22ca4601844104ca27c22eac5c90ba618a4358832d0c2e1a7c39380111eee0a1c00283bf0dee04642e88c8310b6217463f45d382ea00422e4c0110d5605cc189438b8b360e2c2cc45c1938a119a021c043000a00dc3a68ae300023a422c6c005077e300c42d8b3511922f7a116cbf9045a2ff209fcc03027e320a2bec8e511a60cec48a41398ba604e21fdc00507f60ff4664457b800a0efc2d585ad1836300c41587b70e422c5a2bacbf918062ca42358c228273305c09c8bb28abf313c1168c3484eb09d4790454d9fde21cc04e4543824e25542f0895a857b01bc03682bc8777198c2a14257a26a1662012c2b50c4a187418383250cf2103c6fd401b804a006c01182570775152e4d785db024d14f62b5853c8a8b34cc0c78d068a871a0477c867e8a7f19fc34086610c010c7e31a831e8827331420984e0858f100c20082c68a7b1b346238c5c850b09fc2e08284889b1134093453785121f62291c61d134d0ca633283290cfd145688681268a27440c31844f98716168a27bc24f0e1e36ba1efc64107bd13ce0258051092d13c671c867889db16a432c83ee89bf19a41f085f12131120e2f68482814f194c05344938b4e15ea248c38b0d5910f621e9082873f192c1cf40b58d7e02d21cfc3cf0da23cca1c3c3870592389c1cf86e9115d121e3a38f3082bb0f5c0ae42a385760a8a189c6a70625120e1f086f288d3072424081cc889311a4224447d855a2c1a234c4692196433a238c3750a2a211a1e3c74114dd0e661e783988527111c6f583c68397073c17681ca851f0a3c1498d8e88d329bc5908aae889f186c3118678889328bc5578367151d0fae2a5913483bb3e4477340c983ba03246bf43b981a6357c0d58d30806300c472687570f023a648468f8505a6157a1d0c2af22210e7e3638e37068f0b241cf832e868b0e842a943138d3e1ac435783468487090c109419d8626066c0ce8d02864b17dc2fa808483eb07d436943138342066a16cc2d9090640fa16cc665092640fc2f583ea8137026c29f42078092010c69341dd819213da0cdcd251ada066c6a841db98ee0ee47d34195804e402a0c4c18903160c920c4cd6d032a3432064c0c9032234e40cc8d34830f1bfc37e86b481ff13e481c40db8c3a189433e40d3833e069469e40cd8cde0772064c18b030e3542052c189030e33f204dc49106720d144d5400382823ee4001837b019902366928d51031e35fa001cdf7019a023400180c902fa077c052810902fe06141c88fd3159e17e446c847105761afc243809b1b7235e46438d6903b61e7c40884491a9607046d4837515e213c427687610f960b6a04dc5f9090e094446c84710d7e0aec04d80d308fa3abc31e80ff01b607f4100806709e503fe2fc88d9024e03fc29b910681ff11f42388467040e074427940d391b2119c05682d90ec9029604680031bee0292064c25f213a070a052cfd30625000e04680d31b76000c066817d02fe0e446b58d7b01fe06142278469014a02ac064444f9d5e077e1c081ce81ff04fc15f8d4d030e03fc7b281da81a7034c001c17f02fa02340568fd31bee000c6b58dbf1af6184415f80b7030e3532001c17f0152028c0be808d019a113c26f80c9019a02342278d8102fa137c0c28dd902fe02a4231813f04ba0e4408b82af03be368c6eb8003095215d226fc2bf0a261722227c08d1fa605fc0568611089d03261c080c9039d113e2a286090676175422785c8890f121c5174483881a123a234c463094a077c6db431388e217e4234831285b31cfc16c446986761812227c7650a8a182415d83770676182a189caef15020cec52841c3959a2bc44e7857d15b902367dc808c81a737dc2e8408d862616740668469089e) (ReplayFast.packedGroup 6 0x27e000884c8133000435a408f8c8a3ca2045c61d0c4a19e2044c00105de0ec203dc29b0bb10196565857f136d01861b885b8808707cc16240138192004c1dc81911a6901060cc83b8806f00dc02081a5033206b46824041806e06246b181a11a2500de01b80410162357a020c18d032e342201bc1891afd00d61f5848e803b41e40ed4019868a3912009c18d01a5004613681f4801b129c204400b8dc213fa002c3f701f5000634f86170c4e00141df80110002002c00e800d02ce05943968b6508be146a006c011006a002c00e82bd00a2013c00283bf0b5616b462a8cbf19be17344bb8f770d19002e04c801101f200040a880350d4e187c30b84a10cf219ec20a8307024602f42fd400987fa110406e8ff51ff1000601a85ad0012013c02882bd000220ac4ad4001801200d42d585ad0a8600d400482bd00a20fcc026800b00d2013c020804b00de00440028037077e189c66f8bd31716022409b818f0002118c7d482152011000601a82bd009a2f4c0258b8b031e04dc027801119be01441f9800b0082001481b8b51042a0002004c011000a0efc004821105be045400e40098026010c00c80090022007408c8b650bbe02640028101088a2ca40308a651f2a0032030c5b10b5e004400e8115005a2d942ed89ef0902030c5938b4d031a3fc2021c0090bbe0b82009c5b10b5e004400c8009003a0454016811916ca177c0b880a314ca00362d885ab04321a7c00886170e5a17440218fc28013006404c8011000a16c42d7801d001a308c0048115023200b4043801316a2111404f87670eda3a643f088250f4201840048035024e15743a281e080c30014030813707822f4c1d983d5198d004e2d885af00f600b2006c0650132006401a85ab0b5a00341118c22801b004400e8005077e16b42d885af0012004c7c08cd3087e045408c802d010e01ec5a88ef5001a0ecc4008cc70936102c815407b8022185c34f817101461cb40968c8e803302640088035000a00dc1df8c1b001200740a680f919be0ffc03d843708ae140420a850701e213ac0428bf1045600645e68045026e3034090401989d60044002850b07aa006466e8cbf011e3edc2378b8280f700d404c8011003a044c2838415029a03e466f85b10b5e045408c802d026604e403d913f024a0c1c250808a824b3ddc0088005077e049209cc011000a0efc2d585b1042e0a9c092c68d024904ce00886170d3e05c4051872d191204b653285d08227026407c82e0820300d409385ab0b5a2afc2f08ac0815f134c76f409980220502044c04b00a209ec0088005077e115c01a82bd19a62e2c21f81011239004e01a861f0c2e148433f40118ad2004401a806b00de004c2998567006a01a4037808909622efc28a4089806a01bc2ee4013802200d415e8051009a16ac2d683ed127a150c09940118c2e1a7c00881750e4e1ac434f86af00261a9c008815502ea05cc0a5808909aa1a9c30f87350cee091c7bb842d050e17040964089802205a40ba8173011204647ca4089802600440ba8a6509aa04642e88c03027e0222008c14b002206dc0a54065806a0f9202fd1210245004e0a5801302d205b405782408027052c02f867700260fcc0898035000a00dc353861f048e01c4032839107520e8c3fe8737029e3ddc0b98575001227fc2168931013204e41b0854c8133189c314809880cb052c02f80f700ca053c7bb8173050e14220a7c14b00be0046038801080cb017c0a5817502ee01941af814e80cb00d4353861f029e0d6c03287370245053e52080350d4e1ac435590a505ee14ec24081c7178d017e0a5861f0c2e017c0b4814f0cf1017e30b869f03721c9c0a581b914ca0b8401a8005077e187c357852106a2103408981bd072241844ff82ab002205cc02f8d910ba1017e601800900bd06f601a8005077e1abc6c88f6c8373052c0ba81b785c2053e01a85210021052e4ae803507ca278204cc019208e026209dc24b1d5503e601a85ab0b5a088a045cbbf0245017e1fd8005077e216c09f805e81132f7c645818d0b19019612386a70d5e1ac4355869f05da275c1c9405f80be08b40f087a50fde128c2af405f800a00dc0328a63100e128c60940358112022c00283bf0c4e185c491803508be2d9428d803500be03e408c8f950b56022c47086290d620cb447780890c2e248c6448b4b1876300413288a681f3022400e4035806a02240b2801c811304ec07c846112ba159c01a80f9011601ac35386270d62214c2798089115d04ee0a580f9806a00141df86af0d3e236a045c035011603d430f8617029e06dc07c8415069619ea045c08b006a27840fc82e0825b322c00285ab19c22d342358c3c815f1a9c35580ae80bf00d402f8167003903e607c8b44824b18a42d58617050628244fe40f9806a121404540af837a06e429d408b93c200d434f80f30d4e053c2a7405f82de00d2021c005185216dc64740358396022c38180af00be3ddc0a98261082a08f430b869f0e4e143c12380f7070a15ec038803b01f204dc4988043086e00d207cc5ad0489010e045815304c2017c287824701ee1c0c20a823d00e2072c057803b07ba44fc2318f77048e054c1c286170d3e1c9c2bd83f31262002c5b2852d025a010c09b851b179902be02f84d50115017e0e5850f0b5616c4358805f197a3a340e9405f803a)))) (q (q (ReplayFast.packedGroup 6 0x7e03d892100d601a4036806f1d2a159c035801f079e0c540de8bcb02320e7c6c480ad0c5e3e9a03dc07b0365014601c81a100a2055404a81af0367448449541af8aaa00e424c856b12fe07142b28936812b06bc5df8094835f2aec2b5894082ab16cc01c8155035e076449e41af8aaa01a4036806f0c0206f4331893d177e32941d18e2b0961055601c849902aa155449981c512b5014624c8051125e15ac28a84a503b2046c4ad893b038a25120d0c973007210dc034806f0962448409b81d90b6614d4404856d021642146ed82fd0bdd04de28a896b024b42140de40fd8e2601a403686630b46019c7f083a3024a0ada059c6e316710256034803900de12c403dc6451ce625aa027c55517d6150c026c6e30129012e0f380b6807300e405981b900f64394028804b035e199489a80fd0c5e04dc026804f034239640d941a191060dbc72c8886809b01a4036804d176a0ada09bc8ef026e013c1ba836b1166068444141af927622dc1b7837906ea2404444804d11cd01ee01c90e500f505562b2892080f706e4059803902aa013e0e5804b00a224ec89a88cf085e253c2b2892f0c7618bc20d85c70ada1994384811b07be013c03d897d0cb21af40ec89450dc21a0c25a8b5d0662207440d882f10aa094415c832711f505560dc80b3126619942e3856d036e1d04028811b035e012c89a842f00a2046c0ec8155128d06ce1bc8371116502ce0dc8039016643940d987dd0b8606ce0d080b6816700e487285c50e32145487280510236071c4ad88c101661c24028804b12e622842c0837902c618f41268d211a4621e42329088826f0ddc1b988ce807301b403781b90366155401c83bb074606f200dc559003501ee2d385a912ed00e60d98555037200e41c1895b121223040df866307be255432b833721760bf405b88d701660d7415d88a100f604da0d9c1b9036625cc3a083031211071e83086250c8e071a0e5c7190a29071e74e82af06ae0a0418688e0837344844b54039807224ca0d7c04b00a244d420d85650cca24a447f85a90caa058c8308875116a0a9444d41558c760554481893f20c2058c45d889d10f2065e12684ec82ab2d7436f875110f61ccc0b1865d118900e60d781b9009601442e3866501fa44d42178039038e159408d8365032e156c4ad8973128e25ac49081551279071e02580510cca03f489a842f006a17cc2b285c70b220e8c484896b02160cdc0dfcddb11dd00e6034806d0a0a00e415b41b9926644840dc896b037b049c3a289088373012c0288665074603f20dbc72f0367448428a41af80a2012c2b6848f126506860f39104832f07642ce404d809601340f3837d0391064625c83c8831f1b5c238404f80a2013c49d89850cd236c20c4c56310ce159c26941758cba07a207cc0ed03dd02de89080b7139e27343a089af06063fba05bc9cd016e159c0ba89c70c6a42144d786ef0cc61c4c4ce80f9134602f409684bb2296454a07cc5670b4e03e44d48fb506ba1f644c990af13720a245b789c2816f27340ba89c70c6a03e44d49085135e0cdc38789b3133a0d9c128818913463ed401e87d90aae02dc2a5851101aa26e485489c883131af438980bd025a12ec4df89c308761a0a0bad085031103e607c834d1b4a0b0c82c8f051d7643d44e68189061a0dfc7f740f981f22e144e640f98fbe268c07c899321ba26bc0ba89c7031326bc38c888b0a961d041e989ce82eb1d14093899d0f72177c3a08135139e0e2487540f9911605d42b084bb078603e4363854a81f3222c07c8308830f05fc26d81788003191c00041778f9e0d4a0bac561074d05b62b382a904a503be077827482bf15cc1194133826605e20a2c145027d04de1b382970b0900fe06f81270b2616242ca803f0d8612e406c856918d2057c20383b50a7900fe2ca8137007e296c2c4859301be049c0b68557097203643638c6902be041c5bf416d9626049c557833315fa2b7418c8449145e00f4249863b160e3c4c563403f81be00fa09bc0df02570c0c09340dfa242037c09b85950ada04ac37b90ff024504ae36b86f70632174439f8a5908e2113206fc13701be164c2c485950e1e2b745898afd14b60aec19d84e302da2c34330911b07c62c1c2d381751406093c095820104e611dc19182250a721be434c417586ae41840df80ad1e8d05b60f38b130db205a43078a0282d3195c2d484230e1e18f412784f509ee2124432853904e504de37b8595026d037e37b85950d6e1aec06f8a59026f0be409140df8d721aec06f8c0514a9037e388812c81af15dc211865f016638fc128837302ae099c0d787d90fb613a406f8e250ff61e7425b829908ea1f440d9822f07ea04dc06b41658dce1b1c0adc4b901310326330851d1c5219ea020c419089e151a007cced1ad635340078d7a80270324020801280cb26ec03289bb02b615c42bc89b482c31904192867882ab30e40b1411f849a047a032c15b00c9053e1d183a9064d006e0ab8e048003000400d414b8002061a066c0010199050600085e2827f00047ef41038002040a09cc00104dd04ce0008426825b00040b04125800209da090c0011da9018e000806282270004236410180020f6207dc00104a903e600090fa81bb000456840d380021372061c001204502460008090817b000411a40b1800238da051c00110bd) (q (ReplayFast.packedGroup 6 0x66c108840b101600d2019c3f1024e076c7958483053209dc145823104fa0dd439f8da71aee361411e803704a603840ff803284630aec35d82db0f9637f489c8375160e280c1188b0c83370204814819b0172101c1e58035852200d20ecc3a3056a12a41d7803b08d103c62eb80f103b10776715913e8327064c0ee4169867a05a20e3c4b520f500861638021038e3752136c26d0a3e0912114c5231c72022a107c63d045100461a6801083d7326c19741b98d7e1af451f406980d2117a026c1eb03da08540dc820f009903ce07a80f30e061a020f4c1e90405095612a820a85472a6c5638741033109fe182822a80d701ac13d41a38dd2068a102d03304fe38846ef9111082e081214fc663074619fa0a9c41902a6013214cca5b0e7e08b214bc49f00bd0a4608c90a6851f163c2c48002851b0cdc0f44061a2420182145d12108990a1e8908fee8137448404d4031a24200c2141d121098509ee89085ee84ef44848804275a2420f12139d1210ec909be890845082bb44840ae426da2420cfa133d1211f8509968908af284c744845424261a24224e212dd121159d0956890894a84a744845824247a242262a122d121155909068908afa847b44844b4423ba2422592117d12111e508b68908a58844b4484585420ba2422c4a101d121151907e68908aee834b44845384199a2422b120c6d12115b5056e8908a2c80df44841b14037a242280200cc06f059e00641978433086a0b440164021880610141d54013804200dc00981851f160ba40ad4187830e06640d28d5c830f35dc0c68d6682b7061c0ad822e824700dc0c288730761024617c809122420bf40914091a10a0bec04885fb00ea1762048c20b017a0d6c11e86630e26191c048805083d3448450083351559031e06380a083b744842e8400d8c8a1994456800d03d106c629b8584832f18fc0cb41a3906e02120a3c147034500560ed801482b30b3c0ac832e8227158408982cd059606c20fbc75321721a8c3598136837f37b45f581bf040607da088c12f0221056e37a815a83c30dac86741a38dd204fa0cfc37702ae0a8a0cec6db096a18340f0415f8db61aec15d815e830302b41ab817f030207ac03a81150365025604a9072833704646c880e509c1053e11d822c807306740cd80391a1903c60cf81a31a0103be0a987031ffd03ae6348002804b177c112401b866e006a008c0990022148c0fc401182320b0c36a8cbd01d6053c1858025002103ae1618cbd01de05e204cd0dd069e026407840b38e2e028e07580a281331bbc16186d50e2e02cc04c40f181e2048a11ec11902f108ee1478d15051634620acc25b005903c6188830f058603c418180f7222e0cb2078c2c31bea0b8c078815903c630aa078c0f501e108d62cc838b0b4507e6161832c835b02dc09381ad21722aba0d6d1211d8d06ae0fc81ab035a069467c41d99a1606a469b4015802a07644d641df839e085a0a6c4d502990646322845a829b0534159819100da106422781df099a154a0efc2b5029a0acc0c8806d08320e1401a8235075e08ec842859903bd042e836810a846b053403684190566064415a838509aa08ec2278035046a3fa42cd423589aa08d411d82bf21f20c0c1d780a11fdd08ee294852500d908d61d1873a837f06fc14f4233824a049a0dfc429037e14c460a422f857e05e2065c7390b2e43a2051c0cb0cca028a116cd951b420a34692401b8c76107c00d41b3815a06ca06ec48b01b90856368821483b71cbc0ed41c787ee071a0e9c3af03a5064e1d781928367159c0d9422b8a5e14c4026408d83860232111c59d0433004c05b4217806e02da10ac3cd037237ea00fc0ad003d0596389816505ce168a108c41900e503c60788178840b03c4026419b833607e60fc81a3033e33fa0fccd09035234d20fac36d145d07ce1b984230aee055c71786930d0e1a3c34a882083d31294332864509e222b20f0c573229d076618c8015133e07620edc0150b7e076600a87071361074e0a18e7083971b54179813e838f10042028dd082db0ce4238401f803e05b20bbc01f02ed058600f8160804b007c01241c5803e12120dfc01f073106f600f83468373007c1924019803e0062001c01f000506de00f82908367007c12941b1803e11720d7c01f0779069e00f83d08343007c1f440b9803e02e2053c01f014d064600f82a680e3007c038415d803e265a0acc01f07b5055600f81b08203007c0804137803e0c22092c01f07a5042e00f901681fb007c1d64073803e01ca059c01f0735025600f82a8810b007c1a9407b803e0d2a037c01f062d01b600f830680d7007c17a4069803e0baa028c01f05c9013e00f8e16805b007c016404d803e021201cc1a71a71007e01c8303003d00e609b901f003f448400f85c312d5007e00f89730a32013c028804d0071013e3768190807315544ad85a9224225ac01c893d0dc2013c2b29029124202dc8568573103a206c0ac806901660492034c93d096a25ac386853512aa042c35e84c9066221540fe82b905aa37d446b404d8a32177c37d804d024d013e2aa895b0dc21264034806f096224cc211856f02ba177c027401f803e25cc028c03900d201bc0358051096101ae5b7894680a341bc4a3401f80a225cc01c801f224225ac092843700d201bc258806b00da202423c80fd1d29) (ReplayFast.packedGroup 6 0x4e2b380ad06ae01a40c18013022a168c1d181b280d3159c0f3818080270d5c3638567015a060c08b8115002614bc1e580ea8017159c0568653001637b41e78115041a01a2035c06b045901ee5018603006d01c633880a280db0c0c55485eb0192286a035c1d91489015e32980ad0ace0a1427d845e80ab1c5c0dd405386621584035404f8c761542024c04f00920c0c50d404f809213e40ad8741145d012686e811e808f4164615801103ca08a200cc037003227aa021c1851b3e351c28181a903de039c68b402782ae009a00dc369003501063328040803f109400f403b8bfe08b2019c35b008500be2b381be805b020410a402b86f205d2003c007040d009e2a083210c0e0d6200fc6450281004e1ab801e801f44242b08eef1fd60a3c898817f20fa186c31784330a6214bc08a80a9012a0a0401682090455002e6f6820d014e1522004c3a90012003c04082b5042a002c1d18ca505f20c0c157837b07460ebc14d828b050e076c0c3812704ee0a640c7827c801f0acc15a803b05660ad4027800b074600246528303075e05e47c5809d050d002e004800b0746329418183af001e10840e68ed10656049c06f8276801f04bc004400b874600241d7812f039100260048303001e133c038800b0746421415783af004e05f40bc85670ac2004c83981cf0126095a013c0090606003c2658411055e0ebc26a814d02fe02bc757400f875e0ad41578009004e01c4007811709aa053426b844f02163abc0bf400f855e0ebc007801302f9009e15982b502a5003e1d1800b075e0722005c3af074642140dc800a80134214004400b8b3a002a004c009060201b2004c2af004e1584004800f0b32167471e8032801f0e8c1d7822307460ebc0e64009801e002417c8081056a085401380e50ac2159c15783af005602e4336867309ca1a74099402b87460ba4157808b065e00ac1d182af06060ad41d7829b00f6049c0ed80e10532119c14582771b560dd413e400f8012009c0728567075e103c272869d019a05e2004c2f907460abc04082b5042a28e401380e50ac20ebc1c884d902e6136c1bd80090cee12a42338599024600bc09081cd001d00be6718cb3187e32342358b4e8013009c0b984d906f6136c08a80e50ac20ad401782bf05e20ba409086190c5618b40fd80090c4219e408681ae801318b4043892d08ce16646598cd119b200245a7402f87460ebc0178045839a0862017c0270ac20abc015c59900661672013c3af210a000a011c023004e0dc405b4027804e07d405b40278b460e44872805e8047009c2d183870045009e1c890b900bd008e1c884488027159c853400f8136003a005c013016d001e01582f1001600ac00381b51cfd001e023802b1ae6008c0e0802f000d008e023802b0016359440280471ae600ac0248d990a1a36742758023008e35cc013818b016d009e023802b05da3652003c02b00a601540c281d70f423a64097804700163b7c67480491b32001c63b8d971ff2366c0ca8eda8047061402980570939002e0248047038a36642448d650046125401580271b2a002c6b981b5027207741b981571179002e02381c502b2364c0138d95009236642448d6500461254015818b02a201140ee80c1205204a4097835503be0314005837501d1077e1f081b683bb22041ba8b75111d01160228367205222020a8c18b110a0544814804482b3011c0e280271b2a01246cc84891aca008c015831b045e014409c81511ae504e650a81b5110a0de45ba88f881d322f425a88b8818b098c0238049048e253446e894311f223344c186bf057612d432c86e1107101160f088f906ce2332011c023004f0bb40154023808a1c5c18c802b008e012401181c51b2a36646b28d7302a20e441ca8d8f01d204e4284402381ce06d4062802700460b240ac41c585e200aa0a8c05300aa062c70c8e5103ad011601582ed21d9002e02280470092054446188b90caa002a0a8c045008e01241ba865d1512002c474412991c622c41ba8918823f017c377849081eb10bc7f540dd81ba21ca079c9e5040628f408f8a8681df19e4207902680f704c409481de80e701cc07a8415010a01ec039841501e63b9a03dc07301ea054420a81b70bf501ce077815100e601d4340407381de01cc0e2852b00f61a020e2c07301e7079c14b4073a17201cc02f80731dce0ebc7c840ef8496054c38180ef01e632940f6805e81e705441d280f300be1c4c0e281dd09de04b407741dd8cc61a0433c80751d6a398a0e2c3a501e6017c331823101ea071403881dc81e703cc0398415010901ce07987030d0214bc0394231977e40a466a422780a20e441468202842344ac43c844683ff0a6409340a5898a02942a241f78e82006485c8a0283731584260400d8b96003200cc0190e82280a00cc0b700a20e440dc801903ee1d144fc81270ae6413c092859b13fa1af4341915f13e107de3a28165024d06e64fd8019837215841c48018837343944e9847313ca0d9437782fd024a277417f803d0aae07dc04f405183fe01440dc83430e8211520ffc051068207663a08a5a82330ac443f405183720cc47294043823212f425f804300a106e611385e8833706e435b823282c30ebc79a40e1875200ca01ac277024d00ce8148303056607641c082b50cca0ebc1c8829b030a06dc04081610066))) (q (q (ReplayFast.packedGroup 6 0x7c2ce834d062202640f780f900ea039c16c8741000e155c13a86451dda19fa013c01b00221f7c01b824503f202dc17e822d0dd2056c0158b3904a5006e05b801b004e09040fc8203033e00a617e822c804f006c05b85bb078e1d04550819f05b9006e000859d04be02dc1058afd155e2bc4547805106d2055c00d80270106155c32280bb012e06ec25780ab15ba023c0148b0d07ae35ba00ac001016e049c36384b901b203ec17e827b002a2a3c1058afd14b62abc15d8e490d7e1f5c73587cd10de013c0418eeb02120b6a00ac001016e03ec363827b0066005403082410406011440c8e6b10fa041c0b182248067000403540158d8e1b9c00a855718d20efc59c80b701f616ec3a08a6f154e0ddc0ab82bb08fe0c7a00ac0b701f616ec2bc874114de0ddc013400d8e82080a000c001024e42140194001a10a42e400084eb002a0034875400180b200e43898001025a08b202cd0850dee00e4376874500b202dc25c8001002a2914552823f14de2efc54e806913d6019404840698dda12e411f8a6f002a2a9431e809080b3061482581ac807301640fc40018072000402cc745210a2a82000c039210a016400040658c7618d4041800b154d016619d86ed0dee005414b874500b21ab405b8aa50aee0d94013871f012100068428ddb000101663a290fc800329bc24f8000807307e45df8039210a091201cc49f007100ce0b28032808304840e44033801a168a014cc77003a12b422c40218fb639ac3a8886f148e1a2425a804f03f1003600a871307120e340008021209e0bf42cd800d010600a4552824504f60232014d04f0ada0bf400a81a514da29ac0cd868300760a0a010c38d00020e2400a8127016e0d945378aa5048a286c550808b04a2057c522803300a6436c0e3855704ea452c54e400780fe02dc3ef8235209e097c0108e9701da039c00380f102de3c1417e8213017e27aa010c01f0fbe058200fc0110d8e007c11a904f00ca0084037904f0d8e02dc38b86a901ca000c176809d014213440b8802900e21c12014c04108b2020a010c021003e08d482786c7016e1c5c35986a903d6051403440218d8e02c200fc6c7016206f43ef8011005207c412f859d0d8e02dc38b802100f201bc00f86e905920394041813f0006010405080d3210101062708171088500863ef802903e2097c2ce86c70162021402a850901ca17f4041802105b100a60f880290b3a02dc02082ed014101062ce8216805312ac05986710345004638b80110b460e1c36381470b3a00a2008c3870021008675785b507f2110a008c011004212ac13f4021802219943ef871707be01f482781bb0082020c12f802100b2110c07286c700dd01663328eaf08620ca2010c66500b2046c010401180e60e1c11a87170d8e051c05b8011014221cc5e384ef0d01027606380b681372abc1228aa1148a09ac552409782ba068a04ac4950319024e116831d040501260248a14812307cc50d408d948a02dc0ab85590d7e02d4027856d10ca205c6fe843d06ca3f42045c5731541018607d8060805b00b40db408381060e44151808321720002041c08b01062b1a045d0851535011e023834d0131020e0cc872f0546020618186028057121c015407d9fca0e242ce406f81620e3a029c22713d6091419e8a6e808b09941054033858202441ad8df480030114000401f8ace10e2000c0390cd63904101801f00720e4437790c1177e19ac72080cb06ca1fe42b68713016e049c12081f902b612d40af822d017a056c128800103d2131c8af8198800300040194039803e049c3a28053002a00e405b8241031a02f4259834902b5014e00a80b700721c3c18c801f0722049c13d8045048208b40c6823b1c920aec35d87d70fb61d440ce80d702b500e601c8045803e11ca01ccddb0405007e00f8015209e05942cd401f8e260e44827812505fa07c42c88039142a003453a80d51512196401d80f2801b129445680c3003e1094006808f04e2219c0c8403983e20bf401c803b8c8e25640bb4039872209ec2d18365209e16442b68125002a003405b8019007200ec87b8a0f045a436c529403b9452094c86d8af4807300ec87b8266801b191400640158dde005480c90150ac21b4425d8136802b00545d080390ac2161c25d866316de3fac30d84350866011411084e709c21b1c2e78ef10106384429f404582f609e483940399742163c00a86630976158402286c709ce2dbc7f5861b08663c4401c8220808b00542b08ba10b0e163c331819309c2162c25d8b6f1fd6186c219841301dd00e60408074802b4054837804500722dbc7f58eef086a10cc2c3908500a603f404f82bf0c3602dc3318713002a02947b6813b204d005630d80dd0029011625d814920ea2dbc80a8feb00ea186c02286ad03da144c14f404580ea17ec2de4039897605547f540318012017a014c0b7008a299c01c402190ce12342b183b6802b2d042de400783a60bb4178814f000e0c0c39d828a800f0bb439d805f05da1cec0a180f900e604c408282cd05fa02ec0a5814302620b3401482bf03a617ec0f7821f00fa033c81f81c307ce001c010806f1c8e00546d08d6d1b9234bc6788dc701fe08dc09e803080df036c197801500de0a0c6d54039835600e2043c09708f640b2034c1850386168403481d50bcd01a60c285a10119) (ReplayFast.packedGroup 5 0x18f40b48add03a2020c1f7886b009d002e000800b009a020c13990e70c760d9410e40118c060036129800d05f20012006c001045a082c0028009001a090418190dd024e080c36b82bb02b600541c08011006e05b42b682610b0600b200ac001016e01140ab829280230134873400d80021c54002822d04160c0c86e8127040612ec36886d702b60dd47f5862f085e10d4219818d020207e412a826908e200dc19881190059001e000856d016e01142c08094800b000402f81130002017c00086f7000a001c373800d063211240088245154a2abc50d865d05fa09ec52288470d7e1f647358e2510de21f402780830c8a01b400b81628023000400683190892001c37b80050022056c00a80010416089436e815b0002082c18c82fd04f601ac23880178ada044200ac00104161974128824106321b9c3308a95031a069c17e82530126169c3ec82891c4a18cc14a40118e8200fc088400d8002001c0088015001a2a3a00ac0070dee005c00240118dee001400b8a6e800f1bdc00280150022001c53787df13d5001e37b8005000e0054008800d0fbe1d0401b40158dee0014003801500321d040fc826f02b61b7c238802880330c6417e827a802b000418c8449048a2a845528a1b0dbe15c432e873310ea1f5408782dc802300441c38a6e8023004412e80531be609b2008c049053a093412e8007002200540fc826f040608b436f915d10f2112c595825300ce418c12c8242802b1d040034011800e1d040238202800f000400387df151e082c557805115e22bf417e8a5b0d7e0aec01d8a1d15ba1a0c0418f13160e169c31a81b1145d001e0008afd000e15b450e800115fa0044041820b155e07dc00c8b0d0b4a17ac00a90c501ee113c2154019800228bc1058aaf00a2065c3ec886b009e0e1c3458a8f089244e200ac001145e0044139808304162abc0fb805115fa00545868239032e019c435847c802b005426f8084802b12ac06082d8802319940c482490b4a17ac862859e800f00041058aaf03ee0e1c54780071e2600045838a2f06ba0bf452d400780022bf4578820b00a2020c139868300421a2c03b8365004500160008127016e005412f859d00361f7c008801f000a25c41058afd12da2abc57881f700a2001c52d86bf0d06020c7898b070b4e0154517820f15b9001e0288717016e049c1a683110132072c6db8d4d1b7601d402180e3080204741508e8e800b049c00a8027000e1d040008127002a006c3ef80190d8e09b400f807f00221c5c2ce825f148a026c04185671e262a9c10d82011b0e3634636816702d60f2c695869b003a040c6c580051a85001e00080270036)) (q (ReplayFast.packedGroup 4 0x3400240098002000c57e84b5000a0024006c6db02550026000800506ae0cec169800b0006034443482ad04e6004c0568031167a015c0f1400781020012001c00100060044005800500120c0c003807b1fd6009431840078002001418182f903fd000e323800506ae00340018185000d00361ab800d002d001e00080070371000e0008561000e001405b804b0032000a006c1e7001d001e894800d1be2018c09380110016169c5b780830c6e006c36b801d031a001c20e821102b50076301801b8002002c31b80b700221c3c2d3820b15ba296c20e833b145e0944850865f0fe9006600485611fd644c431181170b9e14ca00bc00109761b1c004871506ae02240d08135037100460068001000a437401a400d86060012005c0050606000400290dd001a049c17c86b70022296c5838a8f0da200248778b0d0db228bc128865900162bf438a84bb002e280c1ab804d0111005e000800d000a0be40088b07024e1adc52d90dd151e00248778b0d0db228bc128865900162bf401780830ac212ec38a85a90da20cec00b8add20e21f6465690a106ca02dc02585530b7a021c02040178002003400282f900222c1c09386b714b64374547800921de2c3436c8a2f04a2196400580f515f9002e0008005001243bc58685a905760cec29a800b1406) (ReplayFast.packedGroup 3 0x506060004093800304ee4374002400380020014003820b05f208b40ad8375000602dc02583810016001487b90e7006d000e000815b000a0be411682bb000609041058185002a1b5c09540078012001c000800505f2296a004c00700020024001800515e22bf40068a030606000419d800500062bf44b6800b0c6a003c1b28381016e0a2c06b803d15ba155c8578272801f000400283570062002c18083b10516081402581fd00b5003619d82bb0016001412782010606049c87b847706ca382c05b804b01be421a004c00106760aec00586bd0006096c2d3800715fa12d40048a03001a1d843e5805c801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26740 : (runProg 6 (evenMask 217) (s26740,get4 s26740 0) p26740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h92 h106 h112 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26740 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R (R Z5176 u48 48) u112 112),Z882,Z882⟩,⟨(R u4 Z1836 4),Z6304,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2716⟩,⟨⟨(R u68 Z172 68),(R Z4055 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R Z5552 u48 48) u112 112),Z1124,Z1124⟩,⟨Z2012,Z6548,Z2012,Z2012⟩,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4428,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R u91 Z1426 91) 92),Z5837,(R u92 (R u91 Z1426 91) 92),(R u92 (R u91 Z1426 91) 92)⟩,⟨Z2216,Z6913,Z2216,Z2216⟩,(R u92 Z3094 92)⟩,⟨⟨(R u78 (R Z703 u77 77) 78),Z4706,(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨(R u91 Z1585 91),Z6085,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2421,Z7483,Z2421,Z2421⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R (R Z5251 u48 48) u87 87) u112 112),Z940,Z940⟩,⟨(R u53 Z1883 53),Z6340,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u117 Z2743 117)⟩,⟨⟨(R Z254 u14 14),(R (R Z4164 u48 48) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1193,(R (R Z5618 u48 48) u112 112),Z1193,Z1193⟩,⟨(R (R Z2055 u48 48) u56 56),Z6594,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u121 Z2933 121)⟩,⟨⟨Z515,(R (R Z4488 u48 48) u112 112),Z515,Z515⟩,⟨Z1471,Z5956,Z1471,Z1471⟩,⟨(R Z2267 u48 48),Z7002,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u64 Z3174 64)⟩,⟨⟨Z719,Z4938,Z719,Z719⟩,⟨Z1634,Z6144,Z1634,Z1634⟩,⟨(R Z2452 u112 112),Z7657,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3470⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u68 Z1008 68),Z5338,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z6394,Z1937,Z1937⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z316,(R (R (R Z4228 u48 48) u87 87) u112 112),Z316,Z316⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5688 u48 48) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2121 121),Z6640,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z574 68),Z4616,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1513,Z6004,Z1513,Z1513⟩,⟨Z2318,Z7199,Z2318,Z2318⟩,(R u64 Z3268 64)⟩,⟨⟨Z748,Z5028,Z748,Z748⟩,⟨(R Z1734 u42 42),Z6202,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2602,Z7773,Z2602,Z2602⟩,Z3542⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,Z5407,Z1088,Z1088⟩,⟨Z1976,Z6460,Z1976,Z1976⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u4 Z352 4),Z4370,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u92 Z1326 92),Z5745,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u106 Z2184 106),Z6702,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z622 u14 14),(R (R Z4663 u48 48) u112 112),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u78 Z1546 78),Z6044,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7303 u77 77),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3359⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z5102,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1797,(R Z6258 u77 77),Z1797,Z1797⟩,Z2668,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z891,Z5186,Z891,Z891⟩,⟨(R u68 Z1851 68),Z6316,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u1 Z176 1),Z4080,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R (R Z5567 u48 48) u112 112),Z1128,Z1128⟩,⟨Z2022,Z6554,Z2022,Z2022⟩,(R u57 Z2917 57)⟩,⟨⟨Z440,(R (R Z4444 u48 48) u112 112),Z440,Z440⟩,⟨(R u92 Z1431 92),(R (R Z5844 u48 48) u112 112),(R u92 Z1431 92),(R u92 Z1431 92)⟩,⟨Z2221,(R Z6923 u77 77),Z2221,Z2221⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z707,Z4730,Z707,Z707⟩,⟨(R u91 Z1592 91),Z6092,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2440,Z7536,Z2440,Z2440⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5292 u48 48) u87 87) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1905 117),Z6362,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u78 Z268 78),Z4186,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1219,(R (R Z5633 u48 48) u112 112),Z1219,Z1219⟩,⟨(R u120 Z2062 120),Z6608,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z531 91),Z4496,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1496 u77 77),Z5970,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u106 Z2272 106),Z7031,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3207 u128 128)⟩,⟨⟨Z723,(R (R Z4972 u48 48) u112 112),Z723,Z723⟩,⟨(R u92 Z1643 92),Z6154,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7737,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3808,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z5351,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,Z6414,Z1948,Z1948⟩,(R u117 Z2784 117)⟩,⟨⟨(R Z330 u87 87),(R Z4248 u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5696,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),Z6654,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z583 68),Z4644,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1529 78),Z6012,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2322,Z7235,Z2322,Z2322⟩,Z3319⟩,⟨⟨(R Z752 u77 77),(R (R Z5037 u48 48) u112 112),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R u106 Z1746 106),Z6214,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2611,Z7794,Z2611,Z2611⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,Z5417,Z1100,Z1100⟩,⟨Z1984,Z6476,Z1984,Z1984⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z366 68),Z4387,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u92 (R u91 Z1370 91) 92),Z5795,(R u92 (R u91 Z1370 91) 92),(R u92 (R u91 Z1370 91) 92)⟩,⟨(R u106 Z2188 106),Z6815,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 Z691 78),(R (R Z4667 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1556,Z6054,Z1556,Z1556⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7358 u77 77),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3376⟩,⟨⟨Z790,Z5114,Z790,Z790⟩,⟨Z1814,(R Z6270 u77 77),Z1814,Z1814⟩,(R u120 Z2693 120),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R Z5207 u87 87),Z908,Z908⟩,⟨(R u68 Z1859 68),Z6324,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z207 65),Z4128,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1140,Z5572,Z1140,Z1140⟩,⟨Z2026,Z6564,Z2026,Z2026⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4458,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u92 Z1436 92),(R (R Z5851 u48 48) u112 112),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2236,Z6937,Z2236,Z2236⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z711,Z4907,Z711,Z711⟩,⟨Z1606,Z6110,Z1606,Z1606⟩,⟨Z2444,Z7589,Z2444,Z2444⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z5298 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),Z6374,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2752 117)⟩,⟨⟨Z281,(R Z4203 u87 87),Z281,Z281⟩,⟨(R u120 Z1224 120),Z5638,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2078 u112 112),Z6618,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2943 121)⟩,⟨⟨Z541,Z4520,Z541,Z541⟩,⟨Z1500,Z5982,Z1500,Z1500⟩,⟨(R u106 Z2284 106),(R Z7173 u77 77),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u64 Z3221 64)⟩,⟨⟨Z730,Z4990,Z730,Z730⟩,⟨(R Z1656 u128 128),(R Z6172 u77 77),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7746,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5383 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,Z6428,Z1963,Z1963⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z335 4),Z4260,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5724,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2171 106),Z6664,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u68 Z590 68),(R (R Z4649 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1534 78),Z6022,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2345 u77 77),Z7262,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3337⟩,⟨⟨Z756,Z5042,Z756,Z756⟩,⟨Z1761,Z6224,Z1761,Z1761⟩,⟨Z2635,Z7821,Z2635,Z2635⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,Z5519,Z1105,Z1105⟩,⟨Z1998,Z6484,Z1998,Z1998⟩,(R u120 Z2897 120)⟩,⟨⟨(R u68 Z373 68),Z4414,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R (R Z5801 u48 48) u112 112),(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,⟨Z2195,Z6853,Z2195,Z2195⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z695 78),(R (R Z4671 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1563,Z6069,Z1563,Z1563⟩,⟨Z2413,(R Z7392 u77 77),Z2413,Z2413⟩,Z3384⟩,⟨⟨(R u1 Z814 1),(R (R Z5131 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z6278 u77 77),Z1818,Z1818⟩,Z2700,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R Z5234 u87 87),Z915,Z915⟩,⟨(R u68 Z1864 68),Z6332,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2739 117)⟩,⟨⟨(R Z225 u77 77),Z4143,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1155,Z5586,Z1155,Z1155⟩,⟨Z2030,Z6580,Z2030,Z2030⟩,(R u57 Z2929 57)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4467,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1447,Z5862,Z1447,Z1447⟩,⟨Z2242,Z6979,Z2242,Z2242⟩,Z3158⟩,⟨⟨Z715,(R Z4923 u87 87),Z715,Z715⟩,⟨Z1620,Z6130,Z1620,Z1620⟩,⟨(R Z2448 u112 112),Z7615,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3786,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z5327,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1929,Z6384,Z1929,Z1929⟩,(R u53 Z2760 53)⟩,⟨⟨Z304,(R Z4219 u87 87),Z304,Z304⟩,⟨Z1235,Z5652,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6632,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z555 4),Z4550,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1505,Z5996,Z1505,Z1505⟩,⟨Z2302,(R Z7185 u77 77),Z2302,Z2302⟩,(R Z3260 u128 128)⟩,⟨⟨Z738,(R (R Z5005 u48 48) u112 112),Z738,Z738⟩,⟨(R u65 Z1698 65),Z6182,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z7759,Z2581,Z2581⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R Z5401 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,Z6442,Z1972,Z1972⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z345 4),Z4308,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1310 u28 28),(R (R Z5735 u48 48) u112 112),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u106 Z2180 106),Z6680,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3001 57)⟩,⟨⟨Z618,(R (R Z4654 u48 48) u112 112),Z618,Z618⟩,⟨(R u78 Z1542 78),Z6036,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2356,Z7287,Z2356,Z2356⟩,Z3352⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5075,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1787,(R Z6238 u77 77),Z1787,Z1787⟩,⟨Z2660,Z7843,Z2660,Z2660⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,Z5534,Z1116,Z1116⟩,⟨Z2005,Z6538,Z2005,Z2005⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z387,Z4419,Z387,Z387⟩,⟨(R u92 (R u91 Z1421 91) 92),(R (R Z5820 u48 48) u112 112),(R u92 (R u91 Z1421 91) 92),(R u92 (R u91 Z1421 91) 92)⟩,⟨Z2204,(R Z6901 u77 77),Z2204,Z2204⟩,(R u64 Z3057 64)⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z4686,(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1573,Z6078,Z1573,Z1573⟩,⟨Z2417,Z7449,Z2417,Z2417⟩,Z3390⟩,⟨⟨(R u65 Z849 65),(R (R Z5158 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),Z6294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2706,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,(R (R Z5177 u48 48) u112 112),Z885,Z885⟩,⟨(R u4 Z1837 4),Z6310,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2722 53)⟩,⟨⟨(R u68 Z173 68),(R Z4056 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z5559 u48 48) u112 112),Z1125,Z1125⟩,⟨Z2014,Z6550,Z2014,Z2014⟩,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z427 65),Z4436,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 (R u91 Z1427 91) 92),(R (R Z5840 u48 48) u112 112),(R u92 (R u91 Z1427 91) 92),(R u92 (R u91 Z1427 91) 92)⟩,⟨Z2217,Z6914,Z2217,Z2217⟩,(R u92 Z3098 92)⟩,⟨⟨(R u78 Z704 78),Z4707,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1586 91),Z6086,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2423 u48 48),Z7509,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3743,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u27 27),(R Z5263 u87 87),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1885 53),Z6342,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u78 Z262 78),Z4167,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1203,Z5624,Z1203,Z1203⟩,⟨(R (R Z2056 u48 48) u56 56),Z6602,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z517 u27 27),Z4490,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1472,Z5958,Z1472,Z1472⟩,⟨(R (R Z2268 u42 42) u48 48),Z7003,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3183⟩,⟨⟨Z720,(R (R Z4945 u48 48) u112 112),Z720,Z720⟩,⟨(R u92 Z1637 92),Z6146,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2453,Z7682,Z2453,Z2453⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u92 (R u68 Z1010 68) 92),Z5339,(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1939,Z6402,Z1939,Z1939⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z322,(R Z4235 u87 87),Z322,Z322⟩,⟨(R u121 Z1268 121),(R (R Z5690 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6642,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z577 68),Z4619,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1515,Z6006,Z1515,Z1515⟩,⟨Z2319,Z7212,Z2319,Z2319⟩,(R u64 Z3271 64)⟩,⟨⟨Z749,(R (R Z5029 u48 48) u112 112),Z749,Z749⟩,⟨(R Z1736 u42 42),Z6206,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2607,Z7779,Z2607,Z2607⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1090,Z5410,Z1090,Z1090⟩,⟨Z1977,Z6462,Z1977,Z1977⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u4 Z353 4),Z4371,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u92 Z1328 92),Z5752,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u106 Z2185 106),Z6704,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z623 u14 14),(R (R Z4664 u48 48) u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1548,Z6046,Z1548,Z1548⟩,⟨(R u78 Z2383 78),(R Z7304 u77 77),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3372⟩,⟨⟨(R u78 Z785 78),Z5104,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1799,(R Z6260 u77 77),Z1799,Z1799⟩,Z2670,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,Z5191,Z895,Z895⟩,⟨(R u68 Z1853 68),Z6318,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u1 Z180 1),(R (R Z4096 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R (R Z5569 u48 48) u112 112),Z1134,Z1134⟩,⟨Z2023,Z6558,Z2023,Z2023⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z461 u14 14),Z4446,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u92 Z1432 92),(R (R Z5845 u48 48) u112 112),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2222,(R Z6928 u77 77),Z2222,Z2222⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z708,Z4731,Z708,Z708⟩,⟨Z1595,Z6094,Z1595,Z1595⟩,⟨Z2441,Z7549,Z2441,Z2441⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,(R (R (R Z5295 u48 48) u87 87) u112 112),Z970,Z970⟩,⟨(R u117 Z1907 117),Z6364,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u78 Z269 78),Z4188,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u120 Z1221 120),(R (R Z5635 u48 48) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2066 120),Z6610,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z2939 121)⟩,⟨⟨Z532,Z4508,Z532,Z532⟩,⟨(R Z1497 u77 77),Z5972,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2276,Z7092,Z2276,Z2276⟩,(R Z3208 u128 128)⟩,⟨⟨Z724,Z4977,Z724,Z724⟩,⟨(R u92 Z1644 92),Z6158,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7738,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3809,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R Z5356 u48 48) u112 112),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1952,Z6418,Z1952,Z1952⟩,(R u117 Z2785 117)⟩,⟨⟨(R Z332 u87 87),(R Z4250 u87 87),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5717,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2163 106),Z6656,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u92 (R u68 Z586 68) 92),Z4646,(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1531,Z6014,Z1531,Z1531⟩,⟨Z2332,Z7253,Z2332,Z2332⟩,Z3323⟩,⟨⟨(R Z753 u77 77),(R (R Z5039 u48 48) u112 112),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u106 Z1749 106),Z6216,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2613,Z7805,Z2613,Z2613⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,Z5512,Z1101,Z1101⟩,⟨Z1986,Z6478,Z1986,Z1986⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z367 68),(R (R Z4393 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u92 (R u91 Z1372 91) 92),(R (R Z5796 u48 48) u112 112),(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨Z2189,Z6826,Z2189,Z2189⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z692 78),(R (R Z4668 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1557,Z6061,Z1557,Z1557⟩,⟨(R u78 Z2394 78),(R Z7359 u77 77),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3378⟩,⟨⟨(R u78 Z796 78),(R (R Z5120 u48 48) u112 112),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1815,(R Z6272 u77 77),Z1815,Z1815⟩,(R u120 Z2697 120),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z911,(R Z5222 u87 87),Z911,Z911⟩,⟨(R u68 Z1860 68),Z6326,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z208 65),Z4135,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,Z5575,Z1146,Z1146⟩,⟨Z2027,Z6570,Z2027,Z2027⟩,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z472 78),Z4462,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u92 Z1438 92),(R (R Z5852 u48 48) u112 112),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2238,Z6943,Z2238,Z2238⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z712,(R (R Z4914 u48 48) u112 112),Z712,Z712⟩,⟨Z1609,Z6114,Z1609,Z1609⟩,⟨Z2445,Z7594,Z2445,Z2445⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3782,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5302 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z6376,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2753⟩,⟨⟨Z301,(R Z4204 u87 87),Z301,Z301⟩,⟨(R u120 Z1226 120),Z5642,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z2083,Z6620,Z2083,Z2083⟩,(R u121 Z2944 121)⟩,⟨⟨Z546,(R (R Z4528 u48 48) u112 112),Z546,Z546⟩,⟨Z1501,Z5984,Z1501,Z1501⟩,⟨(R Z2293 u112 112),(R Z7178 u77 77),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3237⟩,⟨⟨Z731,(R (R Z4995 u48 48) u112 112),Z731,Z731⟩,⟨(R u1 Z1663 1),Z6174,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z7750,Z2560,Z2560⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),(R (R Z5390 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,Z6430,Z1965,Z1965⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z339 4),Z4264,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,(R (R Z5725 u48 48) u112 112),Z1288,Z1288⟩,⟨(R u106 Z2173 106),Z6666,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R (R Z4650 u48 48) u112 112),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u78 Z1536 78),Z6030,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2346 u77 77),Z7269,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3339⟩,⟨⟨Z758,(R (R (R Z5066 u48 48) u87 87) u112 112),Z758,Z758⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,⟨Z2639,Z7825,Z2639,Z2639⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,Z5520,Z1113,Z1113⟩,⟨Z2001,Z6486,Z2001,Z2001⟩,(R u120 Z2898 120)⟩,⟨⟨(R u68 Z377 68),Z4415,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u92 (R u91 Z1377 91) 92),Z5816,(R u92 (R u91 Z1377 91) 92),(R u92 (R u91 Z1377 91) 92)⟩,⟨Z2196,Z6860,Z2196,Z2196⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z696 78),(R (R Z4672 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1567,Z6070,Z1567,Z1567⟩,⟨Z2414,Z7420,Z2414,Z2414⟩,Z3385⟩,⟨⟨(R u65 Z840 65),Z5142,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),(R Z6282 u77 77),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2703 120),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z916,(R (R (R Z5240 u48 48) u87 87) u112 112),Z916,Z916⟩,⟨Z1871,Z6334,Z1871,Z1871⟩,(R u117 Z2740 117)⟩,⟨⟨Z228,Z4144,Z228,Z228⟩,⟨Z1182,(R (R Z5591 u48 48) u112 112),Z1182,Z1182⟩,⟨(R Z2052 u48 48),Z6584,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2930 121)⟩,⟨⟨Z493,Z4468,Z493,Z493⟩,⟨Z1450,Z5868,Z1450,Z1450⟩,⟨(R (R Z2264 u42 42) u48 48),Z6992,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u64 Z3169 64)⟩,⟨⟨Z716,(R Z4924 u87 87),Z716,Z716⟩,⟨(R u64 Z1621 64),Z6134,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2449 u112 112),Z7620,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3787,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z5329,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,Z6386,Z1931,Z1931⟩,(R u53 Z2761 53)⟩,⟨⟨Z306,(R Z4220 u87 87),Z306,Z306⟩,⟨(R u57 Z1242 57),(R (R Z5673 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6634,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z557 4),Z4552,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,Z5998,Z1507,Z1507⟩,⟨Z2306,Z7192,Z2306,Z2306⟩,(R Z3261 u128 128)⟩,⟨⟨Z739,Z5011,Z739,Z739⟩,⟨(R u65 Z1700 65),Z6186,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z7760,Z2582,Z2582⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z5402 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,Z6454,Z1973,Z1973⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z346 4),Z4310,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1311 u28 28),(R (R Z5736 u48 48) u112 112),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u106 Z2181 106),Z6682,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u57 Z3002 57)⟩,⟨⟨Z619,(R (R Z4656 u48 48) u112 112),Z619,Z619⟩,⟨(R u78 Z1543 78),(R Z6038 u77 77),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z7290,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3353⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z5077,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1788,(R Z6242 u77 77),Z1788,Z1788⟩,Z2661,Z3595⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R (R Z5535 u48 48) u112 112),Z1117,Z1117⟩,⟨Z2007,Z6542,Z2007,Z2007⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4420,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 (R u91 Z1423 91) 92),(R (R Z5821 u48 48) u112 112),(R u92 (R u91 Z1423 91) 92),(R u92 (R u91 Z1423 91) 92)⟩,⟨Z2207,Z6902,Z2207,Z2207⟩,(R u64 Z3069 64)⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z4690,(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨(R u91 Z1580 91),Z6080,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2418,Z7450,Z2418,Z2418⟩,Z3412⟩,⟨⟨Z859,(R (R Z5165 u48 48) u112 112),Z859,Z859⟩,⟨(R u4 Z1831 4),Z6296,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2707,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,Z5182,Z887,Z887⟩,⟨(R u4 Z1838 4),Z6312,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u68 Z174 68),Z4067,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,Z5564,Z1126,Z1126⟩,⟨Z2016,Z6552,Z2016,Z2016⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z428 65),Z4440,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 (R u91 Z1429 91) 92),(R (R Z5841 u48 48) u112 112),(R u92 (R u91 Z1429 91) 92),(R u92 (R u91 Z1429 91) 92)⟩,⟨Z2219,(R Z6917 u77 77),Z2219,Z2219⟩,(R Z3099 u128 128)⟩,⟨⟨Z705,Z4708,Z705,Z705⟩,⟨Z1589,Z6088,Z1589,Z1589⟩,⟨Z2438,Z7522,Z2438,Z2438⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3749,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5278 u48 48) u87 87) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1900 117),Z6350,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u78 Z263 78),Z4182,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1207 u56 56),(R (R Z5625 u48 48) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2059 120),Z6604,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z518 u27 27),Z4491,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1473,Z5962,Z1473,Z1473⟩,⟨(R u106 Z2270 106),Z7006,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3205 u128 128)⟩,⟨⟨Z721,Z4950,Z721,Z721⟩,⟨(R u92 Z1638 92),Z6150,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2507,Z7733,Z2507,Z2507⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5345 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,Z6410,Z1942,Z1942⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R Z328 u87 87),(R Z4236 u87 87),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1270 121),(R (R Z5691 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4620,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨Z1518,Z6008,Z1518,Z1518⟩,⟨Z2320,Z7224,Z2320,Z2320⟩,(R u64 Z3277 64)⟩,⟨⟨Z750,Z5035,Z750,Z750⟩,⟨(R Z1738 u42 42),Z6210,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2608,Z7784,Z2608,Z2608⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,Z5411,Z1093,Z1093⟩,⟨Z1978,Z6466,Z1978,Z1978⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u68 Z361 68),Z4372,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1339,(R (R Z5789 u48 48) u112 112),Z1339,Z1339⟩,⟨(R u106 Z2186 106),Z6761,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z689 78),(R (R Z4665 u48 48) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,Z6048,Z1553,Z1553⟩,⟨(R u78 Z2384 78),(R Z7329 u77 77),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3373⟩,⟨⟨(R u78 Z786 78),(R (R Z5108 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1808,(R Z6262 u77 77),Z1808,Z1808⟩,(R Z2691 u56 56),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z5192,Z897,Z897⟩,⟨(R u68 Z1854 68),Z6320,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u1 Z186 1),Z4104,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R (R Z5570 u48 48) u112 112),Z1135,Z1135⟩,⟨Z2024,Z6560,Z2024,Z2024⟩,(R u57 Z2919 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4448,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u92 Z1433 92),(R (R Z5846 u48 48) u112 112),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2224,(R Z6929 u77 77),Z2224,Z2224⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z709,Z4732,Z709,Z709⟩,⟨(R u91 Z1598 91),Z6102,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2442,Z7558,Z2442,Z2442⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),Z6366,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u78 Z274 78),(R Z4198 u87 87),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1222,(R (R Z5636 u48 48) u112 112),Z1222,Z1222⟩,⟨(R u120 Z2068 120),Z6612,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z535 91),Z4510,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1498 u77 77),Z5974,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2278,Z7135,Z2278,Z2278⟩,Z3209⟩,⟨⟨Z725,Z4978,Z725,Z725⟩,⟨Z1646,Z6162,Z1646,Z1646⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7739,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z5365,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,Z6422,Z1954,Z1954⟩,(R u117 Z2786 117)⟩,⟨⟨(R Z333 u87 87),(R Z4251 u87 87),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5718 u48 48) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2166 106),Z6658,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z587 68),Z4647,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1532 78),Z6018,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2342,Z7254,Z2342,Z2342⟩,Z3327⟩,⟨⟨(R Z754 u77 77),(R (R Z5040 u48 48) u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u106 Z1752 106),Z6218,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2623,Z7812,Z2623,Z2623⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,Z5513,Z1103,Z1103⟩,⟨Z1988,Z6480,Z1988,Z1988⟩,(R u120 Z2892 120)⟩,⟨⟨(R u68 Z371 68),(R (R Z4394 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u92 (R u91 Z1373 91) 92),(R (R Z5799 u48 48) u112 112),(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨Z2190,Z6845,Z2190,Z2190⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z693 78),(R (R Z4669 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1561,Z6062,Z1561,Z1561⟩,⟨Z2401,(R Z7367 u77 77),Z2401,Z2401⟩,Z3380⟩,⟨⟨(R u78 Z798 78),Z5125,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1816,(R Z6274 u77 77),Z1816,Z1816⟩,(R u120 Z2698 120),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,(R (R (R Z5228 u48 48) u87 87) u112 112),Z913,Z913⟩,⟨(R u68 Z1862 68),Z6328,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z213 65),Z4136,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,Z5579,Z1151,Z1151⟩,⟨Z2028,Z6574,Z2028,Z2028⟩,(R u57 Z2927 57)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4464,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u92 Z1439 92),Z5854,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2239,Z6968,Z2239,Z2239⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z713,Z4919,Z713,Z713⟩,⟨Z1614,Z6118,Z1614,Z1614⟩,⟨Z2446,Z7602,Z2446,Z2446⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3783,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z5311 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),Z6378,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2758 53)⟩,⟨⟨Z302,(R Z4208 u87 87),Z302,Z302⟩,⟨(R u120 Z1228 120),Z5645,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2095 57),Z6622,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z548 4),Z4536,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1502,Z5990,Z1502,Z1502⟩,⟨Z2295,(R Z7179 u77 77),Z2295,Z2295⟩,(R Z3258 u128 128)⟩,⟨⟨Z736,Z5003,Z736,Z736⟩,⟨(R u65 Z1689 65),Z6176,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2572,Z7755,Z2572,Z2572⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),(R (R Z5397 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,Z6434,Z1968,Z1968⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z340 4),(R (R Z4286 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1293,Z5730,Z1293,Z1293⟩,⟨(R u106 Z2175 106),Z6676,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z613,(R (R Z4652 u48 48) u112 112),Z613,Z613⟩,⟨(R u78 Z1538 78),Z6032,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2347 u77 77),Z7275,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3341⟩,⟨⟨Z766,(R Z5072 u87 87),Z766,Z766⟩,⟨Z1773,(R Z6234 u77 77),Z1773,Z1773⟩,⟨Z2649,Z7835,Z2649,Z2649⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R (R Z5525 u48 48) u112 112),Z1114,Z1114⟩,⟨Z2003,Z6534,Z2003,Z2003⟩,(R u120 Z2901 120)⟩,⟨⟨(R u68 Z378 68),Z4416,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1384 91),(R (R Z5817 u48 48) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,Z6871,Z2198,Z2198⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z697 78),Z4674,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1568,Z6072,Z1568,Z1568⟩,⟨Z2415,Z7424,Z2415,Z2415⟩,Z3386⟩,⟨⟨(R u65 Z843 65),Z5143,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),(R Z6284 u77 77),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2704 120),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5245 u87 87),Z917,Z917⟩,⟨(R u53 Z1874 53),Z6336,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2741 117)⟩,⟨⟨(R Z249 u14 14),Z4156,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1184,(R (R Z5601 u48 48) u112 112),Z1184,Z1184⟩,⟨(R Z2053 u56 56),Z6590,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2931 121)⟩,⟨⟨Z500,Z4472,Z500,Z500⟩,⟨Z1469,Z5872,Z1469,Z1469⟩,⟨(R (R Z2265 u42 42) u48 48),Z6995,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R u64 Z3170 64)⟩,⟨⟨Z717,(R (R (R Z4930 u48 48) u87 87) u112 112),Z717,Z717⟩,⟨(R u64 Z1622 64),Z6138,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R Z2450 u112 112),Z7624,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3789,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R (R Z5333 u48 48) u112 112),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1933,Z6390,Z1933,Z1933⟩,(R u53 Z2762 53)⟩,⟨⟨Z307,(R Z4223 u87 87),Z307,Z307⟩,⟨(R u57 Z1253 57),(R (R Z5680 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6636,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z4596 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,Z6000,Z1509,Z1509⟩,⟨Z2310,Z7193,Z2310,Z2310⟩,Z3263⟩,⟨⟨Z740,Z5021,Z740,Z740⟩,⟨Z1706,Z6194,Z1706,Z1706⟩,⟨Z2585,Z7761,Z2585,Z2585⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,Z5403,Z1076,Z1076⟩,⟨Z1974,Z6456,Z1974,Z1974⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z347 4),Z4311,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,(R (R Z5737 u48 48) u112 112),Z1313,Z1313⟩,⟨(R u106 Z2182 106),Z6690,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z620 u14 14),(R (R Z4661 u48 48) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1544,(R Z6040 u77 77),Z1544,Z1544⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7297 u77 77),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3355⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5081 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1789,(R Z6246 u77 77),Z1789,Z1789⟩,Z2665,Z3596⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3886,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,Z5536,Z1122,Z1122⟩,⟨Z2008,Z6544,Z2008,Z2008⟩,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z392 1),Z4422,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 (R u91 Z1424 91) 92),(R (R Z5822 u48 48) u112 112),(R u92 (R u91 Z1424 91) 92),(R u92 (R u91 Z1424 91) 92)⟩,⟨Z2210,Z6907,Z2210,Z2210⟩,(R u92 Z3087 92)⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z4692,(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨Z1582,Z6082,Z1582,Z1582⟩,⟨Z2419,Z7451,Z2419,Z2419⟩,Z3413⟩,⟨⟨Z864,(R (R Z5172 u48 48) u112 112),Z864,Z864⟩,⟨(R u4 Z1833 4),Z6298,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 Z2709 120),Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z888,Z5185,Z888,Z888⟩,⟨(R u68 Z1848 68),Z6314,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2725 53)⟩,⟨⟨Z175,Z4072,Z175,Z175⟩,⟨Z1127,(R (R Z5566 u48 48) u112 112),Z1127,Z1127⟩,⟨Z2021,Z6553,Z2021,Z2021⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z436 u77 77),(R (R Z4442 u48 48) u112 112),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u92 (R u91 Z1430 91) 92),(R (R Z5842 u48 48) u112 112),(R u92 (R u91 Z1430 91) 92),(R u92 (R u91 Z1430 91) 92)⟩,⟨Z2220,(R Z6922 u77 77),Z2220,Z2220⟩,Z3105⟩,⟨⟨Z706,Z4722,Z706,Z706⟩,⟨(R u91 Z1591 91),Z6090,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2439,Z7528,Z2439,Z2439⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1903 117),Z6354,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2747 117)⟩,⟨⟨Z264,Z4184,Z264,Z264⟩,⟨(R Z1208 u56 56),(R (R Z5632 u48 48) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2060,Z6606,Z2060,Z2060⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z525 91),Z4493,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1495,(R Z5966 u77 77),Z1495,Z1495⟩,⟨(R u106 Z2271 106),Z7019,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3206 u128 128)⟩,⟨⟨Z722,Z4966,Z722,Z722⟩,⟨Z1640,Z6152,Z1640,Z1640⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7735,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u92 (R u68 Z1013 68) 92),Z5350,(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1947,Z6412,Z1947,Z1947⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z329,(R Z4246 u87 87),Z329,Z329⟩,⟨(R u121 Z1271 121),(R (R Z5692 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6646,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z4624 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1528,Z6010,Z1528,Z1528⟩,⟨Z2321,Z7228,Z2321,Z2321⟩,Z3317⟩,⟨⟨Z751,(R (R Z5036 u48 48) u112 112),Z751,Z751⟩,⟨(R u106 Z1743 106),Z6212,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2609,Z7788,Z2609,Z2609⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3875,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1098,Z5416,Z1098,Z1098⟩,⟨Z1982,Z6470,Z1982,Z1982⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z365 68),Z4380,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u92 (R u91 Z1368 91) 92),Z5794,(R u92 (R u91 Z1368 91) 92),(R u92 (R u91 Z1368 91) 92)⟩,⟨(R u106 Z2187 106),Z6803,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z690 78),(R (R Z4666 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1555,Z6050,Z1555,Z1555⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7353 u77 77),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3375⟩,⟨⟨(R u78 Z787 78),Z5113,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1813,(R Z6266 u77 77),Z1813,Z1813⟩,(R Z2692 u56 56),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,(R (R (R Z5201 u48 48) u87 87) u112 112),Z903,Z903⟩,⟨(R u68 Z1857 68),Z6322,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u65 Z202 65),Z4119,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R (R Z5571 u48 48) u112 112),Z1137,Z1137⟩,⟨Z2025,Z6562,Z2025,Z2025⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z464 u42 42),Z4452,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u92 Z1435 92),(R (R Z5850 u48 48) u112 112),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2233,Z6936,Z2233,Z2233⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z710,Z4905,Z710,Z710⟩,⟨(R Z1603 u87 87),(R Z6106 u77 77),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2443,Z7575,Z2443,Z2443⟩,Z3428⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R u4 Z976 4),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1911 117),Z6370,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2751 117)⟩,⟨⟨Z277,(R Z4202 u87 87),Z277,Z277⟩,⟨(R u120 Z1223 120),(R (R Z5637 u48 48) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2072 120),Z6614,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z538 91),Z4512,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1499 u77 77),Z5978,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u106 Z2282 106),Z7142,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3211⟩,⟨⟨Z729,(R (R Z4984 u48 48) u112 112),Z729,Z729⟩,⟨(R u92 Z1649 92),(R Z6170 u77 77),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7741,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z5371,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,Z6426,Z1961,Z1961⟩,(R u117 Z2787 117)⟩,⟨⟨Z334,(R Z4252 u87 87),Z334,Z334⟩,⟨(R u121 Z1279 121),Z5723,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2167 106),Z6662,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z4648,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨Z1533,Z6020,Z1533,Z1533⟩,⟨(R Z2344 u77 77),Z7255,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3331⟩,⟨⟨(R Z755 u77 77),(R (R Z5041 u48 48) u112 112),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R u106 Z1755 106),Z6222,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2634,Z7818,Z2634,Z2634⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,(R (R Z5514 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1995,Z6482,Z1995,Z1995⟩,(R u120 Z2895 120)⟩,⟨⟨(R u68 Z372 68),(R (R Z4396 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u92 (R u91 Z1374 91) 92),(R (R Z5800 u48 48) u112 112),(R u92 (R u91 Z1374 91) 92),(R u92 (R u91 Z1374 91) 92)⟩,⟨Z2194,Z6848,Z2194,Z2194⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z694 78),(R (R Z4670 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1562,Z6064,Z1562,Z1562⟩,⟨Z2412,(R Z7380 u77 77),Z2412,Z2412⟩,Z3382⟩,⟨⟨(R Z809 u112 112),Z5126,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1817,(R Z6276 u77 77),Z1817,Z1817⟩,(R u120 Z2699 120),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,(R Z5233 u87 87),Z914,Z914⟩,⟨(R u68 Z1863 68),Z6330,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u65 Z214 65),Z4140,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,Z5585,Z1153,Z1153⟩,⟨Z2029,Z6578,Z2029,Z2029⟩,(R u57 Z2928 57)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4466,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u92 Z1446 92),Z5855,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2241,Z6972,Z2241,Z2241⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z714,Z4920,Z714,Z714⟩,⟨(R u64 Z1616 64),Z6122,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2447,Z7609,Z2447,Z2447⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z5312 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z6382,Z1924,Z1924⟩,(R u53 Z2759 53)⟩,⟨⟨Z303,(R Z4212 u87 87),Z303,Z303⟩,⟨(R Z1229 u87 87),Z5646,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u57 Z2102 57),Z6630,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z551 4),Z4548,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1504,Z5994,Z1504,Z1504⟩,⟨Z2299,(R Z7184 u77 77),Z2299,Z2299⟩,(R Z3259 u128 128)⟩,⟨⟨Z737,Z5004,Z737,Z737⟩,⟨(R u65 Z1692 65),Z6178,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z7756,Z2576,Z2576⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3839,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),(R (R Z5400 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1971,Z6438,Z1971,Z1971⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z341 4),(R (R Z4288 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,Z5731,Z1305,Z1305⟩,⟨(R u106 Z2177 106),Z6678,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3000 57)⟩,⟨⟨Z615,(R (R Z4653 u48 48) u112 112),Z615,Z615⟩,⟨(R u78 Z1540 78),Z6034,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2348,Z7280,Z2348,Z2348⟩,Z3351⟩,⟨⟨(R Z779 u14 14),Z5074,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1782,(R Z6236 u77 77),Z1782,Z1782⟩,⟨Z2658,Z7837,Z2658,Z2658⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,Z5530,Z1115,Z1115⟩,⟨Z2004,Z6536,Z2004,Z2004⟩,(R u120 Z2904 120)⟩,⟨⟨(R u68 Z379 68),Z4418,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1393 91),(R (R Z5818 u48 48) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2199,Z6878,Z2199,Z2199⟩,Z3052⟩,⟨⟨(R u78 Z698 78),Z4676,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1569,Z6074,Z1569,Z1569⟩,⟨Z2416,Z7444,Z2416,Z2416⟩,Z3388⟩,⟨⟨(R u65 Z845 65),Z5146,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),(R Z6286 u77 77),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 Z2705 120),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u27 27),(R Z5246 u87 87),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1879 53),Z6338,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2742 117)⟩,⟨⟨(R Z250 u14 14),(R (R Z4162 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1187,Z5607,Z1187,Z1187⟩,⟨(R (R Z2054 u48 48) u56 56),Z6592,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z514 u27 27),(R (R Z4486 u48 48) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1470,Z5954,Z1470,Z1470⟩,⟨(R Z2266 u42 42),Z6997,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u64 Z3172 64)⟩,⟨⟨Z718,(R Z4936 u87 87),Z718,Z718⟩,⟨(R u64 Z1626 64),Z6142,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2451 u112 112),Z7649,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3793,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z5334,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z6392,Z1935,Z1935⟩,(R u53 Z2763 53)⟩,⟨⟨Z309,(R (R (R Z4226 u48 48) u87 87) u112 112),Z309,Z309⟩,⟨(R u57 Z1254 57),(R (R Z5687 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6638,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z564 4),Z4604,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1511,Z6002,Z1511,Z1511⟩,⟨Z2316,Z7198,Z2316,Z2316⟩,(R u64 Z3265 64)⟩,⟨⟨Z741,(R (R Z5022 u48 48) u112 112),Z741,Z741⟩,⟨Z1712,Z6196,Z1712,Z1712⟩,⟨Z2600,Z7763,Z2600,Z2600⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3861,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1087,Z5406,Z1087,Z1087⟩,⟨Z1975,Z6458,Z1975,Z1975⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z351 4),Z4312,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u92 Z1325 92),Z5741,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u106 Z2183 106),Z6694,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z621 u14 14),(R (R Z4662 u48 48) u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u78 Z1545 78),Z6042,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u106 Z2379 106),(R Z7298 u77 77),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3357⟩,⟨⟨(R Z783 u48 48),Z5087,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1790,(R Z6254 u77 77),Z1790,Z1790⟩,Z2666,Z3613⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3951,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,Z5540,Z1123,Z1123⟩,⟨Z2010,Z6546,Z2010,Z2010⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4424,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 (R u91 Z1425 91) 92),Z5823,(R u92 (R u91 Z1425 91) 92),(R u92 (R u91 Z1425 91) 92)⟩,⟨Z2215,Z6908,Z2215,Z2215⟩,(R u92 Z3093 92)⟩,⟨⟨(R u78 (R Z702 u77 77) 78),Z4704,(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1583,Z6084,Z1583,Z1583⟩,⟨Z2420,Z7458,Z2420,Z2420⟩,Z3415⟩,⟨⟨Z877,(R (R Z5175 u48 48) u112 112),Z877,Z877⟩,⟨(R u4 Z1834 4),Z6302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2710 120),Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26740 ok26740)
