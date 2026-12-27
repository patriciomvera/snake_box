import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s35675 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1024123) (lf 828740400922951694) (lf 90117)) (node (lf 10847144904496058220550) (lf 1144026463994478599) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118210990497987) (lf 963865986091106350) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025097375) (lf 1144037459111149664) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 918813498284261508) (lf 3522869) (lf 936830091722735636) (lf 918813498284261508)) (node (lf 130304812884133) (lf 1035953267547095140) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 9372062981116543303732) (lf 130305886822541) (lf 130305886822541)) (node (lf 108203214782563297027211302) (lf 1130522264061280282) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1302681) (lf 3391859) (lf 8191201133424225517600) (lf 1302681)) (node (lf 12550824099) (lf 1008893184392724510) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 9150566957436944203852) (lf 5704933443) (lf 5704933443)) (node (lf 1663147) (lf 127558583386174) (lf 1663147) (lf 1663147))) (node (node (lf 18144022454287) (lf 94566926483500) (lf 8191291218610912624696) (lf 18144022454287)) (node (lf 103916399583387) (lf 94566322176044) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 1035951066443415636) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 958515) (lf 792710504392294412) (lf 958515) (lf 958515)))) (node (node (node (lf 1089541) (lf 17114718431) (lf 8191327224318187470862) (lf 1089541)) (node (lf 7046766629) (lf 117656670355540) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 1080959576402952238) (lf 7047028807) (lf 7047028807)) (node (lf 9371950412022486253726) (lf 1022398488668962828) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 113811198697611) (lf 3260741) (lf 720660606935629850) (lf 113811198697611)) (node (lf 34637770711055) (lf 1144046255204073477) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364581849158054887438) (lf 981886979388637242) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 66527500755017) (lf 1130522264463933472) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1319065) (lf 3416479) (lf 6936768495413189017636) (lf 1319065)) (node (lf 103916265447573) (lf 9371927861033094037534) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 1026933971449708622) (lf 5704818709) (lf 5704818709)) (node (lf 15906676941) (lf 5460875833932270125068) (lf 15906676941) (lf 15906676941))) (node (node (lf 122606352326811) (lf 1080959577006932014) (lf 972891874627551294) (lf 122606352326811)) (node (lf 8389107757) (lf 9371972904725949218860) (lf 8389107757) (lf 8389107757)) (node (lf 6510305357) (lf 1144046255204073556) (lf 6510305357) (lf 6510305357)) (node (lf 2056403) (lf 8191237151226128269324) (lf 2056403) (lf 2056403)))) (node (node (node (lf 79791760605869320014184452) (lf 3211529) (lf 7231844334202947633172) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1008923973201428566) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 8265060178308352278580) (lf 15638143177) (lf 15638143177)) (node (lf 15101272273) (lf 1022405086275698708) (lf 15101272273) (lf 15101272273))) (node (node (lf 5436088337) (lf 3293529) (lf 972862187813453850) (lf 5436088337)) (node (lf 1071952929991475342) (lf 7600842271570151194654) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125265038) (lf 9150566947541339553850) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136904835899593) (lf 1022424879364341808) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 102815008776331) (lf 810734797835190279) (lf 8191327236412815376420) (lf 102815008776331)) (node (lf 66524279119913) (lf 8412499018511429255212) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110881991) (lf 9150566958536455831630) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114734831) (lf 7231790286609372577804) (lf 17114734831) (lf 17114734831))) (node (node (lf 15100813457) (lf 98964972994612) (lf 8560289158177139441734) (lf 15100813457)) (node (lf 1548449) (lf 7527109347266800336942) (lf 1548449) (lf 1548449)) (node (lf 696397) (lf 1035945570361720918) (lf 696397) (lf 696397)) (node (lf 16712114405) (lf 8191020979543525720078) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 10403029131) (lf 3326247) (lf 6789194534027151147028) (lf 10403029131)) (node (lf 26941055082509) (lf 119855089664005) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 8486484157588052852788) (lf 14698537163) (lf 14698537163)) (node (lf 130307766132933) (lf 1022405086678351898) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14161191059) (lf 3359079) (lf 8191102054232423186464) (lf 14161191059)) (node (lf 132503030833321) (lf 918821191039942686) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 8855365009061525962828) (lf 132505178595473) (lf 132505178595473)) (node (lf 1007659) (lf 1022424880169648188) (lf 1007659) (lf 1007659))) (node (node (lf 4093861909) (lf 86869740339207) (lf 7231970450385677025328) (lf 4093861909)) (node (lf 34638710399019) (lf 9371783753541599313964) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426882121) (lf 981902372551442516) (lf 66526426882121) (lf 66526426882121)) (node (lf 111225344864161882050265136) (lf 6936696424625011425292) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 95119098552483) (lf 1144016568860000314) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042086981) (lf 8043708253324154880046) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909938719) (lf 1035947769384976474) (lf 52232909938719) (lf 52232909938719)) (node (lf 2089207) (lf 7674566188674247294990) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 846754799432466446) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1008919575154917454) (lf 11745419427) (lf 11745419427)) (node (lf 127007486173379) (lf 8855419035764380090414) (lf 127007486173379) (lf 127007486173379)) (node (lf 122610245099679) (lf 9372026978707803340900) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1171471) (lf 3277113) (lf 7674728321559367811092) (lf 1171471)) (node (lf 8707655931444491223180) (lf 125353252061284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697804) (lf 8265060181606887161914) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407143297191) (lf 1022407286104293408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429708435) (lf 3539315) (lf 1044923081460006944) (lf 14429708435)) (node (lf 31339638579237) (lf 1116979577060229150) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134467) (lf 1008918475039309900) (lf 14430134467) (lf 14430134467)) (node (lf 8389533805) (lf 1022435875957178438) (lf 8389533805) (lf 8389533805))) (node (node (lf 52229017165839) (lf 837765197128482862) (lf 972880879511126076) (lf 52229017165839)) (node (lf 9224218816401005428890) (lf 963864886579478572) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087579) (lf 1144037459110920276) (lf 6376087579) (lf 6376087579)) (node (lf 811059) (lf 6936804511016068513804) (lf 811059) (lf 811059)))) (node (node (node (lf 565253) (lf 2089201) (lf 6936669407425293664276) (lf 565253)) (node (lf 11342766245) (lf 125353251864660) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 1144009971320455214) (lf 5973352521) (lf 5973352521)) (node (lf 6510338081) (lf 1022424876948422668) (lf 6510338081) (lf 6510338081))) (node (node (lf 927837190414786698) (lf 3457359) (lf 8191075029336124031002) (lf 927837190414786698)) (node (lf 91277957943850287122169870) (lf 136348368339064) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945543) (lf 1080966172667183162) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454227497) (lf 1044959918857977888) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12416393365) (lf 3359103) (lf 828752495550857252) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 1026907584781385758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 113258019848270) (lf 48934106587207) (lf 48934106587207)) (node (lf 1957999) (lf 7305550241306580729868) (lf 1957999) (lf 1957999))) (node (node (lf 10671579279) (lf 1144009971319816197) (lf 1044957166320730174) (lf 10671579279)) (node (lf 103916332548268) (lf 9372026947921477763116) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389353557) (lf 8265123247394833252438) (lf 8389353557) (lf 8389353557)) (node (lf 9224480056518695862450) (lf 8191291194421656813580) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1646725) (lf 3326217) (lf 8191075026037589147668) (lf 1646725)) (node (lf 11611234467) (lf 1117010364258517078) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 8855364995867386429492) (lf 6107537483) (lf 6107537483)) (node (lf 1859683) (lf 1022413882368851988) (lf 1859683) (lf 1859683))) (node (node (lf 11879456911) (lf 3490139) (lf 7969930273233320935450) (lf 11879456911)) (node (lf 62125695688721) (lf 8264925058224903012382) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434573) (lf 1008908579434659898) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855486620552901755048) (lf 1022435874480783408) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 120409073868939) (lf 86870344761374) (lf 8191183122324250886182) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 810742496564248620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631495) (lf 8855446074954330406990) (lf 122609976631495) (lf 122609976631495)) (node (lf 16040911055) (lf 8191020978444014092300) (lf 16040911055) (lf 16040911055))) (node (node (lf 11208532131) (lf 102263507550266) (lf 11208532131) (lf 11208532131)) (node (lf 1450145) (lf 8264979110216524578862) (lf 1450145) (lf 1450145)) (node (lf 53332690034775) (lf 1117010363654537302) (lf 53332690034775) (lf 53332690034775)) (node (lf 2023543) (lf 6789095451536813932558) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11476787339) (lf 3457325) (lf 8191147083631627206676) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 1144034160575987719) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 9371927873127721943092) (lf 1679437) (lf 1679437)) (node (lf 128108474179749) (lf 1022418280818081818) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013756563) (lf 3342697) (lf 7674638256163890004000) (lf 12013756563)) (node (lf 8855234388183685070992) (lf 8855355976573503766558) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709085556881) (lf 981896874993287244) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941731) (lf 1022435875286089788) (lf 1941731) (lf 1941731))) (node (node (lf 499739) (lf 783720896249823239) (lf 7969876242132420296752) (lf 499739)) (node (lf 33539064422427) (lf 9150503889449974857772) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865689) (lf 1080981565829988436) (lf 66526426865689) (lf 66526426865689)) (node (lf 16175194321) (lf 7969714092754625363980) (lf 16175194321) (lf 16175194321))) (node (node (lf 99517413531813) (lf 963882479369502796) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 9371873826633658515502) (lf 125907840344261) (lf 125907840344261)) (node (lf 69825364418639) (lf 1117012562677792858) (lf 69825364418639) (lf 69825364418639)) (node (lf 2039929) (lf 7305649321597894688782) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 972855590743687182) (lf 1597573)) (node (lf 1035923583082487970) (lf 1080977167783411719) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1035941177416278210) (lf 8412724199592309817390) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 140202699579599) (lf 1080990362728530022) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 81605370651179753903570950) (lf 3440955) (lf 8560181044298291658772) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 1144039658134208519) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 927843783457488954) (lf 44535523139655) (lf 44535523139655)) (node (lf 9076870067985174806694) (lf 1022420480244023328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1253401) (lf 3424633) (lf 8191246169420499304480) (lf 1253401)) (node (lf 33538661720085) (lf 8265105202209998159902) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 9371981929517390020684) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7315693645) (lf 1022435876628267088) (lf 7315693645) (lf 7315693645))) (node (node (lf 52231030431771) (lf 927837185984806919) (lf 8191246184813662093372) (lf 52231030431771)) (node (lf 4094124085) (lf 9150566939844758159404) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 125352647884884) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056437) (lf 846753699920838668) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1613957) (lf 2040033) (lf 7969687075554907602964) (lf 1613957)) (node (lf 11879653541) (lf 136348368306260) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 8043618184630142189620) (lf 14027399367) (lf 14027399367)) (node (lf 6510288977) (lf 1022405085873045518) (lf 6510288977) (lf 6510288977))) (node (node (lf 1140973581) (lf 3342673) (lf 747682204699901978) (lf 1140973581)) (node (lf 97318524477583) (lf 139646903238780) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 8043744288718243676218) (lf 122609439695047) (lf 122609439695047)) (node (lf 132506789404901) (lf 1022425978070679588) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14564139161) (lf 3473791) (lf 8191201135623248773156) (lf 14564139161)) (node (lf 9002857885867424645268) (lf 1080950780309930014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 8855401038958056620110) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584210991) (lf 5682263784414951669772) (lf 7584210991) (lf 7584210991))) (node (node (lf 999887088878043278) (lf 918833288956182580) (lf 8560181070686570725444) (lf 999887088878043278)) (node (lf 69823216607263) (lf 6862999539014284247086) (lf 69823216607263) (lf 69823216607263)) (node (lf 1024091) (lf 9371927891819419615318) (lf 1024091) (lf 1024091)) (node (lf 8121131093) (lf 5903624714399380570126) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1384601) (lf 3490079) (lf 6936714443421567451156) (lf 1384601)) (node (lf 12550791339) (lf 1144031961552699397) (lf 12550791339) (lf 12550791339)) (node (lf 5302214667) (lf 1026919677798547508) (lf 5302214667) (lf 5302214667)) (node (lf 1892579) (lf 1022424877485293588) (lf 1892579) (lf 1892579))) (node (node (lf 14026940557) (lf 3375457) (lf 8560289133987883630618) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 9371729702649489375262) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553310987325458780586000) (lf 1035930177198932026) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 909421) (lf 1022420481854636088) (lf 909421) (lf 909421))) (node (node (lf 981886983952621706) (lf 981871586225405959) (lf 8191237165519779430438) (lf 981886983952621706)) (node (lf 1515673) (lf 8855247897879028072492) (lf 1515673) (lf 1515673)) (node (lf 14967038151) (lf 9371972923417646891086) (lf 14967038151) (lf 14967038151)) (node (lf 16040714415) (lf 6789095450437302304780) (lf 16040714415) (lf 16040714415))) (node (node (lf 8338730055520019054755) (lf 981886979388424199) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 9371783754641110941742) (lf 14161584323) (lf 14161584323)) (node (lf 53332690001999) (lf 8855446081551400173658) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523800679) (lf 8191048001141289992206) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7453250302387237781643) (lf 3457327) (lf 7969822183543728963604) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 1080987064797626464) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448837) (lf 9371954894725486215220) (lf 5436448837) (lf 5436448837)) (node (lf 9003056068993060733092) (lf 84669039624218) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 46732801155093) (lf 3285391) (lf 828750296527601696) (lf 46732801155093)) (node (lf 3959840787) (lf 7896134291938117009438) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 1080976068271833164) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1958115) (lf 1044959920737026108) (lf 1958115) (lf 1958115))) (node (node (lf 4093911053) (lf 918828890909671468) (lf 8191327243009885143088) (lf 4093911053)) (node (lf 32439015923739) (lf 8855364991469339918380) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509769) (lf 1008926169741606996) (lf 123709622509769) (lf 123709622509769)) (node (lf 16175177905) (lf 6936714439023520940044) (lf 16175177905) (lf 16175177905))) (node (node (lf 6641602578041397330052) (lf 1026932874152804428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878448541828) (lf 1026916379263664174) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 105784551419033653416149022) (lf 1026943868665102432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 13872496543863466033208) (lf 7305658328797149446158) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1335443) (lf 14093884496544902398014) (lf 8191237152325639897102) (lf 1335443)) (node (lf 3825541159) (lf 113258019799047) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 9371954891426951331886) (lf 1646665) (lf 1646665)) (node (lf 8265145767599913156766) (lf 1144040757646032998) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 113810124972175) (lf 3326271) (lf 8560289130689348747284) (lf 113810124972175)) (node (lf 26941189316623) (lf 1144040758115811430) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 9150512904345811009594) (lf 44535523106831) (lf 44535523106831)) (node (lf 57731273498697) (lf 1022425977802244128) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3825475609) (lf 3187075) (lf 8191327234213792120864) (lf 3825475609)) (node (lf 93091568025196665124454420) (lf 8265123216608507674654) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973385285) (lf 1144026463994871884) (lf 5973385285) (lf 5973385285)) (node (lf 7315497005) (lf 1022439175700070488) (lf 7315497005) (lf 7315497005))) (node (node (lf 10551960982613844549646) (lf 981880385204600878) (lf 8560289152679581302844) (lf 10551960982613844549646)) (node (lf 8389107771) (lf 8855446056262632734764) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967331803290) (lf 126452159529044) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023651) (lf 999876089398935564) (lf 2023651) (lf 2023651)))) (node (node (node (lf 139271) (lf 3293443) (lf 6493974571253223391252) (lf 139271)) (node (lf 15637881001) (lf 139646433132549) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 837768495059386420) (lf 14564270277) (lf 14564270277)) (node (lf 12986944728738332016672) (lf 1022435872199081998) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 2214731789) (lf 3424599) (lf 828746997992718362) (lf 2214731789)) (node (lf 792729753094504590) (lf 774706002963824670) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781650092566125297862) (lf 963872583160873018) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789404841) (lf 1044959919126413348) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 6107389979) (lf 774706006252159006) (lf 7674728330355460833316) (lf 6107389979)) (node (lf 1466535) (lf 6641611587432091074604) (lf 1466535) (lf 1466535)) (node (lf 12618104422856315822150) (lf 8265123242996786741326) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 8523735119) (lf 6493920523659648335884) (lf 8523735119) (lf 8523735119))) (node (node (lf 10625756950164884619280) (lf 981883680853491719) (lf 7969930297422576746566) (lf 10625756950164884619280)) (node (lf 12685090977) (lf 8264952088618760306734) (lf 12685090977) (lf 12685090977)) (node (lf 8389402701) (lf 1008923972597448790) (lf 8389402701) (lf 8389402701)) (node (lf 8389566517) (lf 666610814337318926) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1138699) (lf 3195173) (lf 7674584206371291693076) (lf 1138699)) (node (lf 6862972516324592599178) (lf 1026940570734198874) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 1144013269855010868) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280644) (lf 1022435872601735188) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7674638256168252850316) (lf 3391845) (lf 7969732118148251156512) (lf 7674638256168252850316)) (node (lf 11879702697) (lf 837756397747126302) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573321) (lf 9372062984415078187066) (lf 123709085573321) (lf 123709085573321)) (node (lf 909387) (lf 1022435875017654328) (lf 909387) (lf 909387))) (node (node (lf 2214813709) (lf 1080950780913909790) (lf 8560289140584953397286) (lf 2214813709)) (node (lf 12416622745) (lf 837764094328520748) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 9372026966613175435342) (lf 1777753) (lf 1777753)) (node (lf 62129722499121) (lf 8191048000041778364428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 55528894308389) (lf 1080966172666970119) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 8855355985369596788782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689936415) (lf 8855464095949909688410) (lf 53332689936415) (lf 53332689936415)) (node (lf 16712130775) (lf 6789122473134578204686) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 112709673787531) (lf 3309873) (lf 7969840197942238478356) (lf 112709673787531)) (node (lf 97318390243469) (lf 123154228805728) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 9371981916323250487348) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563847118798918) (lf 1022425977399590938) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 810731505810817156) (lf 3457393) (lf 8560118000500578123808) (lf 810731505810817156)) (node (lf 12148170899) (lf 927828392979054622) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 8043744298613848326220) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859787) (lf 118753900298302) (lf 1859787) (lf 1859787))) (node (node (lf 172045) (lf 981879285692973100) (lf 999900278654746680) (lf 172045)) (node (lf 94905178115550791936065562) (lf 1008900880974118956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570696) (lf 1117012562409111636) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8892402629997261095088) (lf 8191093036038052151308) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8412526040113757855876) (lf 1117004865827602439) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 95665833803822) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025195679) (lf 9371981940512506298464) (lf 123710025195679) (lf 123710025195679)) (node (lf 16712114393) (lf 6936768483318561112078) (lf 16712114393) (lf 16712114393)))))) (node (node (node (node (node (lf 286727) (lf 1040507) (lf 7305739393590442262542) (lf 286727)) (node (lf 11342766243) (lf 113258623828046) (lf 11342766243) (lf 11342766243)) (node (lf 118211393167559) (lf 9371909855430677545006) (lf 118211393167559) (lf 118211393167559)) (node (lf 140202833862815) (lf 1035953266943115364) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 7527046280383705464964) (lf 3178809) (lf 972858889278570516) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 1080989263820882020) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697860) (lf 1144013269855338548) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131407277777095) (lf 1022439171539320858) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14429708441) (lf 3424627) (lf 936836688792502304) (lf 14429708441)) (node (lf 12550824083) (lf 1026907583170641950) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 981896877275037772) (lf 5704933395) (lf 5704933395)) (node (lf 9224444023323630321834) (lf 1022425980218163268) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 34636831121435) (lf 1144008872278605868) (lf 8191327247407931654200) (lf 34636831121435)) (node (lf 1126003273486450858) (lf 1144008871808499756) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1117015867454455960) (lf 1080987063388209236) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 974947) (lf 7674638245168773726220) (lf 974947) (lf 974947)))) (node (node (node (lf 106501) (lf 1148555360443678942) (lf 5903651739295679725588) (lf 106501)) (node (lf 3825606697) (lf 119855693643860) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 9372026949020989390894) (lf 5436416069) (lf 5436416069)) (node (lf 1843297) (lf 1022401787203895308) (lf 1843297) (lf 1843297))) (node (node (lf 113811198828687) (lf 3162439) (lf 7305631313796454940698) (lf 113811198828687)) (node (lf 91276186993368266130636814) (lf 1144046255673950320) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929432590) (lf 1008908577555513402) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66527500754985) (lf 999887084851019808) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1515673) (lf 3441021) (lf 792723698531827748) (lf 1515673)) (node (lf 101716973625493) (lf 8855446048566051340318) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 1035941170838667342) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 15906676909) (lf 5903597691702104670220) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805829775) (lf 1116988374025961518) (lf 999913472794427454) (lf 10805829775)) (node (lf 12685107381) (lf 1035922480617537580) (lf 12685107381) (lf 12685107381)) (node (lf 8389402715) (lf 136347764326484) (lf 8389402715) (lf 8389402715)) (node (lf 1859795) (lf 8560172032700990390284) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1187973) (lf 3227913) (lf 7305631310497920057364) (lf 1187973)) (node (lf 3959775267) (lf 1026938371710943318) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 8855355988668131672116) (lf 1663051) (lf 1663051)) (node (lf 15101272225) (lf 1022407285298987028) (lf 15101272225) (lf 15101272225))) (node (node (lf 5436219409) (lf 3391835) (lf 999883785980330010) (lf 5436219409)) (node (lf 1450033) (lf 783713202218582046) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 981886981670387770) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136904835899561) (lf 1022425978875985968) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 120407194820747) (lf 837756396002066439) (lf 8560289139485441769508) (lf 120407194820747)) (node (lf 66524279119897) (lf 9150368781461153497132) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804653084887) (lf 981897976786665550) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194319) (lf 7305577262904345001996) (lf 16175194319) (lf 16175194319))) (node (node (lf 1008894837821472912) (lf 1144013270325116980) (lf 8191327260602071187536) (lf 1008894837821472912)) (node (lf 12416589985) (lf 837765193840148526) (lf 12416589985) (lf 12416589985)) (node (lf 1024085) (lf 9371981935014948159574) (lf 1024085) (lf 1024085)) (node (lf 16712114357) (lf 5903651735997144842254) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 11476770955) (lf 3375405) (lf 6936768486617095995412) (lf 11476770955)) (node (lf 33538393350157) (lf 119855693922394) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 8855419039062914973748) (lf 13893197963) (lf 13893197963)) (node (lf 130307766132901) (lf 1130491477735243802) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1269907) (lf 3408231) (lf 8560036935707285307424) (lf 1269907)) (node (lf 11879686289) (lf 7896125284738862252062) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 9150512914241415659596) (lf 123709085556937) (lf 123709085556937)) (node (lf 614443) (lf 1022425979681292348) (lf 614443) (lf 614443))) (node (node (lf 221205) (lf 1144001175697211422) (lf 8191201142220318539824) (lf 221205)) (node (lf 34638710399003) (lf 918828887621337132) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882073) (lf 1008923970718318676) (lf 66526426882073) (lf 66526426882073)) (node (lf 13577312605488510795824) (lf 720652910354235404) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99517413499043) (lf 1144016568389681159) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 8265069182209072152622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364451407) (lf 9371981937213971415130) (lf 69825364451407) (lf 69825364451407)) (node (lf 16577781975) (lf 7969714093854136991758) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 2056411) (lf 7674692289463813898254) (lf 1138821)) (node (lf 127005338427555) (lf 1026933973664432206) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 9150566940944269787182) (lf 127008023044291) (lf 127008023044291)) (node (lf 140202699612367) (lf 1117018060235931748) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 25840603766799) (lf 3309881) (lf 8560172037099036901396) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 125352647884807) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 8855355991966666555450) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9076870068535266394310) (lf 1022413883174158368) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1761427) (lf 3252619) (lf 7674728328156437577760) (lf 1761427)) (node (lf 33538930286629) (lf 86869740781598) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1026932873548824652) (lf 14430134419) (lf 14430134419)) (node (lf 7584194637) (lf 1022439174492110918) (lf 7584194637) (lf 7584194637))) (node (node (lf 52231030448159) (lf 918829990421299246) (lf 999902477678002236) (lf 52231030448159)) (node (lf 1126002723126591642) (lf 9371909854331165917228) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909905995) (lf 1035953265466703956) (lf 52232909905995) (lf 52232909905995)) (node (lf 679987) (lf 828739301411323916) (lf 679987) (lf 679987)))) (node (node (node (lf 1155205) (lf 2089185) (lf 693635710636474388) (lf 1155205)) (node (lf 11879653543) (lf 126452763508820) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 7600896326860307644468) (lf 7047094345) (lf 7047094345)) (node (lf 53332690018385) (lf 1130525561656688652) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 927837191354318991) (lf 3178833) (lf 8560009910810986151962) (lf 927837191354318991)) (node (lf 91277957943850287122137102) (lf 136347764326407) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 1116994970223018042) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500738633) (lf 1022418281489170468) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14563877013) (lf 3383707) (lf 7969822192339821985828) (lf 14563877013)) (node (lf 9002857885867424759956) (lf 9371972897029367824414) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 1144027563506171982) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584211047) (lf 7674485122781442850828) (lf 7584211047) (lf 7584211047))) (node (node (lf 14966579355) (lf 1144009971790233646) (lf 7674737355146901635140) (lf 14966579355)) (node (lf 34638576082975) (lf 1116987273910353964) (lf 34638576082975) (lf 34638576082975)) (node (lf 745557) (lf 8855419057754612645974) (lf 745557) (lf 745557)) (node (lf 2007157) (lf 8191327223218675843084) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1253521) (lf 3162383) (lf 8560009907512451268628) (lf 1253521)) (node (lf 12550774955) (lf 117656066375685) (lf 12550774955) (lf 12550774955)) (node (lf 5167996939) (lf 927840487606960180) (lf 5167996939) (lf 5167996939)) (node (lf 827491) (lf 1022418280415428628) (lf 827491) (lf 827491))) (node (node (lf 14026940559) (lf 3539291) (lf 8191291202118238208026) (lf 14026940559)) (node (lf 62125695672361) (lf 8486285987109820284958) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 9371954898024021098554) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150634525732254580904) (lf 1022439173015715888) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 837756402512576650) (lf 963857190602063902) (lf 846767993571999782) (lf 837756402512576650)) (node (lf 1515701) (lf 7896017206044386557996) (lf 1515701) (lf 1515701)) (node (lf 14967038163) (lf 1008919574550937678) (lf 14967038163) (lf 14967038163)) (node (lf 16040911023) (lf 8559955859918876213260) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476967587) (lf 963872583764852794) (lf 11476967587) (lf 11476967587)) (node (lf 103366442483872) (lf 8855274920576303972398) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690034767) (lf 9372062999808240975958) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523817079) (lf 6936669404126758780942) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13624270987) (lf 3522861) (lf 8560081965106489327636) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 1026943869269082208) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 8412724202890844700724) (lf 44535388921925) (lf 44535388921925)) (node (lf 9003074085041039229124) (lf 846761398985261082) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161240211) (lf 3359083) (lf 7969786161343779700768) (lf 14161240211)) (node (lf 1466419) (lf 918821193724297246) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1008918473160163404) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056429) (lf 999902478013808700) (lf 2056429) (lf 2056429))) (node (node (lf 2214764557) (lf 810742499852582956) (lf 8191246178216592326704) (lf 2214764557)) (node (lf 34638576115755) (lf 918828890305691692) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769417) (lf 1117010363385823316) (lf 66526963769417) (lf 66526963769417)) (node (lf 16175194289) (lf 8191075021639542636556) (lf 16175194289) (lf 16175194289))) (node (node (lf 125905692598437) (lf 981896877879017548) (lf 125905692598437) (lf 125905692598437)) (node (lf 918844288368394372) (lf 963865983540953134) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 52232641437727) (lf 9372063002007264231514) (lf 52232641437727) (lf 52232641437727)) (node (lf 66527500640313) (lf 7674584203072756809742) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1204363) (lf 69826438225983) (lf 999877188910563342) (lf 1204363)) (node (lf 1384489) (lf 1117005966212005966) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 8486511175887282241582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 122609976598687) (lf 9372026979807314968678) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 81605370723237347941498886) (lf 3473723) (lf 8191291198819703324692) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 1080990363332509798) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784587) (lf 8043708259921224646714) (lf 52232238784587) (lf 52232238784587)) (node (lf 1908841) (lf 1130506871300915232) (lf 1908841) (lf 1908841))) (node (node (lf 2214797333) (lf 3449251) (lf 7969930276531855818784) (lf 2214797333)) (node (lf 64324987297813) (lf 8855401012569777553438) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369477) (lf 1080976069077368908) (lf 48933972369477) (lf 48933972369477)) (node (lf 7315693613) (lf 1022439175163199568) (lf 7315693613) (lf 7315693613))) (node (node (lf 52231030431759) (lf 95666437783598) (lf 7969930291925018607676) (lf 52231030431759)) (node (lf 68723570860085) (lf 981879285088993324) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245001371) (lf 1144039658134208596) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007267) (lf 7969840193544191967244) (lf 2007267) (lf 2007267)))) (node (node (node (lf 122887) (lf 1974497) (lf 8191048004439824875540) (lf 122887)) (node (lf 12416524453) (lf 8322187269) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 8264979113515059462196) (lf 14564270279) (lf 14564270279)) (node (lf 6510288929) (lf 1022420479036063758) (lf 6510288929) (lf 6510288929))) (node (node (lf 2214731791) (lf 3424597) (lf 8191102050933888303130) (lf 2214731791)) (node (lf 131403519221903) (lf 139646433460231) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 8265105217603160948794) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835916005) (lf 936838889090973732) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269787) (lf 3506559) (lf 936838887815757860) (lf 1269787)) (node (lf 1515699) (lf 9372026940224896368670) (lf 1515699) (lf 1515699)) (node (lf 12617996333166656897094) (lf 9150548944137946316878) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 8523735143) (lf 5903624713299868942348) (lf 8523735143) (lf 8523735143))) (node (node (lf 1318945) (lf 98964972666932) (lf 8191291225207982391364) (lf 1318945)) (node (lf 1432179320012783646) (lf 7600869301964008489006) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510256205) (lf 8412724221582542372950) (lf 6510256205) (lf 6510256205)) (node (lf 8121131061) (lf 6051198666989325418510) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1646745) (lf 3244321) (lf 738671706910261268) (lf 1646745)) (node (lf 11745452171) (lf 1144031962022789206) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 1080962874132299828) (lf 6107521091) (lf 6107521091)) (node (lf 1859779) (lf 1022425976996937748) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 3408225) (lf 6493992592248802672672) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 6862999530218191224862) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 1080966173472718906) (lf 123709085573325) (lf 123709085573325)) (node (lf 893003) (lf 1022424879901212728) (lf 893003) (lf 893003))) (node (node (lf 981886983751221386) (lf 1008893186875850782) (lf 8191246172719034187814) (lf 981886983751221386)) (node (lf 2039993) (lf 810742499248603180) (lf 2039993) (lf 2039993)) (node (lf 16577716439) (lf 1035941172315209806) (lf 16577716439) (lf 16577716439)) (node (lf 9372026984762097385646) (lf 6936669403027247153164) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1351717) (lf 1008908577555300359) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 7600977388355065577518) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701911) (lf 9150593986731289870426) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523800663) (lf 6051252710184853962766) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1155085) (lf 3506479) (lf 846758097967349780) (lf 1155085)) (node (lf 95119232770189) (lf 1080987063388209159) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1026919679409291316) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074083391570215076) (lf 124804905025562) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5704687637) (lf 3375473) (lf 7674674284960909033504) (lf 5704687637)) (node (lf 1482931) (lf 8043708244528061857822) (lf 1482931) (lf 1482931)) (node (lf 8855378520966094717072) (lf 1117004865827668044) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056431) (lf 124807723647038) (lf 2056431) (lf 2056431))) (node (node (lf 270349) (lf 927836090164428844) (lf 846777889176649784) (lf 270349)) (node (lf 94905178124558541550665770) (lf 927836089560449068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930391) (lf 1026940568519524436) (lf 136904298930391) (lf 136904298930391)) (node (lf 16175145169) (lf 738667308863750156) (lf 16175145169) (lf 16175145169))) (node (node (lf 8412490009117514285188) (lf 1080976069681348684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878649892996) (lf 1035923578652622894) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025195735) (lf 9371972933313251541088) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712130793) (lf 7674593210272011567118) (lf 16712130793) (lf 16712130793))))) (node (node (node (node (lf 1597587) (lf 14093884496544365527102) (lf 8191246159524894654478) (lf 1597587)) (node (lf 7046766631) (lf 1144027563506122757) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 9371972905825460846638) (lf 4899528773) (lf 4899528773)) (node (lf 9371954918371161194654) (lf 1117024657305698416) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 113811198713999) (lf 3350935) (lf 6493974574551758274586) (lf 113811198713999)) (node (lf 34637904994319) (lf 131949717749765) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 927843786141843514) (lf 52232238784527) (lf 52232238784527)) (node (lf 66528037642343) (lf 1022431475360464928) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5972959257) (lf 3219847) (lf 8560262115688654241824) (lf 5972959257)) (node (lf 93091568025198314593222676) (lf 8486484145493424947230) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7852466261) (lf 963883575726997582) (lf 7852466261) (lf 7852466261)) (node (lf 16175177957) (lf 1130525566756962392) (lf 16175177957) (lf 16175177957))) (node (node (lf 10551960982613777399822) (lf 981880382318559239) (lf 972885277557686334) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 1008900882853265452) (lf 4094074925) (lf 4094074925)) (node (lf 1126020317460381850) (lf 1144040757645852756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023635) (lf 1044912086343729164) (lf 2023635) (lf 2023635)))) (node (node (node (lf 204807) (lf 3416479) (lf 6789122476433113088020) (lf 204807)) (node (lf 1400875) (lf 139646903238740) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 9371783757939645825076) (lf 15638012101) (lf 15638012101)) (node (lf 15101321433) (lf 1130525561790906382) (lf 15101321433) (lf 15101321433))) (node (node (lf 3288473613) (lf 3473751) (lf 8191183115727181119514) (lf 3288473613)) (node (lf 1071953480082866342) (lf 774706005648179230) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8191291231262545068174) (lf 9371909862027747311674) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835915977) (lf 1130525563401519142) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 50031738740763) (lf 774706000279355399) (lf 8191246171619522560036) (lf 50031738740763)) (node (lf 2023591) (lf 6862972516317008347180) (lf 2023591) (lf 2023591)) (node (lf 12618104422856248672326) (lf 8412697195586731589710) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523735087) (lf 6789068428839538032652) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805829785) (lf 1008905281503756340) (lf 8560226107782356140102) (lf 10805829785)) (node (lf 1548473) (lf 9150395804158429397038) (lf 1548473) (lf 1548473)) (node (lf 794701) (lf 9371954913417183887446) (lf 794701) (lf 794701)) (node (lf 7852564565) (lf 7305577264003856629774) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1812062219) (lf 3227941) (lf 7969732111551181389844) (lf 1812062219)) (node (lf 1417261) (lf 1035947769988956250) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 8043744285419708792884) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076773038304280612) (lf 1022439171136667668) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1220755) (lf 3424613) (lf 8191093047033168429088) (lf 1220755)) (node (lf 11879702673) (lf 8855274911780210950174) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595529) (lf 1144016568390221882) (lf 132505178595529) (lf 132505178595529)) (node (lf 909355) (lf 1130525564609478712) (lf 909355) (lf 909355))) (node (node (lf 4093911067) (lf 1116979577059786759) (lf 828759092620623920) (lf 4093911067)) (node (lf 16711622837) (lf 8264979109117012951084) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348821) (lf 1117005965608026190) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129454063665) (lf 6051252709085342334988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 55528894341157) (lf 1116994970222804999) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 918829989817319470) (lf 1613893) (lf 1613893)) (node (lf 69825498701855) (lf 1026940570130219098) (lf 69825498701855) (lf 69825498701855)) (node (lf 2040055) (lf 6936696425724523053070) (lf 2040055) (lf 2040055)))) (node (node (node (lf 112711552835723) (lf 3375413) (lf 8191201126827155750932) (lf 112711552835723)) (node (lf 130304007577765) (lf 123153624596487) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 1080962874937835572) (lf 112713566560397) (lf 112713566560397)) (node (lf 108203214782563847118798886) (lf 1022431474957811738) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 98966046916740) (lf 3482023) (lf 846764695037116448) (lf 98966046916740)) (node (lf 1532083) (lf 9371873817837565493278) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 963882478765523020) (lf 1728595) (lf 1728595)) (node (lf 1859755) (lf 124809065988158) (lf 1859755) (lf 1859755))) (node (node (lf 499733) (lf 1008900883457245228) (lf 1044936275599540280) (lf 499733)) (node (lf 94905178124557991190806554) (lf 1026915279752036396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 119855089664084) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 974965) (lf 8191102043237306908684) (lf 974965) (lf 974965))) (node (node (lf 1368103) (lf 112159112527948) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1144009971320127534) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025162959) (lf 1080987064193646688) (lf 123710025162959) (lf 123710025162959)) (node (lf 16712016089) (lf 792711603903922190) (lf 16712016089) (lf 16712016089)))))) (node (node (node (node (node (lf 548871) (lf 1007707) (lf 7674674275065304383502) (lf 548871)) (node (lf 11745435815) (lf 963883578881130574) (lf 11745435815) (lf 11745435815)) (node (lf 127007486189767) (lf 8265123225404600696878) (lf 127007486189767) (lf 127007486189767)) (node (lf 122610245099727) (lf 9371981942711529554020) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 918828891447050372) (lf 3211577) (lf 999880487445446676) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 1117018060839911524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 7600977394952135344186) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407277777063) (lf 1130525562596212762) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1761433) (lf 3473779) (lf 972865486348337184) (lf 1761433)) (node (lf 1482805) (lf 1035914782559600670) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 9371927886321861476428) (lf 6107619411) (lf 6107619411)) (node (lf 1941613) (lf 1044959921273897028) (lf 1941613) (lf 1941613))) (node (node (lf 52229017165851) (lf 1144008871808172039) (lf 8560289150480558047288) (lf 52229017165851)) (node (lf 1126003273486450842) (lf 8043744281021662281772) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 1117015860944044116) (lf 1794139) (lf 1794139)) (node (lf 974931) (lf 8191147079233580695564) (lf 974931) (lf 974931)))) (node (node (node (lf 172037) (lf 17114800369) (lf 6493947549655459119124) (lf 172037)) (node (lf 7046832169) (lf 123154228576340) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 1116988373421981742) (lf 5973286981) (lf 5973286981)) (node (lf 6510338137) (lf 1022405085738827788) (lf 6510338137) (lf 6510338137))) (node (node (lf 783713206245908618) (lf 3211591) (lf 7674566195271317061658) (lf 783713206245908618)) (node (lf 91277957943850287122169894) (lf 1144046255204073479) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644899552838074382) (lf 1026922976333430842) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528037642341) (lf 1022439171941974048) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1777817) (lf 3473789) (lf 7674638258362913259556) (lf 1777817)) (node (lf 134702591025301) (lf 1008893186271871006) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1080977167783460942) (lf 1761367) (lf 1761367)) (node (lf 15906480301) (lf 6493893502061884063756) (lf 15906480301) (lf 15906480301))) (node (node (lf 14966595743) (lf 95666438111278) (lf 999917870841004094) (lf 14966595743)) (node (lf 12685107373) (lf 9371981911925203976236) (lf 12685107373) (lf 12685107373)) (node (lf 794715) (lf 1144050653250650196) (lf 794715) (lf 794715)) (node (lf 1859763) (lf 8191246158425383026700) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1253509) (lf 3260681) (lf 7674566191972782178324) (lf 1253509)) (node (lf 3959775243) (lf 1035945570965700694) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 918833288352202804) (lf 5302231115) (lf 5302231115)) (node (lf 15101206689) (lf 1130493676355878932) (lf 15101206689) (lf 15101206689))) (node (node (lf 9731956877) (lf 3440987) (lf 8191237158922709663770) (lf 9731956877)) (node (lf 62125695688749) (lf 7895990176750040891422) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 8412724206189379584058) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063176) (lf 936845486160740400) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 120409073901723) (lf 918821194328277022) (lf 6936768496512700645414) (lf 120409073901723)) (node (lf 1405154423310975000) (lf 783720901484331052) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14967054551) (lf 9371927887421373104206) (lf 14967054551) (lf 14967054551)) (node (lf 16175194287) (lf 7674512144379207122956) (lf 16175194287) (lf 16175194287))) (node (node (lf 2617548835) (lf 1144013269854748679) (lf 8560262142076933308496) (lf 2617548835)) (node (lf 1515697) (lf 7896044228741662457902) (lf 1515697) (lf 1515697)) (node (lf 1024077) (lf 1080981566635507798) (lf 1024077) (lf 1024077)) (node (lf 16443547829) (lf 6125012664882062114830) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13624254603) (lf 3391789) (lf 792714902438805524) (lf 13624254603)) (node (lf 59926672416781) (lf 119855089664007) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698504387) (lf 9150566944242804670516) (lf 14698504387) (lf 14698504387)) (node (lf 134705812644037) (lf 1022407285701640218) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1466515) (lf 3424615) (lf 6789194540624220913696) (lf 1466515)) (node (lf 16174686381) (lf 8043699237328807100446) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 927853681746493516) (lf 132505178579145) (lf 132505178579145)) (node (lf 109412288176133264657432618) (lf 936852083230507068) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 4093861901) (lf 1144001175226662919) (lf 972874282441359408) (lf 4093861901)) (node (lf 33539064487979) (lf 8043699245025388494892) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769429) (lf 1026938369496236116) (lf 66526963769429) (lf 66526963769429)) (node (lf 13577312605488242360368) (lf 7305631306099873546252) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 125905692565667) (lf 927853682350473292) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342723) (lf 8412643134799017001006) (lf 112713432342723) (lf 112713432342723)) (node (lf 52232909873183) (lf 1080983765658763354) (lf 52232909873183) (lf 52232909873183)) (node (lf 2023655) (lf 8191075022739054264334) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1204357) (lf 2056379) (lf 8191201123528620867598) (lf 1204357)) (node (lf 15503515811) (lf 1035941172919189582) (lf 15503515811) (lf 15503515811)) (node (lf 127008023109831) (lf 981880384600621102) (lf 127008023109831) (lf 127008023109831)) (node (lf 122610245034143) (lf 9372063007504822370404) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 43433863667727) (lf 3359035) (lf 7674737328758622568468) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 1144039658134208517) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027648652) (lf 9150503897146556252218) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9076870068535266394278) (lf 1022418281220735008) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1761439) (lf 3375481) (lf 7969876233336327274528) (lf 1761439)) (node (lf 33538930286613) (lf 1144001175227105310) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 9371972922318135263308) (lf 14698569923) (lf 14698569923)) (node (lf 7584194605) (lf 1130525565549002822) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636696870927) (lf 918829986595848199) (lf 7969876248729490063420) (lf 34636696870927)) (node (lf 1548349) (lf 8486484153190006341676) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 1080989262411497556) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 111830139851395718072385586) (lf 7674674273965792755724) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1220741) (lf 16712081633) (lf 7305604288900155785236) (lf 1220741)) (node (lf 12416524455) (lf 131950321729620) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 837768492375031860) (lf 7047159881) (lf 7047159881)) (node (lf 53332690018337) (lf 1044959917515800588) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 927837191354310794) (lf 3244369) (lf 6789140494130157486106) (lf 927837191354310794)) (node (lf 91277957943849737030778894) (lf 1144050653720461432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606508239) (lf 102262903570490) (lf 131406606508239) (lf 131406606508239)) (node (lf 66527500738601) (lf 1022420480512458788) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12416458905) (lf 3408255) (lf 846766894060372004) (lf 12416458905)) (node (lf 9002839869819446395028) (lf 8855473070163815612446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317923927) (lf 8043744299713359953998) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523751535) (lf 7969633027961332547596) (lf 8523751535) (lf 8523751535))) (node (node (lf 122606218076303) (lf 1144009971319816199) (lf 7969885260326791331908) (lf 122606218076303)) (node (lf 69823216705583) (lf 9372062976718496792620) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389353549) (lf 9150566962934502342742) (lf 8389353549) (lf 8389353549)) (node (lf 8389599349) (lf 8560289126291302236172) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1384593) (lf 3326223) (lf 6493992585651732906004) (lf 1384593)) (node (lf 11611234443) (lf 117656670666838) (lf 11611234443) (lf 11611234443)) (node (lf 5302214723) (lf 981883680853753908) (lf 5302214723) (lf 5302214723)) (node (lf 843875) (lf 846758100450377748) (lf 843875) (lf 843875))) (node (node (lf 10805715085) (lf 3318163) (lf 8191327230915257237530) (lf 10805715085)) (node (lf 62125695672337) (lf 8855220868584682405918) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434513) (lf 1026922977944174650) (lf 62127843434513) (lf 62127843434513)) (node (lf 9150666052579047833768) (lf 1130525564072607792) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 981871590588432522) (lf 963857187447488519) (lf 8191201136722760400934) (lf 981871590588432522)) (node (lf 16711622837) (lf 8043591158634331406380) (lf 16711622837) (lf 16711622837)) (node (lf 14430134471) (lf 9371954909019137376334) (lf 14430134471) (lf 14430134471)) (node (lf 17114718415) (lf 5903651734897633214476) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013838499) (lf 963872580610506759) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 9150422825756193669166) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 1144031961553010774) (lf 69825498701915) (lf 69825498701915)) (node (lf 8121147495) (lf 693632412101591054) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11476885643) (lf 3359023) (lf 828743699457835028) (lf 11476885643)) (node (lf 90673421238057828838834188) (lf 1035951066443415559) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996997) (lf 8855446060660679245876) (lf 5167996997) (lf 5167996997)) (node (lf 9003074085041039229092) (lf 1022420479841370138) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1220629) (lf 3391851) (lf 8191147090228696973344) (lf 1220629)) (node (lf 3959857203) (lf 9371864810638310735902) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 1026932871938080844) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941707) (lf 1022439173821022268) (lf 1941707) (lf 1941707))) (node (node (lf 4093911061) (lf 837764097616855084) (lf 7969930285327948841008) (lf 4093911061)) (node (lf 34638576115739) (lf 8043708252224643252268) (lf 34638576115739) (lf 34638576115739)) (node (lf 103971162662587912732344344) (lf 117656066375764) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16175177961) (lf 8560009903114404757516) (lf 16175177961) (lf 16175177961))) (node (node (lf 125906229469349) (lf 1008918475643289676) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 981880382318870574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825364418591) (lf 1144034160576266330) (lf 69825364418591) (lf 69825364418591)) (node (lf 13872496543863466164312) (lf 8191093037137563779086) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1335435) (lf 14093884496544902529118) (lf 7305793436785970806798) (lf 1335435)) (node (lf 2751782949) (lf 113258019799045) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575865450695) (lf 8855446057362144362542) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 140202699514015) (lf 1117019159747559526) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 96216999387275) (lf 3522875) (lf 8191327227616722354196) (lf 96216999387275)) (node (lf 26941189349391) (lf 1117019160351539302) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139599) (lf 8265069188806141919290) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129454243941) (lf 137999447212064) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3825410069) (lf 3473785) (lf 8191291205416773091360) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 963857189998084126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 9372026965513663807564) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389501005) (lf 1130525566220091472) (lf 8389501005) (lf 8389501005))) (node (node (lf 10551960982613844549658) (lf 963865986695086126) (lf 8191291220809935880252) (lf 10551960982613844549658)) (node (lf 4094124077) (lf 9371927868729675431980) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967331868874) (lf 1080990361923141716) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2007251) (lf 8191201122429109239820) (lf 2007251) (lf 2007251)))) (node (node (node (lf 319495) (lf 139654621692128) (lf 8559982885914686996500) (lf 319495)) (node (lf 15637749925) (lf 8926494804) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 8855274923874838855732) (lf 15638012103) (lf 15638012103)) (node (lf 6510223393) (lf 1022424877082640398) (lf 6510223393) (lf 6510223393))) (node (node (lf 3288473615) (lf 3359063) (lf 792718200973688858) (lf 3288473615)) (node (lf 96218744414351) (lf 6641602572536254922782) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 8855401027962940342330) (lf 131405532684431) (lf 131405532684431)) (node (lf 128108608659657) (lf 936838890701586468) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3959676955) (lf 3539327) (lf 999889283538468900) (lf 3959676955)) (node (lf 1515687) (lf 1116979577328959518) (lf 1515687) (lf 1515687)) (node (lf 12618104422856315822162) (lf 963883578277150798) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7449927759) (lf 6051198665889813790732) (lf 7449927759) (lf 7449927759))) (node (node (lf 6509830175) (lf 963869285229969460) (lf 8560226106682844512324) (lf 6509830175)) (node (lf 1432213954964701214) (lf 810743596075876398) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 8389402709) (lf 8486511197877514797142) (lf 8389402709) (lf 8389402709)) (node (lf 8389566565) (lf 6124985643284297842702) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1646761) (lf 3277089) (lf 7231862348601457147924) (lf 1646761)) (node (lf 12550758563) (lf 1144031961552699399) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 1116991671688134708) (lf 6107521035) (lf 6107521035)) (node (lf 1859747) (lf 936830092997951508) (lf 1859747) (lf 1859747))) (node (node (lf 14027071633) (lf 3514795) (lf 6789140497428692369440) (lf 14027071633)) (node (lf 11879702701) (lf 810734799982854174) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595533) (lf 9372026955618059157562) (lf 132505178595533) (lf 132505178595533)) (node (lf 892971) (lf 1022425979412856888) (lf 892971) (lf 892971))) (node (node (lf 8043618172539877081226) (lf 1035914782559158279) (lf 8191291208715307974694) (lf 8043618172539877081226)) (node (lf 16711622825) (lf 9371756731943835041836) (lf 16711622825) (lf 16711622825)) (node (lf 16577650887) (lf 9371981930616901648462) (lf 16577650887) (lf 16577650887)) (node (lf 1974385) (lf 7674539165976971395084) (lf 1974385) (lf 1974385))) (node (node (lf 29140078338083) (lf 1026922978548154426) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 918829987132964910) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001951) (lf 1008926171620704346) (lf 53332690001951) (lf 53332690001951)) (node (lf 7986798679) (lf 6125039686479826386958) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 3020038157) (lf 3244337) (lf 7231970434992514236436) (lf 3020038157)) (node (lf 103915460059277) (lf 1117015861816655968) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448781) (lf 9371972909123995729972) (lf 5436448781) (lf 5436448781)) (node (lf 1892455) (lf 137999044558874) (lf 1892455) (lf 1892455))) (node (node (lf 810731505810817156) (lf 3408241) (lf 7969822190140798730272) (lf 810731505810817156)) (node (lf 12550840499) (lf 8265069173412979130398) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 112158508220492) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1958091) (lf 114355853721662) (lf 1958091) (lf 1958091))) (node (node (lf 499745) (lf 94566926155820) (lf 7674692312553558081592) (lf 499745)) (node (lf 94905178124558541550665754) (lf 9371873825534146887724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043081) (lf 1035947767908483156) (lf 136903762043081) (lf 136903762043081)) (node (lf 132506789224625) (lf 7674584201973245181964) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8412526037914533249156) (lf 1080976068271767559) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1080959575597416494) (lf 1630279) (lf 1630279)) (node (lf 123710025195727) (lf 8855473106447699329120) (lf 123710025195727) (lf 123710025195727)) (node (lf 16712130777) (lf 8191102044336818536462) (lf 16712130777) (lf 16712130777))))) (node (node (node (node (lf 1597603) (lf 115457101795695841518534718) (lf 7969930266636251168782) (lf 1597603)) (node (lf 3288670245) (lf 1144027563976278094) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 8855473078959908634670) (lf 5436416071) (lf 5436416071)) (node (lf 9371954918371161129118) (lf 1144046255204171888) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 96217938911371) (lf 3547567) (lf 6789122479731647971354) (lf 96217938911371)) (node (lf 61027123601455) (lf 131950321827952) (lf 61027123601455) (lf 61027123601455)) (node (lf 52232104501263) (lf 9371873833230728282170) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129454243913) (lf 1130517866417356832) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5973155865) (lf 3375485) (lf 8560289137286418513952) (lf 5973155865)) (node (lf 103915996995749) (lf 8855419026968287068190) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385237) (lf 981897974504915022) (lf 5973385237) (lf 5973385237)) (node (lf 16175177933) (lf 1044959922616074328) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805829787) (lf 1008901980485435399) (lf 999906875724562494) (lf 10805829787)) (node (lf 68723570810925) (lf 9371954890327439704108) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956382669815962) (lf 1117024657037197396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023603) (lf 7305793435686459179020) (lf 2023603) (lf 2023603)))) (node (node (node (lf 335879) (lf 3514795) (lf 6936696429023057936404) (lf 335879)) (node (lf 3154485291) (lf 139646433132551) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 7600977391653600460852) (lf 14564335817) (lf 14564335817)) (node (lf 15101321425) (lf 1044959917650018318) (lf 15101321425) (lf 15101321425))) (node (node (lf 5435957261) (lf 3490135) (lf 846761396502233114) (lf 5435957261)) (node (lf 1071953480082866318) (lf 6641611579735509680158) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781587041621250719886) (lf 8265123232001670463546) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136904835915945) (lf 846773493613166640) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 102815008776339) (lf 783713205506916382) (lf 7969930278730879074340) (lf 102815008776339)) (node (lf 135252279705766) (lf 783720898799976492) (lf 135252279705766) (lf 135252279705766)) (node (lf 122610110882003) (lf 8486484171881704013902) (lf 122610110882003) (lf 122610110882003)) (node (lf 7449731119) (lf 6936642381429482881036) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805829777) (lf 1080962875541815348) (lf 8191327255104513048646) (lf 10805829777)) (node (lf 12685025441) (lf 810743598760230958) (lf 12685025441) (lf 12685025441)) (node (lf 1024097) (lf 1026938371106963542) (lf 1024097) (lf 1024097)) (node (lf 7852564533) (lf 7674512145478718750734) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2885902347) (lf 3309861) (lf 8191093040436098662420) (lf 2885902347)) (node (lf 26941055131685) (lf 1080983766262743130) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 8265105214304626065460) (lf 13758980235) (lf 13758980235)) (node (lf 107598678058756990325784612) (lf 1130525562193559572) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403094675) (lf 3457381) (lf 6494001599448057430048) (lf 10403094675)) (node (lf 16174686383) (lf 837756400431480862) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 927853679062138956) (lf 132506252353743) (lf 132506252353743)) (node (lf 811083) (lf 1044959920468590648) (lf 811083) (lf 811083))) (node (node (lf 270363) (lf 86869740339205) (lf 8191183127821809025072) (lf 270363)) (node (lf 1531963) (lf 9150422824656682041388) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 9372062995410194464846) (lf 66526426882133) (lf 66526426882133)) (node (lf 13577312605488510992464) (lf 6493974566855176880140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88253503491431971867082756) (lf 102263507877946) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 9371864819434403758126) (lf 55531042021443) (lf 55531042021443)) (node (lf 52232909938767) (lf 8855473103149164445786) (lf 52232909938767) (lf 52232909938767)) (node (lf 17114783975) (lf 720654009865863182) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 112711552868493) (lf 3424565) (lf 882786895388983316) (lf 112711552868493)) (node (lf 103915728511117) (lf 1144037459580928096) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 9372026952319524274228) (lf 114912724033677) (lf 114912724033677)) (node (lf 108202919607636519910162470) (lf 1130517866014703642) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 98966248267908) (lf 3539313) (lf 7674692299359418548256) (lf 98966248267908)) (node (lf 1466531) (lf 963857187447930910) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 8265123241897275113548) (lf 5839167571) (lf 5839167571)) (node (lf 2056395) (lf 124809468690494) (lf 2056395) (lf 2056395))) (node (node (lf 499725) (lf 1080958477495304236) (lf 8191246182614638837816) (lf 499725)) (node (lf 103916399648939) (lf 1080958476085788716) (lf 103916399648939) (lf 103916399648939)) (node (lf 1117015867454570648) (lf 1144034160575987796) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 958563) (lf 6789194529629104635916) (lf 958563) (lf 958563))) (node (node (lf 56628003282983) (lf 112158508154887) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 8043744282121173909550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202833862871) (lf 9372026976508780085344) (lf 140202833862871) (lf 140202833862871)) (node (lf 136904835801273) (lf 7674638246268285353998) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 286731) (lf 1007675) (lf 8191183109130111352846) (lf 286731)) (node (lf 15503532199) (lf 981897977390645326) (lf 15503532199) (lf 15503532199)) (node (lf 118211393151171) (lf 8486484154289517969454) (lf 118211393151171) (lf 118211393151171)) (node (lf 140202699612375) (lf 1080989263216902244) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 918828891648401540) (lf 3227961) (lf 1044916484390240276) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 125352647884805) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 918836584202731578) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608413863) (lf 1044959918455324698) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302675) (lf 3506547) (lf 999887084515213344) (lf 1302675)) (node (lf 33538930286643) (lf 1080950779504394270) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698602707) (lf 9150593979034708475980) (lf 14698602707) (lf 14698602707)) (node (lf 7584194661) (lf 1022431477910601798) (lf 7584194661) (lf 7584194661))) (node (node (lf 34636831121423) (lf 810743599364210734) (lf 936852081955291196) (lf 34636831121423)) (node (lf 1126003273486385306) (lf 8265105209906579554348) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6376087627) (lf 123153624596564) (lf 6376087627) (lf 6376087627)) (node (lf 974899) (lf 8560081960708442816524) (lf 974899) (lf 974899)))) (node (node (node (lf 303109) (lf 2089209) (lf 6789095454835348815892) (lf 303109)) (node (lf 7046897705) (lf 123151745449991) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 9372062977818008420398) (lf 7047028805) (lf 7047028805)) (node (lf 6510338129) (lf 846753702403866636) (lf 6510338129) (lf 6510338129))) (node (node (lf 927828394321764490) (lf 3342663) (lf 7969714100451206758426) (lf 927828394321764490)) (node (lf 91277957880799342247591950) (lf 136347764326405) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858300559) (lf 1035930175722389562) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454227529) (lf 1130525562998865952) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805780629) (lf 3539325) (lf 8191147092427720228900) (lf 10805780629)) (node (lf 6936804533563976614036) (lf 9371954882630858309662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721043) (lf 1117005965339295822) (lf 52232775721043) (lf 52232775721043)) (node (lf 1080994217999302828) (lf 639588117061419020) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 122606352326799) (lf 95665833492487) (lf 1044953867785797694) (lf 122606352326799)) (node (lf 12685058221) (lf 1080958476891324460) (lf 12685058221) (lf 12685058221)) (node (lf 6107603021) (lf 139646433460308) (lf 6107603021) (lf 6107603021)) (node (lf 1728691) (lf 7969930265536739541004) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1384581) (lf 3293449) (lf 7969714097152671875092) (lf 1384581)) (node (lf 11745468587) (lf 1080981567239487574) (lf 11745468587) (lf 11745468587)) (node (lf 5167996995) (lf 8265069185507607035956) (lf 5167996995) (lf 5167996995)) (node (lf 1013431976446263456) (lf 792714904921833492) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10805715087) (lf 3473755) (lf 8191246166121964421146) (lf 10805715087)) (node (lf 62125695688745) (lf 8043564129339985739806) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412365) (lf 8855446063959214129210) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150666052579048063144) (lf 936845487771353136) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 120409073868947) (lf 927828393583034398) (lf 8191147093527231856678) (lf 120409073868947)) (node (lf 1405189058262794264) (lf 6862999537914772619308) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14564384967) (lf 8486511193479468286030) (lf 14564384967) (lf 14564384967)) (node (lf 17114718439) (lf 7969660049559096819724) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885984291) (lf 918836587491065914) (lf 8560289168072744091736) (lf 2885984291)) (node (lf 1515681) (lf 8043618181331607306286) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 9372026971011221946454) (lf 1826911) (lf 1826911)) (node (lf 136355885383860) (lf 6493947546356924235790) (lf 136355885383860) (lf 136355885383860)))) (node (node (node (lf 10403045515) (lf 3440941) (lf 7674638249566820237332) (lf 10403045515)) (node (lf 33538124849165) (lf 1144034161046044762) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 981883683135504436) (lf 14698504331) (lf 14698504331)) (node (lf 134705812644005) (lf 1022413882771505178) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1728659) (lf 3457383) (lf 792721499508572192) (lf 1728659)) (node (lf 16174686377) (lf 8265060166213724373022) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 963882476215369804) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958125) (lf 1022431477239513148) (lf 1958125) (lf 1958125))) (node (node (lf 221197) (lf 783720902088310828) (lf 999895880608235568) (lf 221197)) (node (lf 33539064487963) (lf 8855355984270085161004) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426865737) (lf 1035945568885194836) (lf 66526426865737) (lf 66526426865737)) (node (lf 16175194345) (lf 7674566187574735667212) (lf 16175194345) (lf 16175194345))) (node (node (lf 125906229436579) (lf 112159112200268) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 927837189072076846) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825364451359) (lf 9372026973210245202010) (lf 69825364451359) (lf 69825364451359)) (node (lf 2023639) (lf 6493992582353198022670) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347516) (lf 882783596854099982) (lf 1335429)) (node (lf 15503581351) (lf 1080977169192976462) (lf 15503581351) (lf 15503581351)) (node (lf 963883583378350274) (lf 9371927869829187059758) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 140202699612319) (lf 1144039658134405220) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 81604190059559036492267526) (lf 3391803) (lf 8191246162823429537812) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 1144039658604183652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 918836586887086138) (lf 1695823) (lf 1695823)) (node (lf 9076843046387410583718) (lf 846764697520144416) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117658348617874) (lf 3408249) (lf 8191237162221244547104) (lf 117658348617874)) (node (lf 31339638464533) (lf 8043744273325080887326) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 1035940072803582028) (lf 14698569875) (lf 14698569875)) (node (lf 8389501029) (lf 1044959921408114758) (lf 8389501029) (lf 8389501029))) (node (node (lf 52228882915343) (lf 927837189676056622) (lf 7969885255928744820796) (lf 52228882915343)) (node (lf 33539064504365) (lf 8855419034664868462636) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066955) (lf 1117018059967332436) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023669) (lf 8191183108030599725068) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1351813) (lf 2040049) (lf 7674539170375017906196) (lf 1351813)) (node (lf 15637749927) (lf 136347495596037) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 7896044232040197341236) (lf 13490512069) (lf 13490512069)) (node (lf 53332689952801) (lf 1022398488803180558) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187857) (lf 3293521) (lf 8191093043734633545754) (lf 1187857)) (node (lf 97318524510351) (lf 1144050653250650119) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945487) (lf 1144016568389894202) (lf 122609573945487) (lf 122609573945487)) (node (lf 108807751456828358694338600) (lf 1022424878559035428) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14563942553) (lf 3441023) (lf 7969840206738331500580) (lf 14563942553)) (node (lf 9002857884217955877012) (lf 1035914784036143134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470535) (lf 8265105228598277226574) (lf 52232641470535) (lf 52232641470535)) (node (lf 7584211023) (lf 8190993956846249820172) (lf 7584211023) (lf 7584211023))) (node (node (lf 14966579343) (lf 837768495663366196) (lf 8191246189211708604484) (lf 14966579343)) (node (lf 69823216705567) (lf 1144008871808827436) (lf 69823216705567) (lf 69823216705567)) (node (lf 745549) (lf 981902374833176662) (lf 745549) (lf 745549)) (node (lf 8121131109) (lf 5682263785514463297550) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1646737) (lf 3408159) (lf 6789140490831622602772) (lf 1646737)) (node (lf 11745452195) (lf 117656066375687) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1008905279020630068) (lf 6107553867) (lf 6107553867)) (node (lf 1876195) (lf 1022420479438716948) (lf 1876195) (lf 1876195))) (node (node (lf 11879456909) (lf 3342687) (lf 8560262112390119358490) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 783713204902936606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192781) (lf 9371972912422530613306) (lf 62128917192781) (lf 62128917192781)) (node (lf 9150666052578913616040) (lf 1044959919931719728) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 981886983952621714) (lf 981871589111578654) (lf 999890383050096678) (lf 981886983952621714)) (node (lf 1515689) (lf 8264952087519248678956) (lf 1515689) (lf 1515689)) (node (lf 135804653068487) (lf 1026933973060452430) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114718383) (lf 6493947545257412608012) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476983971) (lf 981886982274367546) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 837765196524503086) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034719) (lf 8412724223781565628506) (lf 53332690034719) (lf 53332690034719)) (node (lf 8121147479) (lf 7969687072256372719630) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13624369291) (lf 3440943) (lf 7674674278363839266836) (lf 13624369291)) (node (lf 97318390292645) (lf 1080987063388209157) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1008905280899776564) (lf 42336231399437) (lf 42336231399437)) (node (lf 8707908163813707907236) (lf 1130506870898262042) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3556974613) (lf 3457387) (lf 8560081971703559094304) (lf 3556974613)) (node (lf 3959840803) (lf 927828390294700062) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609906966728) (lf 1035940071327039564) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1941675) (lf 1130525564877914172) (lf 1941675) (lf 1941675))) (node (node (lf 270357) (lf 837764092583575559) (lf 8191291214212866113584) (lf 270357)) (node (lf 34638576050203) (lf 8265069181109560524844) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048106303450790821912) (lf 1144031961552699476) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16175177937) (lf 6493992581253686394892) (lf 16175177937) (lf 16175177937))) (node (node (lf 125906229502117) (lf 1008918473160097799) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 1008901980485746734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69825364353055) (lf 8855464099248444571744) (lf 69825364353055) (lf 69825364353055)) (node (lf 13872496543863466164280) (lf 6936723447322287325198) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1597579) (lf 14093884496544902529086) (lf 7674728318260832927758) (lf 1597579)) (node (lf 3288670247) (lf 113258624155726) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575865442498) (lf 1008901982364893230) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9371954918371161194702) (lf 9372063008604333998182) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 96217938927759) (lf 3162431) (lf 8560262109091584475156) (lf 96217938927759)) (node (lf 34637904994343) (lf 126452763689062) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784583) (lf 8855364999165921312826) (lf 52232238784583) (lf 52232238784583)) (node (lf 66527500755045) (lf 1022424878290599968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5972893717) (lf 3506553) (lf 8560226086891635212320) (lf 5972893717)) (node (lf 93091568025198314593337364) (lf 9371909846634584522782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1117004866096398412) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389500973) (lf 1044959922079203408) (lf 8389500973) (lf 8389500973))) (node (node (lf 86441664369572614550798350) (lf 963865983540641799) (lf 8191327249606954909756) (lf 86441664369572614550798350)) (node (lf 68723570860077) (lf 8486511174787770613804) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126021967331868826) (lf 1117019159478976596) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2007219) (lf 936825693676224524) (lf 2007219) (lf 2007219)))) (node (node (node (lf 581639) (lf 3162371) (lf 6051252713483388846100) (lf 581639)) (node (lf 15637815465) (lf 8322187271) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 9150422829054728552500) (lf 14027399365) (lf 14027399365)) (node (lf 53332287299617) (lf 936826794463068174) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5435957263) (lf 3408215) (lf 8191147086930162090010) (lf 5435957263)) (node (lf 131403384938639) (lf 6862963501421172195358) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 9150548933142830039098) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905372803303) (lf 1022435873675477028) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6107160603) (lf 95666437472263) (lf 1044925280483262500) (lf 6107160603)) (node (lf 2023609) (lf 1144001175227432990) (lf 2023609) (lf 2023609)) (node (lf 12618104419557713788998) (lf 9371909873022863589454) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7449927727) (lf 6124985642184786214924) (lf 7449927727) (lf 7449927727))) (node (node (lf 53328528793617) (lf 981883683739484212) (lf 8560262135479863541828) (lf 53328528793617)) (node (lf 12685090993) (lf 7896017207143898185774) (lf 12685090993) (lf 12685090993)) (node (lf 794709) (lf 8855446079352376918102) (lf 794709) (lf 794709)) (node (lf 8389566549) (lf 6493920524759159963662) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 900812294652559492) (lf 3178789) (lf 7305649324896429572116) (lf 900812294652559492)) (node (lf 12550758539) (lf 1008926172224684122) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 98964368687156) (lf 13893214411) (lf 13893214411)) (node (lf 57731139018789) (lf 1022431474555158548) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14027202705) (lf 3375461) (lf 738678303980027936) (lf 14027202705)) (node (lf 132503030849709) (lf 810734802667208734) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858316945) (lf 1116994970491748410) (lf 114912858316945) (lf 114912858316945)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411))) (node (node (lf 2214813717) (lf 1080950779503951877) (lf 8191327237512327004198) (lf 2214813717)) (node (lf 12416622761) (lf 7600896322462261133356) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 1080977168588996686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856716849) (lf 7969687071156861091852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29140078370853) (lf 1080966174076698682) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 8265060175009817395246) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701903) (lf 9371954915616207143002) (lf 69825498701903) (lf 69825498701903)) (node (lf 16712130791) (lf 6493974567954688507918) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 5167751181) (lf 3260721) (lf 7674692292762348781588) (lf 5167751181)) (node (lf 103915728511141) (lf 123153624596485) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167947789) (lf 1035926878664048692) (lf 5167947789) (lf 5167947789)) (node (lf 57731273252903) (lf 1022424877887946778) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 83572884127876) (lf 3441009) (lf 8191183119025716002848) (lf 83572884127876)) (node (lf 12148170915) (lf 8855364983772758523934) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 1144026463994544204) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1958059) (lf 138002668585022) (lf 1958059) (lf 1958059))) (node (node (lf 4093812749) (lf 963864887183458348) (lf 8191201146618365050936) (lf 4093812749)) (node (lf 94905178124558541550600218) (lf 981879282807242796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043033) (lf 1080983764853276756) (lf 136903762043033) (lf 136903762043033)) (node (lf 16174948529) (lf 7969732107153134878732) (lf 16174948529) (lf 16174948529))) (node (node (lf 8412526040113556504708) (lf 1117004866700378188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 1116988373153251374) (lf 56630151028807) (lf 56630151028807)) (node (lf 140202833862875) (lf 1035951067919859808) (lf 140202833862875) (lf 140202833862875)) (node (lf 16712114409) (lf 6789194530728616263694) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 873787397950750852) (lf 17114783967) (lf 8191291195521168441358) (lf 873787397950750852)) (node (lf 3825541157) (lf 1144027563506122759) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 1035923580129165358) (lf 5973286983) (lf 5973286983)) (node (lf 9371954918370892693662) (lf 1144050653250683000) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 113810124955787) (lf 3195205) (lf 6936696432321592819738) (lf 113810124955787)) (node (lf 34637770743823) (lf 131949717749767) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 963872580610719802) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454243881) (lf 1022435873407041568) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1253525) (lf 3391869) (lf 6789194542823244169252) (lf 1253525)) (node (lf 103915996995733) (lf 981871588507598878) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 1008919572671791182) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177901) (lf 1130531064717836382) (lf 16175177901) (lf 16175177901))) (node (node (lf 88521357615247) (lf 1026916381478387758) (lf 999907975236206654) (lf 88521357615247)) (node (lf 8389107765) (lf 1026915281362780204) (lf 8389107765) (lf 8389107765)) (node (lf 6510305365) (lf 131949717749844) (lf 6510305365) (lf 6510305365)) (node (lf 2056419) (lf 7969876222341210996748) (lf 2056419) (lf 2056419)))) (node (node (node (lf 598023) (lf 3383707) (lf 720657308400746516) (lf 598023)) (node (lf 3959791659) (lf 981902375437156438) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 918833285667848244) (lf 15638077641) (lf 15638077641)) (node (lf 15101321377) (lf 1022401787740766228) (lf 15101321377) (lf 15101321377))) (node (node (lf 3288604689) (lf 3277145) (lf 8191201130125690634266) (lf 3288604689)) (node (lf 1071953480082833550) (lf 6862972508620426952734) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125297806) (lf 8855419042361449857082) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803301) (lf 1022420481317765168) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 120407194820755) (lf 783713199668314119) (lf 8191291207615796346916) (lf 120407194820755)) (node (lf 1515577) (lf 8264925065921484406828) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 8855419053356566134862) (lf 14564384979) (lf 14564384979)) (node (lf 16175194343) (lf 666609714825691148) (lf 16175194343) (lf 16175194343))) (node (node (lf 15100813471) (lf 1116991672560844852) (lf 8560262136579375169606) (lf 15100813471)) (node (lf 1548465) (lf 9371756733043346669614) (lf 1548465) (lf 1548465)) (node (lf 8389304397) (lf 9371972927815693402198) (lf 8389304397) (lf 8389304397)) (node (lf 7852433461) (lf 7969660050658608447502) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9597722763) (lf 3309863) (lf 747678906165018644) (lf 9597722763)) (node (lf 33538393350181) (lf 1117012563281772634) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 963869284625989684) (lf 13893198019) (lf 13893198019)) (node (lf 107598678076771388835266596) (lf 1044959918052671508) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013707411) (lf 3539301) (lf 6789149504627947126816) (lf 12013707411)) (node (lf 11879686313) (lf 7600977379558972555294) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573265) (lf 8043708269816829296716) (lf 123709085573265) (lf 123709085573265)) (node (lf 811051) (lf 138001326260284) (lf 811051) (lf 811051))) (node (node (lf 1812111373) (lf 86870345089054) (lf 846773491130138672) (lf 1812111373)) (node (lf 34638710399027) (lf 837764097012875308) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526963769431) (lf 1144027563506499662) (lf 66526963769431) (lf 66526963769431)) (node (lf 13577312605488510992432) (lf 6789122472035066576908) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88255274378863047984037892) (lf 102262903357447) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 927837186387722286) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825364451415) (lf 9150621008329054142554) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783959) (lf 7305631307199385174030) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 774698310208405636) (lf 3473717) (lf 891794094777942036) (lf 774698310208405636)) (node (lf 103915460010125) (lf 1144037459110920199) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1116991671956865076) (lf 130306155323533) (lf 130306155323533)) (node (lf 108203214755541699262988326) (lf 1022435873004388378) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14429659283) (lf 3359091) (lf 7969840204539308245024) (lf 14429659283)) (node (lf 1466515) (lf 981871586225848350) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 8486484170782192386124) (lf 6107603027) (lf 6107603027)) (node (lf 2056363) (lf 138003608223806) (lf 2056363) (lf 2056363))) (node (node (lf 1302559) (lf 1116987274514333740) (lf 7969930289725995352120) (lf 1302559)) (node (lf 103916399648923) (lf 1116987273641623596) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 1026943867054456916) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 958547) (lf 6936768482219049484300) (lf 958547) (lf 958547))) (node (node (lf 10846892702916925472774) (lf 1144026464464650316) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 113812943986883) (lf 8265105211006091182126) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025162911) (lf 1117015861212676192) (lf 123710025162911) (lf 123710025162911)) (node (lf 9187586568371679461560) (lf 8191147080333092323342) (lf 9187586568371679461560) (lf 9187586568371679461560)))))))
set_option maxRecDepth 524288 in
private def p35675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cb608c925ea657168c9954cfd9ae216fc67e532b8b5a16a4675532590124c94994d3290b92172c2e68d36a6534ca46a685dd1b754ca62ef85e31a5d4c964058809264a375c993cd390bd236a2992c80b10124c84991cdb10ba23512990c5d30bae34b22d0d3210b4234242d38d868b43167c2d08cf4a643375468185b31af54c7e1688347263b221c43a531b901620247008dd50bbe36e298cc41b24bd4c5e20984c2a62b1ef4481c91312061e32425c91910954c3e98a930f1b5d4c562ef85e91a854c4e3ea853124fa19e24b5c397072625aa535c0d500ad2166535805690832164420485b9216216a988ca8f00ad05460658056829f0544009814ea4ef1cec3e99276a61f178c69a530d85ae4c2e3a282bca5f30ddc97c858ca613141c1ea840ea60f0cf4982c0e32607048c0875301843a077297fc80b0e9a1184411879b0b294bb640585990b2e1bd497652fda5ce166c381850f0a1a0934124801ea5f70c0c18092a0a5f3225444e88ca9173244c45c52f7913a225297ac2d505754bce16a82bc91cf23ec47349299252223440bc803102e1e1c1b952f1a4362472977c75f05860aea976c79b104549fe326927ea5d71f443998814a5d3032405352e78df21e8c2cd52e584a24a62971c3fb0cf14b860ae816f205549ee17d927aa553115c24151d1901a473c1c491d106020c0c9544845908a01028e7c80d0e02095412b91ce910f242c44348c19182222e466888aa5bf141429a52dd8d0e1b2a96dc10100ad23be39688148dcb23bc37252d988c24ae296bc74505754a9640687a706020c0c952859c923f143400f438b901a165c3d3838a907720ec48f52d589921d8a41fc83f123a203a969c2510e054b4605184bea56f4adc45c481b9006206a967c80d04ae05241c452cd809e4b2e02981c2a59310342a152c78e72206a962c08d1fc949163a19244a3cb20348f252c381c60532960c25702824a6295fc55b0a69476e19f82c3079515f640691da8af315e4029857ca57b20341c552bb901a1b1a94bc80d028a4a5a95cc7430e054ade489892e88bf118c22f801ea4df118493752b5a50a4ace40187d10e66205a340c64d0d014ac63288749081a1f8c34852af88ae4a3a956c7b718a923ae32886550421232641f88eb0dc920f641e88c8a557248446152a988ce4a92953c06f028e4a96232801ea547092c8f952a188ba116400f44f589ea230a1ebc06f07ae03ac00f529f8d2a19ea94ec8e5125d4a6e3298655003d4a6640682fb07154a5e28386090b394a563e985e910294a4e48f892111e94a468e988f290db1c34940875f10da24ac479528f8e4a4912946c72d2517200c40b528981464a1e12882bca50b49ac49448e592262392941c24105494a0611e82c5054923b647686e4a4ff0fec340527d91ce23ec45d5267903a499c152527b8dee1bcc1c1527985ca0a1a93bc80504820eb409c920da41a207293ac4fd0a6149ce37a86f30b2920564018814a4e313143ae526f8a0e1652936c133033a0ddc1c683caa4d724ac48e487191f621c2934c80304820eb4156881d24cf21c447d8930a4cb02b4055801324c7012c08752618fb60d4c3ff525f868e0104444884591e2211292ec2ff01ce1ea292dc3cf08210cc60178229039207d2193c3270f2e0cc203fc02b04fa01fa92cc5070b2d495e07080df0f51495617a8382a3971f9c08745438fca472a29ec53d0a861ea2929d253223610ac8895253885a10a488b5251839207cc0f887c50655493e0e481f2a49b0f4c22b840ea49708ac1148286896312c41e9840ea48f491c9248415082612a41e78482a49310bc2188482a48f12c48e45245901a092c38152438e92490622b870281eb037407a523f84460d1291ec80b2462020491dc2470e4a153e22d87028a93153c2a487a8a47310c425484f6a46f10d402b523582960544075880b0f5148ce13f9231805601fa42cc91b10b1228e48c88a289c7138c02b522f86f6066c447c88f1242213a916c3ab011a065a915c43f00ad48a60a29212a44f036c07d51f9901617d48fc522590060ebc90191f11039488e025857aa44313f42ad8530a43f1d44261521d827e050c00f51d98a0e202c8ec859d08ca104290dc92b1119486617e834f0407080c19e52178ea2093c10482c089eb20ec49644ef89de013c27a51cda39a167290ac5b71b29484e406824b074a0e1a8f5c71923d548461d383caa41f200c1d6873b0482206c906d1f106ed478e32587bd0e26478a905c2f5065d4826327866aa40f1f9c3d452059016116c2cd520390060ebc09a8395047e0dda900c35b065547fe09d837aa3fb0bec3d451fb87ce007a8f4c80b23d147e62308594a3ef202c283860508c216728fac7b90e2e0e7440751f3901a0bec1c151ed900647ca8f0c80323da20fc48e91e1111e20ec49691f39032206c3bd86d1101d47861ba878123c147c649691ef9242223a8f6c803111a24a41ba8787103147ae03b826ca3d3141c23086050b29479e1768372a3cb0bec1288382a3c7076c32f51e186ee1b5440751df88761b328eec84b123222aa8edc2fb0709476623085070b3923b649088eca3af0f3c21787c107dd4756402813b06ed474e4958928a3a3166c3d38388a39f166c8e6c50d0a1e007a8e5c6510e96083c34851c987a6105a363c7e110451b1636280550d8d) (ReplayFast.packedGroup 6 0x4fd603480aca7e7092c9f453f180c648c29f7c1e3050d4fb622d8594a7d7103425c53e9874649529f3c3d107d54f963df8902a7c747c440c53e1a56e14d29efc69327bb0fd434553db8d264f662ac87eca7af4a1440741cd839a07c29eac3cf081d4f4e40792f106e923fe45e88fea7a3110434553cf8e8e1f749e6c6910d1608bc367409584a6025415e53cb81c6472a9e4c55d0a614f1e9c784bca78b244c9e1c7ed278322d448653bf907622da9dec72107d248229ddc90112594ee619f8328a76f019c05253b58f5e1a5c3f753b390f220e29d8c25107054ebe03380aca75b495c07c53ab907221e416853a98d2e4c063889300a74f07bc19453a5844e086448453a38f860caa9d0c06725d14e7e03380a6a73b038c0a5539b8d2e46a29ccc4d308ae12e29cbc2db05b2015a9c4c0cb01554d86111925ea6af08c40fc533f85c60b7c02b53378f6215943f65333907221e416953138a0e1652980c3e10cb14bf62af87eca5f309041bd52e3917214c2940c0c9015512ee37a84baa4db0f3c20952698d2e1fb2933c55d0fd94946403926ca47b200499b522f90164bf28ffc80725f1479e4019266a39b201c9174e3b8c9a4c4a495ce3b266521b6162886c9243202c8e6491b805e494248cc02b2479244e3ea92e292231cec934490b900e47fa484c64d271122360b6888c920f201c8f349058c9a242a47dc71f26c123e638f935691e30bec99f48e1804e4c0246cc731250119fe326867e8cfb193433e4377900e0dda32cc64b0cb119e6326867883bf009c0ef41dd804e07721f1c02907c5023e019808e812700cc049409180660242100c035040107fe01a81fe87fb00dc1fe48199006206233dc64d0cf52196490886491ab248446c48479256211a45ac92b11c1228649588b4913b23c4450487791e221da440c89d110121ae44e886a917b235445e485191aa2142372c8fb0dc923a647d88f891b7244c488487d922621f2459c9131165233e48988da9137226c46748cd913623a2458c89b1161229e44d88a690f3233443c485f919a217a42ec8cd10b9227e48d889e906f246441b48979232225a3c6c9090f1923fe483878c909324143c6484791fe1e32020c849008120e64238040801320e4004520d875a1cec40181390482483294fc72b0c9a4a7a9cac5e7075e04ec1ba878b10060ddc37187870db620749c9c92d11872484461858ca58f200c9634373900e0dca1bdc80706f50dd6403837486f3201c1bc481d900620722c6c8050b19196e325865a8cbb192c32e465f8c96197a99ec65126794dce26a9372a6ab1c749aa526f901649ba986c24726194bfe30592fe80ff033c03f52898ea24a2294ac739252949664059258a4ab203492a524f8452493a07ac02d01e9208e40488228d8f202436341f3805e07ca2ccc80b0b31165e40585968b3b202c2ce4595901616522cdc80b0b3502160158084810300ac04041d18caa07421ecc65307b103ee01680fa81ef00b407b46918ca21a42913c02d244d020e0158082810f00ac04340f9805a03e207ec02d01f919b6327866c8ce3193c338468f8ca21a3a346c6510d191a2e328868a83e300bc0f841f9805e07e20fac02f03e907de01781f687db00c41f643eb80620faa1f8c03107e10fbe01883ee87e700c41f94383901a0e0a1c2c80d07090e1e4068386871320341c451f5900247d2337c64f0cdd19ce3278672a70720049c1537b90024dea335c71b0cd54d2638f9348a5cf202c97351d78062475a41bc83700114e46061925ea71f0294034938d80d61c0a9c5c4130ca60f543d4450b8df6095c12a87a90a131424285801ea7131ccc33d53878196129c9c2c06b014d1ade328820f0d6d4e0e402880719854e069c085e90bde2c529c0caf90bda34d29bfc71303b609a29bed37d0bb6173458f537d9baa179c592537b900a200c6f653798fa21f4c6e05377a6ee175c2e98d34a6ef352c2f48db8a6eb1cec3998c1ea62f005c2319316a69b4d3467a85ab1a054dce3a18457097d4dc60b781731e914dbe86d9049061e43da9b6d0451f621264821536b9ec605e481f507f9f72420424c907ea69b17042d78d7a912b225444e934c907f200441f53698b8628ea9b3d1d311ad4d96120935ea6c71f6c99f535f875a4d7a9b0c2e5051d4d7e39d8929900224a29aec11524bd4d6e4e385bf13914d663da870f101f2004407535785ca092c144486991f621a29aac02b0062139c246535382be39829a8d09b2072057c7ae534b8e86137426051e78482479a35bc6b70fae4cf2935c02d005600bc9a54929901e49ac49448a991f622a2884c5df10293e6e8438f9b02d644229a7c88d1ec2057c84f488d82ae05ac7a9483f907e223295ac801256a203a9a6c93525654d2e82990d702d63dca46ec31510ff237447d887ea69300ac01782d7048e0a229a3c8db1226219a99cc7c326714d167ec830f1f614ce6016802f05e64ce29a1c1db1d594d0612882c081e303c492f533f86a60cf299ec73f0d1919ae327866a8d7f0bec19e466b8f821afc335533b91f6237299cc35306593bde1d68ef692171ccc33c48439216210c0204841808221040ee53378f6a1c3c325832d0656074c1c6865b101e4cd646d8913124538ee99a85511c754cd60c085511d094cce2a88ea692032484480878ca6632d54997c39316c1)) (q (ReplayFast.packedGroup 6 0x1ddc1e5555f8e3a135425e94ed0911557606393b6959355742f785d71591557656085db17c5556e0a292a52aa955663808255123e1652aabc45b0b3155560a2955325794a963d392a4aaa71c0412a825712411d063a092baa9ef53dc48655518e1e1a5c951554fa7ae2052489c64d12255536090810eaa971e9c2c891cf2579552633c87ed07ea15642ab55478c0e208aaa2d5190eb9550e1fa84c509714f16397864d0d364f12aa0c74d0d8d54fe45a891caa7b2494474875ca54b167423392a4aa77141c2ab5539881a1f8c2ab51098fa64422a9bc59123a154d63ed91fca52f4a5c0a28701257954ce35287ecaa6305141c2552f841a007a921c651248554b61c691f2aa570f6c32c51fd901a47f2a94c24b074a47caa93c7c503de54961d38328aa47084419e5505aa0a196aa90c5f327d9547ea8287eca7831fb49e08678aa3b4a2c36d83728a2b21f446d8903062e14543f8551b8fde546646d88f6aa2f1b7c1b88900aa2b1acc3ff551387f64a542f489311152127aa88c8090fc252faa87c23f06e5543634982c30ebd542e39687cb0d4a485494553b9850e0a3417180809683134c9544b3d96824d641c683a10732170c59e52a3926224bc99d88db0cb61fbc0e993b8967b2cf49518bc2968316f43848b410b862fbc5e18399101e1eb44188bf6a9f71e7419452cfa9f624c28fdc5f30aad2d063848b41071a203c2e187b907462ed25a0c7090b8616c42e28b41101e1eac3dc8bb505ea2fc44c98bed17aa47440a392cf0e42542c0f781e723f65432a85c2f52a15543622d92cf0916120c0689230968316c42e183a1073e2ed4a8692a31681543617a87c513262cf45f681ef23a2051ca85d20b065204a407b550991aa23d248bc917125d541e3528658aa0b235448755038eba18c43f65455a6765152a80c69324c153fe43588fca9fb1c84241848b2412034436186c100ad53ee474875ea9f31e6c3ff54f7a3a62052a7ac7b90726203aa12c723284950d64069434a42b4a443ae4df5a42a37d2a79d25729c153c618781dca8e7104c207924d28e553be3f282fd041a0cf2a76c05f018a48c404094af014a53ae22b8751287153a63a582baa9cf005406381a304120292a72c1250a8e043aa71c6e70dea121a246c48d0dda1212a70c12701ed49061f783eb0e424902341c683096a1042a6fc6ef0e021222260c7c50ce512ee25d84c0a9bb1d1c41154db81ae13e2a6cc04b0b01535e06884f6a9ab10d420a54d38dce1bd424454398e4a50e2a68c055009a13daa67c4211085533617994a0a9971f943a5820f0d1953263768701050d531e1ab83caa98b11e423f87029093239c42454c381d21ea2a60c7490fca1a32a5fc2f30f5152f62558414866f037407b4333866e0ccc3d454bb86721ea2a5cc66907dd52de0308080a96b01b40a654b3879e49b435983ee85ff0bfc00f54b18ee613daa57c05f018a029a40bd1d32436205aa56c80729561b944498931102d52ae3c1878929534a2ca53d1f106e55296230860d0b39528e11881f4a9431f6c19e4e45804a009c722491791b61fba45ec8bd122d527e1249230a93b141427e8d7aa9371f3c2af85c90a6152668cb91930c5e43faa4bc847121952563c38372a92702d405990e8a923016c048548f818202dc7eb5055804a00a40139054a91b1f94348548b8e76090449454898e2e1edc4075487a90e32043df8da4a90f1ec43d98c58a90b1f44959929d120949b6217926ca907236c497548184f207caa3fce5f06223ae2a3ec0310056121a447c3ab048248b44478376a40f203417d9206a8f704ac07e5479825e15ec02781c2a8ef031c05554758e92083434854738e921c0aa38c061029951be033814ca8db1cec40e546b841e23c2a34c0f3062d4efe9df92bea86f1c44a1b546787aa1442a32c73b1829518e3e58818a8c3157c2ad8d9ca8bf142c1c1545d81c6043aa2dc0e3042200540a642a9847a0aa29d1c34d2745322e64b84c71915475612091d4a8b3232c41e92f712665132a2bc04b01ed479e39d91e6a8ab074c32d54538e921f8c206868aa8a3076c3de865aa89f0ec440c544d875e206c40c86db0f0e0deaa24c3b12891512e1c98906a8931cec40d53a385e64e8aa23c3530fb623c417d880d24f60e0c9d883cb0df6095411587a9042251163fb868aa7f30e949fc54438f9a240a485c3ab0482242aa20c39926b150fe179834d065150f612382bca8771f143d45439848e1c0a5b3c71516cd50de1f0865e9893152425e4c439886131c624543585ea142c92a543386fe1ea2a18c45f0e054e9e3e293a6915f4a1440c487990f222baa17c7e30f5150b6269845727d71d249f5542b8f8a4822a14c74f1045307639d8c1ca84f157429a542583de19b25b3c71716cd508e1df82bca843095c1c3541f8d261a32a0ec3c12179506e12893e88553023439e82a8a8331eb43db8d9ca82f211c48e541580aa01442c152bf89fa4afa900c7c32401504e380828a986b30d463d839119a530d61cf83991869504639081f28c33115c30c540f809a01440e14b5196a20e7c1cd8ba696a331ec1d08b50a81b4c74169540b8812007aa04c04b09f1501e09a8374a80b0bd4195428185021c0a9e4c4fd2791500e0f794018e4619ca9ffc72107dd4ff611f8376a7f71d4438153f984960e0a9fbc2f50f51) (q (ReplayFast.packedGroup 6 0x202c3d1879b0f2a53cc6568135075e58c4815817b283958c6287814b00c216447cc8179210906860df81a1293f1694b1841a1837e58fc0d092ed9ae2485e2e18dd4834306fcb2196452c6a170c0d041e18faa15749e241a1837e06846c4860f033a4bb20d0c1bf08b60684512955519460e64286850f003e1e8c3ca880b037606f4b1e8d850f5a485c496883b293e4d644078d7f0e2e4ef45bc805703c21c1433655558f4e552caaa549fac661c743b987670912527c3815633902220d290bca2508b658cc6b181a10f4e4a5468f860d0b3255540cf8ca326e6360cabc83ad242e2fbab1ec1bf08b658cc6b1880b03421e8c3cd879529e61e9cb2392951a3e1834b1e5647837e24b441d83c1105e48047358d83189e328cb1bc70929e958d640581bf2c8a116c0d087a30f361e54a7981bd037658d43d396330016050c2cc85c7034e183c306954b0b86358c6518d1f1b121f4c1cc8739049a2de438b963b1b0a58dcaa787b90f6a313c6bf835b065a19a4a7e563b8f5a553a126c07b049a01c2b1ad64508b658ccb1d963502861662b22c5c50b8633aab1ad6330af601243ca85c70c1e1834aa596350b863622b1ac57b087201242bc85c31ac6347c3e985c50e7233acb1a94fd0e0a35fc3da954f0732328ab21c1a5037e361c2e08d0908b658f2b20d3771c0158fe2dd85bd0b6e35ec67a845b034a58f60ce8598ac7715ecb1a843d087258e63929231091958de3cd8795078e1ffa71dc3fb0d2a38ea0d0c59b03421652b1ac57b087a10e424156338c124c4ab18c5b10b56361a8e5d1cb2bd61ea2b17c551021d493625d926d2c3a49343a484bea98703aca61562d8e4219b2b15c1c503fd58a6a628080ac4f10cc02b562580b60242b11c18d012158860d281c2914f229c020489d895e032c053428f8ff21fd492e4285850a1bbc14746858d0a08443a286cc8adb22742b647fd88760fba098c1310ffa11042bf561f819a48c2a1dc2f3287558761e7842f07d5586e23e84f0ac3310e42bd46118fbe18449955617833a5172b0ac1ad29d9584e02f80c5010158462ca806f0295258e4b18056abcf0374af354cf806e533a29ec7c305ea14f2b07c00d00ad58360058056ac17495c07b5609883a125c26855fd835657f2b03c04b009e160aaf6d25d2bd9581648088e30d01580e11c86caac031d2434655ff80c6019438155fd8a8a57e2a5cc43b297155b6114956c8123126404855fb834653b2afcc12528b957de0629230914b00ac06680568837106c1e683fd07c6227c452532b8e9a208a29bc7cf09fa1ec43f8890d114214da67ec7ad101d168699585a119fa16d42dc8ce8a6574cac2d0534da69a170c2d885c519d157d63068594abe712cc25a8702855f0abc159870288f306aca2e408381a211e40328082abe300742048210abdf014402986870d99199e3338330abdb04942a2810e911720e44458344abd7152c073810eabd3105420b804f002e02a2af3c12b01ed488e0279222abcb084400a80a490a702fc42955e389ee13c4af0c71d0915577e03482af015148ae06b922aabbb0ac410880150151576e01484251089023e02d808e864b0c94ace488d911a3cc40ad8f3cabb31bec32786551d56020402680cf03ea0a1aaebc8d511c55756033929aaba739fc31b8e7a9d571becae94e439c863aac76883111c95574e14694a30515574634d8d8aab9f031402f80a4ab9b489c72f55cb805e00ac1464ed78c6e3b5aae2c6fb0f4a193c32a879305160a1cac195c4ab93004c07b54a38c9e1954a5155c79c9e0caaae2c32b03e9393e08f80db01ed390eae28e4f0616390aae2c30d061e3ab2774cee70c6e3ba2ae1c05f01515706ae08e9f1d4a18ac74d55c1ab823c443168f12ab8318dc3178f18ab7f396431b8e56ab7b3a5c0ab8e76ab771b944498378ab73058c730550b8e0e542aadbc113244e3962adac4970a56346aad9cd8f0d2a365aad8ccf319de1a5c67655af81ba03eaac5c64f0caa562aad6c6331d1956ae04c84beab4756acad18e9eab5718d43198f10ab53193c32a823503e9569e327865307dd5696117833cab4718c474d5583805a560aad0ceb91cbe0c3c76e559f886e0fbaacec12901f9566e49691ef06e922561d68895120d5666ac28ea8ab2f05bc0b98e20aaff55fc3ff55959d56195c7695565ab2a38940ae816f1c465594710559582e6059c0bc8e612aca3902ac2c15d2b09214e4218852a7674ecc167559386620aeaac8c5e915e9563e0a1813f253556362f78d2eab1708cc0fa532790224ca499355899d1a3a241878e40ab0f08ac10855859d0e05bc0b98e5f1c5a560e06e958180c24a6aabfc64f0ca2014c02886c8aafb035c27b557b8e9a185436355798e5a1f2c94554258f8a509296ec5df0b9a32ca65eccb10ba632f2460c43525b915be1a388c10add55de41c888b247d55d637386ef057955ce1d1857caae310cc2bf52dd845e4b7245fc3cf07dd227644e88beaadf118425f45558a9a15543d4485390a606e2a5dd1cb297555b60e481f0a937033c918514585424512747c505293539ae18082550705389e7358e2702be05647268e8f024e03e2ab5c673046a4822ab4c4cf09962f4aab3c725051950860a49420aacb04ac07a55078f5e541aa22c7d7288a1ea2898cf95226209848b155638e3a13ac0668488aac3) (ReplayFast.packedGroup 6 0x5984a9387cb105e3612b30c3ad17de1d1412382baacbf0bb43718c4eacbb1c3c6c35657acae361ab2dd5291945595e3848d832cae59664148d88acaf1c3c6bf864f0e2a33ac38b8b790e12360c0fd86d10e0a54a4651882f1b0a1f2c3718c4f05da0e4ca9383af075a2c045f7820f0e8a091c9868d810146347cb2b88150bc635c4405854eacaf1b4449888e70d020fecb2ac10d1ac5549e36886d529511b8e179834b2a4d1296046873d076217bc40e893110e222a415686e30949594e2208582aca315442a1562d887e1dd411bc2370d9d0c96094832487df0facb1683eeac9f03440434325864a582ab26c05f295e1d44052564b8fd60d1aa15c1f1285607caaefc7c10cd94e3606480a92bbe4e32b24c687082112be06584af035a4e7ab23c7510979590e33481f4ac7f18ac24d84d0ac73493cab687c52779587e38f877887c700141f140cf819e53caab1d1dd09a1557e37b870109854f3e9e786c4aa4b07cc00e94b8a9b31b9c37b828690ab21dc42a5479819602a2915c23724555076037806d0e054fde06b82370eea0ba2965c2f7003d49063a184570e3a1c0a91ac92114d7051c00f48d3824229aa2b6c56d07c5234640693f6914b1c7422b9373055e223e064938e8a830bcca9242bf8862104215cc2b9162e2bec2ee8b2085730ae469b85e51b610ae62f585e11a89065602794d881ab0afc37b82b881a71acca654063834206cca4f819500c635c45808d872c8a116c46880d31b1203545f783b1114a347c29e93af0bde0234099854102f205ec793888f201203340308ca3074a48c2452c1a1032a018ca4f8d711b0e591422d91e928f11ade49a881a81ab06840ca8063293e35c46c386b72c8a116c5128121259a503c0e188a5272e0354aba84888d6f034c6c4964508b6202c58092cd0366022406386b70ea202849208133246a16542e386051ac6234c3e98d8311de24cc4288197075e1f2465152358ea2116c4058b010f2a1e9c3cd87a30a0e48d4a1c8d6311a6506c9d88b790bda1f4c6c18c4f071a1c5c39687b92a9d490622d880b25ce16642cd94ed095e143424294df24811ade9cf853d8b32166c283861e825f1d3c12883c90579034eb22845b205651e2031c195034214f42e1949f1baa018c2ca850728f1018e0ca853d293e170c6ea85c11a12068409780d300c6170c2e08d09283a20d22a0c3b1011a3ee2031cdff14f24b34a07902b0c1636e42ae882925961adc03193d5081e3ecc24180170a81018e3a387dd0ca2202c34893cf0d161c8424184890e060f9c33280cd00c648c40e7922f2986007a35bcdfb1a9636e46ff8df7082a1b341fd869b237d034e4138195293e170c6ea85c11a12068429e812101a511fe405847f00c24b9caff4485ac72120a069ce01164a4b34a0781c3114a121406380d501a6558c2448fb30c72534c6fd8725097a2e6c6a592870d6e305a242d2cd281e070c45280d5090951e6090955f021e4ffe287859491a71354469505983ca0742242c48520af4ffc2444fb3890a122439088be8a831c94b0f453da93e170c2e08dd508b63422097c12f0386013c2c180cd01aa031ca3c949f281e170c2e08dd51a12202c28388d1091212142ca86e90e421c9430285411be20fbc5cd8d4b003a18e40f9853d18de03cc0ed905920ae12647d941958b6e06527d3cfa7032d234eab1871d11a6070c241963d8ca6193c02983eeac6b031c9cf555f824251aeaf584790b3506562de8194a057141c30385949f4f214449948d1824e03dc19b80e10b3518e600b801b0a1a052c2cd4195a93e35ec2dd8cf508b60684815859b0b2a171c7d38da70c7206543028da711a25134a0e8d9ea89b1d5441a48d19a522c2c4178d9f2596432406380cd01a6537c24494d3057a1c945fc8b810d6f02341d882c51ff506565858d6d0fa6157c6d18195289223bc9758bf91b3e1adc6cc419582662c2c0d9893310a206541d78cad028e553231ccfa71b4e527c6bd85bb19ea116c81585950b8e166c09981a1161606cc31c86051ada1f4c4688bf90762513c49988510329234e38e874309aa557c24183cf2492104c45f86b107921de2468c1a1293e35ec2dd8cf508b640ac2ca86390c0a51e46b68fa71b4e171c2cd940f0ea223446cf95630e3a135416e81c3091204b403089190782571491848d18fa616ec67a845b1016068458588ef125a47bc3e48cad075e480c77d943917011f2617d83c1276118e67d38da7293e35ec2dd8cf508b640ac2ca85c70b3604cc0d08b0b036634a4b1a8d9f099618e446988d123de474ca2488ef25d651345fc87c90f963664656946b1b4558d6a4f8d7b08b60684a0ed563219304840e14fa7a93e35ec2dd8cf508b640ac2ca859b0342181c97f9479219220a4694949f1af616ec67a845b101606846cf92cb09963c44a0e874f28720f048c9817d1f4e58c606694f380c248c2a0ecd2916164ebc5fc808d20394326a4f8d7b0b7633d422d902b0b2a181ca798d6ca057527c6bd85bb19ea116c0d08b0b146a1e6c2838d6d28f240ac6d392ff105234a46cf84cb283a1644aa58cad026a4b2c86494f38abe209c6d152cb81aa4b2c27b541da5fe34a458585d50b32209ca148da3275e2fe42af808d204140ae286850f0b7633d422d8a352056552c2cc8149003e0f04735502b83422c2c2838d6d0baa)))) (q (q (ReplayFast.packedGroup 6 0x210abb0c0f313855d7e0a29298adb7134cb6d575d8fae1a2abadc7970f3a1ffabacc7212bbd5d5e22286e4aeab1cf43725753892e19e2289c7ed0a26541aba8c69329955d3e3808288addf1cacb77574d8fbe17f4a14574b828a1202ba4c1c904215d1e395869b0f9a19eaba2c7df2a755d0e34d87cd0fdd5d06390866e89030bec24056f382765bcab8ac64d2e29495e92b80faae7f217c004573d88c217d42cc573b84a6093c00f5739a986052ab9bc46125a15b763dd870b2dba4c02a1fc7c3287d4b6e0d8809725b55cd60fd867aae67246c19357318a0e1ea2b97c73511915cb62fc9556ae5704cc1bc52678f62499ab65c7b12d955a9e3d896a6ae531cbcb8c57278ea21184381572587c2541ab91c06102a55c86107833c826304c43235697a9965a5c2a152678f9e499ab8fd4ff0ec55c7631c85f92cfd5c6e2fc95572cfe4872b8cc4c90eb9542639786a50e0e0f8426495072a121d72b8bc6dd12055c563ea8902ae2721c447482a50ebe507e0fd941eae2307ec19f833cad4f19343e696a6acfb0bdcb3e48c58e8e1f74346437b900e2314465890325ee1b7c1bd45158f621452b3ec2492cf95c3e376870105195bb622b96ec9f6712342178fb28a2314440aa570d805e00ac142570b8e9e1b1ab80c4c12e0219b2b84c0170036052ab83c1891ff55c161e89700a84f1f3ca135703a8065094b80c43b07d55bfe38587071a155bf622b8488adf71e24372454f8e3a153ab7cc0770e3209aab7bc7190dc95bd60948336ade713fc2f296f1889e163296ac72f25a95bbe34d875eaddb134c25f438784a20e1ab75c74d25755ba670d96e79c0e1a5c70856e58d4a3852841c5212105120695e86f7257511ee23d84810e055b8e352865aadc357fc04053b9a772018414656df8e0e1a94a8396ddaa121d7ab6dc45725a15b3e37386f509055b36b66816f2d9d5b66398875eadaf079c00f56d5abfe526ab69c04111621342b68c66d0ce210bc1e7872107d55b3eb66816321354596832851d22c94dae9b5816f02e63cfab66d02502ba40e2b65c7cf0aba1fc2ab8c40b003d4f462bf957127a15b263a792baad8f1bd42ce56c581a253cab61c63f0b295b0634a8e18ad7f0aec06a8751273d4f1e37b86fb0e024f1ab5ec125021d5aee10794e889d313a42ca56b98d363812b5bc06f00c21222b5ac1450bf20e2e1c587010b315aceafb939f0196534a48fc80d257a1ea4a618149123d4ba615d92e905815ac600b80a6ad5f0c04b3692bcad5b526c06a56ab824a15fab54d1f30dee1b1a288c0170a215a9e40284ff120108b6028822d01ee0cb20f0c7b103c1554e0a285f92aa64a9495e56a58c02028c0d8556b8ce655ac0f856a391ce1a02b50c2fb25ca141c0a4850d260e082400f569f8f961f4c6b5569d8e3a1d0c22b9373097257dc45f8486a5a31d44968569b84a24af2b4cc0610109515635287af0e0e4b3cabc82c3126251541435697847210d436754fb8f1e53ea9f7c24927dd5a5699d88e90cb6097c3af5693841e59cc19e801b26055a4610787e529960cf4349833f0fdd54363a582bb2a1a1a32b47c6930ebd5a361289254ad17026425d568981b6043a0e8c24f04120742b43c70f0f6a196ab42c5970b32143cb41c467003d5a0610681d0acff14342328594a51f116c947567d83c60742274c7a30e05138e27484e2abb71c1c352933b11d2541c238875c85934b3cabc82c7059224c4aed8871006a00cc156567ba3de0deaaedd57912624ceca83892f11b64b3c35287cb2cf21fb408e95db111248fab3cc6a52cef245cabc55bb900e56ea967c72d0e0e55e435292ceaceb08f49bf52ef8e96532c107869325dd47fe3a2824705ae1c7c15d8331050d1e16123871f0e051b662f3813b1036206436d86d90f0a47fab39c543299659c621a840eacdf47d49429448a48b1c7c23092449f4f1cec2f7808d1f4e2072a90c5072a4159b600a8019029959ae398873b1b41546ea8d875eacd30e7411e82c523ea4dfc493c86b124d4f5e9eb928aac9753d4978944aa80f0bb41c89406aa1f0bb41c7950eaba31a94ae856058c9a58122b7c11d0add53f63e094fca8bf2034a2f456d884a15b2aacc2572ab151163289444ab8b1ba4ae253c58faa4f12285c80d0a1558fe0258336ac770474b255623885258faaecc0b72c454b763e5963a8a6f157429b4cbda5ba32f2a8bc6e92bb1544e39c95128dc31b84a8b54ab8dae52aa436c73110d9246e114891aac7300bcb1c454186961502b12c0b72c49024605b8090a877193ca1d4685845e1a12b33c5bd2c8918e62328638ab6f046cadb558180565602aeec0c92bb953c610f94f0a96710eca5953b58f9a4ed2b24c4352c91590e11a9642849b117412655f588c257d2a83c7072a0d3aae3748eaa8d0710d434154cd869a5332489c735122551d63f29474a90308c4a405493816e524aa47c0c3291d4e963e893a496cf1c245b349098fa22422482c7d1120923c63ed88f0ac9b0314b2655f780be57dab32c127066d22fe21788beab870314ae156638872569ab30c7dd29b9500e3e29402a7ab10bc9ea525b885e496a927c02f249d4b2e3a880a305810be617c92caacbf07ec19e5657acae2de438b8d86acaf361c3848d832cae5962b2ec60f1601595e6c387091b060b94b2e8d7f2cae54a465183992cbe) (ReplayFast.packedGroup 6 0x37dc77c92e9067a1d1419f97431bf53be6972814714f2052494d880d03f60824ba392a71bf61c6c969478d8b8629e43c68cc91df22c9490b9189aebe05148e74ef98b861e34664836718de21bc70087cb0fd24624498892f10e203cc90b8ef91b7217b4a134ef9aa522e6c637839b05f6380453c87e71df2305c39d823d287656bc83983bb07820cf481f81fb055a02340c48d4b0c0a4212a1dd5291736305c11e87e705f60e148fb8d4b011a0ab41dd965e9df3141c3f382fb101a4ec49728149028e4a6c8fe883507761f1c38d833d2f1e4b4a3c6c5c306ce31bc4378e010f961e340868b25231247c4a03478d8b860d9c63782ed10de38043e588030f621fa42bc8db909fa15743c68ef9071e240c5cd892f25164acc39d97e51bed4626700928b2f9a5eea1b3c5c306960bcc4378e010f9629e4c038cc906ce0ebc1d68b25182e04346dc84fd0aba485c8c492e3a6ee352c94a97a525c624ba8c4c46130190d9e2e1980719920d2c4378e010f96200c3d887e928762c9408685791b7213f42ae8ef9106a604460b873b04824a2c497892d120647bc1b390c106ee0e545cd82e524a10d9e0ae8367220a0f048c458118fd20bcc2e1943b164a04346dc855d242e21bc41a84fd300e332470087cb0f626044497892d1166236c8f7969124ce37dc34986971be21b8c3e2871b24122e6c1ed823f072a148c0b18376b023206495985c726ee37dcb9b8773299550ee2e1980719920d2c182886f1c021f2c3d881352876305c39d8241251624b48f7920306ee2e6c1c686e31be20b246fd97fb85ca018c1e5543b8b8621bc70098071992485c1a582f30f961ec4be68931125e24b447388db23de5a449018df7173650ec3718db91be21a5c933543b90160bcc28387e728760cf4bfd8df0af9b05fc700881925665f342f68df7259236e2c07c73b25b96036306967f0b3216540a1813f0f36007cc05c209067960263d382ff08ca1672c03c2fb2e660e8c1a5878f2b8d60162f68bfeb00755c41f383d8b0031ec42b483430fe15ffe39297fd85aa0a22b41d67f2d061652bfdc1fb2fd15fde39c85ef10295fa634b8908a7b7514c9ed953885171c7c14557d785ca1c7c98682472fad5cbe326972ea84f13f445c9426afbb1a5ca2846818e661a029afc397047e1c5c9af4b118bbe2c42a0fc3ad2f7921be3f097e905f6170ca948829173637ec38692172a8e352cb99872f18de03ccbfb8db92fba1d1cb3097ad0b8e2c94b498531182e21bc47b82c5047a0234a0f875eafef1f84b9995471a9620a46fd952917360bec3039689252e1204b548c17164a4ebcad783bf2fed5fe68f28e6b04215ccea9482fb07460d2c19e8e4f2e655fde162808d1f6d5fd6028810ea83f507c15357e98fc21fa490b95470b8633246a588292fda15e46dc97dd0aba1d1cb3097ad0b8e2c94bf48135182e0eac04690c1275e4042bf9c2ed2ee15fc6120837883cf1f140f3832cafdf088cabb57e7a4ca5f9abf6d3670dea40aabf5c45b205514c63e7855d09fa22e446d853127be499abf4c7cf0aba13f4a6597a50d265f8429851db8d365d0c8ed875eafcf0eac0469010a9130e5ca44541785da505ca7a57e5982e5f8e12382d52d755f8645e9266afbf1c1c37257dd9bf6352c6dc81e11bed577611595dcafb70eacb2557d9818e029abeac7930c9e493c19451d587564752620d7d518810bfe17e82feafaf52bc14557d598da132462357d3810a5a64032859aaf9f0514be757d188c218342cc57cf8c124962be6ce01164a17bc6a556d7ae025b5a18ec31d0f515f2e28386070b395f26b2285c11a115f1e017802d065d5a263a79366aa8f182c99553678fbe551a08fc11f2d11215e0429699106f095c94c41edaaf24d9cb9241e783da079c10842f181460352177c2f105de20dc42b81dcaf8b17b46d457c3828a5a6abe0c74309aa1de23c6c8030f195efe0519372af7b1cec94557bb8e76305ab9dd2e72e76166abbdc7e52679564626a977b2f4d5636ac685ed2b215636ac68b10af6f1cecbdb57b98e5a1c249eb551d8d4a541c28c87eca957202c3a2923a8f1b52ac3c6890325ee24bca8e54ab8dbe52aabdad7b52f7217bc2f38d38af73375c2f28d4ca8b304eca2c96f2af6f1ce45f157b5964e2c642f18af4a5a71d1496947858e8a1e1290bd49f242d5ece326844f2e5d5cae8f7972aaf635c2c3059672af5f20243a7923aaf5b183c36357ab87021c0abd4c6b10ef15cee286850f2e761c0aa3ec049006200ac02195e328f95e9e38e84d52df95e961fa83fb0a8637dabd1c4d508ae121abd0c1fb2e8d5e7e31a916c8c2b1854995579d82ee3d3229bc33f0a6d5e6e3868268af331d1c34557978f9e525c933579588720fcab80c031005e19cab6bd6d72e015e4e27e9426af234ba4bc7c209254d5e3610482baaf171c74bc4c45b09115e1e3f697858a321962bc1c7e506795e0635894caa8871934a21577fa5325df60a0813d2535142e3f3850aaef757dc25e5779abfe0212bbbc6f90f515cb60a2972cadf75bec1bc56db8c025b6abbac7490d155dce17c87a8aee31edc40084fd2e295dbe2308598aedb1314323576b8eb646a20e8c01505fa074410481cb0dea1184974452d8a5a240aa86c20b2a195da6927832caecf1f6c3e1834d0ffd5d963e0956aa9f31e54a7c57638856)) (q (ReplayFast.packedGroup 6 0x36446de98b58b6e0d9ac3dc8b90a6936f63e28dbd1b215f86046819aadbf031c052539d8e72178c40a4dbd9b7a1f144198e069b7b170c9ce882b31761f143ca8dbd30f662d4c3a86a527da54842e38dcd2fc25e4a6dec5c10f8a1e54b6f8d0b0b56376c9f695210b8e36f4bc6d815256e5e4ab6fc72d0f960d743ca87072dbe0b0cc6198152af2171c1d783ad2f1a4d342d58b1f181a5b6c086930eaf1b5c749f685950b2e2bac4fd8bdb0e021bd4bc6921cb18724c4497933b11b65472c5dd39d0b8620ac3e28795300e336c66685ab0b821a946618c8f27da54842e398bb19715b7e35296deb1832b3c1628abaa73b170c3e1939d317f16ac6f4539d8b861f0c4158e1f0e5a1e542e08d1727da548490285c70c7a17e46e487d3273a62f6c038cd6a73b2cd41ae922517561c94b5b939cb1776054a419266922f1f2c48b9814b1731cbc3988be8afdf030cbf756df8ebe5b7c47b851911b654caae8cd8d1b3a1a5c6ca55b3aba256cac5bcd9f1b461a946c8565facbe5d1ac5ac82b1c1d62ce34d86951c1554763e5951cb1631d3425c58af80ce4e72c56c72d0bda1f4c40a58ab8866104ac54c4610c161652c53c067029562963ec87feb1471cb490a88ee85170b9414558a1a756088c11287eeb13f17bc963589d88c261aac4dc5d331331f4c47758978fb61ffa668cca719a162560f3833c994f170c65358938bf24fb2c48c7cb1029623e3499450b11b10f425d588ba4ce520c884588984fa033abeec12701e95f567af817920755ece349866ea7f7115c26a84828ed71dacaff46d984a24fea22cc3af0db10f9622c83e4af631c4cbee57a98f4a5f52b93c8052f654b4e40692d2ad5f5a24bd8563b84aa5abab11c80b2e4d153e405854eabb302dcb11547d844e58ea02dc05b2bb150de38d97a8a6ab4d54a3e542f901650ba3ddc7bb286d1a063e88680af471c74bd1577f8df65dfa980c7bb26015bfe38496feae6f1834b9b568185fa5a02a28c71328a155463da9550a5471ebc9515887809a1b3a46ec71328a2076c46e58859802307c1fd8be6a6e34dc482481791ed513c621e84f0af331f74bcc588389aa12e2c40c5c30b8233eac3fc5f727d961f61c78baeb0f7170cc3cc5c11a3161de2d58daeb0eb16ac6f658738ca21cfc3bc95ff05ca526ac38cc211662355c0da808d0bb23f92c37cb3130622ca2c36c6b10cdd61ae051921e9a1b16e468658698e0e546635295332a32619aaa2c72b0d365512c33c72f09961d72c32cb2f0d362cc2aa2d545266d525e32594972a654b5638592d4b0c7157c6b640d981320362c30c4cb0ec5617e396875cb0bb1c2c5b5523b901619443a5923aaf531cfcbd4552b89061a4ca95585b99ba47a467354318e8650c2babc7152ead6166325871130a5615e09984610bea1672c2ac6f50915614e403873b04821b92c28c807047e1c3437255338f5e54ca61ec4cf1879613e204921cb09b1ebc388865ab097028c16a943d8ea250f236cd39523e21b62c24c5ed1b5d611e0df96a4b08b319c1d38b92b087091c3a282d7057561061fa8904b07f1324694583d8d36244ac1dc7430e3a13541df877895970e445de4ac19582514c565542d8bf650b2bb6c7ed0eba1564bb658038a124a84c01801e85530b1415458378e424a84c1b801ea3b71cac8ed5839811a17bc809583787ce120ac1ac39b306708f416296f8adaf1c6c3e296d68a27236c3d8864b0a25549ea9393d6af9b115cbe645138a26240aa17c651285d0c5e0798391062d54763d8951cb0631ec41f0951ead2b1a94b4a547d8e3a51f2c17c73f0a6151f6018802b2f4651f2a37d5710d214bce3a792f2835b06b4a37582d80960ba2c15c04d2d7d0f9627283e5090560a639687391a9104b609681c2b04f00c4015848aaf6f5edc40a542f8a0e50bac12d2e32af15a8e00c814aa7bf11143ae93df093d22eeb5188bab0474a1494a550d849e5432c10c6072cc1607e1ce93d6b03b090443757458c0e5d12289c7b10d4a144aa8fc6a52a3e541ac0dd5af01f60c0c1c25819900e08fcb7bc4452ded4ea63d893a8a54b051430492a5252d605e34d8678b02b1f2c47758138e5a4422b4ec4d52d395bee1ca823f0e1a5beac08c45b0905603617697978f6213f4bcb5347a68e4dfabbac7e52ee921fe0ed945110fe0c62bf2c3b125155f363a184d52b2222fc24157c9875e543abddc73f0fca14c2bd2c1db07364142a54c3ad0e760904a54578f875e480c2f693e2aeab141c9035717a83a052aacdc135075e566c945543b858a1d7a43cc223059e21e426852e38d4a192c3e588030f6224c4497933b11b6144c481521781461d449688701057946261768c7092170bcc1a5833c86f704ec403890b06f62244b8b858c9df30624804486f8e7a1114464478d889e5d521b3c5c314f23be4592921706ce46246644367a42e170c1b38c6f01e63be4592878d10de38043e58a790fd20d741d68391021a305c2bc8db909fa1574971860d0ea2028c2309737243e040421880fd272e41e4a1e83a89df31e342e1836718de21bc7008a790f621fa40bf83af0762332460b880d04a24b94ad780f3242e05240a3929b1df215e46dc855d0bda425430f883524825f2277cd2e5028e29e40a4929b04a20bec0bf87cb0fd21f9c28392070f8e47a46a597f7126224bc47388db2d22) (q (ReplayFast.packedGroup 6 0x8843e1819b1177170c6c2419b9066066a439c40d27d651d4085845e909f206c40c86db29291eee38084b30581112e16182bc888f183ca1442218f86088470f8829033508863e1878f24e6309411083ad10e508863e198bd0f8649cc6129297166a08846e487d30bda513c4998851026a111cbf08d5a888f1f0c3ca84471bd2368c8fc85b71bfd111e3e193cc84431f0c45d9273252e088459a8c251b4604d42d58de92a4247a46ff8d5b0bb606d47d3922d0f0e59ec42742218f864a5c59a9273184a368c5558aa70da20c143d58d170b4e37a49e98d5b044247a46e442218e76200c32587d309fa17b4a279225126224bc99d985912061eec980844b088e088417753d3888a17bcc2c893128914b1e30084baa52f1f0c9398c251b46066c3ca810d1b924a5c2ef85e91bd257d46ad52978fa61cec40e892f117220cc95f8dfea4e71f0c9398d5b0f2a502c9638b350f1e066c6d192971bd2624c6ff85d731ae242c0868e1503f637249bc83fb257e49f434052c78f8649cc6ad85ef2836335c1d7819b2816368c3c98e3b1bd252ac5d5920325ee24d4963527383361f0c6d192731bd24a5e41996c6a4e71f0c3c88793281653ac5d5819b09aa506c66b9737166a480c3e1819b28161354b9b8b350da21e443c994eb17561c4c22b871d2836335c3d58893267654ac97b8935075e532c9598e149acb1374b9b48bb8f86368cc5f87c30f1e21cc3e1819b0482309411f8bab0f26368ca5592728c2b22ec29d419b8f861e3ca9c819b2e6632aa0cdc61503361f0ca9c8d9d0e5a1b446d1870f0f5635945848dd3873204d49eb878727a5359630a819b0f8654e46ce872d0da2368c38787ab021a5a7cc6f46158f8654e40cd8615161236743968dd31af228c46d186d10f1e4a5c65583ad07322fdc9ac8d65021a242c4928d972d3e07ec473929ea52f1b4438787c30f561e5c94b955b028a5a7c2e3857d071a553a30ac3af076218545fb58518c4620d2bebc3a32a6154e62e195390b8e374c3e187951bd24fb493956978ab63722a9cc7c32a72374c3e196970b8637a2b4bc5c303365a5cbeb86d10f861e54c3f8e15319637243e9929509fa24bc45c85c11a2e624c22d93ed240a14ec09987c3166a4a54498887107ea61441ed8543184a0ec41548bab0e4a18f4241585187ea4a54499885112624cec3d586d10f861c1c3c786590d266142c65c7c32a4249cac3fc69525d624c499d88e72602244c68b95211b916146345874b184a0ec4bf057d78f2a47e43e185c31ab55d4e3ca91f8ad2f1f0c2e18e1aaa7358cc0cd53cd8b56368a2b8c7490f8a1f0c3ca878f0bf654e420685712799374e3e185ab1ba55166325839730a224949ac4e3b8bc651626e9c5b11b4536f6396881a8c2b506c655419b8c2a36f43e18dd30b86066a683c695122518562de819b9a0e36f430a86d10f861e543c78da31c362cd4b4b8de930fe37fcaa38d5b0e5e17640cd96891b9213f42ad98d71c7638520cdc7c30f1e2cd4612819b10e75ccc66b419b8f861e3caa38d5b011a1e54c3f8dff0bb20eac120890b03f60ab44398851026a066ab63c59f1bfd5a5e3e1882b0b4a37fa683cd072815522e34a91b4a8171f0c6d192738b82345a683cd070f8647562e28cf29ba720ac6c24d079b7a1f0c2da882b0b7e341a6dec7c31b1f329470f4d658f8a1f0cb4b972097e35d4c3ae46158da21f0c3c78bf11c3e368c70d861510561c1c6ad8dff0b3e37a430796611c2a1a54c3388f711ca244c0868dc897e31f0c5f88d651056363c6de85a31b0936f63e1882b0b52363e6bc85b51ba535965f887c31bd616a46d24d218e92083425f84b9013e502a5f8c7c317e232962e18da497e31e543c7860f24e6208a3c4c297253d1b463e186d10f8a632c6c746d1b1961f1436898d919491b4636898cb0f8a35945f88dbd0f561e246c983ad0732522a3c4d8cb0f8a36f43c48d730b4620ac6bf47898f1204ccc6587c50f2a5f5c3c6d7ad0c1e5b1a3c4d8cb0f8a36f43c485c519d91e26c6587c51b7a35945f886d10f5663846b98399048220044078925123a486c1bb837923aa0eb43c48b031b261e34abd8d20b1c3632c3e28d6517e209043688dbd0f861eac3ca878f0732203c492891d11d2486c1bb83ad0756364c581882930fe551cbd68d8d1afe34843a395b330cd1b46c6587c51aca2fc46de86d50da21c2438a87171b1a33b45bd88292a52364c65287cb075a4a2c49691ef31c635fc1cc8dbd0f8a1e541bb85a3026648146b957d7826a2c0a6c5c92311b6249447387cd0f561e5c3c7867b2e221fba6b2d8cb0f8a35946c9878f1b7a1f0c3d598d7121620ac4148d8b03f635fc6c687cd0e561c24ad9974711ca239c47b89152a0535963c787c51b7a632c3d587930f22635c485834b1b1607ec6b287090e2a1c5c6c68ced16f60b7498694eb074e0f2c0d197d69acb1ccca0d8ca50f9663841d78b03021a35941cc880f25ba24942e988e71afe5d1cc71c8331b196386399941b194a637e1cc93d6b1bb1d142a753db8f561e549ed58db88c21672c6cc78f2e65635e1a59720ad770944b5d57218f2e1e3cb9058d5806e00d434058d38b6a0d9ac68c82b06cd633e4738678b19b4fa437b8822b197170c6de58c983f6242ac63c7cd27862422c62c74505ba1de2c5dc5450af136f63e287c31c16) (ReplayFast.packedGroup 6 0x22c0cd87cb0da221440cc8815125e04349718dc4965b20443e188350b561a44045819b0da21f143e18795312637946a198150d4a066430089310aba4cec6d79507285a147c3628e4f21311a463488833165a022c0cd86d10c961e5c3ca878f2cce33d438885a12fae57d46568d2923f61114498985311ce242c2528bf8a3f7066c3e592eb102a1ce439d8d2331ae2f7a71dc10d01152cb6c5a819a8d2320443e18691106921462b283668d234d3434888511b3e2b062e08d1290a31a443cb808b2fae066c36898150e0e1cb43528931267623a4a83875d098a2b0467a8cad10a211acc2c973717f12b060cd981512624cec36881990d4a1a4404593010aba043467d4851b07e33d2348c19b0da21c3c42884c50d22605439686a524292146368819b011621442fc81bf0c8d21462ac81990d23170c2e28cf081172144045819b0d221b443c78ac12a565ccc6694ac1b186605254fc40709712a6e97588af86ca24ba428c5c30d210f763ca878f23f50d9646d88e503361b443cb878f2799065e2fd93da8117066c045869106ce1f2c368878f06ca0f740cb8acf31ae242c59781fb0d2e1ccc33d88e5125e6054a05419787ba0d940cb819b01161a441b387cb0da21c3c9ac92dd124a248c399872d0e724cec46d819b0da21eac97188511582635c4198b2c90a31c3c349978687bb065c0cd87cb0da20ebc1ee88af26b10f761d783dd28c6066a1eec19b06ca0ebc09a819701161a441b38931125a4cec47391ef06ee4e54901837504761b5412283dd0da2066c352885110663082428c19b0da21a943e298d710665b9a1eec19b06ba1b4418287ab2602196432d802907ba074c42898d52fd2085417748518f2a0d2c4288c0d168a2f6c39283a7051a481403d832701ba052a428d8d71746343c16a8725074e0a1a1b2c19703361f2c39d8241075a207449691ef06ee04d4368819b032e1f2c1d6873b103a24b441d9359048247bc1bb813312624cec045869106ce1e549068b1f240a2bacb92940a832f066c045869106ce20cc368819b0d22065c2b4819903361a440cb856927a61b44045836707324a5c4284197a7a61b440cd869101160d9c1cc9297060a1eac0cb8a9f06ca214654d892f1172214454d892f11b6066c3e587c50f565b9c3f64a9fa7a61b440cd869101160d9c1cc92970f1e4b3c54d893111ce2a7c70898c92fd12a7e1cc86d103361a440458367252e4f4c9678a9b125e22e4428c8512f2637120cbd3d30da2066c348808b06ce0e6494b87cb0f8a1e543c785590aba065c9678dc5153624c4428933b11ce3844b7393010e6619e468983f52a42155c6f285fb1c76355a54dc19b0f962074a2787331842635c70841978732066c348855d0f560c14368808b06ce4a5c1b28dc527a61f2c40c8931125e239c46d88511c224ed49d2819690a324b495589310da2635c2b88c211aae5bcc6f295211a261114c2c419792662144498933b0aba371454f8a9b0ace1fac91f93011112344c4229521017e02d46f2813b032d0d963e598150e0e1cb4c1296792a1624c41b28223247e030cb4a82c910ef222443b82cea7a71b440cd869101160d9c1cc92970f960c143d5895d12c254ac9e98b30aa57066c0458691292b20cc1b354498886616294bc35f075e4a5ca05c83316614f4e0cc92cf2cf2542c2b385692fdd4b8e0cd855d09fa61ea94bd2e330291a463d586d103361f2c348929727a60e6438793592a9e4d9448e873323a620641d78ab915865f8c58253d3a52e066c34886d1300e2d649e9838d2892502c65453dd8e7e4f72a24c70f302a1cb43528931267623a4a8396870eba1d7c1ed847103a613141618c8729921c94241540bb00e022c4198ca2a7a7066c368870f0f961eac3cb93592a9e248c399873b11b6329cb488bc2a52f066c34886d10e1e1f2c3d583a12a9e1cec0cd86910da21c3cc0387cb0f564a5c5e183a12a9e1cccc6b8ca6a52f066c34886d10e1e1f2c3d5878f072e4d64aa7891d0e66474c40c83af12162b0c1078b048d232c2cc038cad075e066c5198a370f961b4418287ab0d22367c0cc92cf2cf2542c08e84292fdd49ce06195768d23022c4198d86894b07ec10797e91b3107f64198d7683331f2cc0a94832a65022ec0385bd0b6e0884939893310a224bc46d88b9126223a445486d10f8a1f0c656929703fa3664045873f0e92367cc5b8d290e0e619a045c19b0f961e3c04586930d1a1a2c0fd83f5094a34a4a298d6d0abe14e2045c2410e760ebc5198a3703361f2c18287ab0fde1fb408e856b033207ec8f389110446022cabb41998336157c6b6878f0d220fd42068d29011a128c31b819883fb08849398931125e236c49988510b6e32b494b83af146628dc473819b0f961b4418287ab0d2e5fa49da94850fda07f408e841f068a222442281b70116066294bc8e703361b443cb878f252e36649e6d7e92e224ed294bd8d717f14a16a658c00a4e7066c3e592eb103251241d78cd124e616d4c6b8bc2a4e7635c5e74ac195822b12916c73b102908862de85b71615066e11085bd033547562ed944890374a1440d4fa787560dda460c78f0f861f1438e87930f22490426a84571b0a1d0c4858fa7117e2304bd196d50ef13e9e3c7890b039e12f4034973304b136163a182dd0ef2242c46082b509792aae2e191d48337))))) (q (q (q (ReplayFast.packedGroup 6 0xc143d58241075a4a2c498869105923712348c871075a090404585c70b0e1d2452686d109ba1a449b984bf289233ea348c7490f1e022404c82ad03f64cf4a4686b9020248da2c3c7490e5a1cec6e28c0109ba083c2a187bb25a115a634b93c08acf066c0cb808b0f2e071c0868daf0ba60d9c3c7834b067a07ec2ae8107261e298c2e386d10f5611b46f09721041a303422f83ad1a4220cc262950b1bc911b634b98c688375b6c2d38cfa84bb09741a241c7b00e065c04581c708360434658441b832e04342d48cb8838f177c2e18cc2832f022c0cb85db0b9a174c0e3836595fe04346b041c78116065c2e985d70bb6071c3ca810d2bea346a0e3caef23d22bf20cbc08b0b8e066c3e586d10c961e540e383650e1e065c20d846d0ace1cec1d6928b1262614c22185948acf2b0c2f685ef17d647a45ef446d8836065c045878f2e66299220dd807032e0d9404585c70f2a4fb454d81970f2a022c2e393ed03360d9436881c7083617145ea441b8f961cec2b383ad2515065e0cd86d1038e022c18287ab032e106c39d846d1ae2601c6508241075a0b240fe446d832e022c2ef810d0116071c0cb841b0e76066c36883050f56358cc038c9f04820eb416488331ad1106e5f6810d0bbe2faa0cbc1c70116065c5f685e71585065e045819b0f961cec0cb841b25160eb4c0385688837022c2f383650da21c3c3258931300e161cc298ad8832f022c081852503360d94368870f0f96192c3d58d7115fe17bc48b83b108d624c4497933b11b6065cc038d7519421a5ca4298530cb211b420d456995b2179c65045678e1e192c49885970b2a0514221845b30a62a6a235c73b2fc90d96045846b06ca35ea235c08b08d62c2c2f685ef1ada47a469444a58d225212235c08b0f2a04346b685e92bea34a20e3c08b0b8e200c0cd86d10c961eac3cb87950f1e071c6c3941b195a0d2cc6b833d1b32129434b873311c6239446a88f706ca35ec9f68e4f19ea1c44c26865903a60c9c1d38b81047e23b4419846b0eba367a1b2c5e70bbe15a458541c781161ab4457941b31ae0d942b381c70bce204c1d78ca08acf066c3688b0515b21a5c3998d8486cb1e5c3c7834b067a07ec0cd86d10e1e0a4404585c70f961eac0df8833165a159c6bb86970e660d94bf488f711ce2454bb64b2d821a022c2f185df1a365b6c2d68ce6915f35c42f385df2caa2c02356c6ad03361b4438787cb0f561e54a0d98d710263604653839926b24f5c48e86db0e72486c691985706ed204e45792b28d5b506c5968e3b2132249447489230116204c0cd86d10e1e0a44c6b83651b021ab441985e91b2a348c35292712e6d4266a2086d09c77506c59683af0116204c0cd86d131ae2c1434b8d859b165102596c08b0b8e1e549f68a9b8b8a321a532cad90bda17bc64f91e9192129863529718922f179c2f78d1c916f5214959869187ea24bc2ab88db27b1071e6ba85e71609040e0818aff0bbe2bf2081c5e70bda3582045c79501161a4445b9893038e066c08186d10e1e1f2c3d585b1122e32841cc954f26ca1ccc2b34917a8364fcc5f68b770e760e8496e48b7838e040c0458797116e245cbeb8840916f066c08186d1116e1ce4387839925b9245e2de8ca29183527c6b848b7838e040c45b85bd1a3d22de08181c701161e54afa8841a93e16f46b846ad821a0d2c6b3972117d509b613680bb04d1159e5f698d71ae90976356821f2d0d071e2e1810282131eac3cb96908207200c0cd86d10c961f143e183050f56040c51b8a33021234a439c85671af6113c45b98b71b3e60543838199122e24c449688ed023a4cec47495070cb61d743af8425043e09740e384cd108122de081808b033622dc4198d870abe15a245bc103021234a42b38d7b0116066c3e586d10f561e3c9ce892f1172236c3f686930d2e3664419873f1b0e1a2c1fa8e8f0ad304346b645678212040c348808b03361f2c36887ab0f2a1e3cc498d8723f624bc08688b911b635b454d855f1b3206643f685391b3e1a4c9ee4109891e040c5198a370d2211a40cd87cb0da21f143e187ab021262dc6cf98150e0e1cb40cc8917126224bc08e933b11d2236ca83865b0eba1d7c212821f0186210c456950309a104263488833069623041d397fa82071a44045819b0f961f143e187930f221e3c2d581030e3a04242b38d4308ae1354920810d1b5e36149718c0d125e48b22b3c08b021a1e5404587972fae159cafa8c9a8acf159c2b48a9b1aa515a63ca95f50115159e0cd879501161a44c4983670f96159c3499337121a474c40a873b2bea15a22b3c6910f261cfc2a7878f03361f0c3ca808b312615e442887cb10061b4432587ab267a1a2c0e783f50ace13f4c1793c9125e22dc40a881912021cec1af85690c1a60ec8cb4569b1ae2f9a2b3cd35149a613ca524109820616ac348808b03361f2c36887c30f2e1e543c7873910660d9c4288815125e236c99b86930d2e0424beb8e3b0af2159c9718dc1250a0eb48d281ab2409159e65c982f19a10426368819b10660d9c3e58739102a24bc46d93370d2e022c3c78de1305e04346d741038b561a44045817f03361b443d58795165a1ce484c8623312606fc5328a611bca605438386a50332245c49885670ad2157499d88e91b5e541c32d875f0bfe147c10f88530206042407b9048a133) (ReplayFast.packedGroup 6 0x15a4352870f1002022c6758bd5032e33bcc3382410f9a23ccb9798690886157c8158ce68ad31c3c2b485b917dd2a6e22a8a3d1472347a51ec08b0f1e551a51cc5bd038d245e0e3819b0da21a9422a870f300e022c3d5878f1946245cc3395471921245e35288f711b62c6c2dc8c9f2fd6321a3c8c505027616322b4c64b122e23cc53044559056022a0e3c08b10561154045878f038e4cac69441c788aa361cc038cad0116066c36887c50f861eac3c7942917f2090439e88292cc2367cc5b8d990e0e619c3e681c711e661a448986792e4e15646b683f52e8a35ea22acd870116066c36884551af6182c3038d291ada1f3c2af98691052367a22ac5a51b0d071e47288e711ee2454c338b1b038e34a20f6c7cf07f61cd42b441c78c2235b2045c7910116071c0f68791011616f46d341c78f22022c6d381c707320e8465795291705071e3c8808b1b421b446d3870f100228f451c81c70c960c149ac8925123a4cec47388e924365a1c54d8d7d300e329c6578bfb02720904596966b0dca0de43af845308aa0b1c1774a9b81161e4454d8cf70da2369c38781c70f564d64492933b0cb20f6c47488e71b42329c5fd8b2d2cd62e0c3ae8725098a6042653c7910116066c3c798d712165e846cd4b2dacd650ea58dc7cf25f92b8e19f93b494c31cbc5304a9b81161e442e28da6922f201cc0e47918116170c3c8987491431b9c25c479191421e443e188349143245c36887910116170c70e8707038e066c3d587952a424fb48fc8dcd0b8e357c2ae87cf03c2499c397951f1c32245448683db11d222843af875d279213141fa98110a861c94532cc29058a2eba48bc6d10f22022c2e18e1d03361e5468c85b32a120d9c8fc8d5e91ab072c12c48af826a0de23c8c19b106662d22b8c7cd2a91139e38e84e73021071e0cd86d10d4a022c0e388ae83db20cc6c441c783da1b442b8819b0d2e022c0e38d110b7e366a0e3c83303da071c2b8808b0f2216e46c447918ae207b42df81c68d231c0424141ed8f221a44368857103361a9404588d503da35f246ac571011616a42d18d888f2320cc045819b0da21a946d086911bce16a42b8469183361b4404586970d221e446cd48b78b863682348c08b03361b44352878f0d261a44345873f115d1a460cd86d10d4a022c34888af9b421e462e185708d5b1f3c9e446918f8a22fc22d86930f221c7434885710116139c35685bd1b111ab6c69819a8ae3066c0458da70ae262d2348d873090d15c60cd86d10d4a022c4198e1c88db067cb1a42c98bb235120f6c5a90b6a52546f341c78116065c67b85c31a31065e0cb81c715c21d1c36397ad0c0616820e3c19b1056071c1b341978336065cc688197105633aa0cbc6230b42071c0cd81970da21c3cc108ce70f9e157c0f6860b19ba54644148cf083db066c0e3982119ce157c3e186230af21e540f682c931523372164c623091e20a467884ef0996470a0f6c5cf0baa1764c2d8ce8838f16d40cbc19b19ea1e3cc038c8f105621441b387470f86635c5ed96613176065c681860f2a8e4d9c57597e719c9065e2cf8cf481170b24045846d0bde071c0cb819b0da215c4c03869103da118435641ed9936355c1d781ec90274ea4aeb85868d5b1e540e3808b0b8e1652348c19b032e022c23685db292915c604585c7038e1e5423693ed0bde17b467291e919f511b623681c7032e022c2e38795021a15c42f486908ae3066c2b881c7032e022c2e387cb0da21e54356855d0ba60d9c9f682c919ca60c44198d568d5b04340e381970116171c3ca8691a7da62022c3c697120915c63ca95f5038d159e93892d0894b0eb4567446d8592129423681970116066c3688aeb0ace175ca84940b06cd159e0e391e915f1129604585c70f2a4fb40e3446d838e022c2e38795094a11b42528b150b7e065a252c1c7032e022c2e3819b0f8a1e542e985e906ce4fb425291f915bd12962e983670aba1f2c2df883330dd11b69f68ae288370ebc1cb93d6838f11b40cd81970116106c2e683670bbe179c2f181c70b8e1f2c36887ab0f2a1e3c2b38af912be2b3c58a84a5300e2cbc56e8697075a22da2b3c1970b52106a236c1970116106c2f381c731ae11b42d48b2e88db1e3c485820503f61b440cb819b2fd2238c46a93a9011617341b385df0bce178c2e387ab0f2a1e3c23685590b522be44af8aeb162a1d44b7681050aae026c20180568837071c0cb819b0da21eac3c7841b0ace1c3c2b88ac731ae242c58d81fb0d2e11b4bf488e311aa5e122b8d8070ae2066c0cb808b0bb60d9c20d86d10f1e2f1cc6b890b19a207ecbf4883311c6239c65f88d5122a54722b8c3af0336065c04585db06ce17bc2f6841b0b8e204c2c38bfd13322f8460384a5894a15c22c3c3af1026066c0cb808b0bb60d9c36885670e1e1eacc6b88331bba1cb46e945678836071c58f8c0d2836635c6618de1075e204a252c4dd10e5106e20d81c70116171c0cd87cb05922c7c2f685ef08d636bc6a1892f11b64f6a20dc1970b86071c04585c703361f2c36887ab0f2a1e3c58f8de10bda0ec42358697094a36ba0e3c1c70593170c0cb41c7838e022c2b385df021a4c3c1648dc1083630041d688128837022c2ef819b032e173420d83668593022c2ef82c931ae3002164c08b0b8e177c0cd81970b9a0d9c2c387cb0da2)) (q (ReplayFast.packedGroup 6 0x1ffc6ce86971dba3aa478e83bf02323c047678223036e2ccc0868dc70ac2157c42941b7830e060c71e8e870137038caea40959546194470986f10df619543298559036e084c0fd88eb024a015c9cb8095057a007c04b809b02162ccc6ac8dc70bd61f5445d83fb24fa14e2109c7990f4a0cf20dbc38d042615640d9864f1c122a8455286511c261e643d2833d03f60814114822b18461cdc3de8d9d106237f470e870f0f6a4d64492933b10e2239c33e8699054606dcad395948547193c7048e890cae569c74b41b78232497c1a381b7016602fc44182a3054e225c12083b48cfb3b747548ecf0cb219f408c80bf26311ef63e687af0d2e4f0c33d41b3878206ca1dcc0c7057903b6349864f1c1219545d48a3d0e2650fc63e87bd1c860bb41c780ed10fd06ce0d983b9290a367437d91f319aa193c70487990f4a0f2470e833d24962ea492797a9072e3ab40ed8c7ca4971bec32786e90caa0a1c92581f52747393c9d154858df647cc66a864f1c12194470987e90d2e1b1477883c3873238721dcc64f1c12194470986fb0dd20d4c1a586c51b3a562c63e86971d723aa40ed83b9078651661438ba8a89338f4780829b1d9d51061cf92dca87710f427b53d9a7fa1f12640c43f194d31e69ec8d8898eb320463a869718f150d664180f31b4d50b604597c72869502e3a29286a7fb0d9c6c453e58b56367a0a8c43d02a11a06975929d0d014f762de949f0b6e35ea9edc3670f894f660798c70a7a70d9c51253c1873627029d2c50727d94c8e2229512a4d31f3493452a58e7262428fdd2d123f661aa68ac74308c2202c25c8779097a18344474ce1acfe4874b424cb5873e2cb2591c2f52fad2bde57b85d30bbe374257bcdb70b9a36aa574ccb5274a4c8c5748e1d1b8a2a742e985ed1bf6554c5984ae995d22a8c9528b331b424f046fe95210b823452574d1e915d25f3c6708b230bae2bda670c5db0bde3522574cce12a425f3c57485c1160d33862f795210a0e47e469285c119c14c8e65a88b727a64c8c2f785c323d23492991ccb526464f4c9ec95210b8a2ba29ecd3d9116e2c8c2eb91e915ed4f6645b85db0bde47a46a453d3a64632d49e688b70bda170c58353cd8b8635a29e4c11f27454f062ec91e91ab14ed6269848ca64732d42e3817f26464e942e3955b276a5f3c52353b58b8e556c2e98a712e5a28b42e089f2a74b334c9cec5c319514e6e3928b40a72b57dc926533d8e2a33c265accb526794d763159102a67b5fb499e935d272a17ac4158db6a72b4cf49ae882b16454d762ec85d116254cf69ae933d15ee1754698535d9056171caa08d48a67b171caa04cb58b8e5d2c65a957b192d32d62e3974b1056331c2e8810d19694c8e66a8b331546556a98fc7010dde609a980c45708fa0f3c25e52fdaf961bd49b352f584464c7a971c39527f9109e497887d126221a499d8713047e0bb41c787bd03b65144134831504da0c6432f8427044a4d72155c0e902990a8e15586db05454a5e1cb823f075a4a1639d89289c371c5cc0f4d9d9c36170c6ce527f87324782938c16b1f2148b60c09012a42b1414b78520d8e161cc4162971f2df147ee2188412a31b1f4c2f6881ca1330b0c06a50798f02203a45dc7d511753e9e045880b0df2119cbb94e3b90165ddc2ce4dff8fa220726c2c4ff27c9344616292d499d3192cbef483f907e0de265fc2411f4d329e328864f0d9524a64948ca70f02529a653d28b0ef624a2596c709101d2a6e3c0837894c304ccbf846d1848e1b4251ec23503e528e618082552579289eaff807e922f0bec045834b07460ca245dc73524fd210e3e8954e90831f4caa747c5917637fa3e1c7bf01e60c62368c74f25e91aae40597308ad3083c051973701aa04049154495811600bc016832c88ab135cad5444da6524c8a1efc08b06520c9419742ef85e6022c1a5890b2b8e393c1d398952ed108b6114822c833718bc8d04197a0f214848c6408b8336065c04598d10b6e065a167cd572e8e354a0f6c4573105077610e82cf10ea216c421800303b9071e1ef86ab0cb1065e0f6819708aa071c17785a31b0507b60cb808b03da0d864148d7683db022c4148569092a11341b081970116066c36887c50f86349458385d903da35a49b386072d121d1c5fa86c51b2a0eac9cd41ed832e15a458383611a4a12540cd844d08aa1b443e187ab0a4a157c2bc81ed1b2a635cbf38bf48ad3066c2268361032e022c36887ab105234946bb860f021a59846b48d950abe07b224ac197300e022c4148ca888a31a5c489444d811611540cb88291b050d860cb808b0f1e0bbcaa38d7685df20a404541979472115446082ef300e1154651819703361b44352808b0f2a62a422d8d1f205615a46b1892511ce244cc6b8d8085df601c22a8ca3032e071c0cd87550da21c3c400808b0c961e3c67585a1088e28f468f84ef0e5e13242228a6128b2576c47b88f516f2249446788ed048e4d64a83836108ee4bcca578f96832f071c22a819710810b1e2d88d70832f071c0cd86d10d4a115438788010116192c18289171536123c397819708b615a4492891d267623a490d95072d0e619c3af875d07b600a45138bef058a0b1c262824116f21b9439283a7089a114424a8493090e0e6417795c3115e59748064569a132071a0cbc6d10336071c22a89171536) (q (ReplayFast.packedGroup 6 0xb74a0542e785ce0b7410841d98f4a1e6419e830509da106416b80950de21bec32886550ca60ea491382e503b25684ac4802b045e20bc41987730422329c15e844100be007c9ec80e32b7e055cae945158f321bc43d286e90ef220bcad28ca689db1e943cc80950a2a0f2a20cc7990f4a193c33e84190f4a1e4cae344198f321e9432783a7249e0cf21e1c223017e0b4a16bc095105e0b5a170c47d07d90b5e16b8693012a1bc432786e907861ef43bc879f05c210f43208df308320494988441989d63432170c6930dd2025437887bd0ef20b5c17084ed09ca599a170c79f0d261ba404a86f10f7a1de432783c31c1a2a3c17082d7106637cc20c87eb11a656b220cc0950d261ba4378864f10661de47648419262213acb3344198c9e194470286a30d422a4454680950eaa1e643d2811102423a7c05f93ab052210623cfc0950f7a193c1e18e0d0ca2381454782e10f321e943cf879300aa01444198df30b06364c2b28ec9112e043419e8efb1b7e4e2c08382051e124a6c60d83fb0536354404f8e38912f0254419864f165637cca0781b51d3d1ef617080950c931e643d2851585ce0b7420cc8eb06790f0e16b8095106619449ec85b507850b8616b83c508320b8437486fb0c9e194432a834f06960eec0fa8c75050e14541ce93428a2b2eb434b8ba48833025441783c505ae19443278e051c1a1f34374833f10021bec3248655069e0d2c1dd81f518ea47cc1438ccf17420e4c17691f5124614546c943c39b361a5c6d242e1905e025216bc0950c9e383c3288e190d2e20bc70f41d98df61ba414482d705c223aa04ac64f0ca202540ec83c32d82383a1e1c3c3112e1ef418287990f4a193c19e83310831225e3de83c30f321e9444b833c91bb15845d7838f1d59225e18295a90786194432786c503b208bc3fd88310d92380421f92271c860f04ac494352b7d1ef63de88dd112d06ce0d981c291bb0f0c3d287932b8e1e9432786550f260e9c51e887e912f076464147bd8f7a076404a86f10df6193c64183a7175e225c76782c518520aec15e924f2bee3ae41308e2c912f0f0c3d28793036e21fe727832c8f7b0f0c0ec87990f4a194432a879319060ca43de81e910fe0b54a91487f83b21bec8f98cdb1de20f0cae28e8706c63c023dec3c30f4a1e64bd4833c8ac3383c0ed8bae85bf1f5433d41d983b20f0c16f85610f7a16f441887fb1c9e3b6434987a50f2648f472c95a918e20c3c75b47bd8c9e1ef441882de8ac30b7c418864f0f7a02541e182df0ac220c432886950b7a37e22b0c5610aeb3aa42ba8e4f1cbd15d632a865302ae05ac7438e2d00c2038c015801e8ac31e6437d87a507820f248f98ef1067a0e841cc924b16c10b7e0ec80950c9e194436282df106a3c743218ea926d256121e1c0950c9e19441a986c505be0f1c75483bb02ea3bc20ecc64f0ca215642ba81d906a60d2c362959d1cbe0eec1e38ef102da3aa20ecc3c303b215642ba864f0caa194c3fe95a700aa07d42e18560878707643d2864f0caa1e4c72795a7065a0cac02a83a703e507662ac85750f4a1e4c0ec834b0786393c91e46998e561cbc6aa43c383b20d2c04a864f0ca2381434c83c31c1a20c43dec5bd1be51a6637d864f071a0e648f98cce87871eb43cc87a5165a2494473965e83b3076432785c31b2507662ac8575012a1e4c3da8699078620d43f4835324c2489c39b8e4303b20e34b43933516591cde63885b518b1076691385590f321e94327865103b2076c72183bf07820cf4ac4822f11d656dc3648291087e1cdc1878ed718f11cde7258e49068e02fc43b46998f321e94327958b0cfb0cc419e4575812a1e4c349926105bd0f0e37d864f0dd2194441886c51d720f0c1dd83c523e63bc4767828704be4cc21e1cf050786158662c8419a44e56821e1c51f2b990ed6027804d0d910b7e32882df0d4a1a5470b42df8c9e1944b5c8e0c85471a54b6e41b78c9e195413b823103e506ce37886fb03460af20d7c6f90c9e1ba4329843701db12241f840958c9e38243288e130df61ba432a81b3012a47cc66a80ed035e0a8c1a7834b036e07d4a2c42a38c9e38245508aa50ca2384c1e18ed11d223afc7788227023202fc34b869924bd06be0d786fb012a47cc66a864f1c12194470987a50caa1e4c16c82d503e62ea40db832918fa0e3c9a141af8df602548f98cd50c9e38243288e130f321e9432a81af175206dc109d587067906de19f83530696367463e87af0d2e0e3c17688dc835f03b437d809523e633543278e090ca2384c3cc87a505be3874475833d12160d4c63e8d9d07261a5c77840ed8df602548f98cd503661e643d2864f0ca21b141a980ed067a0f2c11782d511d50256328864f012a1b141a987e903662a8455287990de21bec3d2833d045e1fec1df88310d9223ac6fe8419087e0af4ae081af166606d474f8e8b1d1a3a6c08e8223272102560d9864f1c122a8c3288e13012a0d4c6ce86972b3102561c68213012a0154219843d08720a8c59981b30c9e382455186511c260ed46ce86971d5206dc78043b5906215d46fe8e1d1b8e36842ea93590faa4efa151c64f1c122a8c3288e130f321bc437c86fb0f4a043419e8dc7020e23ac94d809d057a12f416a8d59249e0fec7588f0f0cae3c0a109c1b30c9e38245508aa51546194470987990f26) (ReplayFast.packedGroup 6 0x520403f832887db001c0ae80070f3206cc3c987ff011e0b847438e7b07da05d46ce8e6d0eb6399c03fc07f00262a82268c3f101f910be0ba8e6c87e358f404741c38e664b720d7cd810d2e35fa02cc367189d001e04781af000e58f406386f10df2193c0d181c30c8a18fc02c88bf0971016637c86e9295e01621f6ce7f1d0e1fac7344007835e001c7278e2f078205ec71942e78b8661da0d9cb61011d06be003808f1c62393c0188e41013656e2093c3a52761016e24785d72f69016624483f0800f022404786f10df21e8c32786511836001c73081af05c23a6c05b859b02d2058c72096631d3e18c4214812708d206cc25e8e99093201642688ea51156212cb12805b02fe04dc69c8d3b1a7a047c2fe80951a861c3c3da92b48367022437886f90ca2496c9368551097d049e1708e9b01121bc437c864f0ca60fb421784bd024e3a620d7ce6102ce3892003c08f000e06ba093c499012103be2d281b2800f022404786f10df2194406682e1000e496c93684bf0bf6184cb1e81c2800f306c003808f034a2e92048c09119ca16c466f40918b5e01062e28d42800f023c170812705ce001cb318041012211a447540918f461e642ab87a50f2638ec37c86f1011212f40488f071e122a348ee95d881230164788852b0b1234b202cc18f016e589442688b10c4e5822020c7a30f32155c3d287931c761be43788089097a39fc73c852b1a5a16ac68d4007811e0b9c1708127019a00cc3278653187610e41f6846918ea39e473d8e3f016e189c20e817b09a239b445688ab1162216c42580070122064c7394007804a0164003923100fe096c13f8e671cca087447080ef008131d60c781631cae394c05b8627083a558cb124c3b8f4a1e4c3cc87a31c76155c61d8e5902c639fa61dc6f90de2022425e8c3b1cf239ec71f851d2b6930ee37c86f1011212f40b185891ca614ac69642e79d060b9c0b18e5a85cf3a0c0b48eed1e160b84789841d016e1e943c987990f4638ec37c86f1011212f409396630aae3c643188a8d109a22c4268846905cd2a3605b949102fe047a173c0cd010e09f461d412785c2049c73d83c102d23b9a093c651091e496c24c8e7902d2058c7718e53024e569cb318f0905c21e6437886e90f2610ec78780f705ce004c3ff8ed500fe1fac5468ec287e3193c32983f085c3193c329843705c1306e5d08c1a98773b2c04486f10df6194477e82bd053662142d88be09837023c0d7c1af2b4d2efe9909326975b0484b0b4ba9886e569a5d2d5a70c7e4b325d0c0e32b012d8632786530ff92cae72081791c492a86ad3805301ed23ae329808f0c9e0fc244bc5a70b7e2c7a43fc43d0b011ef6ae49230877b4a7497543b98ee61b120fbc5bb0b7a340a0d9cda90b7a36ba047c08f1c9e3942047c87f011e05e471480cd0df21ba432284830f79023e1de88970f321e94047940f03660cf2047cef302f238a40fb83bd1d82225c76981150f321e940bf833d247e0ee40d188831cee38d442580b50536023a1dcc1b3033a503a0d9c6f10df623ac1dc812103650ef65508e2902d605dc74b83bd1dc12a861e48e972b7a05b4c448ee083ef225c769864f0caa0c14187830d1d5e3b8413f81f6952308ac15888ea951b1de43ad8d9c91bb01440f948a3921e1fb244bc3c710ff05bc74b47bd82c605e473b94b71c511e7e0d493b68e6f1d7c9498b2c87131e941c446a38d42320c1cc8c3a8d430e7c1c88cda8cff1a8466d987d190515ae3288653082618142084515879a11066c485c31c010f362de85b71b4d0e26bbe969a85cf0c84ace42d7879a07660b581591c7d02560ec82d70472025437d864f0ca20d4c1a586cb1902562c22083bb0d4647cc17386a12b160eec75686a30c9e20cc1e38e911dd237cc63881db17390b9e0ec834b1906562c04a86fb0c9e1a8c8f982e685af076416b83890ad60d2c1dd85151de115ae0ec82d70df615ac1a583bb1de247cc350456b83b2025437d86e906960b941dd958b050d0e260ec83bb03b20b5c04a86fb0f4a193c778856b2b163ae433f958307121a8c35085618ac2320a350c6a126611a8e37d86e924f11a861ce8397187519fe16b81d92b163ae477886fb0dd238b41468267175e2d548f9932e8ad70d2c0ec4515ab1651fc64144eda692260a20cc22f04210f369a98e4084bb110465341d983b20f0404a864904ba106437d87a50c9e1ba43c9832923e60a1c64182e791ba336a12ec1d908320b5c04a87990df61e9432786e90ca219543c9833d024220bc41983c106520a1c9138e4316aa0e84778822f04221b2c02781b283b3106416b80950f321bec3d286510caa13b40ec825b0c92097418283a925320cf407192272b421dcc117851504220124027940b2efe4a6c050939e84bb10643d2879310fe076412d84ed05ae02543cc86f10df61e944e183a925320cf4071929b00ce097415e8bbf11d608bca24425d8ca2195417341d989da106416b879303b21a841c686a30ca22e943278ba1012a1e643d2833d03f61ed4387882f10664d645d68b9d124a248c3e6933b11ce236c3f687ef0cb219fc33d8b1b0ad6047412e83cd0e6a220c45183fc8d4702543c9854110661cda350cc830a822eba0ecc41905ae076418280950f321bec3d286510caa4a64a94833d01c6260c913929b2b42019c11782110cfb)))) (q (q (ReplayFast.packedGroup 6 0x130439085432472121cb2884b086db201c3d8802d0062011c02486cf1506532c3258a930f9a1a5c99b9097236e433c8d3890f0a2e0db448046538ade63442b78011008e01242da86530d9a5abc2cf8a628ca715bc2da80450092188c2c18565005a00c432986a5212e14848db4653805e00c4a6586530e0a19bc5444653808e012454b8a890f9a551426084cf13f515be4158a250b7a28d2276c4ed09cd14de30580a689db5c2c9728045001a002c23c81ab2d120532273ca3b0b862ac2151c5c72e16015c1518a3b09ce0a8c2b7805709da14dc51185df1441162632588c910c64dfa29bc0a30022171cb9b989d098a104c3f294cb041e1a4c96580d50476091c12882c30eea242c51089c9136625d451685d305da0e3c396870d144a1d84c23972b11e913b6086856e89cf15bc08684e70546015c50185e91441139e15180570b8e5c2c51d42a38ade043415144c1805e00c43908588854715bc02b802b0062171cb8582a309da130429b97a30f76194c50e8a670ba2139c53e4653805600c4bd185d30bd2281c2738a088a6f27fc2e985df0bd227b44f58d6513c9130602b856f0546130427680110b8e5c2c32989ff13e2177c2f489eb13ca627405184132996083c34986cf2596035499c823b048e094416189b112e214dc4e3465380ae130427680110b8e5c2c3299673081e1b243588711102617a45068695141d204e551869515311c4601680310e22287454c83fb212214848d847118bd2170c50b46b1a62217a450546538ade015c00885c708ae47ec107931f259517f64c185d312f514dea28838f268d13b62e18a4c89830a8c2b78057005e00c42e3970b09da294c4f48a4d0e425c0433784c10f821a4c4da8a490a6e291436687332692362c8fa89768a6f1c84b8087c1005e00c433780112ce61ac4b6d883489db015c151856f0022171c27685d30bbe17a429b874b041e59cc06992cb01464f6c37796ed2e0227ac3ca95f48a6f004401780310a6e17f43e086730dda1c848fd89e48bfb00bc01893db0d9a194c337872113c914de018871b0cd65c049ed87950ca6281c9f689e489db00ac01780310b8e5c2c4ff87212e0219bc3ca87c1155a13b436697a30f764fb453344ed8a865c841fa8536854715bc02b80110b8e5834b07846905461c4427684612e6e47eca65820f0d624b2c27c86ef2ea65c02276c4ed0b7e2932276c011081e59cc234802d0b8e5c2c4098a1d15320fec27684f3154617f4264908d0a3e5d848dc93390afd13b6558801100624d24276871b0cd65b5cb80857f155a270c3cb855d073a5f0c1d4918e902717a445547bb8f76177c2ee8a1c8f77204c5294711915a171cb858711156216a453347118bbe16fc5314653814600440178031082647ec9a586ed0b135c0433787c10d990a8e2b780570022171cb8585890826194c38887bb0ea2028caaf82bd058622b42e985df14ae296452d934b0e660a8c52e48ad8b4e28fa3ddc7110b8e5c2c02b856f0b12194c3dd8a3f1027178c50247118b8e5c2c02b856f0b12194c4018011082662743dd8a051486291422283e10e22204c9a48977115a5cbc46b93a923c6292499c89b4915b08ec11f975f1395204e5228a43140a11a401884f30d92291c264948a8f77171cb8580570ade16243298469005600c42f48a0d14160f843dd8a0f09e61b2434a91b508ea3e8a3ddc5e914160f8450685d3141200c43dd852b105a15fc50986cb0d2e46da3ddc813105a284a329c011082600ac01885c714a62a6454783e10b4e299cc4e8a1d07f63e742fe807709d917f650e8469006213cc55184c92355162623480110b8e532c3a58543041e59cc3dd80a325a203543ba94db106258b22b7c0570b8e5c2cb07856f0b12258c2fe91e9021d17f64a3894912be175c4a985e9129654842df89448b1315bc02b85c72e1616242fe8653115a54842e089e50bde27fa456c8ad0bde17ac52948ad943a17b450248ab8b7e285a355c7e701160bcc35546538ca617042c4465380ae15bc2fe884d0b8e5c2c4ff85ed0ca627a2426c02b00624ed2329d1e90add17f62e3970b0bfa194c2f685db23d22902329c5c72e1617f453e85d523d2294a309c2d52e1917f62fe85ef0bb628222feca1d0bb229f22c4c0570b8e5c2c2c48a3b0bde280a2c4c5c72e16015c2b78a3b0bda47a4510456f80ae171cb85960d2c1e15bc2c485e71476179c2e3970b0b522ac22c4c0572c1e58342b789490b52257a2b7c5c72e16299c4a785ed0bde28fc2b78a06892b0bcc1a584948adf5c2c53392c914b61ccc3e8894f0062298c3098a5f0f5a17f44e783af077216249598979136e24bc1798495280615ba309ca632e16299c9648a5b0e661f444a79339136e288c3df8589139e17f60a692e48b130ebc17683932a4d15be46d8ae314b1134604582f32f8d127623989f4885f04f4181969a883709bc13d82b12be65774344938c87e31d6c21593aa87db51ec045960a87731c5c20d4321864246cc24c91ae8643127424d91aa85c34f74a4f92ec83671fac2b740ed8df21ba4245408f9c46055c710407f8c9e19441dc4007811e598c0478ba9011e193c32986e9000e1be4076400780fe001c5d0815d02de38fa03fc3f1066e0fc407e807f000e0c840ae842e80ff13440d9808f05c21bc43d2864f0dd219543c983ed0ef2) (ReplayFast.packedGroup 6 0x279c4ba871102aa00ac0178993075a23e44e447118e220554416870f1366264c51488ab14564acc49691ef11d654a44e4482d936600ac01787b9105a2664496883b101e0e34b879354905b05543e587d1146220b44c98a251456592c2d186510e7e27249478a22937b170c51649a184824a12470c49511c125261cb892891c3281c4df87170b8605544a489a111c226f46ce873b26be24741ce87cb25ba474c2358ae912b229740869109148d25260aa802b006226cc8fa891d23a628c44c989e70f9611acbd189491406043494a8a20937f1eb43dc89be940f170c4178a2c940b174c40a49cb8e3622aa4e3c49502aa262c4d888eb23ea26de4e3952912e126d698f91f29333055401580312f7a4a2c4c587392f46263a4bfc1550b5217b44cc91e9132923ae1d6944a91c305544d0802f26be47d44eb891713792326016802f01160e8c90548ab805e00c4c3647118e3a1c7c4b8426d88de1b920aac26d0b8605522d3c0f31361144e90d91d30bb60ebc42743e1a092424c31b909485471f4c470426d82aa0114021802d005600340178031008e01241f0941b0e2227044c0826d1512076c28985c101e627ec22d85a7028a0a8c82e810f0be6181445545a7a5ca0f82289c1550b56298a136c26d0f821e0c4fd85c102a90f860aa826d005a00ac0178031008e012499c8513138203cc4648981048e4d2430997e32ffa2a7454486c90e4a169c4fd83e1211523264e0802d005600bc12d83a92f4a3cf454480770f8227ec3c1c02f00621c8433946b18e5a1d7a335ca4d021a257a309c02f00621ac22d3c6930d2a23aa289c26d267227041c691e513ba0e3c309898082ab09b499c8047008a010c02482a302aa26cc51a851312ea47d4492891d2676474c9758a2b01a6532cc478a288a2728d4289826d267226cc3dc8047008a010c02482a302aa091c9a48a2d0e5a1c24407954f124a1f4447492ef1455144e136933913660e341c991e5139113060188a890cd62a72136c783098205540228043008e012415188c9124a247499d91d325d626d451541c7838e236c11f87cb10060bb40ed937f3002144c13698a0898305540228043008e012415188c9123a474c9758047008a010c02482a30b4e055426088c9123a474cc0a892311b61eb43e589b712fe1a4c3f689cb2f0228ac41988509397169c0aa8047008a010c02482a3119224748e9981512fe1a4c952892311b628a45408a0b24ce4b2452148c98982232438b85a70f5a203c1c691e509a2254a4dbc047008a010c02482a302aa169c3e58803302a2054952897f145a2a4c36b8a0f0d261f94107894b2592242c4eb8a47301a26f24bfc02f0062532c5498a810e3619ba464c5a7098205540228043008e01243c189752692184c516838d0e5a1c2415192dc8f07170c26046098e5a1c24aa745a7898200ac0178a310b4e25fc12382d505121c942df89f68b4f0114021804700920a8c260871714621edc0aa8803005600c42d3880f124a247499d88e923a64bac54a94cb041e1f94349890b137e514454297811b3a1cb4c4c88ef25de1d74524878304761bbc38084c5259223242438a13088a27da2d3c38d073a13444df44c18982169c015802f13f6260412397fe89832aa42d389fb02aa011402180470092130449782a3136d130651a8aa90b4e27ec24a89c102aa1f2c3d8802f0062011c02488cf11b618241759691152e5ec454484c10e4219bc41989ca8c1328d455484951382169c4fd860913ba236c50280f3071a21f412881550f961ec40228043008e012418c81db05460bec54489b72d22193c260892d152e1d142a796a714c5281651a8aa90b4e27ec30491e513b9182624a89c102aa1f2c3d8825b10060114021802d00560034023804906ba08fc1c782ed054626dc497892d23de0de4a878133075e257c1d48e2701e616ac481907b14c613f43048a4c93971a4c99b8a78936f00ac0189815254a2a74bd18a16936b532c10787e52fc61a4c485897528a226ca2d3c9cb155228d4502855d149a26dc3f385590b4e298ca9d810d136a0124006800b00ee260438897e3029647622d3c5a7146928164da8047008a010c02482a3146a2aa43d88a0502aa1f2c017803126922a74c0a8199125e2a2446d87232f661fb24e5c9cb1469281603b8980936b28d44da89cb8b664f6a4dac047008a010c02482a3155228d4016802b006226d42ae8a4d136e3d2428f8fa0936f28d42f985a714c526d60238045008601241518a35005600c44da8f9f1f42169c2bf85f314c526d60238045008601241518a35005a00ac2d3852114c63d1c7a485f30afd254e8fa880f072e26ba4a7ca890d4a2a724a5c25125ca0bec964820f0fca4b2c98349478bae4a92475d4cb152d238639c954e91631a6c54048ad94ba1a9452c48ababc61232329c6530915204e32593148f77098c89347758abe1f3c3f84761a08e3da40af90a68e230e94309415582aa209c27346b18f825002329c45709ed05560aa84e68adf00b4015976109db3cf481e815920510db608c907082ab0db42768045001a002c2b781552d12043a2b7c4ed06da1d3c006800b2f5a054a28bc0a32abe4b2a1b6c56f06da2aa441585b514e912c61fd927486db20a4276856f008a010c0158031008e012432989d72e1620ac2c193d310a20db454e85b913e6)) (q (ReplayFast.packedGroup 6 0xc426885892af22a24498872311d219bc349875f0eca1c2c262952913f6277424381c72e1d11be18c82cb02aa010c015802f008e1304174846f01e2010c1658155008e130417484d100422a743098a890e0e0c6439d87db2a522774120831b120e52b440b87d111264bdc4798a972e2624d43b187491b7a124c50b44d180421342237c38d2e1e11ba260c319059a00b4017904d064e44841868353223d0c9e015802f1ede00b482683c102d6434a18cc2cd00420b2c54e80f10e760b0c16289812e1a0e341d289dd075a0904176831b102e1dec43d84c106310b3601082cb153a03c40aa8043005a00ac0178031008e0b3416182e9077e0f14b878327138211bc55487cb0f66162454487230cde572c349824b13ba0eb418d830b2ced162601092cf09a30eb4a9489dc88df00841658a9d01e21cec01580311062184c53c8a8909a21c1c4798763098a133c4fd846b8e4a121a166c02105962a74078802d00560b3416289812e1a0f041d289dd075a4daa166c2cd00420b2c54e80f10e7620442378aa9106a1f2c2c488f511e621948e9957908d60eb44af849513ba19ac4e095292212260453198352e5a27ea2c4c5a700420b2c54e80f10e761d7c2c4894e8b4f00841658a9d0e161c344fd89812e1a23ac0e389dc8b131d7c3b18693105a11d44fd446f80420b2c54e80f10e7620c453c84d111e611bc54487c1005e00c4b8086710e0a5a3a268c02105962a7407891d331364754335446f8e0e28d453c8045006201243af87630d261a5432b84cb152e285ca298a4d0af6156c8b442cd80420b2c54e80f1005a00ac01782cd08de0efc1e2832713820c441878f8888df0084015846f058a2604b8683a5074e0eec4ee89c1075a0c3c7c5446f804200b4015802f08de0a147bf8981072a4f044ee808b241511be010802b07763df4187849513810b3601082cb153a03c4010802d00560b3479e846f13ba23244e093c10616260479d83c52e1911be015802d075a3cfa166c021005a00ac1df8f391e7e0b141d68981074a2772165c0f100420554016802b001e011c16582cd092a2704237826103b62a244e58a35042203cc79b82971e7d11be010846f01e220bc5548045005a00ac017804910660f0453c926b0762257c335810d0abe160482d8f7702d64362260c0f3146911be417802108de0b3416580450056012455484c104c220cc51a858310a23e4a260c02101e211bc5548045005e01244198a79225a0ec44af866b021a157c2c0912e88df0084165838d09a2008423742cd859a0e3401084c109a313444e044c180420b34165846f860a4f02166c0f10eaa1cec0108155001e00bc0188047092a270416684c115122aa438d89cb0cde1f2c3d9867304221a4c3c787970636277419e833f07761fbc48691d308d6257c33595312212298a18dc2ed29510b360108495138203c4165823d0e76200c38981db26fe162443388cf23c60b34016802b005e0f041df90d3209a05ac7b742cd888600ac017803122423dc43bb877108de121c4fd42cb80420b2c015802f11f62602165c02113020b2c4178aa885970084015802f038e23e44ee41c78f960e34078802129520bb41d389c081e305544d2802182aa010c0078031008e1c443aa872d0e12169c3c181c711d60ba4165899312ce23244c391f5073a2494491933b11d221f446d8021133e1c84bb28953134624f496e85ef12fe263a010c155126e00b4010802f03b6514435286a70d52268c1a980f1059a03cc828831b07824cb481b40f1805a00ac010802f0ec63dbc826911f017a03c2165c1c70b4e1e0c388872d05960b142fe482d805e00c4ba045fd8e1200ac018848d263e13143b188f5107654b459642cb8e22169c0e38783059624b441d8b2d071a26d2165c7110b4e071c4758811059625dcc4c92950bfa21344b942cb8b4e071c47582cb12f20434a90893923aa25ea165c5a7038e23ac2d48974838f169c3c187110e12071c1658495122e20b44b649178596169c3888709122e0c544e4894508b616a44e749458b4e1c94c134917892a170c4d94315872625aa165c155059612544c342cb82aa1c444c49637124a23a42d381c712ce1c24396802b00620b2c1618763098a1232165c725005600bc98f8288838f169c3c187110e121cb40aa802104b6245c49b899313120e5c11f94891252249449183af267621a4474887d11b6125449e898705da251416582cd12a6267c0e381db28a21a9c18a80f10631254e0aa89930b4e003c01780310e425d9433789a30d2604349338994928b055401780310ebe4dfc3499741133d245e2d387830e221c24396802f00624d7c1628495135e254cb34892513aa23a4390968f0cdd1e0e3d587b70f6a1e0c51448eb805600bc12583a52acd169e388899911d626841d889170f6e1d544018155008600b40178047138e26fc4a289b12a5204344b882e913d2169c16283a123ea1f4c27e90631c8e413449183bb12060c2483049c7919226624dfc711133223ac2df8917805e279c48b9529136625d44ded1f5124e60d24d0c7110b8a26844968dbd251a1f4c4f4810d128a17bc2f389e523d227aa4d0d1ef1076271a475c15511d526660aa88eb0e221c249ad839912d70eb44d048eb8b8a262a470c3a5050922ae3e98a04905b25ac9b247118b8a170c4708495137a) (q (ReplayFast.packedGroup 6 0x4a8a1bdc3ab06f51fc640396fa8f070bccae3476588ae564239ec71d2f991c6637793c68e271f94b4947118e86229235fc8012ead1aa61d89838862f0bb418b46a78f7e51a2338c7d32f1d13a640584e88cd7091c979466787a21ff232bc6570d0e4e2a32bc08b0ccd184e8fe97388bfb20ec8f782ed29ea1b541b940e7867a039c98145b98016052437a84612f21169e09a8cbe8b131b9c37684bc8adf046c08c87f089e718c488a44c1a7da555c22d952127aa4c2421884332492123432387252c611286269939909765934a69449fa93650da24dc00b04aa29aa24ac23f072e2a6c407432d81160cb2237c08b244d048e09195eb066511ae247805b2f6a172c590402b805637a42d78d168057171401544118956029a1aac35529410fb61fd8e8e864f013c02686cc8633028c3a8934086271f2c3e88dde85971eb43db8d78853f1eb43dc92ac852b2bfc2e18b1e852717a42f78b0e851b00940118f3284db04ac1f641558e5e23a445484c927bd01c6222872f093d01260339316808f1c3411e82c504d1011609c83788087005c00d81528063094c0508070805f133c2648c94805b1d1412882ba805716c46804011ab3e122a005c4950015003e37386f7051900367eb82a121b9002e0058327001a11bc021802b0062012441584f7001e12344f9400f80860124006846f064e20ac27b8827001600ac018800f091a27da007c00f00860124006846f064e20ac27b882700160554022802f0062011c136802d0d261a94008898b13da27c4265866f0b06279c391885105d225c4162916c80230c9c4158827001e09b401686a50d26010c024800d08de13dc022802b002200c402394e3105a2a2442c82cb2f32103c9b385a3115909b60218049001a11bc27b8155008a00bc384870d134a29e44c084cb052a28d42c18851227900b600783271056002c260802d13f627b4c3388f5107647d4b1b89b6805b010c024800d08de0c9c41584f704d9003e0218049001a11bc193882b09ee002c0158031091a2792005c327001a002c50b882b0b722822005c00b02aa17144d2400b85260c9c237800b0992131c4158a708017010c2378155008e003c1748049001a11a4279800b015200ac01684a104c20a7c795402d8e3208f4021846f02aa011c00782e90e7a1114024800d08d213cc260802d005e3b1c83391251d8a0c4c18888ed2dee23d44928763101e2a72149c00f08de25f41498980853f00ac7c1829b1f2d003e193846f08d62a7414f84c714e215bc00783190bee16b452e431980860124237800d08d213cc193800b02aa02a4015801100625984208831908e63cbc24b8f28801f0c9c006846f02aa003c00880470092023424d8499054225643019661042210448a9456f88d611bc14f84c714e20c9c01580310ade023424d89590c063e64239919c8adf002c0218155001a02a40158031201e11cc793429f88de13040218049001a11a4279800b02aa02a401684a1053e3ef4188830f20160eec802429f88d612842378a9d0e2a130440080430092003423484f3011a25642b7829b053e1624437891d0b7253d42d68a7113ae5ad452e4589898200b472a8ec506220efc772456f88de2a7438a80430092003423484f30982592c4eb839f074a461a250c46f00860124006846909e600ac0178031227211dc7ba446b80860124237800d08d213cc0058155015200bc26482951d663ad47f591330e160a6c14f92d510de23ca14ac00b0086055400680a9098200b4015802f052a3ef4235828520ee0f14185906e88d70efc840829b20cd0a562608311061e0a548ba802b1f1a0f040b590f2852b00ac01783bb078a0a12149c4c90e16010c024846f001a11a427984c1005a00bc01888010f720a4c407829508ee44e41889088852b00b4015802f1e8a0c447ba429389921c2c39e844500860124237800d08d213cc193800b02aa02a40078047124a247445488e90ec61d743498295094238dc1fa886f2f320a4c1088ff2852b1324385829b052a3bd4437426d805600c42464021858a59d2006c4c108de00840068ab1154609b44f096370042003451d802102aa00344d5826d13c209042378aa308d6260c16284c10b4e29f40248047008a010c558891d2436512c1d5896307260bb41bc8133037e0ea42b7446b80420034558846b0b7a29f2235c00d004211ac4ff80210b8a2ac2235c02b0062134c22b846a84db0084237800d15462ac4260858904da29f42d3898311d616e44ff45a780422ac4384815513561cc48fa9669124a2a3c47487630ebe133c349882d13fd1626010815513560b0c1628589130509b6010800d005600c413693b513fd09b6010846f001a2a8c26085a72a5200842378aa315621c24400815513561cc42608043005600c402382e913060e7411e91f51d7a45847bf826d1249169e0108ab102aa26ac1d289bd13051626015802f11c1139e38497da801b0114006957b0c22043a268c30f21a5130601089c3105626ec4e085b51365124e3f086be88df20a4193c02109cd0c860b581571e9d0b2e16588b086330c8480b9019092e4052166c08b2a210b2e35286971525071e8328f8102d6439a078c3910635008624a802113820c6416682cb02aa010c017804701e22604174832727824482078c02108de2aa418c82cb153a03c439d802b005e) (ReplayFast.packedGroup 6 0x40e254ac6332f3d02ce05c80b31e491cde38487ad0e6d194e4be83d889f3194c27c4a318eaa55a45188bd6952702d47f04a91883a46fa44fc6350c664712442c0b501763c8a197c2f9003e072419743e386b620d21a4c02906922214444889f07c62112147c28f021d173614b829b1f6911ae3f082f306790b2638e93fa82c31c8c3e0920880b7016c0b08e9d0c4e3a9a0b0c6290c6a3c5206dc4330a8e04942c0405b81b6016c1e082c881b7036c0ce88e081b7016c06d86271d0a058472e42c98c4e3bba02dc80b0dfa1bcc3118f150592174c2e68a91021a11ac02d4a919e2a202c40486fd101a281c2268cbd25a23bdc5fe42c98dfa1bcc16484bf03461bf437982c908d712fc063862321910b2678a880b1012188c548846b0b9e0b22235c80b101211aa548cf150c460434992446b88d62bea547c8091016186a188c6e90df2121a0b2cf6b2152059488040db81b6538210dc21b044e437a10cd0e3043243e2186c30d062244a2546c1251341223611397628a170bec285417189da05c44464a899b3a133c2658ce2950b150cb3993d5003a55aa541c16102ca3cca276d34f09d92a060d4894501a91a36346947486e70e5c11f871720f20dca53ec69b0ae11a36202820d00ae1a3411c833c94f3022c32887e5297d29d6123864f0e461c0a4a4c23f12910c76045831c94e31c5c94b4a6b844e009408a94ce822f045c08d811d2075299e37c86f10979298e00981070149297e033806d0579297606884372c35296e21f94b094b34974aa64a579002505a529c05130590aa643882a8949b501c8f8918c94931f4c2f69224945342ec819830f215d281e5148a07164e36ec2f08dd6948f3d247c7830f1ef129165228f4902c63d62522c16702f240ca521d2b31b01290622b8749097928fe8f88dbc947708bc02b405b8c46016a51ac17702e2412226fd085231605dc7cc44d989be136402b4a07940e5f1458c4a078bce2c423ddd1310f76097c1338f848f771eec7bc49f193e23d8c87d8177207d27c6503816d13e128c660a84c917c528be7ca907b02d64402516c02f1916331a017c02f1912132c6424a2b814655d2514ca290bb617542e78db0945328a459085c9162d28a62e985cd161d2896ac685db0bae174c578444da6521132511d0f121ae0c3c81f405b80b617342ed8af280ab0154028857a889b2efc2268dd69443421c187917a943b2f0c1d88ad8942f2adc1d88b3a94272ec41d88ad2941f0eb41d78ac290331f4c2f68818941b393c5024a0ba25a45cc187907294132e7c2e18b7a940f49c48394a05a99a493c1a64a03875e47824ffd24f0659268e23289a293f718344c4423387be022c02882332c160caa1a6c2f3069a0cb24fbc69528a114a63e788e511b6510c33c85290fd927ce181813d0709233e3d788cf11b6196c3f781d3067e0ca24f8d03f02e23cfa4a5c23d24190b063a58251041e4b944a592e900ce0b024f6c053281127ae8fd870108be082496549e985da204a4e3c20f138d279e399872d18392796124905893c31f9c3f2926c84e7034413989ddabfe58a22fec3930bf9002e2838605001516e612885b925c9275e2db93da93ab193c3e087a885eb0e8c17a49cf8e46577a4e5c2f306510fc611283f0939304acb0c49c78e92523420480a30582094c1278107003d270e1d6946c938304e497149bf8e6637fa4dec8bf094126ee41387c49117047444549b784525d224dac4e12b551ae610386b92ef521ce21f84f888c71d24958840d28a60834117800b0a12118c9f584c3087e032c08280568017514c958822f041a10343f2874910e6155c085812508be002c2614215806a5cfc10a41bb837a06ec02b49b3858a5b624d8c085010e004ca2b49af80c2052a489c913253a4a524d5c831154e170c51741518732169a005c00b02a1026e005809a8713002c1c449a580165df24d1c00b1f4d26860059626933f002c6704569801615a2439c00b10e526660058d20932b002ca1849938016600a4c7c00b28dd262e00598369313002caad42ff80160bfa4c3c00b2439260e00596829303002cc04497f80165cea285c00b0a1525f6005957092f7002cb50497980165c6a4bbc00b25b5138e00584e2923f002c48f48d38016234a4bac00b2a5d0be600582f892e7002c91a4971801655524b6c00b2ab1259e005922a92c7002cac7495f8016552a4acc00b29f9254e0059536929f002ca2f4509801614224a2c00b272d24f6005933e87af002c1eb493980164bea49bc00b239d24d6005922e9243002c8e8445f8016117a48bc00b254d23ee00592a091f3002c49048eb801648da00fc00b003d015e005805691c32034405814e91a32d5c1cc8b729037206c59648c98e9e1d1c108478381161e0a458c8051b09125638b849488372a4420d42f585ea50b2226c623089922b6396988a8ecb170cc3a47198e861d9236cc6ff0e3108b6045822c893701b424d4071899201c2324c80d0db10ede1db864883ef16940fb405b9022016a452c1212c41224e3dc8cb488ab115c22a43178f7e0c5a208c0cb082100c62318030842b0854b15487b8c1a6272437c72d31710f9638e83e490b3022ca024851811623422a0c08b0a810ca60458328865f022c197432b81160caa3e3c08b0f8d067e0cf955c85b30b6410280d4909b022caa8482d8116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb45664e678f72313a732c8030fa24eec97544e189c2015a730c71d2f81210e399884283cf079c9274e55905e395272fd1f11385225644a8c169cbb0054b514e559cba0dfc72a85c31cbb0dfc72dcdfb1caf16dc6cf4e558b7a360a66ac3b11795308e66a8b330756308a157d385055d0ace15992809ca71c244b5437f877e0dfa728c797067929060c78fdc881b10345204e4b8f8a0d9c6754e49b0ca2cd271cce391d4e398c0c88e94912b38046648c6f112a37da723c7212df932d63d693d6983b038ca3849b58a0e48121bfc9b50df20dfc3aa82e1205620d24dac9b506fe1d54bf68834936b26d41bf81252ca52c663e28367160126d6086837f136a513440487df04da581c1e08a9d0866053c1d294f2936b0dfc21e84e9824a160a1bfcb1906fe1ba437d86f90de232d42d0854509d1206e396881a81cf1e9c07345698ad2532a10cc15d1839044e089821893671d0c4da44ed8e1a26ca149c5e3052507b63a181ec83d71b0c0f54229845213b271bc60f2e95374e12397fc83bb009c0ee498f875e374a4bfc7af292d21363e6884c87e3030c1f847e3901625fa2bbc7e3131d0dfe08687d9163215dc71b87f907820b84405850704da2a741bf84329c8741741308f489c83450c1308fac9c7338e40c2818b1ce938e677f81831d092c663aa82e10a8a38e251fc3af147d167e2cf8b25163216a4580459f8b3e2bfc2d18b0a86ff1ea4a61837e9c7f38fc8b34b11abfe2c4251fca3f06e938feb8390e69c7b038c00f4e39a3d24e942774e378ff6594a71ac80d286538ce79181791f6134867db8ff7061e3f9a588cd212461228622b848485130a2458888a0973b2e741628c1899133224718caeb0b822c2a590cb210b8616c468e46af88561aba550d10102f6412210fcaa121a6087c8724e2f8d9e1b14026822f29d202a26f9c16f1be538b613f9233009a07ca42ad28d25221ac2144cb1105121bdc25c41b990aa06e2714d1a32ed6459a23bd613273657da23ac4751f4211c47d4447588ea11dc8d94e278dce1bbc15d4e25a23a43b43ad91149c470bfcbc14e218b7a16946064e179c2e05740b98f589c2f42a40b38f6a9a7334e40b48175215134e6880815d217d32fe70b8d39197e05a48114e179a7232fc81e4e13a2c646643ad91949c1b38348548163209138360ae816f206514e63e98815256e14e2704c17502ba39ba2c4c4570b12120a702c9af1749380e0678ba49bff1fe441a4df382e63d0a686cd0d183a3d340bc9022983b059c0b18f32977f2efc60e90449b7f1f4c18d4a9d967622143ad8a9d177f05bc5df4a9d967622143ad8c1d153910ce2198c7483d707ac4e74d3b8e0e1c3450440f993e655cc07c4a9982c62a625cbcd3b058a2e5a6d4c0cb276d0a5614a8d858b5616c45854d6580c2053c9ff814a8ce707943394b6199920e446374b219a5216ac6a1488596c22c8482546618cc21b12058c88501613566911943a991317142e18ae083b307640ac81571e752e7e5cf902f191242925cfcb9f191205647a24b9f973e41126a8ca090d2a2e8a5cbca090d2a2e5a017c02f048228c269dcc130d2a3042288c5910a210c06180801e86ff01841bf814a997b32f48814d3982f632fc0b1909e8c33116c30c4d218e4a09d43814ad395ae2ad41cb8ad285af0b5c9a84d0d82de05740b98f30910b02fc4424a9982f205ec7a94a938dce615210aca99152507160e2821486f714141bd4ce398763d9c0be90fc999f005cc554c75999e31d48224ce1ab520a22667c16f02ba40ba65fc16f02ea0574814459f8b6a167c58f4cbd9f2e05ac8404cb5acc6320222ec48d002e117482b4c3b82ea30ea645c16902fa3d3259dcb3b02e605bc79c432193fe242a16bc2d70642056479c4c8982ae05ac7aa4c818dd21be42414433ad9a1d6c2194c7d85e60caa0e6d56d039a0cf263cc249133d31d60b190a495eb0be41954ab1904e20ac2bc4a9b95362ac42648af4987b0bdc1964a83809e012c2bf44ed839223220b8c17109da2a0cbce902285af0c8481241d99ea205ac813408f85ae38940ec808e987705cc0ae8f52983b05e47b34c1b852e0a6c7ea4bbf82e63d1259dcb3b207101ee03d807d09092ec6242808097531bb4a094ba597522e940bd817d1e65228e3d9890111452ea60ba816f02e63cf25d2cf6102f240f2219c43302de057481a4433953a058c855428188661052138c27105012e7e0af8f6696f71c942444b6182de05cc7a54b5785e60cb259dc1791eb92c860bc8f6c962f1c1c3d795052a651a6639686989443288489b4b118dda5d3a55bcab707262aea587ca890f89134681c84d121c92bee384870d30b92b9e384953d154d288e511936f03264d147e94ae3b1665b947014aa78f722cb213bc037006a00cc7f84231a94608c413b81cd0f5100a6012802900463d0205ec0bd154d2b7e111821d209d2ac654d8ae6955b1d5462084cb18792aa622f84b8817b02fc05e4aa7817a030c05d8f669547009401380231e691a463778690953302fc54c4a9d953a4112549ca9315312a8610e822321a92a4e0618a92953b40e43ad904a86db08ac02b421b8c5e18dc8b84219822e0db2060c21b043102f605e80b901823e0a05ecf5d017a43a2059c45f243d02c60598fd701623d7254dc4cf09962b7a54cd493291e3ff254bd0670c6a) (ReplayFast.packedGroup 6 0x361c62781530f720bb441f417da106466a0a9cd8719460e4c6274081810208cc7448d390c5218940b490a6810308cc0408e8902a605f40fa41538c5218940be8f68810308cc279808102a63a240ba8e89154218940bd904684673adc040823284f30344b2793f1298909ce7278ba4846706ac30d415381ba0184b62815327e656ba0facf6b0c663eaa06fc4db09c1035e1d692f88103020406b8273101607d441a8cbf01be26c422d92050f2a1e9c3cd850d064a495cb0587ff04660f7c02594b9090a120c00a941083eb020406b892104e6202c4b3859b0f2a1e6c65f960b00a6012c27b97d10a2a16f42db8b470e5a32b45c08b0b149235b20b0c47f2461020606b8273197e02041f1959c810309cc06b8cbf06aa20d4405808108b6481439284830f2a1e6c28694f924ae52e4759408181ae09cc65f835501be20d40408eb304f20f2a06fce8b0ed6338a040c80b01f603f400d80190026038406f805300a2012c2cd8acb07d60204b87816103e90d5640589670b3616643ca879b2c16014c02589ed09ee1c942568934860f0d4c41a40d781ae0d4c4a942e3a99627aa06bc27301ae13cc41a8591060e1f04a9a830705c6035c2d984f304e620d474587c10b22164c40587db24c21b0435981ab09d619fc30f97090c26285c20980672c8d0c1e06b83cb09e616441398835060e3a940a481471cd6187c00f944711e2479411595f0860f0b8c1e580d70b6613cc13988351d16164440587db09d630d40d583070cfd0bfe54a8acd21d1035e1718273079620d43ed80d706aa050c0d5967f133e0bfcc054355879609cc1718835279256bc70140d781ae4fdc174975b04560d524b3c45b08c213ba171c27305c654a427981ab101613cc2c888350fb613ac3334873ab5e3812333d5af01c63812171c273106a0f2c33387c10e460b8c40595290fb61b8c43992612986259c0809717135e052c549800f002a590a333c273106a0f2c171952910e6116c392866703561654a7c810112cd199e22d880b18a233346b285950916199ca7c4ccd895a187a628c0e32e2d21ce27789ed10e61184a7c84790b29308e2de8b598b6e2fe25a3c5bd1cad2b3631890ea95971fdc3f987a8952f599c76149d781a252da4a9c273106924660279886860f4d5c1838ead123216d475a49198b6a2d62183c8031232254c61c8cb9199a32b43e9989b09fa156c0ed892f10260c1c8954953875e0e3c56b491995760ebc5af489f959a308a2d9c5b30c6218cc8814421884246e2275c08b297d0fbe44f91170c62446a1f3c2c517f50f963db87b50f723142139c80b07ca3a941f784f312a6187c13984eb0e3a0f9cbc4476b82ea05f43188f6887df0f94752892109d6135430f83ee89d70f94490814709d61cf64b691f289d70f94752892112a609ccc038ea684e71c7c17292450c3e09ca1f2c3e51d6d127e3b5949a87cf1c743a1873d0e3257fc24f924687cb3b0422d84eb0e3a120cbc4882f09e6202cb5b961507ca0b743a28e8d12323b243bc8987009e01341e783e70a861b2a1f2c80b09d63b0438e978909e658542c8845b090620bc74583e529e6033cb1f8ec92bea4f541e589d707420e641cf834b168d275e0bd817513ae4db469443e5901613ac760871d2f1213ccb0a845b09063a2c172807d1d920f2cb7a83e50b7a0b941e58acb069e10ec1f4961f29b20cc40bd85cd152d0f9617283cb0e3a4fbca638359130e0f9402b4ec98e3a120cb84861f0e86398425e87fd286e491a763c34b0f053b161a583ca9d8716dc2dd8cf49d6f393c65f44eb9d6e3b021f7c4e509d61c7422d880b2cfe16543b487730ede1e54287941d003e09240e594f307de578275bc4e509d63ada760c5bb0b6e3afe2de8cf49d7b0d2c57a4eb9886e10c41ec4eb7869e558275ac397073a30b2759c32929f61e9c4d1859a9d631c0caff88d48b67468431a910486a3345c2d98da2869f0d441a780569d5f0e845a34a17894a3ab4509839d142d3ab61c98397075e2ad2252c4a515ba0ec45e744a5875e1292139c80b0b2a13cc37a827329912b2e5658bce9d57545c0308eaa9d4f56bcb4c8ba49d4b051449049e9900e27a274fc55f0ab6369274cc70f2a9d39ee40584610c1a31e473d4e8d849e6372734d6571cd10dce8f7883b06e513ce74c84f29d133a347444e9789d6139402b4e8b9d1618cc31a919284e709cc5d444f39d2e13cc88c4e9b90161184bb787430b2a03acb8b4e998c4a18a431391129d2f18cc31a91c29d2b078c1ef4e918f6a553a746c6250c5243fa745d0ff0c6243f2744d1010c66465a743c7c506ce4f64b2b8ca31cd2361a741d08522f20c3c89a476f8ed21dba73fcc25075a335a73dc71f2571269637d87a5134a4af21e1d5f7010a593c03284be83731f2c8f340bf878602fc0dc4e798b7a39d62d28de499ab39d48248f6b02be42a2566cacd075e335273bce77052e0a6c7e24e779f9a0a6485845cd8b9a417c14c8fb89ceb39d481981591e9139d60b581571eb139ce38e870104ae1a4424584eb246139b665196571b1239a64b58bee8edf1dbc3814a3d847e20fa261c743098502e605f80b91f0908961128223230906de378864f0dd219540db8a3d0ef12b6e6698c7b063630824cacdfb1732331c5388c148d6f1ecc3d88c5686fb4bdc35b430386060df44ca4acd95b6)) (q (ReplayFast.packedGroup 6 0x15603d847f066e18346ac880b24462a540d088a100aa272409580f70f7a0c44070832880ab068419b8a950c1a11fc03d8a0311420d6c6ac805524461fec48392051a1a32fc3d395f7077e0cb406a96390fe9241e490860d14ea0ba4b668c750eb20b145cd896b16b52286a3d83a9197d1dee1d68e5f120d01ee19b847f0c1a116c6ac8b7b08b604942bd843900f5078e0f188a10ef61f4c40d8cb3075a2ffa450c1e3147a1c242d888a12a9d28f63969464927b248449e8a3c94eb29d460a4a95abfa0cda549cd630b8636e253acc17146b28d45ff4a3d871a054c1ad83ca9387270c8f880d6946b30645f1982316790cde4138336945f17746a44a17a0763d7c0af909c82db05b451749a180aa26820b6ca351ed605b47a449a1a44615ec4d0988c930332cc50b8cca866f0d4c9118337087a1fd6092857a83c736dc6fe81e314790cde170882f1bfe1fd419b814300aa049402b847f090b10e422d8484866f06840d88107066e5dbc4c043e59b6e37f46fa8cc7182a31b43ea831a85bf0f946598cc519a21a5416f43e587ca20045448a750f0e0bb494f8c6a9513170c6c04a758c9a240cb8a87d11b7526060548015133d0cde04e89811c765284286833685430a6c15091469493081cb004a3d998e374493b8c14944b1e0c0a94a178bd23252501cdfb0b86360a4f6c0771ef126c685e907302be3e4246ec6f50b3522863da8dce90e7375c09c8cca8b13162466788a08deb202c37686f508b65b823ffc7e110524cac27b45659a36159469947fd886a57bc51d4793a3ae52cc3ff473d92be166a378c6f10aca5a5a288c0eb0a211bc6c318da28dd3349c2af8d1a89ef014c02584f68cab2a242b2855f1ad2132c68d424794ea091cac9428b85163f62126c24d220a0934853818d1fc507a60f48ad28c4b017cae783378412007a197c0370066406a194c7db09d50c96192818324590c9686181871fa10bde37786f70ef10a2e84e818d21e10a1601b80331fbd093612690c103024042126c183030e3f3a0f4cab7071e0e7456e408185c2003c973800707b602040f48c812d8a03b20f4d2e70f4a1e8c32786552fa62e9475396f5066e23741944081a5ce001c1ed8081174203b2040d2e70f4a1e4c3cc8eab010220d4900835b2afe0cda040ceab0df61ba49dc81e90de220bc14582e513ae52dc3bc804f194d003e007857d05c2003c12681470e79003e040800f049a0b842cc845b08fd078e57b8dfc801f0b84126800f133e078c17b828502020cda143c5150b8639a4651428586960caa0f1c081001e078c490824d133e59fc09995af142e11fc22d85950f2a0a140fa8197050e0fa419285150b864dda192d5af174a5b149ca4287864a20d2142ce8d0465078e007813f028609344cf967f050a0bdcb3e81e3065e5bd41944285849a003c4cf824901020a1423f845b0e4a16543ca862503ca0d641f48287020224f2312c1532b5e20d422d8595142e59fc31287fd032e358c6c485e91a3d1ff641a845b0b2a1e54b3f83248c4b56bc0a9984b0c4a065c7368d868c4b1e54192c7fd24c10a160a9899f04920b9438f828703ca47fc119c82f1d0d003e0998081001e08cc9d18324809344040b98f9480231ee451e400f93da0934b3f8081106a08cc1ad8625002250949d381ef2e061acc36082f92e1e0a140078b7b009255f2008d67f08fe116c392801116f508ce040824d046626c423085950a1e21ca119c081049a04cc0a995af0466465c28e907a93db04cc126808113da20bc192ca030649285e88095af02de41ea501c7c527b22c641b385ed1ac527b64f689b1105e1f149ec8b1906ce361c65183af24fd27b638f8e9a936328946dd8b270bd63532416c6a5105924d6c148814924324841d0839916b524865cd839519910c963e283670649093612682e0896f0e6472942a39ec2059c84f424d854624844058081049a11fc90287950f36143c25b8515126a0d4c65f878324ad24d658c93db1946358c3388b78849b0a8c040824d0c3e11fc902850f096f040407b8cbe849b248440584612fa2166c31c847f0f4e1e6c2878725126a12dc126801f1d2a19ce07d8cbe89172e6c6a58d091a22305a1acc7230ce50c8e1a581e313950a8e24582a31d4a0b82151c48b23ca0c8c15180810c3e0d641838a5308f1254e52983ca8917020419182a3035604cc2e388e10c36164419293db0fb613ac45f4359af4e11fa183c30707950c8e170952912a60a8c040880b0b2611fc3928b7b091610dc19182e5127a55f41ac860d095a5c24b8b941d01ba2bd2191cba5050a0c8c1e54953854622fead78ba48ed71f3c6dd42a385c20a8c3b580cf1d891daea9482a30356189603089af2e12037475e42a3854653cc270c04b08f111f623e83a109b7170c5bc447d97360e6c63742d59b0e595c96e42a3aa52202cb0a85c701021454ad7847f02a6136c30682a327b6065c23e93d509c20b541a983ca89c3170c6648c6f1a96305c07983ad20fd0a8e6c38d632cae313c68f87b90545136e040815308fe145440581330b8e187ca7582330b8636e46648b2518de305c252873b1499054e0a985c316c111feb228d090b82361a1efc8bf01a649b21aac3931ca50c966c38ca316f20e5c119c2331601065e0cb85190a3a41d2119cd871946280c6c441f599462de411f96571946) (q (ReplayFast.packedGroup 6 0x361c0fac82f27b5078e1de97e8837b1f94107890a81bf037c022882f27b1037e0de8399008a078c3e293db066e1eb411982f303ea36046b196570e66553c2e385e91a3e0b74051921705b2040406f41f58f5a5e0410796913086243c41d81f48467078c3e287ad066e4f6c0de8399008a08cc6278d811ac6595c32687330b62203c52b954f1ae2248c27d95f505c508ce3d69781041e610c4e381f5123a474c6b192951a3d07d69ac880f0e2e282203dc69700f6161a0f1c82f008906f61cc82330089069634d8736832f1fb410b811d05da0fe493941538e121eb43968b2d2a9e249449188e711b61a6c482807b8a561fb2022c8350882065c2e38055034a01ec0228cc719663324668872d313224c449688e71076224c0a98c32808b280c0d2807b032e171c02a872d102a24c447381bd1bee01140a9c08b24c253343499734808b06940cb81bd1bee36e403d85c70e5a205449888e911ce4cec02a815318de225417681e31be21f04a8085c7102a24b48f7893111ce244c33d8d4b03f618349658dd5047601120f1c6951a0e1c1c4fb875f1a962e6c16180a3287906f603d85c70e5a2054496883b1262239c02a88930b86313c3969767299a1a4c0fd867b1b0106960cb85c700aa06f46638cb319926264496883b112630ccbb386bb0d6604040d28cc5127a4d620dec1970b8e01540de8db71bf61f4c1cc81e32ece5334359820f1bde28f43878e9083c71f4c6368aa10f72034c4e38def30523a620dec19700aa06f4bb383e3299a1a4c35d86b3020206940fd820f127a078c60b83ad10da285c5cd41e38b8e1c240f1896b0c1a28d20dec72d0b8e1fa40a981bd1b7229dc53d8c6f0fa60c6c40a8c171262150c06989c711520fd46f886171a9601c42138d0924762e6a0dec72d0e1225ac0de94cb01a61a4c0fa8b2d2a9e24943e9933b18ba36ccbf19451170d06f65dc8bff0f7221020cbc3530e7a1f6c0cb805505be06f4045976712160bcc34981fb0412041c1438db91c0237ec6fb807b0e5a244c4848d4b11ca028c059892f086a205498d938a850f1f6c0de810705be242c104820503f60154bb38693032e0a1c6fe8db7198e37d448989091a92238cc2580a308be02cc8f7883b17324b4421a849511a604cc4bb42878a2a1f6c0de810705e6040416f890b041208140fd80552ece1a4c045819700f61e0c50b8e4f077e28143608057012e0a1c16d875101660af437f938a85b70b6c3db8d811226347a16dc72d0e122cb4aa789250bd2239c4848d46837b0b7c0cb8a0300aa0b6c6dc8e01199231bc6fb880300f60bb432681bd24c25d6c3d587c126c6361c6f881fb09fa1a544248908837b37dc70086931226352cc2580a30752040416c83b50d8206f21dac3b50d9223ac21f84ba85b70b6c6dd8ccb18e237e41768aa712465dc46c442db85b61a4c1ff84b78f6e399a1ffc72d00f61c24596954f124a248c47388e90d62617c16184c5242e26041718db51a5e125c48242e38bd21b0a0dec94500ae06f418342db8e5a01ec384805524c25d6c3d593630202553c1028209020e0b6c02b84b701460b8c1ff80b28d87347c62397f31a8d0b6e0de82db060e0ea4c2584b7933e113216fc7db032e015416f976712160bcc20c81c907cb393c19642df832e01541f288950e120b7c6dd8ccb183231c46fc82410f7219343ea87f514ae04cc43984fb0b2d0b7e1f2807b147a12dc930975b0f561f049b18b2d03f6249449188e705be1b0c65984fd19451b0e3848a8912d64a7c60844b78d2612dc36086c30202015c3c48cb3186633445538ae7122624942628c9511ce6104b45478980f61c244b58bff18262ee459e864d0f72295c492954f0a5e633a25bc07b0e1207d459693d72a9e249449188e711d21ac425b8cc517921e2466844b780f625ac5ff8c1118262ee4482852f13d107d63dc87b518d5065e0cb81f52996150c08086bb0d7a23ac0de897683eb07d46db8db91b7632cc25b8bfe83eb0d4c0fa873d871a28920fac05506a6241c540873d0d261e4c0fa876b97de170c60b473d9502065c02a8353120e5d9cbad94f907524d8c0808081040e165c0de873d00ae1014bba473d889a1cf43b58cca8e7b113439e88730272078c6ea473d889a29d439e920f1bad065e0cb94cb0d761ef20cbc19715250a1e2e18d62832f2adc490805506a6241c3fd8749032e1a4c35d86bd050e1e4e4ca8dfc850f07d45f78c170b7e2f5c22a810100ad07d64908a951a7607d47008b9b0fa60eb4162885483eb2484143419782661f5c02a97752ece1e4c1d481f52b5e065a3fdc921026629d450187311a761fec6658981199233143e98e90956f0d4c50b815315030d4c50b8055120e2a04550cdfd198e30546df8c6c95032a045e48bef182e30445dc8c190f6e13f4384864b0fa6295a540ca81152b0a1c6644a81850e38046df8c6e942f0e9c3c149c9ac025dd41068409130d241e3eb87c12a291fee14387fa914308344cf47fb9c02590490747f58e1225ac8c4883e8f7b083c0808a808e7b29d42c2844d0e7a483c3b5c1e319911cf62d88e0083b3076450b435b889e4e4a19bc7cb0ed50c4630b844d1c1904ae9278b5680ab01542bc40e1a42655cc23e4055904e015205bc0b72da5015602a851480f71f4c3e88db480ab20bc170805508fe116c19b8a950e79) (ReplayFast.packedGroup 6 0x17e43e9817f073204c46ce87ad09b61ce42f4929525ba24bc38b88db0b8659fc20b8d9507f646441df83c1077645ac888917d0ade02fa098c3990fa61a6438481310bd24a5496e954f125e1dfc3db88b91b2e0fec29d413187321f4c09881530b86349a098c5c31a45042641880448037011400d8131021237342d88db08213042435bcdaf0d1f16ac6b6410982120ffe2d88daa821304242d88cb0821320c4384839912d614c439687e52996083c34985b11b5a1f2c3d68737101e0b0c49181bf12165f8c71388db07fe042454245318b622ff2098c1311b9a170c6b741318a621f942fc81bf026262046b64531a79a14c42c3c5c3193d04c6c49897909821e9c0809219041a0cf427181310d1d14c61cc870912d6170c5f5971d2ce5006e00d804483eb17740fa4495925a11f641d8b3c8883170c65541b99126161a00dc8310882006c0dc8d5f19b638743f2890b041a083c614824108fa1adc6f6447d8e5e201c09c844f0bba07d446388cb19d24bdc70787f10dc62eba0dcc47d0fa606fc24a85310bd24a54498892f125a21c445c92ab03ea17a4bc98d9f0fca242c107820d03f60d2c18281bf03721ade2fc899e837330341d682410372236416186a1b08a0f2a298cd570fca242c1a5872d03f6083c5f383ad251624c4438928311b20b0c9088b72892b1f4c0df8d9d1ab61cb42f492950fca242c1a58931125a07ec1078871255647bc6128e7f03ea090448892831bd2022416185f924a206c200dc4411062006c6af8cdb286a320c70e8e1f290e1a846d387cf0b5637b42ae84fd0e5e0bb4403897f1c1e125444888f70a625fc41bc8c2904761b5497745318bf2369c099955730f112562ae84fd116621f446d85230f86499c2e083db03a61a4cba08d1880371104418801b08fb326c6698cad19ae17a4bc643bd98fe309416dc3910ef5006e3e9844110621f9400d85e9252a24bc49692ab03ea0ef423e82db186a2b6c6cf874b0a6111f63e98c671af603c4298874b18190b6e94a892f117217a416d979318ad0b6e2fc86b7252a24b48f789310bd21f943e98803037e0e4417680f108fa240427d84fd31262fe416d8cf488fb1b7c751815d06f10ef63e988031b4631fc6f484fd07220bb43df80f10bf2240c6128eeb2fc60ea200dc7d3100634a46258d5b01e60e4417683bd2ce6532cbf1801b0d260ea407d8e4d2f2d1106418847d088216c435a85f90fca228448544418fa6110424a8ca91b3a325c27e855d252a17a49f04495892a1b262d885c319411b0e64885a91925125624a85e90e5a1c243f2890b06961e0c106838d12f24b7455544958fca242c10689790b8a3212220c4412832367426d83990fa61ce42f484952a9e1c5c2e186e316f911061cc87d30e121cb44b585b10d9217a436181bd08811b26aa792dd0f6e06f45fb46c38fca242c106820f12f217145e9448b971e1b8c6ec447d906211f424586738b8632ba245c83108fa122c45b85b10ce61ad62e18d7c8ce719cc33dc5c318b119ce2fc8399053e2cb448e921b1246236c49288e90e1206fc17686730b861cbc0df8da50f9e19ecbf192ef02121bbc542467b8bf22fecbf881330362393cae18d0c8ce70e64596892311b6249447487090b861cbc6d28d930f9e1a94bb6448b8b8634aa23ec47d09160e7c2c3c5c31859122e3e9829f09161ce42f4954f0e124e72245c5c3192111f63e981bf073216c423e8467088259ccbf1801b00860ea4339447d8bf20e643e9847d0916367426d87390bd24b7438b85c316fa314cbf180f117e9122e3f285f907321f4c14f87090e5a2cb44b5954f124a17a447485872ce6532ca86801708ca1ad424545878b862f7a23ec39908fa367424a84db8b86349224ac3990e7217a496e870f0b86363223ec7e50fa60a7c384872d165a25acaa78925124617a4474847d2ce6532c2a1950d002e119421a848b8f7a23e223ecbdf17ca2ecc27e89e888cf0e64078896b0e12318a220cc0917c2302c384872d0bd24b721ffd67329965f8c00b804312320ea4913923102e10f8e39c85e92a9d0ef66af94a917cd0e261cf839918550cde1cf831b873230c2171c353142e283216fd83d2a7e33f2163c7c506ce2fba119d7a324da07b2022c23310520112119c2330f8a0d9c02282c71c6e2302163c04504661f141b38ca31b06358c6c383990f5a2cb449288e711d20b1c3e287cf06ce595c6c1860f2cc23604395869b307a19e43ae8d1f07ea131423098b08467209c022405592c652aa022c44105c20114591805481c30e2421792d314720b7202ac04500aa0b840a29229131203842e3860d046636e45c38d2f0e2e1ce496e882f0f8908ce4c4860d0b8e0514070922908fe0b7c119838904a26372119c7d32f6e24b441d82330e2e12dc40742df89b62e6a16ec46708ca007a02ac04500aa2c8c17040559526280c02a804505ba11f417087d305be31bc6c384fd27b61efc3e98803131227ec2e38935126224bc43488e910fa0b8cbe182eb0d4e204cb8a833f1be237dc359975a85c72e6c60b848b008e13b401081d30d265d646f842df8e5a12dc384954f0b8e262216ed52900890b6e3a581558e16055215ec4c926450a1ebd08d8083eb04e490a40df8d36244a022c0df008a07d4651407b8fa64d6438789251246553c47388db00f5037e02280df0467)))) (q (q (ReplayFast.packedGroup 6 0x323a015c01b2af6006c0158045138e010a015c01b008a080c269810900f600ac022801b04061804be895f52cfe04fc0a1879b0202007c90c84d8840701140df8109008a006c03d820300560dac300837707f3534c246926d27310dde015836b0c020ddc32343f78362041cb91437795060ddc21c96aa86ef11dc2c4436b8e9218040158337adda4e6422a80be840701140df801b008a180408482030c8d09ee70f8e190d363872137cae32dd1080e30082032fa259fcc5581a9258d080e3a487e502024f420ffd5f5133e1e9c10141ef87220e545a941e1880a1aecbba41978fae1af452440bf880a0d3c0ff402b866e07840df802b106602fc16f937526f20eb409c8241032e4a2c1a5892d23de27041bb838d0b5e0f2c4e58d1316d607bc137827b28aa342a05fcded1bca37841898d03017e0eb4385869b060a0d2c42a82c3058a1a820f0c1e1066f30342d78bda83c300ac0f080bf032e0b7e2d78d18832f1f2c07885af188902fe6f68daf18ce1f4c078407b803655ec05f807b0ce601ec9ce807b008a20c40cb41b98f961f4c65b4197808a065c0dc86c8853f1edc3d68caa837333440ba81b905be161a0dcccd1037e0e341cf8ec70372248c46d892511d21c2414f91db186d0b7e3e881531555065e02281bf0e12006c30081e105be16c40dc8337124a23a40cb42df808a006c0f0829f0c0206fc3848b2d124a23a436481978e921f9423082df13921a4cc2f84c5097255bc20281ff01320d3a06fc72b0d365d1c33c81fb07ea145a03dc109008a006c0cb807b01be05d42e185b11af9037e2e185c519ed01ee022807b06d64f32021c0df00850dae022807b07321c244b583f700860daa1fbc04501be0e262e18bea80f701ec06f817507120fdc2e18bf487ef0e644b585c3267901ee021807a87130e64384896b0fa6037c0ba8aab02a6170c5f9436b80f60ffc1cc870912d614c203dc9e707321f4c2d8836b1b3a377460487ad00f629c4245846686d71c244b5832280871804c23804301c627aa191c7d3180e054c6054197837e18040f08323116e19ec0cb891d2436271c1cc82ed06d65fc42e18bfa86d704cc09c86b505bf0404a52850d05bd0c8e0f089c70c0206fc1cc829f06464f34384872d165a25ac4918beb176e21f42d582ed0d4e2ff419f8461042e10240ff81b129de261a191c1e1138e18040df87d30b620c8c1b585c5181205d45ec436b8b8603c462943238b621f4c4e383990e121cb44b583230b862fb2191c399053e2cb449188db0fca271c3a48323176a2eec93396cb0d260cfc34589c903fe06c2191c46107322cb449188db0fca271c10b840902020b7c0a189c90b861a4c3438bf70fde0cfc71142df8e921f94a5281b10f4e143c04f80990d1a007a167c7cb01e1085e3a4977509721a4c2628ae683ff026404f8409080a0404711820700ad07863f2860112160404106820709b2041c22f899881bf1804afa850f0a1a15a44f540bf9066011200dc045106601144158045003602fc06f8dc71b9a32ec5288a551a6e370c34c839903c220c46e541e18c9a200438487ad0d361f345968737124a248c47388e911b65d1c33c875d2e861fb410b83f7099a124408e88390dca217c120824303fd037e05f804501be1adc4188d6d310205d64bc801531261e6c2fc81bf020248642718647150612142bf40df817e006c02288310b0e4f341cc869901be05d40f081f58b8635aa0f0c7090f5a1a6c596891d23a64bac49288e911ce1f4433c849730bd05d62e18d1a81bf170c6b340bf803602fc06f8e191abe38740848e1f03c2369a06fc045003602fc45b80df193a33444188cd903c232ba08dc7090b620b7c6f540df9062046c1cc80df032e05d449241978732170c59687ad1b4905d6473983d1949046e2e18d9a81bf1c2434c88011aaa287c50d8d5d0faa1eb434d8737101e249449188e711d2236c29497470cf21d740cb9742817f006c05f80df021236746ab8e1107f617a494a892f11721ab46cf40df817e006c02288310236326c66880df19ad046e022801b017e20c434c811b261e05d41679295122624b434d92ab03ea37a2167cde11c2a07d427a981482eb1f4c50c8a151ab6350c6a9869b302a141409c8931125e24b447388e911724aac2d782cf0cf216341fc86d32dde617c06182172da6158c96f411b808a006c05f869910620c8c1b581bf07f617a42fc87d302fe4a544898681126224bc3498ae30d361a7c34e803503f621a445488b9135601c468b989312f213043908da30f2a1e9c4f291110cda49d45d581750236214c0e9823f2f350dae34c83231c2a17a4c0a892f11725e4c6cc43239ab6354c34d838906d6605449788db06450dae326869b0fa6200c297852b0882312c1a582f31a521ec49339797318e245448681fb10d2474c48592b31c9e1e6c1af836b06560cb4c4983a703a633948f58b7288830bb445143898d361f4c33c88e7122a0c8e9338d28817f006c08480bf064636742d88d3f1bba17a494a83fb125e22e43568d7686471a641c48cd106461b0a1c4c7090fa60e642d881310bd20b2caa741318fa635040a98d3c817f042400d8045017e33440988c9715d2367494a83fb125e22e43568ca882633344098832392261a6c220413199a217e43e98c9902a60e341d0838911a20c8c4cf40bf808a) (ReplayFast.packedGroup 6 0x55ec010402b8036601c01540418e8657dc9b983c280570114010801b2d6a01049bd8109106654a4b5a8601106204f4015937501664f940398c5f18fe2ef463b8b5330261a6c1014073a6ea4de42478073149e292c6e48c01090a2e246e087b30e1a08f4162864d0d361ac4a8d88f711ea0d041a188e511b6219447689050fda04fc229841f07fa01d44534073a6ea01cc60f8c250d3622b45fc4073b02616bc49888e910d204a40a0839b0e1a0b14276813f0ec65bbc5718073098a391c687414197461a6c4568b8082532eac68b839b028604fa059cdaf1bca37a46338c0d1bc22e4c3d9869b073613b405988f70f1614a2015c13d106204a40158d9d18f6371461087cb0282177c39d94f6805705d4349813d2a5200ac62f8bbd16a6604c101d29109d900ae09e88312a52080c6e48c0117121f2c015420382ea1a4c09e88312a521f4cc098931125e23a446d8141184a13b45d541418f66080a094c13d106254a4b5a8daf1bca37a46338c0d17261f4c015c7b3005502ce16287310e1a1ecc3e7951b0ebe23dc47a80b32e29042664188311c3e1ecc6e687cf2d6a37b4282937b1066387409e8c290e6254a408d8baf0e1a0b14015827b1c321d7ca8d864d11ea23cc42380b390ca0c24023402b840624540ba88e90055024600e84128083008405985b1008a20cc418801b027a0424b5a8601062654a402081410122319462d8c6302a63182048c9e70626024449288e90252082c10b85c31aed085e34d815309da2e12105c5c31af104a6048892510d237746ef8b8d0e1208f4162826b0252050e03984d307f10506604832317f904f694483bf23c90426022801b2d6a16c44008db11bce37ac6f18c69181e1eb4395869b073e224c39b8923058a14a45ca82eb27f102ce0228021003602cc41988312a525ad46ce8b510f5a042449188db04061f3c3e58dc682131eb440785b10e2e2e3a059c709008a008400d88312d6a02cca94813d021205043d6880f124a248c47488db0166080c3e58175180600ac5c541418b6236b2059c601037e10bc05183192d4a082c0a08e3d081202ca09ec0450042006ca9481430b6204f2101c6010e920bec3f2810102ea1a4c3f7833f067a081c1068687020e1364554413dad6a010438487ad101e248c46d892511d21f3cb5a86010e920bec3f281750d261fbc09e833f181e0cf4c2f820d0d0e041c2628aa8827b05d434987090f5a203c49288e90e6213b409e4175a582041c0b8413dad6a18040df8b4d027a4a640d88701013202fc10b413da5821c243d6880f1246236cb5a813d02e21a4c9338b7682e31f94bba9601081225d20a1c5b12d6a18043a48c0b18ca224c49288692a522e44c1a83371a0104c6397869b17e10086022882b004104a63d68b2d0e6e249434d886919fe2e34c198c0682130e7c1d08b4a81f3393c1a64091a3ea2a9c5c740218036601c010402b8d2613b2010c045003600acb969529106220cc010809116a216c407c844f023612142ee81088237320c1cd8bae82131414084981281f3312c1cd8b728123011400d8833106254a4015972d004202442d8868e812320cc2d893e52e5a16c404887651b4d024628285df302624c449688692556024422785ab0b1a04cc0b38b81027e4b945fc4091ae5a2c82010c02100822e4c1cd8c6680830e841cf8b4c804300846d785c31ac100861f180210eca35f2010c72d164217a494a8931125e24b443488e711d222cc41d8041172637a4633870d307a050c0108c0d04a24bba010c7b3008e13b401081d30d26376c390866f1af652741ed855d01e6148a020c72d0e12224c96e8c648057011400d9529106220cc02093e9283655cc591823b02660dac0488505005603e422785dd0b1a231c41e88e912664a542d88e1d175e30a46888d1881f303e41d08d570262357a07ccb7102622dd2015c203026210142d88baf00563462048c09101f2046c94a8ded07422e5208dc93111d2046c5c98c0d1a0634446f2411b874217145b240f99a860e845b6409187c621bc233817515f61f4c04885e9252a553c96e89310efa1afc6804041808a006ca948833037e010442b811b070e05c407c812912a5046ea9488572d6a20cc1c6811b057a0ddc972835a82370efc1c681bf2d6a20c4419811b05be08642d885af1a25086609892270431046e1f18afb02360ffcb5d8438890b317c1cd8b8885bf16c416f41318e5a04c2020c1ab008100ae0158c2887c736745c78de51bce34fc3e787ad0e2e0f8a233cc0f1a8a34140158b94887305d457d87d30e5a02442f492dd2a9e1ee46324041803601140df95292d3205141b595af26e201042ef85dd080b16c46af4041808217a41ffcd050b8235f2020c04119bd0dae1b582bc86ef16c46e2436b8b6216bc67d435b8b6234d46008cfb00562e2215ecdaf0b8a33e2101c5b11aae387439c81318a0a44242ef835b0121046e34c811b0faa050a08dc6990286046c6f68d43057a340a08dc13102363512098c15302620af46804175972630346a1802b1a05050e69e8ddf1bc631846f085e9288104fe38682c5047a09aa084c92d02d2230a03dc6a5162d010e3268e64805713244a5401b803655ec03d802b008a006c66d8043021232e409f8cd1195a20c466b869b115a05d4661413f8c021d2419b41099066334a021ccad0b82)) (q (ReplayFast.packedGroup 6 0xdfc55840cd819a04b200cc10f00320394a91437785062a3c10c86192dc1091e123956c86d70334452411ba44e3432070c11b01c10d6e71392d286b33e1c835816b21dd0d46842816b220d0d3673c8dfb0b6237420f0c1e10ec10d060b78fb682c7058c7e1433782c6428a191c16b1f550c66832915b061e448a189c7eb0f890c36343841886171994b0142e987760f1c5d242df82e605bc79042d981a22772167d4df091224e495e42bd8ed209e208dc29702350a668a5915f05324022151c62f0c561d8213dc637084610748d6426b901a5eaa124c29b275508ce37c86f4843309d41418702842f1234b6784772dd9082e41882e0840730ec64582a283ff0d9c6c141efa142058c81f41ed82de05748164025804a009c81b41eb8c5643aa0f2c7fd0d0e0c9a0f0c1e11e8e056481841e182d6055c7ab41198232444c212910a823310a4211910c8227044c08b81188377045c08a419d837606740ff4119a1ea045608a8119208d050679681411fc50516a788fe8828305ac7df413f861a414c185906c82370a6c7f740ffa44e32fa02cc0590f8903f601b8033200503be07e80ff01f5034e0698c408023043400840e1a28a3fe206cd0bf20f6057c7ca40d38c462ab462140958a4e14b202ac14501c101263ea84b080833da40bc90468043156c37440118022008404a8055012a010400880210092034c08d8c4b18ee0fec2e8860f1052209c63d8c7f1562157c34d91bd29aa471a069d6610c1e046a04ac0110082034c0248021012a16946d74095904e37243078e371052598465c8dc51b820e44326869b0f9a5c2c60086f105da201c3d987ed0882243c27d91ef0129034e020801101b20124413802101a603bc01088291cad03be01085b70042368c3d9855f278a3662069c6232cc202fe30782e0812b29843c640558b7a317a020c0410092004401085b718ad010600880210082012409f40418022008404a87d30092034c02080bf028203bc38e86230af20b840f08c2300c6020422d8745075201543f140efa52a24bc2db8da30f66236c58d86931b3e03bca6581e482834a5449788db0e72174c3e983510f66157c58d85bb0d26323c16d8bdb2996343c1fd853881a7034c0248011004204fe2db8d6c81a70044010807d0022008402080950b7a036441780110042395c00880210b6e034c077d89b126223a447388a909961ce42e98d9903ca0feca8988bb09461b4c0fd808921321d8a069c02101de1f5cc4d85b71262174c3f481e5146628dc3a5815519ea48ec5c080d3084e3642077c0210b6e32b206cc01101b10106008804100fa0082020c041004216dc010814512e216ec9028cf481b3010405fc0210b6e34a204ac011079a0082024c011008316f40104011aaf601cc00880ef012a01cc0f58ec10c1a010423089b303da4dcc05f82328023012404a80d9028201cc2e9860d13120ea400881ef0abe04fc0dd81ff87323aba09fc60d00e6188c09f41ef8b7a31fa008c60d13120ea403985d30c46067441a80110abe04fe2bc91968023067430683a90ba601047ca87d300225efc1014011833a5f44099813f00ee345c0088c8c827f2da45ae8bab0e2a0bb43dc883f0db6553a06cc0950092036409f807281b301cc306898903de3a7c06c41619b420f9c5c140d98c4615e406c83a9106a010411984d52d3a50dc1e49498812b02540f58743009201cc172984b042e3984349821902c2082c08d85d30fa607fc3d98b1b121a474c40a873b1c4107fe2e987d303fe168c66080f11815058612485bd02c1092631185790ba61834101855f1e3239ea10cc9a5255d085e03981f72fa2258c73d409583d601cc09f80951cf5082e10585a518b5082e2d28cb117fa0b3c6d642038ba61f4c2de81ff877a335a0f7c0730b6e16ec67b41eb8092065ec288072809320bc02440ef8c4603ba0bad15d224e0c3c83440498092050208dc5a50235050603e8072823716f4633407d8c460b82024c11b00fa01240ba860d131205045a58c5f185e29c40f58bb6828318344c483a9028232e40cb81eb81461d4443d973705b2040422a843100ad065e03986231802065c9bc80f082eb012408d807d309648a40a0816198be300465c80f102ea4de2024c1eb00fa046c3068073131205840f2887b07be01220b0c5bd037501263a8860d08aa5cdc0b0887b086226241d485d30c4613e451583c9009107ae039807d2452612c0f2cc230fa607862db85bd18ae03c465641bb833a07bc61c419d87360e441cf8b5e80231c5c176801082373b04039407d80e601f409f40d982360e841cf8b5480fb01f406c8072832f1d240f0819708aa06ec174830681b318344c4867f075203620a1c7c10d824ef203ed52900e61a8c03e813e828316f4039407d905e01cc03e80d9afa218343118101033a06a44d08e8880fb18340398623077e0f04be8814102861f040f581a90202268493086c100ae135c03e80d882875f440a087db02ea57d43ca814282eb1c94306880b18f2490a0a0d7d102821834afa899f0f2a1e6c0a181e506b25c144e741438c1a0eec0398623020207fc0d483b5134249820a0c60d08c2202c04a874904e2267c1249680827f16f42d28dec827b532c6ba4129a5224a52084c3d5082d02ce059816f02ba409a059d09d02c640ea03ad7d502de05cc79d40738056) (q (ReplayFast.packedGroup 6 0x33414d821e839757f408941198006072c0a081d927e2012c37b86ff0dde5de413c95f70e02022c241960b039e04642a9881f0c2e278425e41cfac7e4fc20e5c14103b21bdc37f86ef2ef209e4aff87010006022c24181cb106a207c275890b24ba0f440e7801e83971bfc37786f703b2289c0a082790e025de424195ff05ee0eec13d81cb0cd238b213dcb570005076672781d904b306ac68641d98dee1bfc37780030746050404581d92bee09e49f897790096096418f837f0dfe046413d881f2c1509ee38086f70dfe03f4624861a82331c0437f81190b3509660a081d927e2012c37b86ff0dde57dc51380030746022c09195eb0e021bdc37f86ef05e613ac19d832d01aa3ac2124c8d5187a096210fc22305a24c741a241d983b208567278d0c83b31bdc37f86ef00060e8c6284141874e000a010c0210ac904663cd960a8007050408c86fb0f4a000c5d092bc838f4b9c170419f87362b5a0a0c141001e15f40014141801e0464001880d00220e940cf83c11052208440f83bf04f2050491381c7009657ac902804d009e4a648fe869103b2199436741d988660d320e3c0030232003c1d293f1253105060018119074a003c0a0419f80060e940078119101a0044a768835057a28e40a0871d01fa4aa43a1983b0e32490422b8303162210ec49b804d0c3610342a486650d95050641b808481fb18744da861e801f000c08c800f2a5258c2007c11900c2000c008952929e6012c007883501c611e4067c6070299003e08c80032a525b14a7980cf2d32203400885c71052003c1c6838101fa490430e854f0e5208840cf400f8e3a54a493d91f307961de4026804f1ce6581c007850b0cca1b2c19a8551291903f608c80032a525a6438e880d002253b4414875529e6012c07a804d2d8a033c10a85c7071a0e041dd9241038e18743f385930a9e57f42a881cd01fa1ca4089819f036a16cc17f83ef043e0a14012925304923f647f187eb0281067e3e2836705aa4f6208cc0030232067c2be41c78c364b6430f419fa44e04641e08d0c82834bd49b0895b07622aba037c06f0b26053208cc00302321e9437d8383078256bc097d597165504660a081c70232000c0088835025e067c23680672762182c155412f8022503c0018e6b106a0f1c09795fd23e6124c0ec806d061a2eb40719745029907662498211175a1544bcc4119838e0f240e38141000607648f2801100060f1c73591f305f601b417b8bad01c6154c0a6833d0232106210ec39f07422ad20ecc011038e503c96688d2838f22fc0a0c3c1028106560e3875b1f3505061708195000616442c983bf106a207c3058607104238d413595af00220504270939e828307645df8b3b26d60334aba829b0af21f1c16387210caa05020ecc4ef0e421f1a0cac2e100060e0440685930ede5e2c54b847e81fb1d9c3b6826a81a70a6c066c2df1c65000e91380030792033465f80cd03b22e92066c3bf0007004400180d3019a567407e4083810614f207ec0fd032a000a0ffce770b9a0a5c14d81571fa906561dd8cbe81fb00440a280d380065674174402f82420062001c06304f60b4c17080fd0c16181c40580110c724b9c41083cb071a0ea412d811b295e0b5c10c837704fe19ac2218619009e06542079227042a0044b668c7507d608745878a2d01a60bb40018a9b146200bc3ab8759075604d473895ba80074154089800303fd0b5e4058967043209e2169c063079600440a282d704f60b842c980fd0c16181c40583a9104256bc5bd825b017a004459d8075177e088c58780d306860ed4442875b05a621d41e1888d14e6284426389f4878729bc4ab81b505190ed61da805308f10ed6b84840f279e193c3918c5085af09ec17080fd0c16181c27b847884f720a407e41e1861e07720b3ca991e7a059c81440fd80c620d4913827b174a0ea413d82e103c203f43a1922710160b5c25784a902f2096c3aa8b3b00ea088c05882d310ea221c38f80110ee62214a3e8a6b18a2559472c41799be6410c0bc8f6485af0b840f0827b0e3e03f43a180112c3e0b5c37d8ce085af1d0c38f880b18a109ee17080fd03c220d430282d704f653cc0ca83a9001d09ee16b874308c2202c10c827a85af001c1ed82c9296e275cb09804f0ad6299a13dc6050af202020f0d2271a1a20d407e874305c21184913880b197e4b9c10c83a881fb03f441a416182c2283c50e40fd85c203f42c980110c3e489c405875503c22cec5d28075071a0ea4111936b04b609ec9d78e8705ae02c43b982d3110a21d4443947d0a8a050216bcba5071a0ea413d8e8700224ebc9b58b3b177e57f4318814182820a6c611427b8e3e1d14c2182471ba5078607e81d98022051607189ae823350dc1da40fd906a0b84008861f0a0e489c07e8d0d01a2046207ec0fd0022151430f4119a5ce237207ec0110c3e489c17080ff079a15441d4825b071a044c3aa8215261a3a1c07e81e105ae07645cf84290c6e088c1e140fd871a0ea49868e87042a154412d81130eaa141c008827f07be08744da863925ce166c63a86f5009e0fac82a800382320b4c999887510b600dc019800301fa05147dd411984f604621efc3a9071a4c3417f8e86879b52bc686421d843e088c56f821d02ae42b21e1c28d050a4cca1dec42b08522a421dac7c7285d0dfe06e89ae825b) (ReplayFast.packedGroup 6 0x2fbc11f8d8911ce209c5bc88290f8a1b44bf182871b0505563e287b309921cbcb2b839315ce2cb4bed869b124a2fbc6c0874f0fba0554b3042c7a566627c6c08d1f001620646b141a5821a011202cc7c506ce347c48e91d3124a239c3e28367300e00440018b0100b20b249fe40598f8a0d9c02c96611ac660f46c040598f8a0d9c6c387df0c220bd468f80590e5e54a45bc839d00065984a148d81058e0b140d244e18e165ca226dc7ad0f965ee226cc7cb105a55e2266d88119cd131ebd6860f2e161f84260c74705dd12ee176823f115d12e62ed83af0726144c2fe891d125a47b2139d48d0d95087610e82728963164419444a9a99a072407c449f8e2e203a15cc49f05722cca251c7cd02a5003660d800c85bf55bc25d874931550ae615c82de893f0ae424f8b12809349f4024449f8bda177c58e42b98bce17b46d54293a7ce275213cc2b904f20ae414985df0bce2bc224bc45f153e007a248d1a5233a147c84241558b8e0552124c40d0491122e111940d068d09e61498278890b2bbc2f48afc8907032c9cf447b8bce11de2f18af8823304dc09c8adc800f001c08c435b800e0d6a007c007001d0b6600382d88247001c091426b800e09aa10cc00704310af600382bc88e3001c9d64329800e0ca2235c0071d19119e00398dc88ab001c24f4453800e2b2a227c0070edd110600384ea887b001cb8b4439800e5de2138c00704e10c76003831c851f001c1474433800e2962217c00708f5109e00386488667001c1994425800e184a211c0070d5509b6003826c883b001c68a4413800e4b4a206c0072839102e00397ae8813001c4474405800e247a1ffc0072c450ff6003854e87f3001c3c243e7800e1c421f2c00710a10f8e00395fe87bf001cafd43dd800e57b21e6c00729850f0e00391ca876f001c2aa43b5800e52ea1cac00729d90dfe003947286ef001ca1c42cd800e0b321a8c007240d0d3600394c4868b001c9c74343800e4972192c0070e050c8600387a882631f340984311b00e0042181c72d0e66384217fce1507f6372216ac00705a908761cc83a116b9067e10e819f15750876008821c850b188c2ff802a828305044f84237846e0a1216fcde70bc2371a16bc0e3279654ec08742d587ba5d52169c3a310b10b4609b813519850b263e597f6855f1ccc34b857085570ebc1d88bcc850b37342f08dec84f72c542ef8b1e84f334b42f68af284e7335c1ca8baa84bb575cbd84259a502001c06482ae846f179cc24416d8e56605a0a0c14102d9085e61383ab19b106564f88cbd077e06520c4c40b12e905060c5819302823f6a0c2c185031206440c581931f8506260c28325215206347f24185842e061452090a0830b06140c48fcc842f0c9488341ff869631f20f9c0072ea9079e1a88f9883bb134c10b41cf90561ffa0d7c79b035d039e3cd80e6822b047408a41cb846e38ba0e2c7d50c2906ee21a8656835f143c4bd412f9c0632fa076c717129101fe1d78a4c804f009c0e24007800e018c03f400781da01fc00383db0c8a3202076c1cf00ff001c1ed80ed190201fc21e81bb025e13a2076c1bb035e01fc0dd812f0af2581ca0a80ed1d52072c78b84f123d216820e5c12f000e11c431a8e4a81db04bc12e407f8376001c1ed807f01da0b845d092e680ff06ec03f81af825e194432781af0b6e16ec0ee407f8aea04bc00383db039601fc64041cb825e01fc0dd95a308fd06ee0dd8641000e0f6c64081cb0c7606ea0eec12f0c9e1944ad841bb9066393c09786510c9e1b140dd8575025e193c32895b3025e193c32895d0839f1be43d180632d864d320ddc1bb000d072e37c87a30b2a4d320e3c5731ca906ee28c85211cb106de72a857a82d30cb4008412f9c9e04bc4188062825f04bc5d08831038d048e041812303563ada091c0830006022c0b4880d1c9e048c42c4169810609cc0a281690106000c0458e4f024631f20d7c7c506ce06ba0bbc0830af905a67048e6302d23a4a0a0cfb102ee3c8a05fc14f296a495204dc26103b9023e1a589ca81070f04032c083106a02fc0018083106a0eec03281410c0e0b82041c1bb021a01941dd8003074e1e941db8083036e0f92041c1bb0a8a019441481cb0c3a0eec00183a7060a026c0418e4f011d026e5d0809b0162393c08981cf00e9072e0dd860505c106ee03288290376185c30f81ab25cd06ee0dd860d05c106ee03283bb0006050608f83a70f321e94327832082331f9c2a584ea80cb0f0403240fd8c6645fa032ce4f01fa02fc03240fd906a0efc0a081190396019407e83bb037657dc9858003021a0bcc19681e7062239843a182c9260252e20f3c2f3065a116c2cd854f0f361cfc0f3890a837706ac03240fdabee5a6404380852c9e005441a80af00960134027800307764c2c05987552d9a0c1408682f3008a160419681bb0b6607cc10f9437042207fa032c0fd0006019416681052bd5019608c814101fa000c404806510420eec30c87030e420bcc4ff846a81fb20d40a081cb2bee04642e3806504b203f4920871910162a3c495859e84b3000c0e583a3028901960a081cb2d32021c04280650b42012caf5859a8397096408c8003074634340a7859107760efc0e582cd1069072e68680750396053c2c988e100060c143b780bd315e073a0ecc71b249d073e3aa8b3b26d6))))) (q (q (q (ReplayFast.packedGroup 6 0x43467380df12161f94677869b1226393c66e81ff077e0bc206fc16d19e6040c5ea815315c2043467387cb100604f40fd820f19de1a6cba3891311ca33744978751309660545b185c70e1a037a0a9ccf502da33cc09e810317aa02eca0d8c87075e55e449788db05e61f2c39687550e121eb41dc84db2d222d8c1c68357105a33b205dc16d19e61f2c0818bd5027a1cb461f80110176321c12891f305820e346778cf50b62054c34d8aa7012a13346c581f28207040c679816d906205b2081c13d19ea07f434986a519da040ca128b6314e2601c6434103827a33d461f8103073e136a0fec1fd190e09041d68cf5027a1cb43848399125107f6c038103187e04f40fe8c8706aa33d20fec13d2a522d8c38682c510da21540fd87cb11e233ca081c3b1020505b6b338cf4827b33c475f883300b1040e0088ae0817730fc17683910022566c57040958a5202ec0078095194102ee4158d7c812b0254165400fb00e02ec6be813d104e15f400796a88177082c0088aff02062fb41d8873b189a35e46bd80bb06c904f61d18c4d1af6040c5f6813d1afa1cec1d28b7700222bfc1d880bb1af220c4291413d905614a2081c10323c9003e415800e820735ec0818d7d02da0e945bb8361020635f44138d79283631343dc91f51246236c415813c82db506c0818d7d0fbe5d34a1488270005040e408810315fe35ec08685bd0055040e03e805903fa09440bf82c11aea1f44399952916ee01f402c8d7b0e2e4fa462687b925ca59b48f2838d1126553c49289230b8e17bc08188e711d2236c68e87e70ea220c46bc816d07ae29f224fc5d31636520c9754365aa522dda18ac3a300ca0b0e08f81fe837f1f84485413d80b2358409e8b1a812b20cc4188d771af235ec39687090f5a02540df8314812b20cc6bb8d7b106235e43d6813d05861f2c384872d06ba02546ba97e30fca083c5bb890b1d6a127c96e89250b8e23a4bb642c38e12245448788e910761ac4b1b8b2d058631341c68ec4812b1f2c3d687090e5a1fb404a976d23b6171c1c692dc812b19343d6880311ee23d4479883b23a62cb4abc9815075e0d7c04a8364827b1a4c34d813c862b263c57f42cb9af62fb41d68833106229c46bb8d7905962ddc3849579062a24c4626933b0a821b8c0e996e31ae514a66bd85238b7a016205dc7b30f96386a05cc0b921da02ec7b54517885210b48dd44f98dee1bbc065834485af0b5c1c5428f8ba613e20e3c1c7024a0a3a289c343076907764de81dc89f320c4271437791f60dda27bc82b09c5130e1e680be8437086c8b6447f843645ba205c40b08fe46020cdc19b234a18dc8d1419b8c5a066a0b6c72b0d3605b4aa1875c83d743b40f590e8850b180c142444b8b7a12ea191d11906464252221c04509c50aa61548930884f1c84bc444078e5e618212ad1f70292051c230860510161d0c38d8325084e126c12a8407092e36a426143018a0e202c3ec89d481d303a4180814a865b17bc2f28dec84db1e9c3d0834b04da0cb20f5c62f03d50be604582f90641037e06f88e511ee028c22196ef0476112a221c64d0e561a6c06f88e311ca23b447b84430acd0d5e1d3942528064e9c1ab91de89e31cec8c644ef891e02b435444eb98aa170c63f44e98ea24a1a1f1c135147d00c61f18030887b439c7fd8181216909ae135843c89c72c9425dc5c300b112de4138268886b1f9c977820f0e965434129810b0aed06de0db8582812310d41868687012111fe31b9182881718bc316917e86f713342f08aec86cf071cc5242c98ea21d2c92d42c7a8c237ea143c5e106f509a63e281a586ce01620aac717093e249c13440658116142c9f4405980b20a1c5bc4059834a36240328ca3058e01646c1882500061d0202cc15517de0b146c383a1058e313c0328ca3034a362411e88932cd224946bf886911d25be402384ed19d6074c34987210cda577c3c7800326560162163c065300e328a0d2c2c7034a2c02163c8c11b0e019465182c91b0605545f783b1058e24b441d8893300e313a164c065194654a46c3815517de0ec439d965716f220bc1d087c50f9632d2143c0652cb5055623f82e11b0e05540088b01050e36246278065194609442338d831126249448e933b23a60bec16093f91b022de43e889f72fee35fc68f872107fd0a1e0aa882700065c2a0aac0652836328a032c1a50592360c0aa8c4f160201946c483af050e36f449691ef08161a4c25b8b790dc635fc34a8d812996361c0a88bee896f2c040328d89075e055462782870592360c6de892d23de480a205cb0100ca36241d78155189e0a1c1648d831b7a24c499d872d08162de40768d8688171b8c2a08d7f03a65a1c6c342878bda179c14340659376102c0aa8c4f0fd21f84404808b0696001c219811f00ca31f2205c7e116020b246c18155189e5c2c5f783ab104e5984363890b0f8a36040fd82290d3615044368b78859359644088d8706ba595c1cc882f0f8a3a1c3d6880f1246247446d91d302aa313c17987c50f9606945809691075e290a143cd63084635c20aac30502aa004458041559b0e0a1cb2b94f5123a474c0aa8d89075e0b1a0aad65729ea247490d97db17de0e4c1438829104e360c0aa84bb16f105562058ceb02aa4bfc68f428785da0c14b2b8d710276361c25b839329ea5f6c41f8459124a) (ReplayFast.packedGroup 6 0x3092076c10d03ea22ac0154047800e309c3968c2501da15dc086802b06ca07d2010cb3d1849001e0038c2510561f142da8bf6800f096c16280070042601c10e402189d60e3c1ce8336800f20ac1559661000659843e28809000e07d43f0966110120d2c003808b068629e401081d30545008627d96610b8e0b14386852b008e1a4c433886b2f3222e447e83f528ce101c299954700410aae17c82ab058a20ac3e285bd066f20ac66b8011000615dc24096eb2d520f041df93af0add0aae41587c505560be42758da3058a1c34b1b84e7124a15dc474957b080e349a17cc7e105dd0aae41585b70f890a8e7278b5684f709041d6873b102d09de3f084c12f59099e3f098cc83eb07d46e442318b7a138a02fc3bd00be107c8e241fd84ae142c4c987c683db10f42b8909b087a15c40c68fd683a3020c1e0911881bb03749d792bc839b09ec6e88a2f1b6d037612893f4817f053c05f80dd05a502de01980b682fb2e7c1518cd48183030402c41259016148c17c411181762bbc96a8b06818b163c4d140c182fa146428e907c80bf10ac2168420805f573c10280c500ae0824a57964d00be043c312845f03fa125a00cc10b0a0e16740e883e8801b004441587e12cc200bc99586c7104e20a44049265030a038c08f945d260a014c0288111039e288c20a86cd003208a40e682770182124c07382ab04b626bc0928231051a02f42b793b3266600340ca4125830a26bc0a04019acc2209c3f088290032014c0e781250d9a494a017d40f078e00ba0b9c173167a24748e981ed315a0e220f6c5c3158505ce3968c01159e2ef403f83610e5a1f4c0b98011159e17b40f68c251062305c40a892f11724afc5fc41ed82e6004456785ed302a24bc45c979317f105ce2928811062a2c8c60685a5005505be08585f30bfe17ec31e81ed02e6171ca57852f295e03dc029804b02de029a0f6c1730c7a18fc2fd85f30aa2393c0b181ed16410576740815d1d4106b673e815d1d3905ce2fd85f3164217cc2ff863f0c7a154460e80e31c9e05e45df81ad093205ca0f6c08918ea12640f6833726d905ce727817282df11749a6416384ce05bc0b1431f901a52bc05593af27ea080c686804b063e4af2133cfb102ba3eba0b9cc1d01990106020816f02e63d1a131c2631c0217546e642638bb617b46dc425f8a6e098c7c0825f1ee5098e1338263224514de896915f04c23e42290c3432d7911fe866909502be3eaa10dc003090107ae0f5847f0c5a086a024c04911750dfe51c837f25790dd617683af06e911ee307853687db14143e7864d11fe0fb207ec0fd21e50d560d785b90b290c26a8d852b06120d5223bc521221a1474820432d88ee0cb46a1847b1abd11de58f8477166d15de59a85c3161113c668395d713ed0aa61d882a909e113d649b9298850f1ecc17682868817102c27a918c8a43146429090468aeb007c28486528ae7088427145638ac618dc31790208a5f291431f8d0c85330bb43d9890281c3038414c428b8e9e4a1a0c0c28b0a5e42e40c090008ae3061c0c18fc68adf38fc2b5c56b0326062c7eb456b9ffe061c876434d869a275a2b4c4312979159e29f81028acb393c88a90cb02ae424a2b1d01f0c5a407223fc47f21d913361e081fe82eb133414d8174899b401c7e0830f1fd90fa616e859c868b110400840318ea200c2150c80d270e032c2098344852f0a847fa82971ffd0dfe12b801e81d754842fa846110161c84aab93ed1682128426984892cfe018407583e906fe262c926824f2b9d02d605a822309990bf617e980a8abf30a40468d5e899b0a6c9d943f3a5762324249429385260fca1bdc4cd06f6341215ccae905710c767358e5c82db05b4313862922050b96417883304d20f24417883302460b941df812f0eee016c279831d2bce080a0cdc19b220a4d74883427b84f634fc2e48d3084f717442e58daa846f08dc13d8b36899b13342f685df15c9156e2e285c30175145e4af83e489632a3c258861a88ab37942e18094868b02ac3a1834481a74dac0698b3a863b1dc422a4231863a08c20cfc011033d0c7e3cb831e881b1ebc93442f1922e0bc2018c40d0061107e20f851689f31bfc27c4555835262ba2a9c4692699109647084248a9f153c50983ad1579153e1d783b106c104fe09f8a0a85571e3c72842178556085a2a4c3a70021150ec62883485a30b442a1454585624a022a1c119163d14e6216936089af10fc26b8056846b08d433495248a6323344304471809653ca18fc79d063e11c2297c28b0306061c7e4452d81063b1c001452b808e53fc276452994f2532c2a1810d138e0f54b3845238a1e007a24ac707105903b61d780ec881717843c843e3a7960cf21ebc0e329690df6be483af06f90ee626587d10bae628a1b0c361077220cc5e543b98c460ee400d8abf179e2f141eb849531590ee65e783e307722f221f1cbc30b522f1ca9085bf17810f5e4158bd0877316d45e14399820600421b2c49531350d865e18bc90b6a2f3a1aac69b0c9a200c11e84ed0e1a23dc47a88f3288623b48e9858b10290bc60a48972859703340c9937084170bb41f141efa5c207ba0fec5091d7105b68d18635220d054e20590f521e618ac87b41038fce110206fcfe30c563f9205dc0bb19ee3afc4158058817704f40818bd502da33cc05d815315c2)) (q (ReplayFast.packedGroup 6 0x60643dc87b70691028687680a1130a098416290db154a493c38d942a814343b414e83ad13be25bc13282c525ba276441789da8133068c0d492990e02108201ac02f013200d40d19476813f06a49d74035806a438401780992b863dec05093af013d028601a802f0132570c7bd81a9013d026601b803522a63aec01780990346438405080a30a520d2ca6682810ad253548a4915722aa191c8ac86370625028e00880988143043404cc037006a454c01794af1ef60264bec801700d201ac1e48e27228e0aec96b94e905921a0c15f9151090e45648aa875b0939026604c803521c200bca578f7b0aaa027e0ac90b2813300d4870802f295e3dec01b915304a2026415d82c922a2056485980e3090653948aa94e30c8e455c31b83e8813300d475d802f04b24e8415986ed216602841c3402f806a039c20f8157005e42cc04c80a3229e027c4e881371285027e04f813912a1027e01a8363229a060c1e090e0813300dc01a802f22a612d420f90b302ae039c8a7809f21c2068c04c80a5075604ec4cd409f806a00bc04f914d006e454c25984b5083e028485940a5927e0eb4363896481433aec0ac82191ef5027e01a802f229e00dc8a984b5083e42cc0ab83630132056c870409986c2068c4a183b10d8e278a017c02f0146026404f80a5136e040408380a0814b0cd41518011005d0286103820d02e2015c22f843f133100be0ab841f01ce0cd419d932b005e047c0508b570376083c05241bb823e07240ec8a69138a06ec4f141d9806a00dc0ec8cd1139a27443998505038907661d790c31d0604ec4dc41c9a70600d401b894312c225344a889651282255417687b90a0a1f4c3999604837704ec51440c7806a00dc4b2868112a90286063820f02ae028419d932b01ce10cc09a8294818f107c017811f014b573c66a80c714c65532050c02f023e0cec99583350672055c20f8037218e3a1485d84b5095612cc0dd80a108360efc48d40a1a1a2432c74290c3216e1d6c050889f0ef2587c0ec40a1807200ec1488247060a087a017c41f08c6080405284b5096615340508e85020600bc12389b6805f107c05083352176080485b80a50a8e43340858105005e3d6425590cb080600e401d90af04c207240638a3b21a21fac3ad848a8393107c10080a1066a3a14052824b079502860528547095612d419a833b02160414017820108c64cac19c8157083e072424b80a1136e1064219830f06c60a241e081690ac90a2601c803b22ee1eec8cb91631c260a248cc430f807200ec8b39179234a3e6489a91a91c520984144c7eb0915072605284ab066a0cec0858105005e4cac19c8157083e539c0e482fd0aca05a4883821782b23e620b4c54d0a8e191c10e805b02a60edc081846f02d20f849b7830f0c6e4502052c3350676042c082802f0402107c01b90c7233e45ac7d28217002a539c0e482fd014a444489d80cb03060984144893a842f00dc19a833b021604140178fa522fa467c20f90c708c64cac0ab843d0f2a142429f80a1237a106493091c10fd6085c4ad443d806e3c34081922702be423a219c035006e334434089e282af107c972841f02ae031c0d188370149108640683a30432489c66a4157883e10840ab880d049712cc25a8e1704330864afb4157883e00dc863824b086644440ab842b211e4fcc9134433818e068c36c9298849700dc20f90c705f64af412584f903464444215c1592bee3e92210c57d083f039c138c1a904e1101e03380e3035239ac24b945d009647943cf40e788c24c4c07341698a9e2712073c0e706760ce419a880b1c9e05a41ca840728ba155402583550f3d104e5368a7f108629ea04dc039007600fc7b590ed26de026c86d44079016636c3ca843319a905a62308e4f0352027c47c81c902d1039e23080e703525f42073c0e70b290fa623989ee877b176cc02438f9a3217046d3438988aa0d962d585b11b3d0cde28591f2816302f425780b085f3088459b42ab8fca1a2a154c5b90825088611084f682ef1f84411882702ed094e29686c6849f5d445974125849e094c09242a595de170c57c429f88460a5213dd8c9318d09c603392c2801f170c2d8800e8457188c00884230055087653f899d075a274a100c54501920ac411584632bc907c600a806b04e207c2095c90b06961e0c72783a70255075e311963283731ebc34b849e82ab123c14897e681db17f44968393109e4bc48f640658eaa011a010c00716fe001c2e18baa800f001c6c78021000e096c386875500ca0874076896b04f6218cc198d17106a188c0ea85770ce211640fa95211bd103b612d8065043a008439880070e1a335c076862303aa15dc1d885b102aa3304275842303720a7c9eb41d5821a00aa076c007289901960038755106a00843aa8007008e13ac1cd80110aee0ec40aa806503ea0b140b780ed0bde179c1544155847a1cc4162870d23ea1ee4b34892502aa5ee443888e903aa075c3e882a509da1d8c357853104010aa60b78d5b24de37a2076d167077e462a032c755002215dc1d884eb047a1cc4162870d055217b43e9918d2cde20d442a91e7126224bc6ad869303f621a445c94c1306a38541378d170cee03aca4e853a808f01940cb83148043001c0238361004224748e98c270e5a3094076831502e616c460582ab0f8a548455542ab8b7a) (q (ReplayFast.packedGroup 6 0x334c3cb882b1b8a1f84aa38d57104e0b1c404803d18422cc4009815480ff1ecc6e287cf105637ec3f0880501020bac17d807f19a6355c143957b166102062e485050f9e0cf419f8535117a1dd203fc82b1bf637143d983ed1c221d1c4628081291901266e288110092174c2ef85ed1bf637941158b30809337143e9803d184201240088c7b16620b6ca278cd3125e22e44788d9d1b8a5e4c6cf4049809219d401e8c210e7637143e9881100fe2cc418a944f19a624c409a922513864cec4738ba70f02150437194cd03a6381c1378d9d0cb661340dc84510cba1c146898dfb1aae0f6c5a0407f85e64d8c0cb40499c221f94024890b0021012670887e5121638443f2804919a600f46108dc50fa60b6c63d404985f64c1c19e83bb0af900f66e2803d1662025c63d80991c3a17b43e9804919a60ebc03f8e112fc62e9c9f197c880ff2cc463d873300fd01261c48dc5007a2cc404c8e1d0bda025c160952925ca0944708809d1b3a026c04f81fb1b3e15740248d5707fe1c84560409fa3ca0efc01e92e5071209440a392632d7d026e5d38b310bda31ec04d833126ae60ac0fc409d9062396a04dce0703b638446ce826f0d8a06e4bd891431bf6235c2fa88b508a2355a04cc0972e16209c4158002812f00f404b8e1d2e16209c41580830585025e6e281bd1c221f5401e831519a62cc42f683af0606207449691ef058602461d39203174d00f60488011037a384401f8dc50036188c0eb8e1d2af61f8422381bf059a355c0e681fb09f600f2048cdc5002206f4708803f104e533470e81fb0036174c34083f507f6355c2d2887b1bc902061fa86931d1e22f458d403fa836004201ec3fb0e6a0712017c03d005e40340c3918a807b43ec7ed8193220100ee4158230807338dc41582e0806b27cc172981b01ee5a349f98a52805f062c77c4017834e51da00ac6951be1004e3f08520800b00bc01a80810a8a025c002809f28ee4fd419c92bd002a004c1e540158de63bfc71c80a51285004e01a8081005e0014056801501560134108966106724fd404f92bd24ca4e24a3b80910ab200dc00980170a9a467c323821c802f00d4040802f000a02b400a80ab009a0844b30938928ee027c2b2833927ea4af419d9265012e02442ac8545295e29e42ab830d0d1207c40b4830e802700d4040802f000a02b400a80ab009a0844b30938928ee027c2b2833927ea4af493280970122156401b8637033644442a6868902d229e40f84005812e02442ac8035005e02042a294af05220ad415b833b041e5c2c1048013020a042c00b80a72fb2142400f80cb0aae0f4c002803b101a47941a883e5064a0e3407a87ab048e1c1404d86470826054c2ac81eb0c6e0f847d48039227d00ee2aa8005802602442ac80350676082400b85090aae042c00f83cf010200bc05380cb2fb2041429280992e16083ca57800500764b9400c8565007a031c21983af027629a201ece851eb2431485483b508e618dc2b6846f0a3e40ca00bc097006a004c085852501325c2c1078339012200bc04094af007e00f400b806706fe006404e9649018e10cc1d78ab314d204ec85d90d10b5206ca04ec0371f4a431c0af8e4f211d004e0178081295e047c04e801300ce553466a409d8102047c01794af014e5f64025945d19a9026601a820f010200bc01b919f0132105420b804f2d61026601a820f005e00dc8cf925b1dfe0ce415b8097012215640408545295e14942a68103076e026400b806b2c920afc123830e813346740178081295e3e6401b919f01221564002803b2fb210448d1819b08e615b42378490812f0cd401a4091810200d401780910672025c91380990a8e0a043899264813300dc8478037005e0204a578fa502be05ac863846d2221025e0489227005e0204a578096807300e401d803f04c2078204bc32308da11fa048c08b010200d4017803706720cec04b809124ca083c08482811e36110204bc08b1e1a46f41a185672d7902462a38f1b076d02060408097006a0ac414881a3007200ec01b833502020434102820f0122444487690f7151a23ac2b49119223a389404c4091806a0204107810d012e0274017809101424f548e485691761028604880350102082408382b7035200dc78690c72c260ddc2154091835200dc04881a90102025c01a833502020814158820f021a0cec148802f151a23ac2b48109014242ec0ac8f8e814302840ac8e850689028601c803b1f563ea47d68f850eb602663f592f48103026401795c3035200dc08680812bd20242040c099005e570c0d48081042e430a040c099005e570c0d480370102024686381591f490206b30810d006a0cd401795c303464f54048868901020f2c1c685490142013c065840f07aa028c419883108ea12344fa898d140227f45b389f90e624b72051c04f021a04042bd9661014620d4bb3801081470cec19c882f0ef250dc37587c7064102860d18035005e5984103810101522a3402b92c10862191c279821c81030434b3082070202068c064836d151a10c432383bf0101026601795c3034606a404c83bf02c902660d190ed005e00d401b9111220e570c7b58ea3007200ec01f803d066a04341e590f727aa0244af4838d0a92443c34482072cc2083404c80a1134e0d844cb8991135a25a494a87d30e720994498954f25ba) (ReplayFast.packedGroup 6 0x392206ec75529ad033e3aa8a5281971ae4006402d805a0032064c41d0019031e1fe800c817f0fe400640ad87ce0032055c7550d9902a6417800c814f1dcc00640a58ed20032051c7430019028638e800c813f1c6c006409d8eaa1d4a04dc4d5001902363aa86ce80db137400640479066003201dc4e5001900e63aa8726803b1de4006401390520072007c10d04d21f6402c8c17001a1cb4003800f125a4bac40a8c130f0e0bec9fc88f105ea2cfcab68bb9002647d41ce8c111246076c43e87c2801f11f460b4007801a00e401d806d000e2b3c60685db0bde141c60b91f917cd001e003800f034a176c2b9400f86ba011c007400780da001c564808d23d22b1a003c8312a52001a046c5db23d23012036c5e7159e16a4561403b803a2b4401c803b00da303c61485a917f501b600e8c29008f54842ad403b9832173c2ec8c0f23d22fa201cc01d00762b4460185d5183200e4614403b80760ef42f68c01007320c401c403b959e2b1414780398b8e007401d85850b5a281c13c803906f500ee01d800d003a011c0b9403b8b8e00746078ad1180617542f58c1917d22fec01585bf17b900e622b84d309423eccae784bf0e9249b4b67401d90561f8401c932b003a209cb30832714b60034b5483c1025a01b201cc039104e20ac3f08003013655ca00ec82710560074ab9821a803b00ec00e808d00720034413882b0fc2026c04e83c1074a12dc04f8007800e2d0a04fd661102216f417c8be7183e06d42ec869b223902763f0882b104e00e4b54809b901a020c001808b0a2e130a046c039104e20ac3f0880d0e9a551c99581770106000c04584c2807747943a78039077e0a2c9728a5f04e25b24b44814724c611ea01acc230ed5007600e83bf2d5200741df882710560f1401a803b000501b6279826880771f8413395730a2e02fa01ac011006a216200ec01d078200ec2be83c7104e20acb3282d3000500ee00e83c12d510076006803b058a20ac14887e100da4cac41196610dee209c133808d2a520bec1c192bd01ba04b41dd80e3244e124cab6801d28ba5fd4029804b039e1b34a79809908862d3c5c38b6f032a17ac0ba401d892659843f0932b10560a4425b809929a20fcca2d801d057e54ea04cc19b0536158c06f8fe080db00e4415806d012f209c041408d84ce004201dc03b0522023404b817f05f65bac06e856e812f209c410882b04a5024618c84d1030e3482036c3cb23e615f4982806d01c6033a046ce4f10560f0441383c705a6000cb54403b811a00e401d408d902200e417c405580aa0aa2040c98906a9003e00786c8800b0014197407f8f5e0aba039c98905ad0116470826a80330624087400d86ca011422a810d084600640068b0718a60e7c03f8ae9195254a45be8717011a368403988311b3a603c040408d80322c1c03f8ca915d213d4303882b2dd65c2c25b93af2d5234945fa81b507824b1203fc0190846314c006807f1b4220ac2de84b680ff12e402c95210b8a04f2022c019012a0064006804500e620c46ce882b00fe02345838d691b422fd465483af0bda518c076892d18a60dcc17981bd16fa36541ab83a7109a3632046c07f105620c46ce835d009254a415c8081803200346d08bf518a62df4160839f0e2e070c6ca407f905600344188d9d00322c1c6b48da107621f3c2f697bd125a47bc03f8ca9009254a4629966f16f901fe0a8800c80e72d1c5014045807a2d1c022403d8c4601ca015c0eb03b900662e1800c80271f0435995df2da21b9cbae400d871200340098b31003200ac6fd882b1c3a17bc8f48d56805700640098b31001a176c2ec8e1d0c22355a00cc019001a17cc72d4019807a355c0158e1d00262cc400c8c2100fe334c1c5814909dd01fe0098b31007a355c00c8c21011a00342118c7b00563874176813504820ec48e64019801a004c00c800d084631ec0158e1d007a355c39c8013166201fc5d3808106fa334a040c01306a901fea948013166200ac70e8cd3075e04cc006842318f65f8c70889bf125a47bc61a8374807b47a4006402b801a20ac6fd87df0c0e50a4610801316621b1c3a692fd1aae4ebc04690130756334cb5483c130e1004e006850710160e62006cdc5007a308400981fb001a38743e9873b00562cc41d885ed103a24c4438807f0102355c0468911055a334c11d9298810301fc01e8c21001a387439d8dc500562cc42f687d30762207449691ef12624cec5a38dfb010231ec18a8cd3240604d406b8091174e1e0404786e303a6381cb9e8de5081616bc3698d130cbe0f6c9cd408180fe00f4610800d1c3a37140158b310bda1f4c5a38dfb05b6334c1c485f5071501fe01e8c21001a387439d8dc500562cc42f687d3076220744988871168e37ec00981fb00fe334ca948315174e08f4156808d1aae31ec2f68d9f2b5e03cc1c485f5210901fe01e8c21001a387439d8dc500562cc42f687d30762207449691ef05b6169c63d838d058500ae5a3800d005501265918314801b20ac6fd8e75007a003413b8010801b20ac6fd8dc50fc2551c6ab85d1104e0b1c0098b3104a606d4114800d1d8e074413682cc801b20ac6fd81b5104e00f463d80030019004e0248e1d1056371441382c71b3a06fc63d87e1007a308403f8de52a8e0044009833d260e49941dd83c5070a30d4070401385f6)))) (q (q (ReplayFast.packedGroup 6 0x11c18a8ad9011e074c1798009053e2bf403d8b030dc62ae453883971586128c021407b8e121f2c3d688010c961254352807b09b223bc46796870a4e248c46b884706be2cb203fcb0d00db170c004405d906215ca021c1bd1609009e1cf8008801754a40cf400980160be40c58b350f9602b4004881500860884013832d2a4238c2013c04323d2017456780272a520c54021819f05f202b40c58b350f96002440a85c708c62cbc56b87b315762c7cb1d810b08be01fc03680a30e1a037cc60830880db002c17c80ad03162cd43e58009102a171cb7684bf15d613144a5806c80ff042c03f8271253101fe37b825709f2125a02ec02700860be4056818b166a1f2c00488150016123c1ae86232516149414892e50766226444d85f10b0a00b6138875123ca0efc943402780860be4056818b166a1f2c00488150b8e042c14a85072c224962005c2f903162cd43e580ad00124a2c40a804309c64df44a382a523ee002c2528751004e059452f810b0295009e0c582212899002e0c58221289a010c17c80ad03162cd43e58009102a4df40f984e3128e0a940bb87c68013002456e81a300ba011c03f805d031600b45678027157605940048add060a0bec4988871015a010c3f384e3017e1a4c0aa91f307820eec091833d244e07ecab6800b047a4dbc7418175011257dc1538a4702d6390a05fc92f11b60be40c58b350f964cdc585407f80ba011c03f805d031600b45678027157605940048add060a000c0058e4f017e0e2c2cf40bf860a36a4b6282972ada1eec1dd81748017138c02e800915ba24bc46d893111ce010c3f3818b166a0be42eb937d054a141c005407f804e2aec1cd800915ba062c59a82f9060a017449788db1262239c02187e7017e138c00180c90a0e0e2c72796c501ae175c152800b801605dc597807f1651035e8c583c103cd0326182818b05f2009c55d80bf00060e6c0048add00ba2034021937d23160f040ad80ef03cd02fe02e8046805b002456e82fb024e2aec0048add05822cbc02e893111ce4cec0c58b3505f20c5409e816515ae00b4bd881fb1652242404f86930306056202ec00915ba0bec49788db1262239c02187e703162cd402e82c1165e5d1c0fd833d067e0c54ba187b315ad01760048add126223a4056804303162b3ca948abb31821c3427687630d26037ca2982a50992132c57584e32a420a52013c0c900130a5449691ef05f20024021842315ae0bb406b8acf03162cd43e587b3125e200c1c883790dbe08fc122890315765f8c5978b0b07220bb4497887d1262239c3f383170f86140c280833f004e042cba380be8013010c0c581330012017458f80470a0e108c001859680bb0d7408c400981d6062c59a8b0b0f6204cc497887d126223a4496804305f21f2c4b0895d01ce1b7c02e86e106e208fc1b7824306d213fc2818501304a002458f885d084647dc56b8171054a0c5c3e18aeb09c2089c0ef40eb82660d7449780430dba03ac021844508920a948fb8b1e81cf2c2c099893111d2065c3268b2f01ce225c02182f903162cd43e5842323ee2b5c15284e10d26532c0788ace81cf04cc0218aeb136a039a0cbc93105f2200c056813306ba24bc02186e50e1603ae57580eb02e32c2c17c818b166a1f2c4018ad705da0a6445884fb240a2c7a075c42305a1039e1ae82d0815b010c17c873b0e721ccc56782a525922cba021cb0b05f202b43998b2f0e762b3ca658693008604cc9728add0dae2c540c58b351006499cbcb890d23a6065a056cb1505f2062c59a80ad054a4e040d29294819354a456e40ad991203245948b1503162cd411082f9161615740568b1f046e44240cc892f11b605c42068b2e815b2c2c0648b29162a0be40c58b350f96202c056892f102a22ac2e3802b09c502b60c58b350aba0be43e588db24ce1034a998693165e039c0b885c70159032658a82f903162cd43e582210e422c2c14a80eb09c6174c455892f1172236c910926707ea1a4cbba80df0136150c06441a3862a2b5a021cb1505f2088402185c7046e174c0d193808087010c0c58b35162a069649794271615010e17c818b166a1f2c0218add034a4bac40a8b2f0e760b0456741a585f22c5494a82a50442171c11b85d30347138c0cac02b1911010e0cb81951616065c17c818b166a1f2ca0f8acf06ba2c5402181a32fc607a20d1c1bd0085065e1768ad7032e0be40c58b350f96507c56792eb037a2cba0cbc2f9162a088411b85d309c60be494a82a503162cd4585855d05da2b5c3c087cb283e2b3c0de8b2f008e037c13d879b23f106560ca82f903162cd43e5941f159e2c544488379047e2aecbf180431615065658a82f903162cd43e594a9159e2c2c46d818b166a0be440187b109fa499ca21824e808713f40c58b350f620be44018b2f0c9a010cbcb85d301be011c27140bf90160bf416e80be83172c2c41885b709c5015604d84d32899003e3aa800e800f1d54003400d80aa0032088c755022106263aa866083070a84006417784aa00320b8d7bb001905a696b800c82cb0b94006416186b600320afc75502c1056e15e800c82b3631400641578eaa07920aac2f7001905463aa8966827b19f4006413b88d6003209cc467001904b63aa89188213113c00640f79d2e0032076c755060d039e730800c81c31d540e540df8eaa) (q (ReplayFast.packedGroup 6 0x4c03280c28193157c5328fd71c9e0d02061c17f076205ca05fc63f016b004c0328002802f02d400b96df0056020ca1040b5a89a00ac18f40b18fd200dc00980b0812f1fa401b8013012e02c601e944c812f506c3f4803702fe202c001802b09ea052431e809727420e54bec939f009603d45df8b3b0c761d6c442812d0157109c0054097a8361fa400184f502fe051c03781490be654a404b9231009651aa04bc7e92836000c04084f50c7a17ccad78049a836000c14880cd177e2e9431d83bb077e00cc0c3847902264a1c06a8b3b051a082402983f10d0a221201bc049002600dc01e851480930ec404b8037007a2d6460b4037809200da04bc16504a205a4a94941b2ada07ec0bf880b027a0e54128813905824794006809f008e02ac04b8c450b7631ba055cb9b174628242ed81e2812f1fa404180ab03b6025c6fb8d0f0bb627b2055c7e90106342c03b8df1036a176c1e08f6a812f0974bf440958be600f2042c12f01ea080a005c03d0d2602042fc85f30bee171c015800b0e5a02142c8855b012a02ac03098810b821f4c6728815122624bc68788db24ce345c3fb8096812b002c39686931016156c05598810b821f4c40a892f11b6499c68b83530fee1fcc2298095079a010417980fa815702ec6b68d290252138204ac72d3102170428c851b0fa6157467288151a2e244c4988d0f2676241cb7f86591a15021601e80810bf217cc2e3811f010a32fc2978063010d0216405804f009a012caf5946b021e1c04072845301564a6453c8024810318fc01ec047012a00940408085007a02b4b3284cc812b021401e80ad028e0bec04083c112da0e0a042c0810846141c3f39521004a07cc17d88312a521f1c32183c705aa0cf4b0e956d02ae19bc3768594810302542118025131202b40a495212a52021400480ef0056020418f808e812b00f408f80090056202c41580ad01c657e4a2e86470096120cb3f806b0102126c17891f3011e0d34a79827f014a5a0404e406b815a00244d78094805701acb9e85f52cfe47e43d3802b2cca0f1c1e0831d06560bc4012402b8bea01ac01588312cfe5cf405891e91c9e02d432382df15064eda05ac00913ae36a404740b18ea201acb9e85f52cfe47e4040879b0a1e0094c53812528463b1a035d57b0455009e0a78026802b00546fb406980d651e40348108815b02b40128027078215f2056ce4f03fe0f04013c0091c7200240c28e4f004d00d628a83b10069028eafc87f903e501ae03584a728f1018e1d38062812f1f942124063874a009202ecc6f07de010e63b869518e500a6014839f07362d12014cb3907422ef2012c029004a18fc0314025804a00a40088e5d029e2eb40718507130500a600880250052199a01bc0a9008e000a014c09700520efc05680a300ba0ea412d838d00220094b84814f11c200242e38591000602c459d87e901124dacafe80410776010c03a8113036a088c1468037110a114c0748067019a0d1c14d8876806f1d6c2168bbf095e033401980b4805302b402e8011004a00a431e8009011e053cc53938727fd00a60088025029e5c241d4805d014602b401480090c760252014c25b0c8e0ba403a936b00822efc1df859302de17d4089842916762dec3ad88852ce205e401b847900a6012c1f5939f005202d406640adab5e0092051c0a9008e000c04bc05d002200940049227012b1554047c2cb26d50226415809680bb00440a28025802200240448095004a38e41ca8184804b023c1dd8095015a584c23480112b9e0a4402e80250112023c1d4827d1056202c03680a3035a123c311825b0c76057421492272d9a02cc0618878815b004402e80250112025404783a904fa20ac405806d014606b4247862304fe00241dd863b030207b41268223023a489c2148e4502c6154c05b40a39016134c9a6402580ba18f404a8011072a017404783a904b609f413f8089001207b491381ef077618ec0c08113049a058c0c380250159017691382e10b8e023c0418827015202541d4828304ea0044405805d02a20b64256853c80bb02240088009011e0254405839500ba02a44138043038e028a056c033031a02d421490a4814709343188c74808700440048043097631bc1058e00812b022408d408fa44e32fc044c08f00ba0f0404490bf1dde0044004918b031a489c04a900c8113017400880090112063c0c990bc811301740518fcb002239bc1ca80888147017400880090322402476f922707be26c204ac39501b1023e31f805d07820dac044d22702cd01feaf5851280f702a4023812280db18740b7862080bb0e3407f8063105607041e4819d071a18fc02e806d04661662036cba90b31017635180110012017403d85e700d901ee03d831b18cd01ee1cf8391198501b60bd9227206501760048135026e0b441cf8c30808712ec6644027872a3432005c55b071d00261108573008e01fc02e85770016010c013829500121eb43e586090b8e06542b94043808601b456a400b80ba15dc0218d8500da0a9439687cb00121c243d6857315aa02540058aa709b6182449285e911ce23a457e81312a422c1408884351586283c162807a80172b54004800b07262b6203dcad92a522ae2021c05d0aee01fc2b98043071a011c3e580090f5a15cc14f86090b8e0a5464485c300561212021c57300da) (ReplayFast.packedGroup 6 0x4340fb801a802f011c086801b0c460054008944d098e168200ac047021a006c31180a900273b04134400f804a00440018008801b054c006806300220c1410f80992bee393c0d4817c801b393c08a400780b2133c05d4003801a000c2be83c11c9e07ba001c00f078254a40bf831505f6003c09080e3000e2eb41e383e32ada5f74b1883c9001a004c8f9825f027e52d45aa809500062d3c2ed84de801f05fc0079529002a53cc60e804b012a517200ace4f0031003e0078e4f001a54a4b62936a801f001c0bf8315001a000c0b68268800f05fc00680170782393c003936b01c620340e38e4f0026003441883c100520534a9487e92d8a16cc02c85150b860052003c2fb002e038c0bf8013001a20c41e0880d1c9e00a40a681c707020efca94831511e255b40548353001e5a0401595cf29e65b14b4c804b08b651740f983010fee007404e86051c5215bc0cd8007172e0b145108b4e80570f0400c402980c24daa007c80d1c9e071c1c08831077e0f041c680a90fb623c407182fb2a520034009801f029a1194286840513aa1eac00e936b01c6007c0a6850d1c9e53ccb62804d00960844a2e86890aae171c2d9805922ca2e74007881b058a2e6a00ec381078202a44189529001a2034022803900325b1421785b301810066006936a802f54a40bf831511e255b41a9883105f6003440693b11cd647cc93d8257244e04fc00b83c92c62097c5a48b4f0b6a2d4a006c80d001a00fca9482fb006a39ac2be91f324f6095c1888009003a23c400bc7db06a6038c00b802d020a142400c9444803b05fc01a91f304ae1c042be8e6b05f654a401f800d01c6005c3f380290aea00741e2802c805300d473591f304ae15f4071801f079e010a00ec00d007e54a40bf80350afa005c73580e323e6095c1e58041003a15ac0158509005e007c18a870107b2036c200834f0052034401b402984d202640144017802e4c140244043806a47cc00e80412abe39ac12b857d01c6007c0bf927b007e00ac00983d100860144a26816502aa0f2c11c866508760cd41394051806a15f4a94803f001a203419b8333002e01260b283ca808700d401f802b14ba00da020c17f062a00ac001401d82fe00d48f982570e021bbc93d857d1cd60bec01f802b001a004c4068409275e4edc6d483cb01da013c025801d01c6101c19a801f078657acb17948d06160f6201ac047001200ac0068013006900fe0d083c123e6095c380927b0afa0bec73583c70056203418a940f01c604849e5945d296a0f8c4a785092ff225f42ba82ab288a199400181fd2f2a01ca015c03f008600ac056803d07820bec1eb8382807f00ac02180ad001200f40718315007e01040a6403f805600fa023c3a30021010e311801303a900fe00880ad001200f41e0803f183a489c047403f802209c4056402d84260f2a00bd305002e5172015c285062a20c4a94863b0c7a011c31f862302de00ac0169227260a04bc1e5402daa5200ac18a83bf005a489c071945d00de014c028804b29e6122454e8721011900b618a9529001a004cb4c922728ba012c9db80d302e62f742e28c288057004c40684f5253215f403686ef0dee0efc1dd848f005610e410a402ba5321bbc18a8009001a004c23482cf2b9e07b41268181244e045c1118c7502c610a414d80b702e626a200bc0cf07950036972800d002600fc00b802d00d9005e8f283c1001a4b9401f8009002e09c4727808e801b0034225804723ca00f4128808125ca18f404a8831029200fca948009283620341df863b0056489ca2e8471009101060308067006d00ae01595f7273e013c02580f500ba02ac070400da3ca0f040064017a836004460e400d9c9e47941df800d25ca506c00880090026307413884e900da023a006d41b04a20044160800925ca0beca948013101a05240d780170f920034032883111e21f6c727956d13aa005470094350ac206d481b4015901a004c128941b2a524b9400882c10292003403281af05f61f6c4ea88f12ada393c8f28831077e114c1a980090082017c1ca801506b201c45cd80751c8247a41314015802200240218015036a176c9b7405fa3ca0efca0d801105820024a9484e900be01d40da80711446010a03ac011001201646378df11a9603cc0ed85ef20b901c60da85db2239017e69d8ba31aa22dcc1dc8b9a80834b940a4814700260944a0d952900220b04006806511e2082400f880d035e0bec3ed89d5040a55b472780a323ca20c41df845306a616e402e8041170216dc5cd405d872a227454e40418b8e506c0088e4f23ca0efc160838d25ca54a400984e90c3e04142a883d907b60104027843729e602f402e40418226015c057805d01ba033459d804100ea221455180330a710176008800900be01743968113012201c40ed91e311ae237c8e98881102a4bac3c387c31b3101c65438a8b1a9e37c49b084cb01f901960088e1f175613ac70a944d007a00ac04a863d0b8e356c0fa92eb09e20bfc4988e0b0d0222a40fd807125d2345cb5996ad084d0036a0d8251002216e40049529101a059409e8161027202a400683952ada345c5d584eb013e01dc705804703b61f140da8f5a806f393c0a040178fd200dc05880b50fd200dc04b80b1017e05fc00980172a5200ac04a84f50292030c06483bf019e526c03280848187))) (q (ReplayFast.packedGroup 4 0x2c0a7800d2bee047c686400d829e1f9c3ed8009049a07b4727833b03de03540af80210aba0b9a005c083001a5f4c08f800b1539003690281452f1212340c4811f1539001e002800900060f04013803d000e00343f087db2899003600280070f36002400183c10152009c01e859508b6004a003c009000600941e080ad11c2022c1a18e4f00d500161df83bb0782018c0088047021a0c1400d8623000e005400b800d1012202c02d8101289a015400c844d10fe03dc01d80a71db63b347158f1b0172089406584151e3e008c21680051115003600b8015008e043400d862300220034a2687e12e165374177400d802a0434023801b0c46005c2bc800700220b841e084f300c6056c4cf813b003a031c050804707760f04031800d013601a40d88e4f049100361df83bb0782003200ec3bf07760f04052800d817a00340f54019abee0fda00bc007008e043400d86230022041c08087db01160eec03180f9025612a40a188fb036e625c11a8958802b0f040d5821500220bcc023810d0036188c041810702024d8c003807d0fb60bcc4058329025608b4254850d0286007c03c8056800f011c086801b0c46004417983c100c6005400b87db003206ac10a964f010e013c2d0880b1c9e488c1498c750c6a11dc003401980220064254899e8033) (q (ReplayFast.packedGroup 3 0x22c1df83bb0782018c005890b0002020c006806d0c36152c08181050aa20d9c37586f30dfa168411784d7097a57dcb7e400d800e018c1e083bb077e001400480030112002c012890b0002020c045880b084601fc1ee8e4f0962187c07c82e30952012cc4b8d0d120e48cc33180310831000601282f30116002431e863b02de047c5ab924f0002202c062946b0642012c2888d0d18ea07bcb6695f7010e1d6c3908163302206340c38235215500060898025060a00240a7806d1a1a31d40f780b32d9a123cafb948f247e088c12681631106222421480330536212c42280010125002e3cd87db0fce1f94041863d0c76) (ReplayFast.packedGroup 0 0x78ec70782001c03d8007011200140048003004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35675 : (runProg 6 (evenMask 217) (s35675,get4 s35675 0) p35675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h75 h78 h91 h95 h96 h106 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s35675 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u53 Z3110 53) 57),(R Z6983 u95 95),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),Z4511,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1793,(R Z5283 u126 126),Z1793,Z1793⟩,⟨Z2436,(R Z5852 u126 126),Z2436,Z2436⟩⟩,⟨⟨(R Z276 u78 78),Z3570,(R Z7139 u95 95),(R Z276 u78 78)⟩,⟨Z1120,Z4674,Z1120,Z1120⟩,⟨Z1969,Z5416,Z1969,Z1969⟩,⟨Z2639,Z6276,Z2639,Z2639⟩⟩,⟨⟨(R u91 (R u75 Z525 75) 91),Z3835,Z7450,(R u91 (R u75 Z525 75) 91)⟩,⟨(R u121 Z1279 121),(R Z5014 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z5684,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2751 117),(R Z6594 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z707,(R Z4182 u126 126),Z7720,Z707⟩,⟨Z1481,(R (R Z5155 u106 106) u126 126),Z1481,Z1481⟩,⟨Z2293,(R Z5769 u106 106),Z2293,Z2293⟩,⟨(R u57 Z2918 57),(R Z6820 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3245 128),Z7028,Z35⟩,⟨(R u4 Z986 4),(R Z4554 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R Z5308 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2453,Z5958,Z2453,Z2453⟩⟩,⟨⟨Z323,Z3637,(R Z7298 u95 95),Z323⟩,⟨Z1146,Z4717,Z1146,Z1146⟩,⟨Z2000,(R Z5543 u106 106),Z2000,Z2000⟩,⟨Z2674,Z6332,Z2674,Z2674⟩⟩,⟨⟨(R u75 (R u68 Z577 68) 75),Z3875,Z7502,(R u75 (R u68 Z577 68) 75)⟩,⟨Z1326,Z5035,Z1326,Z1326⟩,⟨(R u46 Z2154 46),(R Z5711 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 Z2785 117),Z6713,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z735,Z4238,(R Z7782 u95 95),Z735⟩,⟨(R u14 Z1520 14),Z5182,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 Z2350 46),(R Z5785 u106 106),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z2940 121),Z6860,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3352,Z7074,(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z4594,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z5356,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u128 Z2497 128),Z6110,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3730,(R Z7365 u95 95),(R u4 Z352 4)⟩,⟨(R Z1181 u95 95),Z4926,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2028,Z5563,Z2028,Z2028⟩,⟨Z2706,Z6462,Z2706,Z2706⟩⟩,⟨⟨Z639,Z4059,Z7558,Z639⟩,⟨Z1409,Z5067,Z1409,Z1409⟩,⟨Z2220,Z5729,Z2220,Z2220⟩,⟨(R u117 Z2834 117),Z6740,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4306 u126 126),Z7830,(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5223,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z5809 u126 126),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u121 Z2974 121),Z6898,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3506,Z7107,(R u65 Z206 65)⟩,⟨Z1088,(R Z4641 u126 126),Z1088,Z1088⟩,⟨(R u117 Z1911 117),Z5392,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2598,Z6234,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z422 65),Z3784,Z7420,(R u65 Z422 65)⟩,⟨Z1221,(R Z4992 u106 106),Z1221,Z1221⟩,⟨Z2066,Z5659,Z2066,Z2066⟩,⟨(R u53 Z2734 53),Z6538,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4115 u126 126),Z7644,(R u14 Z658 14)⟩,⟨Z1449,Z5114,Z1449,Z1449⟩,⟨Z2250,(R Z5753 u106 106),Z2250,Z2250⟩,⟨Z2882,Z6783,Z2882,Z2882⟩⟩,⟨⟨Z891,Z4418,Z891,Z891⟩,⟨Z1729,Z5260,Z1729,Z1729⟩,⟨Z2414,(R Z5830 u126 126),Z2414,Z2414⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6940,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3142 117) 121),(R Z6992 u95 95),(R u1 Z18 1)⟩,⟨(R u91 Z954 91),Z4526,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1803,Z5288,Z1803,Z1803⟩,⟨Z2440,Z5859,Z2440,Z2440⟩⟩,⟨⟨Z281,Z3585,Z7146,Z281⟩,⟨Z1125,(R Z4686 u126 126),Z1125,Z1125⟩,⟨(R Z1974 u110 110),Z5525,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2658,Z6294,Z2658,Z2658⟩⟩,⟨⟨(R u75 Z532 75),Z3841,(R Z7459 u95 95),(R u75 Z532 75)⟩,⟨Z1290,(R Z5018 u106 106),Z1290,Z1290⟩,⟨(R u121 Z2123 121),(R Z5691 u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2755 53),Z6634,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z714,Z4198,(R Z7736 u95 95),Z714⟩,⟨Z1498,(R Z5163 u126 126),Z1498,Z1498⟩,⟨(R u46 Z2299 46),(R Z5773 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z2927 57),Z6829,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 (R u96 Z3299 96) 128),Z7058,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z4566 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),(R Z5312 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u46 Z2458 46),Z5998,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R Z330 u67 67),Z3684,Z7304,(R Z330 u67 67)⟩,⟨Z1153,(R Z4722 u126 126),Z1153,Z1153⟩,⟨Z2008,(R Z5547 u106 106),Z2008,Z2008⟩,⟨Z2679,Z6342,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z586 68),Z3880,(R Z7513 u95 95),(R u68 Z586 68)⟩,⟨Z1336,(R Z5045 u126 126),Z1336,Z1336⟩,⟨Z2191,(R (R Z5715 u106 106) u126 126),Z2191,Z2191⟩,⟨Z2806,Z6724,Z2806,Z2806⟩⟩,⟨⟨(R u75 Z742 75),Z4249,(R Z7794 u95 95),(R u75 Z742 75)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5189,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u46 Z2354 46),Z5789,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z2945 121),Z6871,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3359,Z7079,(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),Z4610,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),Z5369,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2507,Z6122,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z366 68),Z3739,Z7383,(R u68 Z366 68)⟩,⟨Z1192,Z4930,Z1192,Z1192⟩,⟨Z2033,(R Z5570 u126 126),Z2033,Z2033⟩,⟨Z2715,Z6474,Z2715,Z2715⟩⟩,⟨⟨Z645,(R Z4082 u106 106),Z7585,Z645⟩,⟨(R Z1420 u32 32),(R Z5078 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2226,Z5734,Z2226,Z2226⟩,⟨(R u117 Z2844 117),Z6745,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4382 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5228,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2402,(R Z5814 u126 126),Z2402,Z2402⟩,⟨Z2999,Z6921,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3531,Z7115,(R u65 Z213 65)⟩,⟨Z1098,Z4647,Z1098,Z1098⟩,⟨Z1924,Z5396,Z1924,Z1924⟩,⟨Z2602,Z6250,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z430 65),Z3800,Z7428,(R u65 Z430 65)⟩,⟨Z1231,Z4998,Z1231,Z1231⟩,⟨Z2071,(R Z5664 u106 106),Z2071,Z2071⟩,⟨(R u117 Z2738 117),Z6550,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4123,Z7662,(R u46 (R u14 Z662 14) 46)⟩,⟨Z1455,Z5135,Z1455,Z1455⟩,⟨Z2258,(R Z5757 u106 106),Z2258,Z2258⟩,⟨(R u128 Z2893 128),Z6788,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z901,Z4478,Z901,Z901⟩,⟨Z1750,Z5267,Z1750,Z1750⟩,⟨Z2418,(R Z5835 u126 126),Z2418,Z2418⟩,⟨Z3052,Z6952,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R Z7004 u95 95),(R u65 Z23 65)⟩,⟨(R Z966 u67 67),Z4539,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1814 u67 67),Z5292,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2444,(R Z5864 u126 126),Z2444,Z2444⟩⟩,⟨⟨Z303,Z3593,Z7156,Z303⟩,⟨Z1129,Z4691,Z1129,Z1129⟩,⟨Z1978,(R Z5532 u106 106),Z1978,Z1978⟩,⟨Z2665,Z6310,Z2665,Z2665⟩⟩,⟨⟨Z546,Z3860,Z7471,Z546⟩,⟨Z1305,Z5022,Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z5701,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2759 53),Z6654,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z721,Z4211,Z7751,Z721⟩,⟨(R u14 Z1506 14),Z5169,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2334,(R (R Z5777 u106 106) u126 126),Z2334,Z2334⟩,⟨(R u121 Z2931 121),(R Z6839 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u128 (R u96 Z3309 96) 128),Z7063,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4578 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z5332,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u46 Z2465 46),Z6042,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u4 Z335 4),Z3696,(R Z7323 u95 95),(R u4 Z335 4)⟩,⟨Z1161,(R Z4730 u126 126),Z1161,Z1161⟩,⟨Z2014,Z5551,Z2014,Z2014⟩,⟨Z2693,Z6374,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z592 68),Z3884,Z7528,(R u68 Z592 68)⟩,⟨Z1340,(R Z5052 u126 126),Z1340,Z1340⟩,⟨Z2210,Z5721,Z2210,Z2210⟩,⟨(R u53 Z2810 53),Z6732,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z755 u95 95),Z4266,Z7801,(R Z755 u95 95)⟩,⟨Z1573,Z5194,Z1573,Z1573⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5795,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u57 Z2949 57),Z6886,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3465,Z7085,(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),Z4617,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1887 53),(R Z5376 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6138,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3758,Z7395,(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),Z4936,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2052,(R Z5579 u126 126),Z2052,Z2052⟩,⟨(R u53 Z2721 53),Z6494,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z649 u78 78),Z4091,Z7609,(R Z649 u78 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5084,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u75 Z2233 75),Z5742,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u117 Z2848 117),Z6768,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z859,Z4391,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5234,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2406,Z5819,Z2406,Z2406⟩,⟨(R u57 Z3010 57),Z6929,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨Z225,Z3540,Z7123,Z225⟩,⟨Z1107,Z4658,Z1107,Z1107⟩,⟨(R u46 Z1935 46),Z5402,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2610,(R Z6257 u95 95),Z2610,Z2610⟩⟩,⟨⟨Z456,Z3823,(R Z7435 u95 95),Z456⟩,⟨(R u57 Z1254 57),Z5003,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2078,(R Z5668 u106 106),Z2078,Z2078⟩,⟨(R u117 Z2742 117),Z6562,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z666 14),Z4142,Z7679,(R u14 Z666 14)⟩,⟨Z1464,Z5144,Z1464,Z1464⟩,⟨Z2273,(R Z5761 u106 106),Z2273,Z2273⟩,⟨(R u128 Z2900 128),Z6796,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z911,Z4490,Z911,Z911⟩,⟨(R Z1763 u106 106),(R Z5271 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2423,(R Z5841 u126 126),Z2423,Z2423⟩,⟨(R Z3075 u64 64),Z6964,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3234 u64 64),Z7013,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z4547 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,Z5297,Z1818,Z1818⟩,⟨Z2449,(R Z5868 u126 126),Z2449,Z2449⟩⟩,⟨⟨Z316,Z3612,Z7170,Z316⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨Z1984,Z5539,Z1984,Z1984⟩,⟨Z2669,Z6322,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z563 4),Z3866,Z7480,(R u4 Z563 4)⟩,⟨Z1313,Z5029,Z1313,Z1313⟩,⟨(R u46 Z2147 46),(R Z5707 u126 126),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u53 Z2763 53),Z6678,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z730 u11 11),Z4222,Z7766,(R Z730 u11 11)⟩,⟨(R u14 Z1510 14),Z5174,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2345 u110 110),(R (R Z5781 u106 106) u126 126),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z2936 121),(R Z6853 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3325,Z7070,(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R Z4585 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z5338 u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2479 u64 64),Z6082,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3719,(R Z7344 u95 95),(R u4 Z345 4)⟩,⟨(R Z1176 u95 95),(R Z4911 u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2024,(R Z5557 u126 126),Z2024,Z2024⟩,⟨Z2699,Z6394,Z2699,Z2699⟩⟩,⟨⟨(R u14 Z609 14),Z4050,Z7540,(R u14 Z609 14)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z5057,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R Z2214 u11 11),Z5725,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u53 Z2820 53),Z6736,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z783 u32 32),Z4283,Z7818,(R Z783 u32 32)⟩,⟨(R u96 Z1644 96),Z5201,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 Z2362 46),(R Z5800 u126 126),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 Z2953 57),(R Z6892 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z175,Z3489,Z7089,Z175⟩,⟨Z1070,Z4626,Z1070,Z1070⟩,⟨(R u117 Z1903 117),(R Z5381 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2581,Z6150,Z2581,Z2581⟩⟩,⟨⟨Z384,Z3776,Z7406,Z384⟩,⟨(R u96 Z1213 96),(R Z4969 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2061,Z5585,Z2061,Z2061⟩,⟨(R u53 Z2728 53),Z6514,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u14 Z654 14),Z4106,Z7630,(R u14 Z654 14)⟩,⟨(R u96 Z1432 96),(R Z5105 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2242,Z5749,Z2242,Z2242⟩,⟨Z2875,Z6776,Z2875,Z2875⟩⟩,⟨⟨Z879,Z4407,Z879,Z879⟩,⟨Z1706,Z5254,Z1706,Z1706⟩,⟨Z2410,Z5824,Z2410,Z2410⟩,⟨(R u121 Z3028 121),Z6935,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨Z258,Z3550,Z7132,Z258⟩,⟨Z1114,(R Z4666 u126 126),Z1114,Z1114⟩,⟨Z1954,Z5411,Z1954,Z1954⟩,⟨Z2634,Z6266,Z2634,Z2634⟩⟩,⟨⟨(R Z490 u106 106),Z3829,Z7442,(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),(R Z5010 u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z5672,Z2082,Z2082⟩,⟨(R u117 Z2747 117),(R Z6581 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4158,(R Z7702 u95 95),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1472,(R Z5150 u106 106),Z1472,Z1472⟩,⟨(R Z2289 u106 106),(R Z5765 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2908,Z6803,Z2908,Z2908⟩⟩,⟨⟨Z916,Z4503,Z916,Z916⟩,⟨Z1773,(R (R Z5275 u106 106) u126 126),Z1773,Z1773⟩,⟨Z2431,Z5846,Z2431,Z2431⟩,⟨(R u128 Z3090 128),Z6972,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 (R u53 Z3116 53) 57),Z6985,(R u1 Z10 1)⟩,⟨(R u91 Z945 91),(R Z4514 u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1796,Z5284,Z1796,Z1796⟩,⟨Z2437,(R Z5855 u126 126),Z2437,Z2437⟩⟩,⟨⟨Z277,Z3581,(R Z7140 u95 95),Z277⟩,⟨Z1122,Z4678,Z1122,Z1122⟩,⟨(R Z1971 u110 110),(R Z5417 u126 126),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2645,Z6282,Z2645,Z2645⟩⟩,⟨⟨(R u75 Z526 75),Z3837,(R Z7455 u95 95),(R u75 Z526 75)⟩,⟨(R u121 Z1280 121),(R Z5015 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),(R Z5685 u126 126),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2752 117),Z6602,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z708,Z4186,Z7724,Z708⟩,⟨(R Z1495 u95 95),(R Z5156 u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2294 u106 106),(R Z5770 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2920 57),Z6823,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3263 u95 95),Z7053,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R Z4558 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z5309,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2454,Z5966,Z2454,Z2454⟩⟩,⟨⟨Z327,Z3642,Z7300,Z327⟩,⟨Z1150,Z4718,Z1150,Z1150⟩,⟨Z2002,(R Z5544 u106 106),Z2002,Z2002⟩,⟨Z2675,Z6337,Z2675,Z2675⟩⟩,⟨⟨(R u75 (R u68 Z580 68) 75),Z3876,(R Z7503 u95 95),(R u75 (R u68 Z580 68) 75)⟩,⟨Z1328,Z5038,Z1328,Z1328⟩,⟨Z2160,(R Z5712 u106 106),Z2160,Z2160⟩,⟨(R u117 Z2786 117),Z6716,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u75 Z736 75),Z4242,(R Z7784 u95 95),(R u75 Z736 75)⟩,⟨(R u96 Z1527 96),(R Z5185 u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2351 46),(R (R Z5786 u106 106) u126 126),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z2942 121),Z6861,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3353,Z7075,(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),Z4598,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,Z5359,Z1871,Z1871⟩,⟨(R u128 Z2499 128),Z6114,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u4 Z353 4),Z3735,(R Z7367 u95 95),(R u4 Z353 4)⟩,⟨Z1182,(R Z4927 u106 106),Z1182,Z1182⟩,⟨Z2029,(R Z5564 u126 126),Z2029,Z2029⟩,⟨Z2707,Z6466,Z2707,Z2707⟩⟩,⟨⟨Z640,Z4067,Z7564,Z640⟩,⟨Z1410,Z5070,Z1410,Z1410⟩,⟨Z2221,(R Z5730 u126 126),Z2221,Z2221⟩,⟨(R u117 Z2835 117),Z6741,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z806 u78 78),Z4310,Z7834,(R Z806 u78 78)⟩,⟨(R u96 Z1649 96),(R Z5225 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5810,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u121 Z2976 121),Z6917,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3527,Z7108,(R u65 Z207 65)⟩,⟨Z1090,(R Z4642 u126 126),Z1090,Z1090⟩,⟨(R u117 Z1913 117),Z5393,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2599,Z6236,Z2599,Z2599⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z3786,Z7421,(R u75 (R u65 Z424 65) 75)⟩,⟨(R u96 Z1222 96),Z4993,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,Z5660,Z2067,Z2067⟩,⟨(R u53 Z2735 53),Z6542,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4118,Z7649,(R u46 (R u14 Z659 14) 46)⟩,⟨Z1450,(R Z5128 u106 106),Z1450,Z1450⟩,⟨Z2252,(R Z5754 u106 106),Z2252,Z2252⟩,⟨(R Z2883 u64 64),(R Z6784 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z895,Z4419,Z895,Z895⟩,⟨Z1734,Z5261,Z1734,Z1734⟩,⟨Z2415,Z5831,Z2415,Z2415⟩,⟨(R u121 Z3039 121),Z6941,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3148 117) 121),Z6995,(R u65 Z20 65)⟩,⟨Z956,Z4530,Z956,Z956⟩,⟨Z1805,Z5289,Z1805,Z1805⟩,⟨Z2441,(R Z5860 u126 126),Z2441,Z2441⟩⟩,⟨⟨Z289,Z3586,Z7150,Z289⟩,⟨Z1126,(R Z4687 u126 126),Z1126,Z1126⟩,⟨(R Z1975 u110 110),Z5528,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2660,Z6302,Z2660,Z2660⟩⟩,⟨⟨(R u91 (R u75 Z535 75) 91),Z3854,Z7462,(R u91 (R u75 Z535 75) 91)⟩,⟨Z1299,(R (R Z5019 u106 106) u126 126),Z1299,Z1299⟩,⟨(R u121 Z2125 121),(R Z5696 u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2756 53),Z6642,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z715,Z4206,(R Z7738 u95 95),Z715⟩,⟨(R Z1499 u95 95),Z5164,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2306,(R Z5774 u106 106),Z2306,Z2306⟩,⟨(R u57 Z2928 57),(R Z6830 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u128 (R u96 Z3300 96) 128),(R Z7059 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4570 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z5329,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2459,Z6020,Z2459,Z2459⟩⟩,⟨⟨(R Z332 u67 67),Z3689,Z7305,(R Z332 u67 67)⟩,⟨Z1154,(R Z4723 u126 126),Z1154,Z1154⟩,⟨Z2010,(R Z5548 u106 106),Z2010,Z2010⟩,⟨Z2680,Z6358,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z587 68),Z3881,Z7517,(R u68 Z587 68)⟩,⟨Z1337,Z5046,Z1337,Z1337⟩,⟨Z2194,(R Z5716 u106 106),Z2194,Z2194⟩,⟨(R u53 Z2807 53),Z6725,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u75 Z744 75),Z4250,Z7797,(R u75 Z744 75)⟩,⟨Z1567,(R Z5190 u126 126),Z1567,Z1567⟩,⟨(R u46 (R u14 Z2355 14) 46),Z5792,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z2946,Z6875,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3382,Z7080,(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R Z4613 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1881 53),(R Z5371 u126 126),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6126,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3741,Z7385,(R u68 Z367 68)⟩,⟨Z1195,Z4932,Z1195,Z1195⟩,⟨Z2038,Z5571,Z2038,Z2038⟩,⟨Z2716,Z6482,Z2716,Z2716⟩⟩,⟨⟨(R Z646 u78 78),Z4086,(R Z7588 u95 95),(R Z646 u78 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5079,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u75 Z2228 75),(R Z5736 u126 126),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u117 Z2845 117),Z6746,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z843 65),Z4386,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5231,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2403,Z5815,Z2403,Z2403⟩,⟨(R u57 Z3000 57),Z6922,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3534,Z7116,(R u65 Z214 65)⟩,⟨Z1100,Z4650,Z1100,Z1100⟩,⟨Z1925,Z5397,Z1925,Z1925⟩,⟨Z2607,Z6253,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z431 65),Z3801,Z7429,(R u65 Z431 65)⟩,⟨Z1235,(R Z5000 u126 126),Z1235,Z1235⟩,⟨Z2072,(R Z5665 u106 106),Z2072,Z2072⟩,⟨(R u117 Z2739 117),Z6557,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u14 Z663 14),Z4126,Z7670,(R u14 Z663 14)⟩,⟨Z1458,(R Z5136 u126 126),Z1458,Z1458⟩,⟨Z2259,(R Z5758 u106 106),Z2259,Z2259⟩,⟨(R u128 Z2894 128),Z6790,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z903,Z4482,Z903,Z903⟩,⟨(R Z1760 u106 106),(R Z5268 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2419,Z5836,Z2419,Z2419⟩,⟨Z3072,Z6953,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3231,(R Z7006 u95 95),(R u65 Z28 65)⟩,⟨Z970,Z4542,Z970,Z970⟩,⟨(R Z1815 u67 67),Z5293,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2445,Z5865,Z2445,Z2445⟩⟩,⟨⟨Z304,Z3594,Z7160,Z304⟩,⟨Z1130,Z4694,Z1130,Z1130⟩,⟨Z1979,Z5534,Z1979,Z1979⟩,⟨Z2666,Z6312,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z557 4),Z3861,Z7474,(R u4 Z557 4)⟩,⟨Z1308,Z5025,Z1308,Z1308⟩,⟨Z2138,(R Z5703 u126 126),Z2138,Z2138⟩,⟨(R u53 Z2760 53),Z6662,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z725,(R Z4214 u106 106),Z7754,Z725⟩,⟨Z1507,(R Z5170 u126 126),Z1507,Z1507⟩,⟨Z2336,(R Z5778 u106 106),Z2336,Z2336⟩,⟨(R u121 Z2932 121),Z6843,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u128 (R u96 Z3310 96) 128),Z7065,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4581 u106 106) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z5333,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u46 Z2467 46),Z6062,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u4 Z339 4),Z3710,Z7329,(R u4 Z339 4)⟩,⟨Z1165,(R Z4731 u126 126),Z1165,Z1165⟩,⟨Z2016,Z5552,Z2016,Z2016⟩,⟨Z2694,Z6377,Z2694,Z2694⟩⟩,⟨⟨Z599,Z3885,(R Z7533 u95 95),Z599⟩,⟨(R u91 (R u75 Z1370 75) 91),Z5053,(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨(R Z2211 u11 11),Z5722,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R u53 Z2817 53),Z6733,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z758,(R Z4274 u106 106),Z7805,Z758⟩,⟨(R (R Z1574 u27 27) u32 32),Z5197,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u46 Z2359 46),Z5796,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 Z2950 57),Z6887,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3471,(R Z7086 u95 95),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),Z4618,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),(R Z5378 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6142,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z3759,Z7399,(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),Z4938,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2058,(R Z5582 u126 126),Z2058,Z2058⟩,⟨(R u53 Z2724 53),Z6502,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4094,Z7615,(R Z650 u78 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5086 u126 126),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u75 Z2234 75),(R Z5745 u126 126),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z2857,Z6769,Z2857,Z2857⟩⟩,⟨⟨Z864,Z4395,Z864,Z864⟩,⟨(R u65 Z1698 65),Z5247,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2407,Z5820,Z2407,Z2407⟩,⟨(R u57 Z3011 57),Z6932,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨Z228,Z3542,(R Z7128 u95 95),Z228⟩,⟨Z1108,Z4659,Z1108,Z1108⟩,⟨Z1937,(R Z5406 u126 126),Z1937,Z1937⟩,⟨Z2611,(R Z6258 u95 95),Z2611,Z2611⟩⟩,⟨⟨(R u14 Z459 14),Z3826,Z7438,(R u14 Z459 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5004,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2079,(R Z5669 u106 106),Z2079,Z2079⟩,⟨(R u117 Z2743 117),(R Z6570 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4146,(R Z7688 u95 95),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1469,(R Z5146 u126 126),Z1469,Z1469⟩,⟨Z2274,(R Z5762 u106 106),Z2274,Z2274⟩,⟨(R u128 Z2902 128),(R Z6797 u95 95),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z913,Z4498,Z913,Z913⟩,⟨(R Z1764 u106 106),(R Z5272 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2428,Z5842,Z2428,Z2428⟩,⟨(R u128 Z3083 128),Z6965,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3235 u64 64),Z7019,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4549,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z5302,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2450,(R Z5869 u126 126),Z2450,Z2450⟩⟩,⟨⟨Z317,Z3613,Z7295,Z317⟩,⟨Z1137,(R Z4713 u126 126),Z1137,Z1137⟩,⟨Z1986,(R Z5540 u126 126),Z1986,Z1986⟩,⟨Z2671,Z6326,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z564 4),Z3868,Z7481,(R u4 Z564 4)⟩,⟨Z1314,Z5031,Z1314,Z1314⟩,⟨(R u46 Z2148 46),(R Z5708 u106 106),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u117 Z2780 117),Z6680,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z731 u11 11),Z4223,(R Z7771 u95 95),(R Z731 u11 11)⟩,⟨(R u14 Z1517 14),(R Z5176 u126 126),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2346 u110 110),(R Z5782 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z2937 121),(R Z6854 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3331,Z7071,(R u4 Z145 4)⟩,⟨Z1023,(R Z4586 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1860 68),Z5339,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 Z2486 128),Z6092,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u4 Z346 4),Z3721,Z7350,(R u4 Z346 4)⟩,⟨(R Z1177 u95 95),(R Z4919 u126 126),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2025,Z5558,Z2025,Z2025⟩,⟨Z2700,Z6440,Z2700,Z2700⟩⟩,⟨⟨Z615,Z4051,Z7549,Z615⟩,⟨(R u91 (R u75 Z1387 75) 91),Z5059,(R u91 (R u75 Z1387 75) 91),(R u91 (R u75 Z1387 75) 91)⟩,⟨(R Z2215 u11 11),Z5726,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R u53 Z2821 53),Z6737,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u96 Z790 96),Z4286,Z7821,(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5205,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5801,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u57 Z2954 57),Z6894,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3491,Z7090,(R u1 Z186 1)⟩,⟨Z1076,Z4630,Z1076,Z1076⟩,⟨(R u117 Z1905 117),Z5382,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2582,Z6158,Z2582,Z2582⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z3778,Z7408,(R u75 (R u65 Z415 65) 75)⟩,⟨(R u96 Z1216 96),Z4975,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2062,(R Z5586 u126 126),Z2062,Z2062⟩,⟨(R u53 Z2729 53),Z6524,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z655 14),Z4111,(R Z7634 u95 95),(R u14 Z655 14)⟩,⟨(R u96 Z1433 96),Z5108,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2243,(R Z5750 u126 126),Z2243,Z2243⟩,⟨Z2878,Z6779,Z2878,Z2878⟩⟩,⟨⟨Z882,Z4411,Z882,Z882⟩,⟨Z1712,(R Z5256 u126 126),Z1712,Z1712⟩,⟨Z2411,(R Z5826 u126 126),Z2411,Z2411⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6936,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨Z264,Z3563,Z7134,Z264⟩,⟨Z1115,(R Z4667 u126 126),Z1115,Z1115⟩,⟨Z1957,(R Z5413 u126 126),Z1957,Z1957⟩,⟨Z2635,Z6270,Z2635,Z2635⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3830,(R Z7444 u95 95),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5011,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,(R Z5678 u126 126),Z2083,Z2083⟩,⟨(R u117 Z2748 117),(R Z6582 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4162,(R Z7703 u95 95),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1473,(R Z5151 u106 106),Z1473,Z1473⟩,⟨(R Z2290 u106 106),(R (R Z5766 u106 106) u126 126),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2914 57),Z6815,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z917,(R Z4506 u126 126),Z917,Z917⟩,⟨Z1782,(R Z5276 u106 106),Z1782,Z1782⟩,⟨Z2432,(R Z5848 u126 126),Z2432,Z2432⟩,⟨(R u128 Z3095 128),(R Z6973 u95 95),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 (R u53 Z3122 53) 57),Z6986,(R u1 Z11 1)⟩,⟨(R u91 Z948 91),Z4518,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1797,Z5285,Z1797,Z1797⟩,⟨Z2438,Z5856,Z2438,Z2438⟩⟩,⟨⟨(R Z279 u78 78),Z3582,(R Z7142 u95 95),(R Z279 u78 78)⟩,⟨Z1123,Z4682,Z1123,Z1123⟩,⟨(R Z1972 u110 110),Z5521,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2646,Z6284,Z2646,Z2646⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),Z3839,(R Z7456 u95 95),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1288,(R Z5016 u106 106),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z5686,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2753,Z6622,Z2753,Z2753⟩⟩,⟨⟨Z709,Z4187,Z7730,Z709⟩,⟨(R Z1496 u95 95),Z5157,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2295,(R Z5771 u106 106),Z2295,Z2295⟩,⟨(R u57 Z2921 57),Z6826,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u128 Z3295 128),Z7056,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z4562 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),(R Z5310 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u46 Z2455 46),Z5970,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R Z328 u67 67),Z3644,Z7301,(R Z328 u67 67)⟩,⟨Z1151,Z4719,Z1151,Z1151⟩,⟨Z2003,(R Z5545 u106 106),Z2003,Z2003⟩,⟨Z2677,Z6338,Z2677,Z2677⟩⟩,⟨⟨(R u75 (R u68 Z581 68) 75),Z3877,Z7506,(R u75 (R u68 Z581 68) 75)⟩,⟨Z1330,(R Z5040 u126 126),Z1330,Z1330⟩,⟨Z2189,(R Z5713 u106 106),Z2189,Z2189⟩,⟨(R u117 Z2789 117),Z6719,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u75 Z738 75),(R Z4246 u126 126),(R Z7788 u95 95),(R u75 Z738 75)⟩,⟨(R u96 Z1528 96),Z5186,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5787 u106 106),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 Z2943 121),Z6866,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3355,Z7076,(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),Z4602,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),(R Z5361 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u128 Z2500 128),Z6116,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z361 68),Z3737,Z7374,(R u68 Z361 68)⟩,⟨Z1186,Z4928,Z1186,Z1186⟩,⟨Z2030,Z5566,Z2030,Z2030⟩,⟨Z2713,Z6469,Z2713,Z2713⟩⟩,⟨⟨Z641,Z4074,Z7568,Z641⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5071 u126 126),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u75 Z2222 75),Z5731,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u117 Z2836 117),Z6742,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z814 1),Z4311,Z7835,(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5226,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z5812 u126 126),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u121 Z2981 121),Z6919,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3528,(R Z7109 u95 95),(R u65 Z208 65)⟩,⟨Z1092,(R Z4643 u126 126),Z1092,Z1092⟩,⟨(R u117 Z1914 117),Z5394,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2600,Z6238,Z2600,Z2600⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z3787,Z7423,(R u75 (R u65 Z427 65) 75)⟩,⟨(R u96 Z1223 96),Z4994,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2068,(R Z5661 u126 126),Z2068,Z2068⟩,⟨(R u53 Z2736 53),Z6545,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u14 Z660 14),Z4119,(R Z7655 u95 95),(R u14 Z660 14)⟩,⟨Z1452,Z5130,Z1452,Z1452⟩,⟨Z2254,(R Z5755 u106 106),Z2254,Z2254⟩,⟨(R Z2884 u64 64),Z6786,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z897,Z4470,Z897,Z897⟩,⟨Z1739,Z5262,Z1739,Z1739⟩,⟨Z2416,(R Z5833 u126 126),Z2416,Z2416⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6943,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3149 117) 121),Z6998,(R u65 Z21 65)⟩,⟨(R u91 Z958 91),Z4534,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1808,(R Z5290 u126 126),Z1808,Z1808⟩,⟨Z2442,Z5861,Z2442,Z2442⟩⟩,⟨⟨Z301,Z3589,Z7152,Z301⟩,⟨Z1127,Z4689,Z1127,Z1127⟩,⟨(R Z1976 u110 110),Z5529,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2661,Z6306,Z2661,Z2661⟩⟩,⟨⟨(R u91 (R u75 Z538 75) 91),Z3858,Z7463,(R u91 (R u75 Z538 75) 91)⟩,⟨Z1300,(R Z5020 u106 106),Z1300,Z1300⟩,⟨(R u121 Z2126 121),Z5697,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2757 53),Z6644,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z719,Z4207,Z7743,Z719⟩,⟨Z1500,Z5167,Z1500,Z1500⟩,⟨Z2321,(R Z5775 u106 106),Z2321,Z2321⟩,⟨(R u57 Z2929 57),Z6833,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 Z3307 128),Z7061,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4574 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),(R Z5330 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2461,Z6022,Z2461,Z2461⟩⟩,⟨⟨(R Z333 u67 67),Z3691,Z7309,(R Z333 u67 67)⟩,⟨Z1155,Z4726,Z1155,Z1155⟩,⟨Z2011,(R (R Z5549 u106 106) u126 126),Z2011,Z2011⟩,⟨Z2681,Z6362,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z589 68),Z3882,(R Z7522 u95 95),(R u68 Z589 68)⟩,⟨Z1338,Z5047,Z1338,Z1338⟩,⟨Z2195,Z5717,Z2195,Z2195⟩,⟨(R u53 Z2808 53),Z6726,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z746,Z4251,Z7798,Z746⟩,⟨Z1568,Z5191,Z1568,Z1568⟩,⟨(R u46 Z2356 46),Z5793,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 Z2947 57),Z6881,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3390,Z7083,(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R Z4614 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1883 53),(R Z5374 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6129,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3756,Z7389,(R u68 Z371 68)⟩,⟨Z1198,Z4933,Z1198,Z1198⟩,⟨Z2040,(R Z5575 u126 126),Z2040,Z2040⟩,⟨Z2717,Z6484,Z2717,Z2717⟩⟩,⟨⟨(R Z647 u78 78),Z4087,Z7594,(R Z647 u78 78)⟩,⟨(R u91 Z1424 91),Z5080,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u75 Z2230 75),Z5737,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u117 Z2846 117),Z6764,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z845 65),Z4387,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5232,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,(R Z5816 u126 126),Z2404,Z2404⟩,⟨(R u57 Z3001 57),(R Z6923 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3536,(R Z7119 u95 95),(R u65 Z218 65)⟩,⟨Z1101,Z4655,Z1101,Z1101⟩,⟨(R u46 Z1929 46),Z5399,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2608,Z6254,Z2608,Z2608⟩⟩,⟨⟨Z440,Z3803,Z7431,Z440⟩,⟨(R u57 Z1242 57),Z5001,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,(R Z5666 u106 106),Z2073,Z2073⟩,⟨(R u117 Z2740 117),Z6558,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z664 14),Z4134,Z7673,(R u14 Z664 14)⟩,⟨Z1459,Z5140,Z1459,Z1459⟩,⟨Z2264,(R (R Z5759 u106 106) u126 126),Z2264,Z2264⟩,⟨(R u128 Z2896 128),Z6791,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z905,Z4486,Z905,Z905⟩,⟨Z1761,(R Z5269 u106 106),Z1761,Z1761⟩,⟨Z2420,(R Z5837 u126 126),Z2420,Z2420⟩,⟨(R Z3073 u64 64),Z6956,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3232 u64 64),Z7009,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4545 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1816 u67 67),Z5294,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2447,(R Z5866 u126 126),Z2447,Z2447⟩⟩,⟨⟨Z310,Z3596,Z7164,Z310⟩,⟨Z1132,Z4698,Z1132,Z1132⟩,⟨Z1981,Z5535,Z1981,Z1981⟩,⟨Z2667,(R Z6316 u95 95),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z560 4),Z3862,Z7476,(R u4 Z560 4)⟩,⟨Z1310,(R Z5027 u126 126),Z1310,Z1310⟩,⟨Z2140,Z5704,Z2140,Z2140⟩,⟨(R u53 Z2761 53),Z6664,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z728 u11 11),Z4218,Z7756,(R Z728 u11 11)⟩,⟨(R u14 Z1508 14),Z5171,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2342 u110 110),(R Z5779 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z2933 121),Z6845,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u128 (R Z3311 u126 126) 128),Z7066,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4582 u106 106) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z5336,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u46 Z2469 46),Z6070,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u4 Z340 4),Z3716,(R Z7334 u95 95),(R u4 Z340 4)⟩,⟨Z1167,Z4905,Z1167,Z1167⟩,⟨Z2022,Z5555,Z2022,Z2022⟩,⟨Z2695,Z6379,Z2695,Z2695⟩⟩,⟨⟨(R u14 Z602 14),Z3886,(R Z7536 u95 95),(R u14 Z602 14)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R Z5054 u126 126),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R Z2212 u11 11),(R Z5723 u126 126),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u53 Z2818 53),Z6734,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z762 14),Z4278,Z7806,(R u14 Z762 14)⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5198 u106 106),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u46 Z2360 46),Z5797,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 Z2951 57),Z6888,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3472,Z7087,(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),Z4619,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),(R Z5379 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6145,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3763,Z7400,(R u68 Z378 68)⟩,⟨(R u96 Z1210 96),(R Z4942 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2059,Z5583,Z2059,Z2059⟩,⟨(R u53 Z2725 53),Z6506,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z651,Z4103,Z7620,Z651⟩,⟨(R u91 Z1429 91),Z5087,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u75 Z2235 75),Z5746,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z2859,Z6773,Z2859,Z2859⟩⟩,⟨⟨Z869,Z4398,Z869,Z869⟩,⟨(R u65 Z1700 65),(R Z5248 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2408,(R Z5821 u126 126),Z2408,Z2408⟩,⟨(R u57 Z3013 57),Z6933,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u14 Z242 14),Z3547,Z7129,(R u14 Z242 14)⟩,⟨Z1110,Z4662,Z1110,Z1110⟩,⟨(R u46 Z1939 46),Z5407,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2613,(R Z6260 u95 95),Z2613,Z2613⟩⟩,⟨⟨(R Z487 u78 78),Z3827,Z7439,(R Z487 u78 78)⟩,⟨(R u121 Z1268 121),Z5005,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,(R (R Z5670 u106 106) u126 126),Z2080,Z2080⟩,⟨(R u117 Z2744 117),(R Z6577 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4150 u106 106),Z7691,(R u46 (R u14 Z668 14) 46)⟩,⟨Z1470,Z5147,Z1470,Z1470⟩,⟨Z2276,(R Z5763 u106 106),Z2276,Z2276⟩,⟨Z2904,Z6800,Z2904,Z2904⟩⟩,⟨⟨Z914,Z4499,Z914,Z914⟩,⟨Z1765,(R Z5273 u106 106),Z1765,Z1765⟩,⟨Z2429,Z5843,Z2429,Z2429⟩,⟨(R u128 Z3084 128),Z6968,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3237,Z7022,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4550,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z5303,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2451,(R Z5871 u126 126),Z2451,Z2451⟩⟩,⟨⟨Z321,Z3620,Z7296,Z321⟩,⟨Z1138,(R Z4714 u126 126),Z1138,Z1138⟩,⟨Z1995,Z5541,Z1995,Z1995⟩,⟨Z2672,Z6328,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z566 4),Z3873,Z7486,(R u4 Z566 4)⟩,⟨Z1319,Z5032,Z1319,Z1319⟩,⟨(R u46 Z2149 46),(R Z5709 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u117 Z2782 117),Z6682,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u75 Z732 75),Z4227,(R Z7773 u95 95),(R u75 Z732 75)⟩,⟨Z1518,Z5177,Z1518,Z1518⟩,⟨Z2347,(R Z5783 u106 106),Z2347,Z2347⟩,⟨(R u121 Z2938 121),Z6856,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3337,Z7072,(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),(R Z4587 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z5352,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 Z2488 128),Z6094,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3722,(R Z7353 u95 95),(R u4 Z347 4)⟩,⟨(R Z1179 u95 95),Z4921,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2026,Z5559,Z2026,Z2026⟩,⟨Z2701,Z6453,Z2701,Z2701⟩⟩,⟨⟨Z637,Z4054,Z7552,Z637⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5063 u106 106),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2216,Z5727,Z2216,Z2216⟩,⟨(R u53 Z2822 53),Z6738,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u96 Z792 96),Z4298,Z7824,(R u96 Z792 96)⟩,⟨(R u96 Z1646 96),(R Z5206 u126 126),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z5805 u126 126),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u57 Z2955 57),Z6895,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3495,Z7092,(R u1 Z192 1)⟩,⟨Z1077,Z4634,Z1077,Z1077⟩,⟨(R u117 Z1907 117),Z5383,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2584,Z6160,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z418 65),Z3780,Z7411,(R u65 Z418 65)⟩,⟨(R u96 Z1217 96),(R Z4977 u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2064,(R Z5653 u106 106),Z2064,Z2064⟩,⟨(R u53 Z2731 53),Z6526,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4113 u126 126),Z7640,(R u46 (R u14 Z656 14) 46)⟩,⟨Z1447,Z5112,Z1447,Z1447⟩,⟨Z2245,Z5751,Z2245,Z2245⟩,⟨(R Z2880 u64 64),Z6781,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z885,(R Z4414 u126 126),Z885,Z885⟩,⟨Z1720,Z5257,Z1720,Z1720⟩,⟨Z2412,Z5828,Z2412,Z2412⟩,⟨(R u121 Z3036 121),(R Z6937 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨Z270,Z3566,(R Z7137 u95 95),Z270⟩,⟨Z1116,Z4670,Z1116,Z1116⟩,⟨Z1963,Z5414,Z1963,Z1963⟩,⟨Z2636,Z6272,Z2636,Z2636⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3832,Z7447,(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5012 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2086 57),Z5680,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2749 117),(R Z6590 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4174,Z7715,(R u46 (R u14 Z672 14) 46)⟩,⟨Z1478,(R Z5153 u106 106),Z1478,Z1478⟩,⟨(R Z2291 u106 106),(R Z5767 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2916 57),Z6818,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z924,(R Z4507 u126 126),Z924,Z924⟩,⟨Z1787,Z5277,Z1787,Z1787⟩,⟨Z2433,Z5849,Z2433,Z2433⟩,⟨Z3098,Z6976,Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u53 Z3123 53) 57),Z6989,(R u1 Z13 1)⟩,⟨(R u91 Z952 91),Z4522,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1802,Z5287,Z1802,Z1802⟩,⟨Z2439,(R Z5858 u126 126),Z2439,Z2439⟩⟩,⟨⟨(R Z280 u78 78),Z3583,(R Z7143 u95 95),(R Z280 u78 78)⟩,⟨Z1124,(R Z4685 u126 126),Z1124,Z1124⟩,⟨Z1973,(R Z5522 u106 106),Z1973,Z1973⟩,⟨Z2649,Z6286,Z2649,Z2649⟩⟩,⟨⟨(R u91 (R u75 Z531 75) 91),Z3840,(R Z7458 u95 95),(R u91 (R u75 Z531 75) 91)⟩,⟨Z1289,(R Z5017 u106 106),Z1289,Z1289⟩,⟨(R u121 Z2121 121),Z5690,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2754 53),Z6630,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z713,Z4190,(R Z7735 u95 95),Z713⟩,⟨(R Z1497 u95 95),Z5158,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u46 Z2297 46),(R (R Z5772 u106 106) u126 126),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u57 Z2922 57),Z6827,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u128 (R u96 Z3297 96) 128),Z7057,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z4563 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z5311,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u46 Z2456 46),Z5989,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R Z329 u67 67),Z3651,Z7302,(R Z329 u67 67)⟩,⟨Z1152,(R Z4721 u126 126),Z1152,Z1152⟩,⟨Z2007,(R Z5546 u106 106),Z2007,Z2007⟩,⟨Z2678,Z6340,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z583 68),Z3879,Z7509,(R u68 Z583 68)⟩,⟨Z1335,Z5041,Z1335,Z1335⟩,⟨Z2190,(R Z5714 u106 106),Z2190,Z2190⟩,⟨(R Z2805 u126 126),(R Z6722 u95 95),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z740,(R Z4247 u126 126),(R Z7789 u95 95),Z740⟩,⟨(R u96 Z1537 96),(R Z5188 u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u46 Z2353 46),(R (R Z5788 u106 106) u126 126),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z2944 121),Z6869,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3357,Z7077,(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),Z4606,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1877 53),Z5366,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2502 u110 110),Z6121,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u68 Z365 68),Z3738,Z7380,(R u68 Z365 68)⟩,⟨Z1189,Z4929,Z1189,Z1189⟩,⟨Z2032,Z5568,Z2032,Z2032⟩,⟨Z2714,Z6471,Z2714,Z2714⟩⟩,⟨⟨Z644,Z4078,Z7575,Z644⟩,⟨(R (R Z1419 u27 27) u32 32),Z5074,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u75 Z2224 75),Z5733,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u117 Z2843 117),Z6743,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z817 1),Z4374,Z7846,(R u1 Z817 1)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5227,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2401,Z5813,Z2401,Z2401⟩,⟨(R (R Z2998 u106 106) u126 126),Z6920,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3530,Z7112,(R u65 Z212 65)⟩,⟨Z1093,Z4646,Z1093,Z1093⟩,⟨(R u117 Z1917 117),(R Z5395 u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2601,Z6246,Z2601,Z2601⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z3789,(R Z7425 u95 95),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u96 Z1226 96),Z4995,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,(R Z5663 u106 106),Z2070,Z2070⟩,⟨(R u117 Z2737 117),Z6546,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4122,(R Z7657 u95 95),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1453,Z5134,Z1453,Z1453⟩,⟨Z2256,(R Z5756 u106 106),Z2256,Z2256⟩,⟨(R u128 Z2890 128),Z6787,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z899,(R Z4474 u106 106),Z899,Z899⟩,⟨Z1744,(R Z5266 u126 126),Z1744,Z1744⟩,⟨Z2417,Z5834,Z2417,Z2417⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6947,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3180 u64 64),(R Z7001 u95 95),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),Z4538,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1813 u67 67),Z5291,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2443,(R Z5862 u126 126),Z2443,Z2443⟩⟩,⟨⟨Z302,Z3591,Z7155,Z302⟩,⟨Z1128,Z4690,Z1128,Z1128⟩,⟨Z1977,(R Z5530 u126 126),Z1977,Z1977⟩,⟨Z2663,Z6309,Z2663,Z2663⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z3859,Z7465,(R u75 (R Z541 u67 67) 75)⟩,⟨Z1302,Z5021,Z1302,Z1302⟩,⟨(R u121 Z2128 121),(R Z5700 u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2758 53),Z6646,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z720,Z4210,Z7749,Z720⟩,⟨Z1505,Z5168,Z1505,Z1505⟩,⟨Z2332,(R Z5776 u106 106),Z2332,Z2332⟩,⟨(R u121 Z2930 121),Z6836,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 (R u96 Z3308 96) 128),Z7062,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4577 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z5331,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2463,Z6030,Z2463,Z2463⟩⟩,⟨⟨Z334,Z3694,Z7317,Z334⟩,⟨Z1158,Z4727,Z1158,Z1158⟩,⟨Z2012,(R Z5550 u106 106),Z2012,Z2012⟩,⟨Z2690,Z6370,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z590 68),Z3883,Z7526,(R u68 Z590 68)⟩,⟨Z1339,(R Z5049 u126 126),Z1339,Z1339⟩,⟨Z2200,Z5718,Z2200,Z2200⟩,⟨(R u53 Z2809 53),Z6728,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u75 Z749 75),Z4258,Z7800,(R u75 Z749 75)⟩,⟨Z1569,(R Z5192 u126 126),Z1569,Z1569⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z5794 u126 126),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u57 Z2948 57),Z6885,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3462,Z7084,(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R Z4615 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R Z5375 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6130,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3757,Z7390,(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),(R Z4935 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2044,Z5576,Z2044,Z2044⟩,⟨Z2718,Z6486,Z2718,Z2718⟩⟩,⟨⟨(R Z648 u78 78),Z4090,(R Z7602 u95 95),(R Z648 u78 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5081,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2232,(R Z5741 u126 126),Z2232,Z2232⟩,⟨(R u117 Z2847 117),Z6767,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z849 65),Z4390,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5233 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2405,Z5817,Z2405,Z2405⟩,⟨(R u57 Z3002 57),Z6927,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3539,Z7122,(R u65 Z219 65)⟩,⟨Z1103,Z4657,Z1103,Z1103⟩,⟨Z1931,(R Z5401 u126 126),Z1931,Z1931⟩,⟨Z2609,Z6256,Z2609,Z2609⟩⟩,⟨⟨(R u14 Z452 14),Z3806,Z7432,(R u14 Z452 14)⟩,⟨(R u57 Z1253 57),(R Z5002 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2077,(R Z5667 u106 106),Z2077,Z2077⟩,⟨(R u117 Z2741 117),Z6560,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4135,Z7675,(R u46 (R u14 Z665 14) 46)⟩,⟨Z1461,Z5141,Z1461,Z1461⟩,⟨Z2266,(R Z5760 u106 106),Z2266,Z2266⟩,⟨(R u128 Z2899 128),Z6794,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z908,Z4487,Z908,Z908⟩,⟨(R Z1762 u106 106),(R Z5270 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2421,Z5839,Z2421,Z2421⟩,⟨(R Z3074 u64 64),Z6961,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3233 u64 64),Z7010,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4546 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1817 u67 67),(R Z5296 u126 126),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2448,Z5867,Z2448,Z2448⟩⟩,⟨⟨Z315,Z3606,Z7165,Z315⟩,⟨Z1134,(R Z4702 u126 126),Z1134,Z1134⟩,⟨Z1982,Z5538,Z1982,Z1982⟩,⟨Z2668,Z6318,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z561 4),Z3863,Z7477,(R u4 Z561 4)⟩,⟨Z1311,Z5028,Z1311,Z1311⟩,⟨Z2145,(R Z5705 u126 126),Z2145,Z2145⟩,⟨(R u53 Z2762 53),Z6666,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z729,Z4219,Z7760,Z729⟩,⟨Z1509,Z5173,Z1509,Z1509⟩,⟨(R Z2344 u110 110),(R Z5780 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z2934 121),(R Z6850 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3317,Z7068,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4583 u106 106) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z5337,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2472,Z6077,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z341 4),Z3718,Z7340,(R u4 Z341 4)⟩,⟨Z1174,Z4907,Z1174,Z1174⟩,⟨Z2023,Z5556,Z2023,Z2023⟩,⟨Z2697,Z6382,Z2697,Z2697⟩⟩,⟨⟨(R u14 Z603 14),Z3907,(R Z7537 u95 95),(R u14 Z603 14)⟩,⟨(R u91 (R u75 Z1377 75) 91),(R Z5056 u126 126),(R u91 (R u75 Z1377 75) 91),(R u91 (R u75 Z1377 75) 91)⟩,⟨(R Z2213 u11 11),Z5724,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u53 Z2819 53),Z6735,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z767,Z4282,Z7810,Z767⟩,⟨(R u96 Z1643 96),Z5199,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z5798,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u57 Z2952 57),Z6889,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),Z3488,Z7088,(R u68 (R Z174 u67 67) 68)⟩,⟨(R u117 Z1069 117),Z4622,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),(R (R Z5380 u106 106) u126 126),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2576,Z6146,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z379 68),Z3775,(R Z7402 u95 95),(R u68 Z379 68)⟩,⟨Z1212,(R Z4950 u126 126),Z1212,Z1212⟩,⟨Z2060,(R Z5584 u126 126),Z2060,Z2060⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u14 Z653 14),Z4105,Z7624,(R u14 Z653 14)⟩,⟨(R u96 Z1431 96),Z5104,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2236,(R Z5748 u126 126),Z2236,Z2236⟩,⟨Z2869,Z6774,Z2869,Z2869⟩⟩,⟨⟨Z875,Z4406,Z875,Z875⟩,⟨(R u65 Z1703 65),Z5251,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2409,Z5822,Z2409,Z2409⟩,⟨(R u121 Z3027 121),Z6934,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u14 Z248 14),Z3548,Z7131,(R u14 Z248 14)⟩,⟨Z1113,(R Z4665 u126 126),Z1113,Z1113⟩,⟨(R u46 Z1942 46),(R Z5410 u126 126),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2623,Z6262,Z2623,Z2623⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3828,Z7441,(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),Z5008,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,(R Z5671 u106 106),Z2081,Z2081⟩,⟨(R u117 Z2745 117),(R Z6580 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z669 14),Z4154,Z7694,(R u14 Z669 14)⟩,⟨Z1471,(R Z5149 u106 106),Z1471,Z1471⟩,⟨Z2278,(R Z5764 u106 106),Z2278,Z2278⟩,⟨(R u128 Z2905 128),Z6801,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z915,Z4502,Z915,Z915⟩,⟨Z1771,(R Z5274 u106 106),Z1771,Z1771⟩,⟨Z2430,(R Z5845 u126 126),Z2430,Z2430⟩,⟨(R u128 Z3089 128),Z6971,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R u128 Z3243 128),Z7024,(R (R u65 Z34 65) u67 67)⟩,⟨(R u4 Z984 4),Z4551,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R Z5305 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2452,(R Z5872 u126 126),Z2452,Z2452⟩⟩,⟨⟨Z322,Z3633,Z7297,Z322⟩,⟨Z1143,(R Z4715 u126 126),Z1143,Z1143⟩,⟨Z1998,(R Z5542 u106 106),Z1998,Z1998⟩,⟨Z2673,Z6330,Z2673,Z2673⟩⟩,⟨⟨(R u75 (R u68 Z574 68) 75),Z3874,Z7501,(R u75 (R u68 Z574 68) 75)⟩,⟨Z1320,(R Z5034 u126 126),Z1320,Z1320⟩,⟨Z2151,(R Z5710 u106 106),Z2151,Z2151⟩,⟨(R u117 Z2783 117),Z6704,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z733,Z4230,(R Z7779 u95 95),Z733⟩,⟨(R u14 Z1519 14),(R Z5181 u126 126),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 Z2349 46),(R (R Z5784 u106 106) u126 126),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z2939 121),Z6858,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3341,(R Z7073 u95 95),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z4590,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z5353 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u128 Z2490 128),Z6106,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u4 Z351 4),Z3729,Z7359,(R u4 Z351 4)⟩,⟨(R Z1180 u95 95),Z4923,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2027,Z5562,Z2027,Z2027⟩,⟨Z2703,Z6454,Z2703,Z2703⟩⟩,⟨⟨Z638,Z4055,Z7554,Z638⟩,⟨Z1394,Z5066,Z1394,Z1394⟩,⟨(R u75 Z2219 75),Z5728,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u117 Z2833 117),(R Z6739 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u96 Z794 96),Z4302,Z7825,(R u96 Z794 96)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5207,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u46 Z2365 46),Z5806,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 Z2956 57),Z6896,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3505,(R Z7098 u95 95),(R u65 Z202 65)⟩,⟨Z1087,Z4638,Z1087,Z1087⟩,⟨(R u117 Z1909 117),(R Z5388 u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2585,Z6162,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z421 65),Z3783,Z7412,(R u65 Z421 65)⟩,⟨(R u96 Z1219 96),Z4991,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2065,Z5655,Z2065,Z2065⟩,⟨(R u53 Z2732 53),(R Z6536 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4114 u126 126),(R Z7643 u95 95),(R u14 Z657 14)⟩,⟨Z1448,(R Z5113 u126 126),Z1448,Z1448⟩,⟨Z2248,(R Z5752 u126 126),Z2248,Z2248⟩,⟨(R Z2881 u64 64),Z6782,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z887,(R Z4415 u126 126),Z887,Z887⟩,⟨Z1726,(R Z5258 u106 106),Z1726,Z1726⟩,⟨Z2413,Z5829,Z2413,Z2413⟩,⟨(R u121 Z3037 121),Z6939,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R Z275 u78 78),Z3568,(R Z7138 u95 95),(R Z275 u78 78)⟩,⟨Z1119,Z4671,Z1119,Z1119⟩,⟨Z1966,(R Z5415 u126 126),Z1966,Z1966⟩,⟨Z2637,Z6274,Z2637,Z2637⟩⟩,⟨⟨(R u75 Z523 75),Z3833,Z7448,(R u75 Z523 75)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5013 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2089 57),Z5682,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2750 117),(R Z6592 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z705,Z4178,Z7718,Z705⟩,⟨Z1479,(R Z5154 u106 106),Z1479,Z1479⟩,⟨(R Z2292 u106 106),(R Z5768 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2917 57),Z6819,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z938 u27 27),Z4510,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1792,Z5278,Z1792,Z1792⟩,⟨Z2434,(R Z5850 u126 126),Z2434,Z2434⟩,⟨Z3102,Z6979,Z3102,Z3102⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35675 ok35675)
