import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s25981 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 126452897726548) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 9371927873127721943092) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960348811304) (lf 6936804525309719674918) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1812062219) (lf 3359091) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 126455380754476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1008923970718318670) (lf 1712209) (lf 1712209)) (lf 16175194287)) (node (node (lf 10182981059645284720644) (lf 16912449541) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091751) (lf 139651667968076) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 846764697520144416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986667575)) (node (node (lf 158336117121048) (lf 1116991672560844852) (lf 158336117121048) (lf 158336117121048)) (node (lf 16980091067) (lf 94563637772332) (lf 16980091067) (lf 16980091067)) (node (lf 52232909938767) (lf 8191075026037589147668) (lf 52232909938767) (lf 52232909938767)) (lf 3227907))) (node (node (node (lf 1597603) (lf 3293509) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 1117010364392734806) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 8265123229802647207990) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 7674692312553558081592) (lf 1007725) (lf 1007725))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 136351119769646) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069898653896) (lf 1135026961187029076) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16175145137)) (node (node (lf 963870386017198214) (lf 94567060373548) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515577) (lf 16912449620) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 1130525564072607792) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16712130777)) (node (node (lf 1351717) (lf 1080963975053443126) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9371954890327439704108) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018337) (lf 7969930269934786052116) (lf 53332690018337) (lf 53332690018337)) (lf 3162383))) (node (node (node (lf 1171591) (lf 3178841) (lf 1171591) (lf 1171591)) (node (lf 130304007577765) (lf 1144034161180262490) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698520779) (lf 9298122885732774887482) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 7674737355146901635140) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 119855827861509) (lf 5435957263) (lf 5435957263)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 9372081014206750490710) (lf 14430134419) (lf 14430134419)) (lf 2007251)) (node (node (lf 12416393367) (lf 810743599364210734) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 131956428636256) (lf 12416622745) (lf 12416622745)) (node (lf 6107586587) (lf 1130525565012131902) (lf 6107586587) (lf 6107586587)) (lf 2089211)) (node (node (lf 30239724216359) (lf 1035930177937129530) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548449) (lf 1144009971320078382) (lf 1548449) (lf 1548449)) (node (lf 1013431976446263456) (lf 7969885235038023893014) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326231))) (node (node (node (lf 1384583) (lf 3457383) (lf 1384583) (lf 1384583)) (node (lf 91277957880799342247591950) (lf 1135039056553410672) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886822541) (lf 1144026463994544204) (lf 130305886822541) (lf 130305886822541)) (lf 1941709)) (node (node (lf 14027202705) (lf 1089620) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759956) (lf 119859250413626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 1130525561656688652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16980582645)) (node (node (lf 14698373275) (lf 1116988374160179246) (lf 14698373275) (lf 14698373275)) (node (lf 9224218816401005428890) (lf 9297942734051098345516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389353557) (lf 8560009904213916385294) (lf 8389353557) (lf 8389353557)) (lf 9408965512754617893054)) (node (node (lf 1384489) (lf 1144026464464650316) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 7896125296833490157620) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731273252903) (lf 7674701306558673305632) (lf 57731273252903) (lf 57731273252903)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3178813) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 136348502523988) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789254) (lf 9298239976024551850036) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257865) (lf 7674701309857208188966) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 139649520484396) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 1117012562409111630) (lf 62128917192783) (lf 62128917192783)) (lf 1974385)) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 15033172046) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 1130517866417356832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130743)) (node (node (lf 1319065) (lf 837769595174993974) (lf 1319065) (lf 1319065)) (node (lf 1548461) (lf 1035922479140995116) (lf 1548461) (lf 1548461)) (node (lf 123710025195735) (lf 7674638249566820237332) (lf 123710025195735) (lf 123710025195735)) (lf 3416479))) (node (node (node (lf 172037) (lf 3260743) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1008926172224684122) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 9298167919530025418806) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 7969930289725995352120) (lf 909355) (lf 909355))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 102266661453876) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898621072) (lf 1135033558256894036) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 974965)) (node (node (lf 2214797335) (lf 1008900883457245228) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119897) (lf 126458199326806) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509721) (lf 972878681226281016) (lf 123709622509721) (lf 123709622509721)) (lf 16712114393)) (node (node (lf 10773132748219717271556) (lf 1135007170716205110) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 105015911309487) (lf 810743596075876398) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510223393) (lf 6789122477532624715798) (lf 6510223393) (lf 6510223393)) (lf 3293455))) (node (node (node (lf 204807) (lf 3293529) (lf 204807) (lf 204807)) (node (lf 8707655931444491223180) (lf 1144037459110920197) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981896882577490058) (lf 8855446063959214129210) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1126030764565676202) (lf 8191327255104513048646) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 3288604689) (lf 11678031918) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 117659958689846) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973385299) (lf 9371954915616207143002) (lf 5973385299) (lf 5973385299)) (lf 2023603)) (node (node (lf 14563877013) (lf 837765197128482862) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 136354877866086) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 7674512144379207122956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8389500989)) (node (node (lf 88859811120682653817520134) (lf 1135009369739460666) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 855787295642878112) (lf 1135002771931168814) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15906709701) (lf 6789140497428692369440) (lf 15906709701) (lf 15906709701)) (lf 3178785))) (node (node (node (lf 1384581) (lf 3260777) (lf 1384581) (lf 1384581)) (node (lf 105015240155307) (lf 1144050653720461432) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062963875027697804) (lf 9298140910026889052236) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1957999)) (node (node (lf 1812111379) (lf 14630821978) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 846758100450377748) (lf 119311441748167) (lf 119311441748167)) (lf 16980549813)) (node (node (lf 12684894363) (lf 1144009971924451374) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860085) (lf 8264952087519248678956) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402701) (lf 8191210130727875624974) (lf 8389402701) (lf 8389402701)) (lf 2089201)) (node (node (lf 7046766631) (lf 126452763508814) (lf 7046766631) (lf 7046766631)) (node (lf 918844288368394372) (lf 98961684283444) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 8191291205416773091360) (lf 131407277777095) (lf 131407277777095)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3244351) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 139646903238740) (lf 3959775267) (lf 3959775267)) (node (lf 5973286983) (lf 8855355989767643299894) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 8191291208715307974694) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 112161863598126) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 1117019159478976590) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 13577312605488510795824)) (node (node (lf 84023517546404981246148614) (lf 819749699107340332) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 16912449614) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 846766896543399972) (lf 66526426882133) (lf 66526426882133)) (lf 16577781975)) (node (node (lf 1843361) (lf 100064618463286) (lf 1843361) (lf 1843361)) (node (lf 1564735) (lf 8265105209906579554348) (lf 1564735) (lf 1564735)) (node (lf 139653010940122) (lf 7969822183543728963604) (lf 139653010940122) (lf 139653010940122)) (lf 3211529))) (node (node (node (lf 1220741) (lf 3457359) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 1080983766396960858) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638077641) (lf 9372062982216054931510) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 8191237177614407335996) (lf 614443) (lf 614443))) (node (node (lf 783705509597364358) (lf 3506559) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 8265123247394833252438) (lf 6107603027) (lf 6107603027)) (lf 974947)) (node (node (lf 3825410069) (lf 1116987274514333740) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 139652339056726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 891816086956720188) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16711884985)) (node (node (lf 11611185315) (lf 102263507501114) (lf 11611185315) (lf 11611185315)) (node (lf 1144019321196298414) (lf 6863008546213539004462) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101321433) (lf 7674593214670058078230) (lf 15101321433) (lf 15101321433)) (lf 3277077))) (node (node (node (lf 335889) (lf 3244381) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 1080990363332509798) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 9372080998813587701818) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 8560289163674697580624) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 12214902838) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 131953610063926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 9372063002007264231514) (lf 48933972254741) (lf 48933972254741)) (lf 1126035163149123762)) (node (node (lf 1269787) (lf 95666437783598) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 138554572243056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868826) (lf 8191201122429109239820) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 14093884496544902529118)) (node (node (lf 100617059360931) (lf 112159112200268) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161584323) (lf 9371954891426951331886) (lf 14161584323) (lf 14161584323)) (node (lf 15637979301) (lf 6936804522011184791584) (lf 15637979301) (lf 15637979301)) (lf 3326241))) (node (node (node (lf 1646737) (lf 3391851) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 98967589650476) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784583) (lf 9298167931624653324364) (lf 52232238784583) (lf 52232238784583)) (lf 7584210991)) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 13690896460) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881943) (lf 720658410395402262) (lf 122610110881943) (lf 122610110881943)) (lf 8121147495)) (node (node (lf 87971266199692) (lf 918833288956182580) (lf 87971266199692) (lf 87971266199692)) (node (lf 1423205656064065580) (lf 7896044227642150830124) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1567320846488993868) (lf 8191246159524894654478) (lf 1567320846488993868) (lf 1567320846488993868)) (lf 2072801)) (node (node (lf 7046832169) (lf 136348368306254) (lf 7046832169) (lf 7046832169)) (node (lf 56630687899719) (lf 981883680853753908) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365787996326) (lf 7010591500505180471332) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1008923973335646294) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 1035927976699084854) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 7969840213335401267248) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030849709) (lf 119858445107246) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 1135024762163740756) (lf 123709085556881) (lf 123709085556881)) (lf 16175177937)) (node (node (lf 118209782145171) (lf 918828891043889196) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 15033172052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 936839988602601510) (lf 66526426865737) (lf 66526426865737)) (lf 66527500640313)) (node (node (lf 12013838499) (lf 963870384875814966) (lf 12013838499) (lf 12013838499)) (node (lf 69823216672815) (lf 9371927868729675431980) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338137) (lf 8191201126827155750932) (lf 6510338137) (lf 6510338137)) (lf 3326217))) (node (node (node (lf 122887) (lf 3391829) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 1135026961791287386) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107537483) (lf 981886979388588090) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 8191327249606954909756) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 100064484048903) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 9371954913417183887446) (lf 6107586627) (lf 6107586627)) (lf 679987)) (node (node (lf 5973155865) (lf 1135001672419213319) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 136354072559706) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454455960) (lf 1130525564877914172) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1040507)) (node (node (lf 12148088997) (lf 963872580610506759) (lf 12148088997) (lf 12148088997)) (node (lf 1564849) (lf 8043699246124900122670) (lf 1564849) (lf 1564849)) (node (lf 15101272273) (lf 7010609507207108591638) (lf 15101272273) (lf 15101272273)) (lf 3211543))) (node (node (node (lf 598057) (lf 3375457) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 1135033558995271782) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 1008918473160163404) (lf 114912724082885) (lf 114912724082885)) (lf 1974509)) (node (node (lf 11879456909) (lf 13691297868) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 112162668904506) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 137999447515168) (lf 52232775721031) (lf 52232775721031)) (lf 8121131061)) (node (node (lf 12550627475) (lf 981880385338818606) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 139654889193596) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510305365) (lf 8191029986742780477454) (lf 6510305365) (lf 6510305365)) (lf 115457101795695841518534718)) (node (node (lf 8486285992611741450374) (lf 1117004866700378188) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 945866985711370435) (lf 7896044232040197341236) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 129757942939812) (lf 8191183119025716002848) (lf 129757942939812) (lf 129757942939812)) (lf 3260709))) (node (node (node (lf 7379454317793767374980) (lf 3408241) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 11543363628) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 123151745450062) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735119)) (node (node (lf 14161207443) (lf 16107217008) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 126457528238156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 1130525562596212762) (lf 122609976631447) (lf 122609976631447)) (lf 8523800663)) (node (node (lf 103364831641740) (lf 98965106884660) (lf 103364831641740) (lf 103364831641740)) (node (lf 16980091067) (lf 7896125292435443646508) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701915) (lf 6789122476433113088020) (lf 69825498701915) (lf 69825498701915)) (lf 1974497)) (node (node (lf 12416524455) (lf 117656804573268) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 1135006070466052148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7969840206738331500580) (lf 1908841) (lf 1908841)) (lf 3277113))))) (node (node (node (node (node (lf 286731) (lf 3440955) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 131950321729620) (lf 12416589993) (lf 12416589993)) (node (lf 963880284776317062) (lf 8486511179185817124916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282196222757367775272) (lf 7674674288259443916838) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 2885902347) (lf 3391859) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 131952938975276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 1135024762163740750) (lf 53331750412365) (lf 53331750412365)) (lf 17114718439)) (node (node (lf 12147925139) (lf 16912523388) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 688206) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191327264458147414166) (lf 855771896774901792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114800375)) (node (node (lf 158336117121040) (lf 1135006070465789957) (lf 158336117121040) (lf 158336117121040)) (node (lf 12685058221) (lf 1008900880974069804) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 7010501419716539875348) (lf 69825364451415) (lf 69825364451415)) (lf 3260675))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1135024762768031830) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 8486484158687564480566) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 7969840217733447778360) (lf 893003) (lf 893003))) (node (node (lf 11611021453) (lf 3506557) (lf 11611021453) (lf 11611021453)) (node (lf 11879686289) (lf 138550143057966) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229187940496) (lf 1035951066443415636) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 132506789224625)) (node (node (lf 963870385950048390) (lf 963864887317676076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136309) (lf 17046683732) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297449857048) (lf 846777891659677752) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 136905775456473)) (node (node (lf 29140078338083) (lf 1080963975187660854) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819292335) (lf 9298239971626505338924) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 8191291198819703324692) (lf 53332689952801) (lf 53332689952801)) (lf 3211535))) (node (node (node (lf 1237127) (lf 3211609) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 1035951068658057312) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 8265123232001670463546) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 8191246189211708604484) (lf 2056395) (lf 2056395))) (node (node (lf 2214731789) (lf 138547525812229) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 112162400469046) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 8486511200076538052698) (lf 14698569923) (lf 14698569923)) (lf 2007219)) (node (node (lf 14563877015) (lf 810743599498428462) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 136354475212896) (lf 16711622837) (lf 16711622837)) (node (lf 6107521051) (lf 972891875365814352) (lf 6107521051) (lf 6107521051)) (lf 2056411)) (node (node (lf 56628540203047) (lf 1080966174076698682) (lf 56628540203047) (lf 56628540203047)) (node (lf 1515697) (lf 981880382318870574) (lf 1515697) (lf 1515697)) (node (lf 843875) (lf 8191246163922941165590) (lf 843875) (lf 843875)) (lf 3375385))) (node (node (node (lf 1646727) (lf 3178857) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 1144046255673950320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027697860) (lf 8043744298613848326220) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1941677)) (node (node (lf 7674638256168252850316) (lf 1106004) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 123157785346106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 846754801915494414) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2040053)) (node (node (lf 981886983751221386) (lf 1135002772535476270) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 810742496564248620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389353549) (lf 7674593210272011567118) (lf 8389353549) (lf 8389353549)) (lf 2089213)) (node (node (lf 2751782949) (lf 1144026464598868044) (lf 2751782949) (lf 2751782949)) (node (lf 11953868503918561476612) (lf 8043699249423435006004) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798918) (lf 8191210140623480274976) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3195197) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 138546787287045) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 9372080995515052818484) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 8191210143922015158310) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 98967723868206) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434513) (lf 1135026961187029070) (lf 62127843434513) (lf 62127843434513)) (lf 62129454063665)) (node (node (lf 47832446984211) (lf 17046757502) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642841239) (lf 15435874382) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 972865487086747680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783975)) (node (node (lf 15100813465) (lf 837769595309211702) (lf 15100813465) (lf 15100813465)) (node (lf 2072765) (lf 1080958476085788716) (lf 2072765) (lf 2072765)) (node (lf 140202833862871) (lf 7010591491709087449108) (lf 140202833862871) (lf 140202833862871)) (lf 3514795))) (node (node (node (lf 303109) (lf 3293511) (lf 303109) (lf 303109)) (node (lf 33538393350187) (lf 1008926172358901850) (lf 33538393350187) (lf 33538393350187)) (node (lf 14564270277) (lf 9371954895824997842998) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 8191291218610912624696) (lf 811083) (lf 811083))) (node (node (lf 43433863553039) (lf 3408255) (lf 43433863553039) (lf 43433863553039)) (node (lf 8855234388183685070992) (lf 112162266251316) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855446076609772716176) (lf 1117024657037197396) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 958563)) (node (node (lf 3825410071) (lf 1035922481221517356) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 131955757547606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043081) (lf 1130525564609478712) (lf 136903762043081) (lf 136903762043081)) (lf 136905641238745)) (node (node (lf 10773132750418740527108) (lf 1144014369836744758) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140200551866551) (lf 8043591159733843034158) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332287299617) (lf 7010483406417541988374) (lf 53332287299617) (lf 53332287299617)) (lf 3326223))) (node (node (node (lf 204805) (lf 3342681) (lf 204805) (lf 204805)) (node (lf 8707709976289488486540) (lf 1144037459580928096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 9298167921729048674362) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8560289158177139441734) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 11678048302) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 119858981978166) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369429) (lf 9298194960918998990938) (lf 48933972369429) (lf 48933972369429)) (lf 2056403)) (node (node (lf 12416458905) (lf 918829990421299246) (lf 12416458905) (lf 12416458905)) (node (lf 33539064422427) (lf 138553901154406) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245066907) (lf 7674584201973245181964) (lf 122610245066907) (lf 122610245066907)) (lf 14020088513050675347516)) (node (node (lf 88859811120685952352403462) (lf 1144016568860000314) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294659) (lf 8265123225404600696878) (lf 4765294659) (lf 4765294659)) (node (lf 15906709669) (lf 6936714450018637217824) (lf 15906709669) (lf 15906709669)) (lf 3211553))) (node (node (node (lf 1646725) (lf 3309929) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 1144052852743716988) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062962225558880396) (lf 9371927886321861476428) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584211047)) (node (node (lf 1812127763) (lf 14630469639) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930803) (lf 138550948364346) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311441748119) (lf 891794096724164628) (lf 119311441748119) (lf 119311441748119)) (lf 2007221)) (node (node (lf 10403094669) (lf 819754097153851444) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860077) (lf 9297969755648862617644) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389304397) (lf 7305793436785970806798) (lf 8389304397) (lf 8389304397)) (lf 2089185)) (node (node (lf 3288670245) (lf 126452897726542) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 1008905279020580916) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 8560226086891635212320) (lf 131407277777063) (lf 131407277777063)) (lf 3522861)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 139647037456468) (lf 3959775243) (lf 3959775243)) (node (lf 7047028807) (lf 9371864823832450269238) (lf 7047028807) (lf 7047028807)) (node (lf 16175145161) (lf 8191327237512327004198) (lf 16175145161) (lf 16175145161))) (node (node (lf 7453250302387237781643) (lf 3473785) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 11677581358) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556937) (lf 1135039055815114830) (lf 123709085556937) (lf 123709085556937)) (lf 16175194321)) (node (node (lf 10256777044238889312262) (lf 819749699241558060) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 17046683726) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 936838889090973732) (lf 66526963769431) (lf 66526963769431)) (lf 16577781943)) (node (node (lf 2617548835) (lf 100064484294710) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148527) (lf 9298122878036193493036) (lf 34638576148527) (lf 34638576148527)) (node (lf 139653010940118) (lf 7010609506107596963860) (lf 139653010940118) (lf 139653010940118)) (lf 3227913))) (node (node (node (lf 1351813) (lf 3490127) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 1117012563281772634) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 8265060181606887161914) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 8191246184813662093372) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 79174434898054) (lf 3539327) (lf 79174434898054) (lf 79174434898054)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 9298140915524447191126) (lf 5704933443) (lf 5704933443)) (lf 974899)) (node (node (lf 5972893717) (lf 1116987274648551468) (lf 5972893717) (lf 5972893717)) (node (lf 12416639157) (lf 123159932829786) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867454570648) (lf 936852083230507068) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136904835801273)) (node (node (lf 12148056227) (lf 102263507550266) (lf 12148056227) (lf 12148056227)) (node (lf 1564861) (lf 819750794927980590) (lf 1564861) (lf 1564861)) (node (lf 123710025179297) (lf 8560036930209727168534) (lf 123710025179297) (lf 123710025179297)) (lf 3293461))) (node (node (node (lf 598033) (lf 3277149) (lf 598033) (lf 598033)) (node (lf 26941189349415) (lf 1117019160351539302) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448781) (lf 1008918473160114252) (lf 5436448781) (lf 5436448781)) (node (lf 8389501005) (lf 8560289168072744091736) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 12214919222) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 136351656640566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 9372081016405773746266) (lf 5704818709) (lf 5704818709)) (lf 2007157)) (node (node (lf 50031738707987) (lf 95666572001326) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550600218) (lf 139654083887216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331803290) (lf 7674512145478718750734) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 14093884496544902529086)) (node (node (lf 127005338427555) (lf 112159246417996) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624729795) (lf 9298239972726016966702) (lf 13624729795) (lf 13624729795)) (node (lf 16443285669) (lf 7010591498306157215776) (lf 16443285669) (lf 16443285669)) (lf 3178789))) (node (node (node (lf 1384601) (lf 3457387) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 100067101294636) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 9371954907919625748556) (lf 44535523106831) (lf 44535523106831)) (lf 8523735143)) (node (node (lf 14161191059) (lf 15435874309) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 117661435084876) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 846759199962005526) (lf 135804250415303) (lf 135804250415303)) (lf 8121147479)) (node (node (lf 103364831690900) (lf 98961684070405) (lf 103364831690900) (lf 103364831690900)) (node (lf 12685107381) (lf 8264979109117012951084) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 8191327224318187470862) (lf 1826911) (lf 1826911)) (lf 16712081633)) (node (node (lf 7046897705) (lf 136348502523982) (lf 7046897705) (lf 7046897705)) (node (lf 56630687948871) (lf 1008905279020630068) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166769830) (lf 7674674287159932289060) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3408183)))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1035945571099918422) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 1080963973643927606) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579047833768) (lf 8191210149419573297200) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 123156980039726) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579089) (lf 1008926169741606996) (lf 132505178579089) (lf 132505178579089)) (lf 16175177905)) (node (node (lf 819738705199775878) (lf 94566926106668) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 15435874388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 1130525563401519142) (lf 66526426865689) (lf 66526426865689)) (lf 13872496543863466164312)) (node (node (lf 11476983971) (lf 1008906381015384118) (lf 11476983971) (lf 11476983971)) (node (lf 1432213954964668462) (lf 8486511174787770613804) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 6510338129) (lf 7674701299961603538964) (lf 6510338129) (lf 6510338129)) (lf 3178765))) (node (node (node (lf 188423) (lf 3424597) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1135026961187028999) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 1008908577555464250) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 8191291221909447508030) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 112159246352389) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 136351522422836) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 9298194958719975735382) (lf 6107586579) (lf 6107586579)) (lf 111830139851395718072385586)) (node (node (lf 84628054252200188107210772) (lf 1135001673158066220) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622839) (lf 138553095848026) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1044938474623098940) (lf 1794139) (lf 1794139)) (lf 1007707)) (node (node (lf 12148121765) (lf 963872583899070522) (lf 12148121765) (lf 12148121765)) (node (lf 1564833) (lf 8855355985369596788782) (lf 1564833) (lf 1564833)) (node (lf 123709622460577) (lf 7969840199041750106134) (lf 123709622460577) (lf 123709622460577)) (lf 3227927))) (node (node (node (lf 79791760605869320014184452) (lf 3490145) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 1144040758115811430) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 1035940071327039564) (lf 114912724082829) (lf 114912724082829)) (lf 16175177933)) (node (node (lf 14026940557) (lf 13691314252) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025301) (lf 12482887738) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775720983) (lf 138001326563388) (lf 52232775720983) (lf 52232775720983)) (lf 8389566549)) (node (node (lf 14698111123) (lf 1035923580867362862) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 6715398563727063498796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510305357) (lf 6493974567954688507918) (lf 6510305357) (lf 6510305357)) (lf 17114783967)) (node (node (lf 8486322021408760414342) (lf 1117004866834595916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 8264979113515059462196) (lf 1613893) (lf 1613893)) (node (lf 134155989450916) (lf 7674692299359418548256) (lf 134155989450916) (lf 134155989450916)) (lf 3309861))) (node (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 11543412780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364581849158054887438) (lf 131948912214094) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8523735087)) (node (node (lf 1220629) (lf 16107233392) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 131955086458956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 738678306463055904) (lf 118211661586583) (lf 118211661586583)) (lf 8523800631)) (node (node (lf 1318945) (lf 981883683739484212) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 8043699245025388494892) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001999) (lf 6936696429023057936404) (lf 53332690001999) (lf 53332690001999)) (lf 1144052860462170336)) (node (node (lf 15637749927) (lf 123154228576340) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768159698950) (lf 8265123228703135580212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 7674728330355460833316) (lf 66528037642343) (lf 66528037642343)) (lf 3309881))))) (node (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 131950455947348) (lf 15637815465) (lf 15637815465)) (node (lf 1035937878814244998) (lf 9298167918430513791028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145191) (lf 7010609516003201613862) (lf 16175145191) (lf 16175145191))) (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 136350985551916) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 1144031961552699470) (lf 62127843434573) (lf 62127843434573)) (lf 16040911023)) (node (node (lf 12147957909) (lf 16912449543) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 14362001486) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 891800693793931296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130791)) (node (node (lf 1297089471455625232) (lf 1144013270325116980) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548469) (lf 981879282807242796) (lf 1548469) (lf 1548469)) (node (lf 69825364451407) (lf 7674584206371291693076) (lf 69825364451407) (lf 69825364451407)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 1135024762902249558) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 9371927874227233570870) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 7674701319752812838968) (lf 892971) (lf 892971))) (node (node (lf 13758505101) (lf 3539325) (lf 13758505101) (lf 13758505101)) (node (lf 16174686381) (lf 139649654702126) (lf 16174686381) (lf 16174686381)) (node (lf 1080978823225868432) (lf 1080987063388209236) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16174948529)) (node (node (lf 1253401) (lf 981879285692973100) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 119861129461846) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509769) (lf 882806688678707256) (lf 123709622509769) (lf 123709622509769)) (lf 136905775456441)) (node (node (lf 88253503491431971867082756) (lf 1116992772072472630) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 9372080991117006307372) (lf 17114325175) (lf 17114325175)) (node (lf 6510288977) (lf 8191327227616722354196) (lf 6510288977) (lf 6510288977)) (lf 3244303))) (node (node (node (lf 1368199) (lf 3227993) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 1135030260326170720) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504387) (lf 9298140900131284402234) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 8191291225207982391364) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 11543814188) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 12214452278) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 8855446081551400173658) (lf 14698569875) (lf 14698569875)) (lf 2056439)) (node (node (lf 10805780629) (lf 819750798618968110) (lf 10805780629) (lf 10805780629)) (node (lf 9150418326558640242840) (lf 138553498501216) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909905947) (lf 1130525566220091472) (lf 52232909905947) (lf 52232909905947)) (lf 2056379)) (node (node (lf 88858040197222780681601030) (lf 1116994971095728186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1515681) (lf 1008901980485746734) (lf 1515681) (lf 1515681)) (node (lf 811075) (lf 7969930271034297679894) (lf 811075) (lf 811075)) (lf 3244315))) (node (node (node (lf 1187973) (lf 3211625) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 1144046255808168048) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 936861435992506508) (lf 8265105227498765598796) (lf 936861435992506508) (lf 936861435992506508)) (lf 16980484301)) (node (node (lf 1204243) (lf 14362386518) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 126456320278586) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 936826794463068174) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16712114357)) (node (node (lf 10805797013) (lf 1135002772669693998) (lf 10805797013) (lf 10805797013)) (node (lf 1548349) (lf 7896017206044386557996) (lf 1548349) (lf 1548349)) (node (lf 6510256205) (lf 8191102044336818536462) (lf 6510256205) (lf 6510256205)) (lf 17114800369)) (node (node (lf 3288670247) (lf 117656804573262) (lf 3288670247) (lf 3288670247)) (node (lf 13758931139) (lf 8265060178308352278580) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 8191246169420499304480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3244349) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 138547391594580) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 918834384776822838) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 8560145025396877279270) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688721) (lf 100067235512366) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 1144034160575987790) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992464)) (node (node (lf 10256632912558071889926) (lf 783720902088310828) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 100617327796375) (lf 16107044942) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 999887084851019808) (lf 1777753) (lf 1777753)) (lf 17114783959)) (node (node (lf 1319057) (lf 918834388467810358) (lf 1319057) (lf 1319057)) (node (lf 12685058221) (lf 1135001672419541036) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612375) (lf 7231952420594004721684) (lf 140202699612375) (lf 140202699612375)) (lf 3383707))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 1035947770123173978) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012101) (lf 9298239977124063477814) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 8191327247407931654200) (lf 811051) (lf 811051))) (node (node (lf 9961448974183116652550) (lf 3441023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 12080234548) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1135039055815114836) (lf 1728595) (lf 1728595)) (lf 958547)) (node (node (lf 5972893719) (lf 1035922481355735084) (lf 5972893719) (lf 5972893719)) (node (lf 94300641405253634983526424) (lf 136353804124246) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043033) (lf 855787289937690684) (lf 136903762043033) (lf 136903762043033)) (lf 136905641238713)) (node (node (lf 95119098552483) (lf 1144014369970962486) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551866543) (lf 8264952088618760306734) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738332016672) (lf 7969714098252183502870) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3178773))) (node (node (node (lf 335877) (lf 3359067) (lf 335877) (lf 335877)) (node (lf 8707709974640019669132) (lf 1144037459110920199) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448843) (lf 9298239979323086733370) (lf 5436448843) (lf 5436448843)) (node (lf 8389533805) (lf 8191327260602071187536) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 12080685108) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 123157516910646) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385285) (lf 9298239996915272777818) (lf 5973385285) (lf 5973385285)) (lf 2056371)) (node (node (lf 14563942553) (lf 95666437734446) (lf 14563942553) (lf 14563942553)) (node (lf 32439015923739) (lf 139653412798566) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 7674692288364302270476) (lf 122610245001371) (lf 122610245001371)) (lf 1139548161054703804)) (node (node (lf 100617059377319) (lf 1144016568994218042) (lf 100617059377319) (lf 100617059377319)) (node (lf 13356277955) (lf 9298140893534214635566) (lf 13356277955) (lf 13356277955)) (node (lf 16443580613) (lf 6789149504627947126816) (lf 16443580613) (lf 16443580613)) (lf 3244321))) (node (node (node (lf 1253521) (lf 3342697) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 1144052852877934716) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027648652) (lf 8486511192379956658252) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523751535)) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 139650460008506) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 936830092997951508) (lf 122610110881991) (lf 122610110881991)) (lf 2023543)) (node (node (lf 10805747853) (lf 819754097288069172) (lf 10805747853) (lf 10805747853)) (node (lf 68723570810925) (lf 9371756731943835041836) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567305452923551820) (lf 7674728318260832927758) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 2072825)) (node (node (lf 3825541157) (lf 131950321729614) (lf 3825541157) (lf 3825541157)) (node (lf 47834058006599) (lf 1135006070466002996) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 8191327234213792120864) (lf 128108608413863) (lf 128108608413863)) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 981902375437156438) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 981884780365332534) (lf 5436416069) (lf 5436416069)) (node (lf 16712016073) (lf 7231970450385677025328) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 11677630510) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 1144052852273938510) (lf 132505178579145) (lf 132505178579145)) (lf 16175194289)) (node (node (lf 10256777044238822162438) (lf 837764097616855084) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 14362001492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 1130525563267301412) (lf 66526426882073) (lf 66526426882073)) (lf 16577650871)) (node (node (lf 11208532131) (lf 100064618512438) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 8265123224305089069100) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943790294) (lf 7674692292762348781588) (lf 139652943790294) (lf 139652943790294)) (lf 3260681))) (node (node (node (lf 1613957) (lf 3244369) (lf 1613957) (lf 1613957)) (node (lf 90673421184014633310388236) (lf 1117012563415990362) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663051) (lf 8855355991966666555450) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 7969930291925018607676) (lf 1958125) (lf 1958125))) (node (node (lf 95667176464518) (lf 94567060045829) (lf 95667176464518) (lf 95667176464518)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 9371927891819419615318) (lf 5704933395) (lf 5704933395)) (lf 811091)) (node (node (lf 3825475609) (lf 1135001672419213317) (lf 3825475609) (lf 3825475609)) (node (lf 101717107974297) (lf 126458467762266) (lf 101717107974297) (lf 101717107974297)) (node (lf 1117012018962432152) (lf 972880880249536572) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 9187586568371679461560)) (node (node (lf 99517413531813) (lf 102263641767994) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 8264961095818015064110) (lf 1564857) (lf 1564857)) (node (lf 15101321425) (lf 6936804516513626652694) (lf 15101321425) (lf 15101321425)) (lf 3326229))) (node (node (node (lf 335897) (lf 3342685) (lf 335897) (lf 335897)) (node (lf 26941189349391) (lf 1117019160485757030) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167947789) (lf 1135019264605536332) (lf 5167947789) (lf 5167947789)) (lf 8389500973)) (node (node (lf 14026940559) (lf 12483338298) (lf 14026940559) (lf 14026940559)) (node (lf 93091568007182266614972436) (lf 138550679928886) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974708232082422267924) (lf 9298194964217533874272) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8389599349)) (node (node (lf 50031738707979) (lf 963865986829303854) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178115550791936065562) (lf 138555109113976) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 8191020979543525720078) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 14093884496544902398014)) (node (node (lf 127005875364007) (lf 1008918475643289676) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161600707) (lf 8264961099116549947444) (lf 14161600707) (lf 14161600707)) (node (lf 134156258181316) (lf 7674674284960909033504) (lf 134156258181316) (lf 134156258181316)) (lf 3195173))) (node (node (node (lf 1646745) (lf 3285391) (lf 1646745) (lf 1646745)) (node (lf 105015105904783) (lf 102266124582956) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232238784527) (lf 9372062994310682837068) (lf 52232238784527) (lf 52232238784527)) (lf 7449927759)) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 119860458373196) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1130525562327777302) (lf 119311441649815) (lf 119311441649815)) (lf 8121147447)) (node (node (lf 103364831690892) (lf 98964972666932) (lf 103364831690892) (lf 103364831690892)) (node (lf 12685107373) (lf 9371783753541599313964) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 8560289127390813863950) (lf 53332690034775) (lf 53332690034775)) (lf 2040049)) (node (node (lf 11342766245) (lf 139647037456462) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 1080962874132299828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108013067185733798) (lf 7010609514903689986084) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 1080981567373705302) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 8265105215404137693238) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 7969930285327948841008) (lf 909421) (lf 909421))) (node (node (lf 9887797121270329483268) (lf 3416479) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 126455514972206) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353737) (lf 1035947767908483156) (lf 132506252353737) (lf 132506252353737)) (lf 132507057660081)) (node (node (lf 963853893275631750) (lf 94563637493765) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651826838) (lf 16107044948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769369) (lf 846773493613166640) (lf 66526963769369) (lf 66526963769369)) (lf 13872496543863466164280)) (node (node (lf 12013887651) (lf 1008906381149601846) (lf 12013887651) (lf 12013887651)) (node (lf 12819325111) (lf 8855446056262632734764) (lf 12819325111) (lf 12819325111)) (node (lf 6510338081) (lf 7674728321559367811092) (lf 6510338081) (lf 6510338081)) (lf 3195149))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1135026961925505114) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214667) (lf 1080966172667183162) (lf 5302214667) (lf 5302214667)) (node (lf 2056431) (lf 8191327250706466537534) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 9060335621) (lf 2214731791) (lf 2214731791)) (node (lf 12550856883) (lf 138550545711156) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 9150666042126304673878) (lf 14698602707) (lf 14698602707)) (lf 2023669)) (node (node (lf 10268893333) (lf 1144008872278605868) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297257) (lf 139652607492186) (lf 136901614297257) (lf 136901614297257)) (node (lf 6376087635) (lf 936853182742134846) (lf 6376087635) (lf 6376087635)) (lf 1007675)) (node (node (lf 6641602578041397330052) (lf 981886982274367546) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548473) (lf 1116988373153202222) (lf 1548473) (lf 1548473)) (node (lf 15101272225) (lf 8191201127926667378710) (lf 15101272225) (lf 15101272225)) (lf 3277079))) (node (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 1144040758250029158) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1080976068271833164) (lf 112713566560397) (lf 112713566560397)) (lf 16175177901)) (node (node (lf 11879587985) (lf 1089614) (lf 11879587985) (lf 11879587985)) (node (lf 6936804533563976614036) (lf 12482936890) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 846753702403866636) (lf 48934106488855) (lf 48934106488855)) (lf 8389566517)) (node (node (lf 12550627467) (lf 1080959577006932014) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 783720898799976492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402715) (lf 7674566188674247294990) (lf 8389402715) (lf 8389402715)) (lf 17114718431)) (node (node (lf 8486322024707362447494) (lf 1135019265209892940) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 97926090784102505085681668) (lf 9371783757939645825076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134156257886372) (lf 7969840204539308245024) (lf 134156257886372) (lf 134156257886372)) (lf 3162407))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 119858310889516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 138546787287118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449731119)) (node (node (lf 10182836929063844724740) (lf 16644087928) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 136353133035596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 792721501991600160) (lf 122609976533143) (lf 122609976533143)) (lf 7986798679)) (node (node (lf 158331889188880) (lf 1035926879402246196) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685107381) (lf 8265060173910305767468) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 7674566191972782178324) (lf 69825498701911) (lf 69825498701911)) (lf 3162371)) (node (node (lf 11879653541) (lf 123154362794068) (lf 11879653541) (lf 11879653541)) (node (lf 118210990497987) (lf 8855419039062914973748) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642313) (lf 7969930278730879074340) (lf 66528037642313) (lf 66528037642313)) (lf 3326265))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 136348368306260) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 9371954894725486215220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 8560136018197622521894) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403029131) (lf 3539315) (lf 10403029131) (lf 10403029131)) (node (lf 26941189365777) (lf 138550008840236) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434569) (lf 1008926169741606990) (lf 62127843434569) (lf 62127843434569)) (lf 17114718383)) (node (node (lf 810731505810817156) (lf 16912539772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669479) (lf 14630469710) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 936836690067718176) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130775)) (node (node (lf 1297089471455625232) (lf 1144013270459334708) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091061) (lf 1008900880974118956) (lf 16980091061) (lf 16980091061)) (node (lf 69825364418639) (lf 6936768486617095995412) (lf 69825364418639) (lf 69825364418639)) (lf 3326211))) (node (node (node (lf 106501) (lf 3211591) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 1144031962157006934) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 8486511180285328752694) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 7969876246530466807864) (lf 909411) (lf 909411))) (node (node (lf 13758734477) (lf 3359103) (lf 13758734477) (lf 13758734477)) (node (lf 16174686377) (lf 100067638165556) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898653840) (lf 1135030259721961556) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8892402629997261095088)) (node (node (lf 1677910037) (lf 981879285827190828) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136281) (lf 123159664394326) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930391) (lf 936849884207251512) (lf 136904298930391) (lf 136904298930391)) (lf 136905775325369)) (node (node (lf 10773096719422698307588) (lf 1135007170581987382) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114325167) (lf 6715425586424339398702) (lf 17114325167) (lf 17114325167)) (node (lf 6510288929) (lf 6125039690877872898070) (lf 6510288929) (lf 6510288929)) (lf 3260687))) (node (node (node (lf 1630343) (lf 3277145) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 1135030260460388448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504331) (lf 8486511182484352008250) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 8191291226307494019142) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 11543830572) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 12214501430) (lf 1482805) (lf 1482805)) (node (lf 981902380672499858) (lf 9298167939321234718810) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023635)) (node (node (lf 12416393365) (lf 819750798753185838) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1130525566756962392) (lf 50033349713947) (lf 50033349713947)) (lf 2072701)) (node (node (lf 88859811084653856798556166) (lf 1135009369605242938) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1450145) (lf 1080959575597416494) (lf 1450145) (lf 1450145)) (node (lf 811043) (lf 8191291199919214952470) (lf 811043) (lf 811043)) (lf 3277083))) (node (node (node (lf 1253509) (lf 3228009) (lf 1253509) (lf 1253509)) (node (lf 97318524510375) (lf 1135043454599921784) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 8265123241897275113548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906480301)) (node (node (lf 1543675923) (lf 14362402902) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 131953878499386) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110882003) (lf 1130525561790906382) (lf 122610110882003) (lf 122610110882003)) (lf 2072821)) (node (node (lf 10805797005) (lf 1144009971790233646) (lf 10805797005) (lf 10805797005)) (node (lf 33539064504365) (lf 8043591158634331406380) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389402709) (lf 8191147080333092323342) (lf 8389402709) (lf 8389402709)) (lf 2089209)) (node (node (lf 3825541159) (lf 119855827861582) (lf 3825541159) (lf 3825541159)) (node (lf 13758963909) (lf 9298077846437966217268) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 7969930276531855818784) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 138547525812308) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 8265060179407863906358) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 7969930279830390702118) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 102266258800686) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 1144037459110920270) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13577312605488510992432)) (node (node (lf 10256777027746147745798) (lf 810742499852582956) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015642742935) (lf 16643981390) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1130525562998865952) (lf 53332287348821) (lf 53332287348821)) (lf 17114783927)) (node (node (lf 15100813457) (lf 918834388602028086) (lf 15100813457) (lf 15100813457)) (node (lf 16980091061) (lf 8043744281021662281772) (lf 16980091061) (lf 16980091061)) (node (lf 123160269373654) (lf 7674674278363839266836) (lf 123160269373654) (lf 123160269373654)) (lf 3178761))) (node (node (node (lf 1155205) (lf 3457357) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 1080983766262743130) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 9372026953419035902006) (lf 14564335817) (lf 14564335817)) (node (lf 1007659) (lf 7969849227131725791292) (lf 1007659) (lf 1007659))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 12080283700) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1144046255204073556) (lf 5839167571) (lf 5839167571)) (lf 958515)) (node (node (lf 2214797333) (lf 1080958477495304236) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 138552827412566) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454570696) (lf 882808887701962812) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16712016089)) (node (node (lf 99517413499043) (lf 918836587491065914) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551833775) (lf 8855247898978539700270) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025179345) (lf 6936723451720333836310) (lf 123710025179345) (lf 123710025179345)) (lf 3195157))) (node (node (node (lf 204817) (lf 3391835) (lf 204817) (lf 204817)) (node (lf 8707709976289488437388) (lf 1144037459715145824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448837) (lf 9372026955618059157562) (lf 5436448837) (lf 5436448837)) (node (lf 7584194637) (lf 8560262142076933308496) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 12080701492) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 126456051843126) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385237) (lf 9372026973210245202010) (lf 5973385237) (lf 5973385237)) (lf 1728691)) (node (node (lf 14564139161) (lf 95666571952174) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 136355548954736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868874) (lf 7969840193544191967244) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2089087)) (node (node (lf 127005338443943) (lf 112159246368844) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624713411) (lf 9298167915131978907694) (lf 13624713411) (lf 13624713411)) (node (lf 16443580581) (lf 7010510433512864399392) (lf 16443580581) (lf 16443580581)) (lf 3277089))) (node (node (node (lf 1384593) (lf 3359083) (lf 1384593) (lf 1384593)) (node (lf 131403519221927) (lf 95669054717996) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523139655) (lf 8855446073854818779212) (lf 44535523139655) (lf 44535523139655)) (lf 7584211023)) (node (node (lf 10403094675) (lf 15033475168) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 13690847308) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653084887) (lf 1130525562193559572) (lf 135804653084887) (lf 135804653084887)) (lf 8523817079)) (node (node (lf 846764701211852940) (lf 837768495663366196) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1423171021246464044) (lf 8264961094718503436332) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1567320846489043028) (lf 8191237152325639897102) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 2072817)) (node (node (lf 3825606697) (lf 131950455947342) (lf 3825606697) (lf 3825606697)) (node (lf 56630151028807) (lf 963869282075836468) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365787996358) (lf 8560262115688654241824) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 981902375571374166) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 1008906378532208694) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 7674692308155511570480) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524526737) (lf 117659421818926) (lf 97318524526737) (lf 97318524526737)) (node (lf 132506252353741) (lf 1080981565829988436) (lf 132506252353741) (lf 132506252353741)) (lf 132507191877809)) (node (node (lf 118209782161559) (lf 918828890909671468) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 14630469716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 846767996055027750) (lf 66526963769429) (lf 66526963769429)) (lf 2039929)) (node (node (lf 11476967587) (lf 963870384741597238) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 9298140892434703007788) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 7969840197942238478356) (lf 1843297) (lf 1843297)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1135026961187028997) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 9371864826031473524794) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 8191291220809935880252) (lf 2056429) (lf 2056429))) (node (node (lf 95667109314694) (lf 98965106622469) (lf 95667109314694) (lf 95667109314694)) (node (lf 12550840499) (lf 126455917625396) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 8486511197877514797142) (lf 6107619411) (lf 6107619411)) (lf 811059)) (node (node (lf 5972959257) (lf 1135001673023848492) (lf 5972959257) (lf 5972959257)) (node (lf 136901614297269) (lf 131956025983066) (lf 136901614297269) (lf 136901614297269)) (node (lf 9150593986187843141784) (lf 999902478013808700) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1024123)) (node (node (lf 11611218085) (lf 963872583764852794) (lf 11611218085) (lf 11611218085)) (node (lf 12819243169) (lf 9371765740242601426990) (lf 12819243169) (lf 12819243169)) (node (lf 15101321377) (lf 7674674279463350894614) (lf 15101321377) (lf 15101321377)) (lf 3162391))) (node (node (node (lf 598041) (lf 3318163) (lf 598041) (lf 598041)) (node (lf 34637904994343) (lf 1135033558861054054) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827885064449117683724) (lf 981896874993287244) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315497005)) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 139650191573046) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 9372081019704308629600) (lf 1761367) (lf 1761367)) (lf 8121131093)) (node (node (lf 1270064574753816586) (lf 981880385204600878) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178124557991190806554) (lf 139654620758136) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 7969669057857863204878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093884496544365527102)) (node (node (lf 6715398561535624495238) (lf 1080976069681348684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14161633475) (lf 9371765743541136310324) (lf 14161633475) (lf 14161633475)) (node (lf 134156258181284) (lf 7969822190140798730272) (lf 134156258181284) (lf 134156258181284)) (lf 3227941))) (node (node (node (lf 1646761) (lf 3375473) (lf 1646761) (lf 1646761)) (node (lf 131404458745999) (lf 112161729380396) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104501263) (lf 9372081008709192351820) (lf 52232104501263) (lf 52232104501263)) (lf 7449927727)) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 123158993305676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 846761398985261082) (lf 135804250415255) (lf 135804250415255)) (lf 8523800679)) (node (node (lf 103364428988556) (lf 98961684070407) (lf 103364428988556) (lf 103364428988556)) (node (lf 1548475) (lf 918828887621337132) (lf 1548475) (lf 1548475)) (node (lf 53332690034767) (lf 6051252713483388846100) (lf 53332690034767) (lf 53332690034767)) (lf 2040033)) (node (node (lf 11879653543) (lf 117656670355540) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 1116991671688134708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 7674692301558441803812) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227961)))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1117010363385823237) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 9150548930943806783542) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 7010609525898806263864) (lf 893027) (lf 893027))) (node (node (lf 13758472331) (lf 3441021) (lf 13758472331) (lf 13758472331)) (node (lf 16174686383) (lf 131953073193006) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 1080983764853276756) (lf 132506252353681) (lf 132506252353681)) (lf 16175145169)) (node (node (lf 7896026202252887867526) (lf 94566926155820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 16643981396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103971162662587912732344344) (lf 972874283179769904) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 13872496543863466033208)) (node (node (lf 801734203301724323) (lf 1035927978779656246) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819325103) (lf 9298167914032467279916) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 8191246162823429537812) (lf 53332690018385) (lf 53332690018385)) (lf 3244301))) (node (node (node (lf 581639) (lf 3473751) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 1144034161046044762) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 8265105217603160948794) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 8560289153779092930622) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 117656804573189) (lf 3288473615) (lf 3288473615)) (node (lf 12282388643) (lf 139650057355316) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 9298239994716249522262) (lf 14430134467) (lf 14430134467)) (lf 2056437)) (node (node (lf 10805780631) (lf 1144008872412823596) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 126458870415456) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 972881979761164350) (lf 6376087579) (lf 6376087579)) (lf 2072827)) (node (node (lf 1368103) (lf 1008908580038639674) (lf 1368103) (lf 1368103)) (node (lf 1548465) (lf 1135002771931119662) (lf 1548465) (lf 1548465)) (node (lf 15101206689) (lf 7674701301061115166742) (lf 15101206689) (lf 15101206689)) (lf 3293463))) (node (node (node (lf 1253511) (lf 3424615) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1135039056419192944) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 1135019264605585484) (lf 114912724033677) (lf 114912724033677)) (lf 2072813)) (node (node (lf 14027071633) (lf 1105998) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759972) (lf 117660227125306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 855760901658624012) (lf 52232641372183) (lf 52232641372183)) (lf 7852433461)) (node (node (lf 14698111115) (lf 1116988374025961518) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 8264925065921484406828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107603021) (lf 8191075022739054264334) (lf 6107603021) (lf 6107603021)) (lf 17114587327)) (node (node (lf 8486322024707295297670) (lf 1135019265344110668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953832472922519257092) (lf 918833285667848244) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 8191201133424225517600) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 1812045835) (lf 3482023) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 123156845821996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929432590) (lf 981902372551442510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194343)) (node (node (lf 10182981044251920580612) (lf 16644104312) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 138552156323916) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 828750299010629664) (lf 135804653068439) (lf 135804653068439)) (lf 7986798647)) (node (node (lf 1297089471455625232) (lf 1080962875541815348) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107373) (lf 9298077842039919706156) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701903) (lf 7969714097152671875092) (lf 69825498701903) (lf 69825498701903)) (lf 3195139)) (node (node (lf 12416524453) (lf 126452763508820) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 9298140896832749518900) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 8191147093527231856678) (lf 66528037642281) (lf 66528037642281)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p25981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df63be80069eef02c404780910c913dd620383d50da13dce11282230da222c625f84c1004511261eb84490032131a419c6730bc911f639c867908fa1d6445888329ee303547b64f6f87a610127b6c091016509a61348267062d3dae020804504f9311639d873d18893da65888587165d3d9e02385029b3f109421583d89aab368c6aa84731b3d3d960218045063d3d8e1a182dc8f1b1cdc3c64f5f922224341c989149e7f170c33b86ff1ebd24ae4958911121a24542e186770dfe070c1078f3e9ec3083c7adc3971eb53d7e0e185e49ebb0a941274f5b8cf61d4e39b87529eb326bc2b589b28e971cdc3a54f57854a086412447e990fe1fa2761c02f006a125c2364e6d841e39b23a9c74b1d861d4a418c87f10613d562c187508fff00c401781788f1b1e343ff4f53837e09ea647c6e5191d3d4639e820f07260d3a7a3c03100663d1a7a7c03100660adc1be82e49e9b00bc0198299042a09227a3c343070a0b7279fc5e51e7e0d3a742ce850d75323e0188033056a3d1a04ec05b191e02727a5c67f0be13d2615e83169e8f0cec1714f338ce6178a3c9c8890f26016a797cf3300b527060a08078908321043dbc8950f6d220e44e88830d7525f64e0836912f932c60bf8f2f0f752dd642187af912e1eba5b9c36916e52db65b6836916e9148e20b8522991f3cf43c84c8d8f9a061a62cc55d18b1319e64d856b18cd31662b1856118b13216073810e8aeb32342ba85770af23212646cc8d191e160465c4c8d8b0616146404c87990e161c6584c7f996a15ec6464c718afa15fc63f4c6998d23d1c638855f194d3d1e2ac855b18bd31a66638c690aca328275bc14302351e7675b879c893f127c03c4f458b0a2fb23fac8910fe9221644888850d75211644488449e871f243d0c8950f413d060bf88451e5f22243e64c959e5e334c64a858119813cfe43088049e7b225c3ce4f2f9e7a160c7974f3d9966161c6454f3b829a037403c490f86d60da44874f3981be01e279bc03b0f72043a3cac05b0f2a211a799cf330f253cd64228f33911220d23ebc8890fad3cc60a780789e5f16146414f2d85520a9c03c4f2b85323ca6340827e9e4f04ac09c84e29e4b12f41ea84029e271d0c2a985510c7e3c4a791c5550c923c8626284c304363c7e10b80229e3b0b141618ee69e371cf41ca878a907b224441e4f1981c201e2403c817100d3b2614a827a90c321fc43048a78e7a0e547644753914e1ffc39c87530d660d3a78bce8311313c56347828504f53c4e36387609e230ddc0b08ef89d9f170c7674f0f86ee3be2786c6f70ce61d42785c3f30bc53c2606980b29e0f13f418f4f05885a01e2781c7451cba0d8472f82c3058a3baa780c7cf1dff1e5402d4e5d8e8a191c11182251cb93bf63e687f791121fda766c2bd1d991fee42b87fa90e719b43a8463390e618ca774c7450d9e0b0c1628ee90aad2fde3a281610aa6154432386cf06c5226e36d8bf68f131e2444d4efb890a1a423c6c78d11321d2a77cc745043e0e7c1af4ef79dce192242dc66710b53bd610c837f10b7029c12547578e721d5a3c5c6fb0ea914ce3c5885a8a5f03d409145098a5e01d429945038a121b1c2814ef38cf61ce437d83990ea53bc639c86f70ce61d4a2f3c5c30bcd3bbe0fd81f50bad21be3c6886f0c653bb644e884e9dd7111c774c44500453b9e221843f00453b9642f88ac9dc71be42c38750905f21fc4174ee19cc221da76fc6671d393b763368edb8e721d4a76cc6e70cbe175a76bc6631d393b5624082890d213b4e76188a690bf224442f4ed184160a2412f4ecf87e6179a760c7591d82097a766c6410c7a0e741ad4ecb814e0932764c2b3069d3b1e31286310d22095423e4ec5841e0acc1ab47518e721d42426c84d1d8722a444c47ed90fe1fb2760c7ed10fe22ba75fc1d70d0a076a75ec0ed020d3aee384833b0e691e5643a87948bd70b0436880f906310b9e1e6840484df01142f5826f03b10b7616e86c305cd3ae63d78eb7912e1f2a75ac4bd0aa103c607980f10da13ace15b835a9d63046c38a811c9d5f0ad418c4e598e263962756c42309493aae36486cf0a013aa6018814700f13a3e2f684271d1d3a9e0ca81bd1d4b1bac1704e9f808e3a7a751c36b10013a8674e86490e86058a74fc3d308053a763a282190c913a6e0a784331d313a2e10a8e8a9d1f01147474e99808a07e403c4e9783de0caa74ac54d0c913a4e10a86671d2311043244e8f83b600842034e8d884612a2745c68504f93a26023842700f105a60b2816905c91f5644b87d4904b22544124493892601e2743c43100f13a16442889110053a0e45487fe9d031ce415986fb06ae39cc3a944a789ba11e2250c4a100e2129a72dce5b0aad39fe3a2821906ea0d7a73ec2b705c939ee3dd88890f4939e638a86d09cef1d0c22085549ceb0d0c17048599cc22162737c3e5004539ae36e865506da1d2a400c7391cde1e3444c8e6b10021e2445587550eae1aa430e874a9cd70d443578e6a9ce722ac738c89d100139be39c87ff114e0d4435987549cdb0ac41a74e6b86a618943a54e698e8a0ddc1ad4e67885a186a732c3230e3d21c631988ab113a21c2731c2b306a9398645488a691631e2c4584e5f8aaa1b3c1b04e5d8aaa396e26184c50045396634281d50bed395e38787609cab15ec21b83f308f1) (q (ReplayFast.packedGroup 6 0x404c47ad81ce03fc3d687b7110d41360d4904b839241263cc87d2a08f1f6c3d9504585e6064c0e444078c0e101a821c3cd07d1410634f84a88f8b03ac0ab810f0f761f1281fc085019e02ca35bc6b10d6e40f676d903b9ce60d3a81cc709062d3c1601a8f049987330c651855d1939330e2b38561198540de25e8504907320e4446503590aa1c72819ce391c6a168c6ee50318f2e222a817c0eb021940b626780fea057195436d874a880f1084203502990aa22b2813c035005e119a655c2bd195540961f5847ea04704fc09050218fe20b4a80fc2bd063132f615e839d06b932ae1d4821f06c5325e6558c970a2e32f2655c5130a1e32aa80ec1d5063d406e07a811ca0330abc17c4e558cf6395280bc2bd073a0d6a80ac2af1109404e1999011856a3a92444c3691111403e1ba8fc0a01b0dc44058784a0171bc44425009857e0762803c2150495401610a827ea0071bac36850018d0e0eb43b04fff83760b927fec37d1fd13fee15b8f731d653fe63308ff78dd617527e7c6871f9d3fd61cf8fe69fe714442714ff1827a046a7f7c1bb0bad3b967728f3e9fdb1c442f84feb8b861bfc4424fe9856e0d727f3c21f1f6d3f9642a871e9fc7029c3338215052a092a7f0c6d50db632aa7efc79711313c06780817c9ceb01dc03985388dcb1b9473a4fdd8c8e092a7edc2b306a13f660a1812083bb07e40ee4fd786b219227eac6270ea13f4e15b82e09efb3df43b04f8386fe3e0a7e8c13f02353f3e1d387609f3312bc7cc4fcd8376198c2ee4fcb80da14e27dec3a11f793f260b08f029f8f11047d74fc582c239da7e1c20d05620d527e0c21906b53cbe15b86d089233cbc2484fbf811e02da7dec2191f6d3eee0d782469f7311042a74fb786e63aca7dac3d107d13ece2fc85ee9f630e7c7bd4faf8cce029c2344fad8dbe22127d5c5f907d617ba7d2ceef1f4a075a7d4ced30e9506660cc81bc9f4f05841bb8f029f4b06542eb4fa3879a100a7d0c74b1e2e0d427cfc0a500f13e760fd81d69f3703d47584f998a2213827cbc8971f2b1c6c7c9c85d11153e4633083e70ba93e3e44188aa9ebf197c7af4f8d811a02c27c5c78911193e2607a8f878282046a7c2c14f0a713e0e10c83609f03081c30d4f7f86fa0d827bec64106bd3dee10f835a8fdf023405b42938f221fbc1494f7983e6079c4194f778efe1e8a7afc6e70ba93d7604680b2853b0a7414d80789eaf0ac41ab488f8906223a799c2a3054201e2791c0f502353c2e36b85170e353b4628185010982046a765c5891d8f12f42a74ec58a261c6a760c20f06ad3a9e102861a9d03034c05a4407879a101a736c77d0f0d398e288871a92573d7c495409d804e027272fc7431e45396e33e8ec69cab1ce47604c8580823dda454c7431cb522760198ea6912f1bf478548958e8a397a448c3951d01223e33a8e549067170c41948898e7a39b2443c03b190922062e18f3290ff19747ae487d8cba3d5a43ac6711da121b63338eca90d70e4c762478b8e721e2a1a9c73d06a503f601480fc8bc7170c2f141ab805606aa0d3c02b034d06a601581a8834b00ac0d243e3805a0f8a1efc02d07bd0f7601683dc87c300b41f0409b804e026a04bc027012d02660138098822300ec088410f8076043a08ac03b0229044e01d8112821b00ec08640ad807202b2057c039015d071e01e81c6839300f40e441c5807a07120e5c03d03950406014810081ff00a407f48698e7a398a1fbc03f07ed0fe601f83f887eb00fc1fa43fb807e0fea3aac7390ea917962e185e49073227441c479791521e5a42ec8a910b91e0e43a8782903f21d440f47e390ea1f8a3ecc8750fb1219e43a88688f4f21d43d3482990ea20a23c0c8890f0120764448866902f222440e47e191121f823ddc8890f751fae40b87ea8c6721fc319485790fe21f242ac891111d1fc644887f09077224441d4815902a2152411c8151045212e40a886c906f2054425482d902a20da40dc8151059203e42b886a9017215c40747ef90ae1fba3f2c8570fc91f6e42b87da8eff225c3bf47dd912e206a3e1c89710151df644a877c8f3322543ee46bb910e1aea3cbc8810d7504ee3e1813a80b71e6402d47918f2e016a3c7c79100b51e1e3c7805a800f1e1c00347838f06001a3c2c785000d1e063c080068eff1dfc003484f915622744278548869f1cf41a743578e7a0d5a1a8c73d06a10d5639e83548eb31ce43ac45498e7615227b7c0471edd3db60208f6c9d6f010c75b4f0980823c2277ac6671de93b0e32d8ec29e4b011c7924f2b842a3caa758c0431d6109be0fb826e9d7f011475f4ebd80623af2173c04705cd14be021852e9dc719e47714eb58e863ad2759c7451d653a3e0fd8e8e83af01140eb41d9808a07620edc04503b5077e02281de880f011c2034405808e1012201c0470805102602384088ec31d043b04e578e82395a0eec04503b9154e3a185528aa31d0c2a843638e8a0d8a2abc7430aad153e3a1854e8aab1d0c2aa40b7808202da08ec0430239047e021811e8247010c09141218086048205ac041016902c602080b08167010405940a9805e02a2083c031020d046e021811a837b00cc0de43e9806a0fa21adc74506b50d763a2835c86bf1d141af43618e8a0d82735c7371cd51d3639f874c9ee301047b84c458e6e31127a6c65d1e99) (ReplayFast.packedGroup 6 0x430e15a83332185471638985f6a38710cc29c4f079cb207547834ca39e7e328a798c2031e61470634285f2a37f07f40de44f789ee047a1eec5a507b945ce8b983e8a37b106c0668786a37710bc29a51b98cca1d328dbc7110be93fde7fb81bca36b064c0d351b38dc6175a8d8c0d51eb946be2938502a05b03a4099902ca35b07cc09c87929d73134c75c51ab8e0e142a8bcc0db22f13a1e1028e86a353112c8af51a781be12aa8d2c45f22bd43d615c80229e73196c3244f2f827e3ce21eec415099a113c87a83dc990b1d14797426b84d6034c64251a388461012140cb311626160459e42798502190413c42638ce2098a8d0c5c30cd621ba8cfc60720c5440632f9100a3171c248c5519d91661d5a7edc8ab1ce23f6a8cdc5530aaa12f42c951998d0e0e9c10f83c704fd465e15e839d201d3dee15e8f7a90b321cc42c85aca32b03447ae5193897a16342a75191853e3ca28c7c3331d5d463637e85111f2d462e19d8318a313193484651878daa437a049c0a10436024a8c2c20f112135ce6b98e4d08e6392288ac0e72229460e20a83cb08e2452a82ec12720b94606758912d0da145fe27e811ca2fb211c290517b8cb2175a8bcc45f0151442e8858602a2ef114c8bac07d017602628b9c6610bad08f611e864887eb11c41fa5171884a01e289fc129227d45be40d805aa2db1a2425043318e521c84842424f8f661fec1984245848a18ec127516ba0e60fe28b4c14d18d143d687a851e83b717b40ed51678bda109c202516588c609ca201c42308051cce0a78733086614d28b1c42708054586009800b08523ce2801c2b52005457e1e6842107d1457622f84a2a2b710ac298515980fe02621fac40f07e9455e0948cb1021d45561038078a22b049c8289114a2a701f405d80aea2a3421408e4efd82fa3bf4197514f884a100a8a6c7cb030d452e26f83f4a29303b408e4e8984023a228a3c90b121201e28a2c42f0b7614da8a1c009002201e28a0c455013144fe01d8f0085b710bc276840285af041c16b82db0da1022e0979054811302240458648a27b11d405750f383ea43ca89dc06f00ee02a400d83e8813701f4228809aa273050c80d4c69805e035c03c4c678daa1d2a139c27318d2319c2b3856918ad09ce62c8c6884d709ac139864888b7036c22d808b015144de07482cd01f944d6117809a9e83133c7a051338f2244c63fd832aa25f04a40758cb102192dd60748133099e03fc5ba851ea25b13e407c811ca25703d475b512983c6064c0d447ad824e1eb2893c0c9219d449625484a32247196c2355121811e09ac0584eb982fe3ae407f4fa388423e8a743c0e11d0d447e01684171dfd447604080aca237030c04e5119859604c407e5117824e4456073810ca227033c8875111806600bc126409780fe025a887c0850161210608788410a3d4436094810ea217203c3c8510981b6128a883c587161144164568ef0990f1d3c2ba8c868d4710c4351910381c212a2880c6e70e9943fe0af815b004543f633686ef1db53fbe3758fee8f2b1e5428f50fb8f221fec74b50f9828613d487bc4250a6943d640f88469d7b04f475e50f3832a06f2878c1f7040a17d2877c2c304460d6a7cec5f71f3a17ba876c5dd04021752875c66107ca1772874c66704991a7635283c88d2f1a7434b8648a1cf11042a94ee98d9e3ba2454c6470446089445450e5896e1522871c6fb1db5423e847888aa1c31c2418c50df9f521d4244bc5c3112d437609f811c9cbb1b3c2a58e5d06c51c0615787010f2d436e2f1871b07d6143428050d98b1a1d8286bd0b90d193e5e33785c30bf63e5a86ac1410241434e45088570d193ba62ab84471dd1434625e85009eab1be47aa50cf8f263232866c6630495432e21b8478a19312042fc868ca18f22b442a871aa18b201c4598edaa1871bac0dd838305bd43062c48eb4a17f16247dc50bd857603c417250bb9db618a41a744cb8fe2215444282d309961c7a85cc85510f542de38885eea16b0af41ad434d8c5a0d3444150b3a0523b6a858c2af0f2d42be3038734a15b0fcc7718587115e20c423c50ab8e821c3c854c2b50da1429e33690a58c9e123434650a3841a0d3a850c5f9050a1a3a84fc19503ad427636482dea13706ec3318246a06b40d445650998d1a169438d50978576040c1705095849e092c0d7821b0045424e3638734a1231c2419b8eaea11f39843a8508d8dba0da43a5508b9dc21d42844c161210f12f473b4fef8cc63fba7fdc7451ff52e168439089170a15745c650898ab2159c5cb5087970e2e542b08b9e8e5703dc07c87238e561c8c36841a5859a0692842c0f901ee1b423d5c81b0f55420e10e81d321031a1413d505b8286416a236c6350c7e119a232c46d0c72119283fc0fd20fb0cac3fd87b2a0f7009c06387868bd317a420250798c76191c2344f419e82147a83bc2d9020d41d637585dca0e7206c3e0505f8d061d823e9d05f0fa541c607084aaa0df036c2544005821a00140e2506ba0d603fa836c6350c7e11a2835c8230f6941a60a68536a0cf01dc03784a8a0cb1ccc30d50638e261a140ea85f0a0c318e432382468dd30cfc1e4431d8dd21d3218ac31d0d920c5282fc799038d417607380fea0b713d408e50598b7214e282bc30905fe1b4282ac0e901fd414e3058f04a0a31ee43d780fea09f))) (q (ReplayFast.packedGroup 6 0x12f42c68556a56b05841b092b38c8e1552958c03300620b9286cc70d21b14abe33d849ea55b496444f45e78386179a35dc7390d754aae33d8edaa24b44942aa52a983ea0762883d107164d4a9e336864d093d42ee40190ba8d771adc35d8885100e42ee45690ba8d6f18b435b52a596664a8e2b08b44a5432d1c599858516114a7e62185611895476634091d8a53b10ac29c529b8d82142a94cc0a702e93ff61f5928c988f05847fe4c3f8882464a61dcc3f18763ba46234e938e821a1c74952978c0a1a9a94acb6f133a266c78f5293871a4a4a923c4411cee449626184c5248e1922813c06b006a00bc0329125204d4a4e14c821510b53a761c682191d3a21b40d78f1ca52305440b94c039dd2300a7ced1f91f394a3e917846aa1631bd48584335856a041419a82e0a51b1a0c2f750318de640c47315243a486043a79bc77f024e3cda911c03500661772900d20124454a2e3868500a513131473b5287892e3f1a942c4af1fe54a0e2208468a4ff49fc44f528182c2087c7bf527f90aa47f293ec5c30cea10ec319527b8c0a418a805c5c320153dce38a8f72a4f315ac2b08c6a9dd71b4415c8eeaa4ef43d436852758c2a0fa2939c105229149c636d873724df12bc6c8526d8902170271fc68b1c7d40de2938707206d067e15f819f03a2065c31f8f08a4d7074c8f54171805e00c40b85269883a433a933c6e323dd424e36090929eff0adc7bf5265883a1e4a931c5f907b61752930c6c30d921cd292fc4370c65497623885e2a4b717e483147e3808a011c2fb41c5838a1f8c3de52138cd6484a92cc6f5055e132a92bc1950635179633585fb0de2179292ac16121813d0e7a1817ea4a719842ea525181d203f241ac835102e0f7a927c5fb0de21c72926c6610bb142d61d590b4a49719bc3474d918b863642924c7e50f09491e110821d00454916223844521ea008c0d782dea0f3029c83c885aa4871e0c3de5241913a0b7291fc4bd0da148f616080229cc71b5c731523b8e2617d28fec6d723f948e633792389073075418b4665a0ea0f6c41c431d8cca0c7241cc6d70bae0b8c2fc80fb1071398e3798e62907320e426a5239890a1a326c8c6fd110906d60538d91036948de3ed8784a46b17e47f7523381de041a265c6d7099548c621583e89b230e340c58105242d36366c88d8c836b199c320906d21d244440da8492a45f18e4323824ca45b00cc0178244a4571a1c1d78e56a45306fc2f85223a0ea488c2eb522787a2488a7f9c6f31fe5481687a9204a44b3dbc7f79223885a0fa2910c01f02c53ffe3758ffea43f09140b582dc9d23196c74850158dea405290ec7111e95486e06c80a8a43305ac12646578cae18ca713c16b05b209126c8c4cf09a6389a6c6cd8d099a364290bc0a702f13bee3378efaa42b070c7c952138bf61a3a908c21f06bd483e2a885530d9e191c1b04e6f8dd639ba906c5350b81482e5a58ad503862a8a904c45d08c21922903c6710d1d48160d982dea4071c142f84e6f8cc2175473785d6a40306cc0114f7b87523dea8ffc3cf07d120b602d882d091d47f637985110e3d442e20e910aa3f7052408351f9808e100401151f783f207628fac48108c9217642e8876a3e7050c08e508183aa420280ec713203920e641c871a87af0f5c2634f0984f63c241414eab9d563adc28550eda1da186c2ea4eef9dde076285ad0b50c82395a7c9c6f10cd617ec2f28f930e3947c639d84b11105399e2eb8e670bb93ba636b918c915322a477483629cdf06cc73751ef8bba43b40de509d8d7a42727ddc2171f7547b60ea90bf063e0c5c00f8141023947ae342827b214217c28f4c5f90d1d067e10e81d1033d3c968318e59084e3c9474f85549dd71b3c15d8eeb0aad479e8f290ff0aa2154c26284470045479626184450a9d478e22080a70cce11aa1eac02107aa473a24cc2b71f05124e24c8492a3c3111422390ff0046477e0818172a3bb0b74830824502d615528edd03521f93c56342906303aa17e478a51cb913218a48e551d9842a197432450bf9cb2458c8314fa9897a42fa3f5c7eb1149127e7d48eda893b127424f51d7a11a3c5c44450a385620d9c85151d58f061f1c0ab4bc7852a0a945e351d386461bd438e4fd78e8a3f5a438c73910e1473632691cc9d7304bc75c42d7828e0b5a83fc13120fd3e5e37e8f969ee71d147b94f75808e3dd2862c6fb218947261c691c8a35b107c8d6515781d6455a8c3c6ef230d42b6094817e8c5f19e4856434d8c5e0d32821c42920851ade31386b6913b07d444e51d1856647428e7c683239d438e33690e29e5f010c7975137826244da89ac0c5226944f6060913c8137030404d5065825e03fa0d2c1ed034913de1039064871f050c27b431d871e0c728a2c14d2289024e2218092a24304f48a441db83f6076a83bc14720ed17a621385e8912f19d444b4f798dee3de27f1c3891fc520ce37b8832910f049c44348818dee2202435c73d10d5427e0fa909ea0bf034c8904fcd8e16417a7b7c6eb1f99108e2118f6e85cf108417350c5872a431445351d1841a0e541a751cf8e163e72438c5c310e23bc287ac2bb21e93c767738f1d02b20d828e6cfa921c53c7e05384411cbe11ac324815b02be0f9478f51cb9d060d3a8e4c6eb037621b4875821b042e008c15d810305c9471e30e86252079) (q (ReplayFast.packedGroup 6 0x2f4414f823905274b3c2b58ba11fc631ca11cc6890a2212bc1ca8a4d14920e4c15986f50e7a1b5c450889f0fd220f442a888523fa398c316861f1a3e0bc41938325064617e42728c071fde196420986eb17420a4c2eb836b018a068411c4b9ba59a0b845668395168d2e4610e926a970717ec8184b5f8b1a3f32521c36d093d086e10d8ae294531324442421b84362d124cdc6d725e11ace10792d684371c5c5148bd50ef61acc4cd821b0cfe4bd437a873d0dae15ac521850917062e445af8c65095e144469f8885115a3b8c6294b5f8cfe478c7e38b5f1f461a7c02285f29723293c5af8c7297071c5c28486f50e7a1d0c36b8ba117222df425785111d2234fc1048885100622b41ab8f1b02a215cc8734a438cfe12f438887e314862bdc5afc389054a48b432e867f0e863c7a521c74317422df45c18e771d2219e40a882091121086e97a86d70ad6309c5af8389054a48b410d8a4318da216c7908c2084371cf436b821b18e6319477884af1885086e15283890e7a216c610821b042e12b426284c32016441495d4b5f8e7a2e845cd8b5f17223bc42568c439b2222b2613c4bd16be0e241528af7184348b432e87431f8e3ee473b885b0d2615cc0a8820906ae201c4598f1b149e3c7a5afc74317422e6c5be86731de239dc45581511ce22244435820916be2fee3408e9097ab1acc3b48b4525ea178a5cec2152135178e2b585e314fe2bdc4cec70b0d061f8c3a184410cce409c78f45e3a59a15ac637899d0712029c8f18fc70bc610a425480df01c205e41e48e2702e926765cd8b9d16fa2e0c2208ee923262e424cdc2e115991ace17082b30e2e3084615877b05c20acc1588bd5133a266c61486b30e864ae45fd8c270cfe3a4462187551db615cc33d91e7043a2ed2621c65b0e8622ac3c492cf25292fee170899d13363bc44558789259e2fea610c2e105660ac45ea8385133a266c6148717257211048c98509183a1444717836b17f747245b74a2998423314951929f0dea31146638c4319924bd45ca838914522fec1918369217634b492c529f85664a7a662cc210ed24a8c9798c45198e310c662864d25ea2e5497b838917f60c8c1b4908d1a5a4ab297bccc725ea2e54514ca291456472413952f5841a0dac9678f17069d4bce1598ae298430b8461485611841195e21b8656a5e312bc2888d3f11094bbe7398356a5db44ac28552eb83861792175c85524e20bac8fe52e985e21c7a973c6ef10e53d563368f54a0631b5c2579030a5cb0e5c87e52e38cfe1c4c60152638a2212bc36b883b10aa498c26a52e185621bbc81ec3970cf6083c81e5263a4c6398a170c2e125bf0e2c88052dd856a0ccc18b52db8cf21d6296cc8ab1ce2428a96bc67d086e21ba952c6810e86196c92342e185c22d12939c29f04f13d9615e846f86ee3ec2170c2e1073a0b842378f6507222d1c37783a324e543ee320824a9ecb0b841c8846f168e1bbc1d18a9b15c619ec76d88ab0f124b3c8618a7e85c34a9461d82e09c7b19642ea4c818cba09225f5c1d1062d0b8664090fb1c7a0b845f545578d9e48f4222855697d715ac59384af0e6e1b5c5718ab515ee0e5c1588a9b1fc629fc967889f10aa402c731925b167d0b862378c8121f638f4952856b06660e1415a8ae305c22bdc1cb831715363f8c5f54e3d9eca32043778e3d24e72b8c54d8ab523ae0da415891c69c7b1c5c23792a50ad61dec71e85730d021d0c47788f115ee479c10e8e909c7b43ec71e8b269ecb11bc87d8f649c7b144438b90fb0a1211bc2c98e3c9ecb4a947b282e1870a0ccc15a86bd213a0b849589273062a01140ca92d69ecb0e1419982b521f64a942378f65231e0c5c9398beb05ba00cc0d792d78b26479a96ad1f925a30f941ec451b8dae146c194871ea1f74a9461d90faa343057c2238556a293074478450fba54a12f464086ef0dae15ac8028ae316122ad457b8369056219e42208e770a9e05442b9875121be22ac3128e7106a9401638a84bd0e86400a7fec295049640fc8024fab854a1974795821525853d6e78f82a5197b190442d4cb786d6083432a8f5a99032d1c237cb4508de30ec9634c499ef643bc0ec4c3b82c230ce1bb8cbc97d70ccc8a449bf83de43ea237c3a5254a4b44966846f168a1c3c1c487690e822fac34187e31f9a15cc61d89bf0ad630cc3338f1e98772d043268b271806227c8468ab498071bcc28884af107a21542708fab1cc52fae3b48c490ed2178e5a0864d164e178c44f908d18062faa2f1c7370e2e142455a836905624b4a237d2a525a24b345a2870f0ed211bc7e685731682193457185e3113e20f442a8b27095e14443798e6309c217e47fe446f8e6e1da45a0864d1876178c450889f1132218442b86d7156a0ac423784af1b222cfa2f1d08d259e2da2237cc81172232dc337820d0de217ec8d0868d08de178a969c6d7095e14443798d3511094b46952870f259a0e148c7927320254b3e1b5902aa59b436431f9192a5970ac47ef908ca593085414a9080a48305cc0bc808702c5452692081052292463a963c561166546360b08f8298df1b5c6328c6f18a6463463652c58b1a48aa91ec2bf24794b0e81f824aa58310a435352bf8c8e1114223911100454af638686d0a577293c5258022a5734ae46075201a446480295cc56b1851312661d8c48a56f) (ReplayFast.packedGroup 6 0x309c15992f5115a215441d866d0e721bd41708191101212bc2888e6323fa22142ff85fd064e18b42e2889102a205cc07d8ebd12461352404cb6517c2289c2da8fc68fff0e5415987390dea1b5c3ff8c09197e0c8c25791fd111a222c4418e610c4e3b6a3ffcc271571116e170874f002606bc3ff839505661de439c86f50dae1c5c0c88b510cda43f4456899b144e47944048229041a22440a8817502e6154c082844708b602a42e080710a69266e42a86d70b6216d4597899b095e144473183b9110a350c3458d1e944f0acc39c8b788fff0acc1ca92f50e721bd417482e10dae06445e9866d0c9a43f445788ad0ad6215c41d88550ffe289c25785111cc647f444285ff0bfa0c9c31685c5112205440b980fb0206041426a811f124700b41ef87dd0f9606046818cf11a160ee401d85b919fa1e3c0668d068fff0e5415987390dea1b5c5bc8441032216c42da87ff12463ebc4cd88c7076a389a5e9c2b3072a4bd43bc856b15f623ec47c91c915052e8e2208661014a389c231833f07ce3aa25bccfb921ce12b40a888850c5a2242491c1910b6a1ffc4914a278cda2de49128fef098611142fc82eb0d1e0824142909a924711047d789230cc2389c231846906820cfc1f38f9e835f1de40d78a270b12430476591e51206241c5a88abd02a243fc33685e306ce2244543820f03622a8c14a9060944f3ea461388c38ad62aaa0d7c779118606ba404d225150d06be40481ae91873ea42c490c111863b2a48cc66d0cf22c32461d1e505660e5497a856b123120261ca90fd115639c445688550fea22bc42b82b30cda0b1c7d48589097a1ce437a86d7032246848608ecb23ca05440ad863911220d4443586250c5a084c108820d06e2289c442880d101217ec2ff84b509661f840e382fd00761df44618cc4835f06448608ecb1926054433c8891041e08345e981af17452466223863902b6489448c8cc496e319ec8c241af8c72191c888863f052a41847b581af23c1004e0098aeb14bb15845704a278e361a34286926c93eb22c477392d50045110e04f844308d1060e3308ee71b22008a009c2e10026060a4dbc21921992556388850480271de40b0819102e205cc77c8fa7002631bc90790c101f601140238c471efe3f142b983910c76190436086c70bee23ec4aa878b144e27d47748a5c92ab22bc456886124c625549758a1a899317ec440418385c2132466f877915da3ea45738adf0306161c56d44c98992337a46ac13d023d132626483b505c21de417483b11fc62bb42208ae721fa22b442a89b71e06398c46b88d50bf2198471386eb0b6a175c0d991e6936f43f445788570cda3ea422086d7136e26ec6208b71185219341b68bd90dd6425c71384810b6a1a3487385f902be39ba713c6eb212e19842348463013e0f94902802289930b8457684c919bf2bac4dcc56b15b1132639c81910ef21bd436b844b1f522b9c87e88ad115621543c48e271e0631045ec89b90646474c28d8e6b0e3e17fc2fe8b710992029c80a8cdf2236340a781d1fd06462aa2713c7791f522b9c87e88ad10aa064446b8adf11aa398c2fc86610dd6175c2ea926303660f9407d90ff02e536461f2846285c30b8410d8acc9a7f0c8c80c4cc78cb233163759200997b471c24f48a7913218a474188a6997315347eb4c738d0a42da632c32323f92ed61598356843731945da8c7304360ddc37391b898e74a8c6324c6f82c205c4781801302ea004402e849901512f3e220919a802705840b881731e06004c5e74c6584360ddc59988ef11e23f2210dcc6504364b1a636c15110d5086e10d8c65a5be2d12622c71725be1dea60bd2df173d0a4e07d926284370a4c10d839105c21c5c60b8389188a0e9c5718c65168219346368fef037648947b7842d0042130c1e691cf1f023a9c8ee4c6d9536475c55a4c6584360e9c1c891e3006a2d0432688f11536475c8e48ab498a732f478f4c4585261d1c621c7170ef530a633691cc983b1a0c3859228980f048c297928885270a4c1c48c1685271da460b82a50cba307410d82e10dae0ec410a824703422b8c1598c290526301c44f832306d230ae3f882d098532ad4613c3690bc5305e10d839115c6305c53f4c1d84360e441708ae305664bd453f8c1d184315ac57b4c1da5261da41d84c1785664bd2607d1f90bed2f5631a906d08d610a42544bcf80be041a5e5c2031d5129365e7856117950de603682aa8437293410d837922012f461528ef4976b157c57b4a4da54629325d0c035005e11aa5cdd021113d2e0e29c8506949b2ccc10d837702c20d743678a4c96df0e649554a4d82c24acc1af4a49852a2e7210dd2df04351826305860900f1217e10a8ffc8eab4b6487e454f888246e4360854e8bc70c8c1ca82b30dde1cf485d86b724b10e1e1c3910089c7266c40142eb872a0acc2a785550ae605449778754847317ec37a885f10aa1794177871c830712bc97388ad107a21540c1421b968a086c5718239258d060e37a851123fa0bc427141818302013c0c1423985c22b3411c8b9b05d62d12272c5c317050bae3b48b27095e139444f883d10aa0bac8fe8b3f05e23f342b98ff289cb4b3c2f1423997360b8411c8c29183a30ac1cb8bb509ca22647308ee3182d1396967856b16de3f8c60742398e2e2e6c284839519ae32e43bd83950726)))) (q (q (ReplayFast.packedGroup 6 0x12ec25c84b706e20c8c8e9924f05f20bdc38f85ff0bfa04b40e3851f106e1f9a1b8c371101a21143c084570bf2266a23ec44d05660e542f190fd115639c41ab862504122dc408580130f1222bc42b866d05a242342b1813b17be3f8c5d4444d85660e542f190fd115639c41ab820d0422084c318862d0c4a2dc40858013115a1bd439e844d0daa221429e84bb097212dc37a90fd115a1fd417e88af106219b448e87850efe1df43f288271086115c2ff85fd0bf6071c1fc82f7064e2e043c3848b08f1115e87e88ad10aa22bc42b866d0dea1a3438d91db08360c9c28f444d85660e5487e88ab1ce20d5c1068bb91719042e009819105661bd41ca85e321fa22b43fa82fd10aa1fc4455866d17721b5c258856123e21aec31685c50b8e22440aa8153021608a40d5832323a6146c17c91fd0bfe043c3df87b90fb61dfc0d3802905a906ae11485c70b8a0dc440687c30fae1e043e581ab130606040dd8cfa8217004c2f1866d072a43f445582b30dea1b5c8f8862d1122054c0aa85c70b8a12c435d8561032222b43fa82fd10aa22bc42b8bb902160c8c3aa851b05f247f449a92428217171c2e286d7021624041e7c5c70b8a187c37a87830efa1f3c0c08d03076a0ee467f8cfd064e0c9414887ff0bfa1e1a085c93502150bf601e803b05f9042e49c900c80272ee41688347002606441ca85e321fa22ac3c486f5094e1b54614864d211a15bc22b8151069605d40b98095014e028c0858c5717be3dbc91283cf07a20baa085c0fb0daa0e54614834b0c9a43f445788570cda1bd40858fef1ede489408285f9002e0f3c1e88f050d1a0bac305844d10e23272085c6d5072a30a41a581510c9a43f44558789211a22b441e88af10ae20bc730866d0dea1cf45f8897312ee43045f7810b17d1115e1ca90fd115639c445788570cda0b44159835704122abc09dcfef2142426a085c587171e121477d84370d6a17142e3868d08fa115c2ff85fd010202fc1f088190fba1df43e5878f021606047938515027515be2538bbf17720b441a3801314f5129e5dc82d1068e004c0c883950bc643f445788570cda32842b78b8d094e2fe440f81512532317c63e864f090a48d4346481f97722fe45c682d116e229245e444a783220e5487e88ab1ce222b442a87f5115e20c43368bb905a21bd415983230db2493c17c82f70e3e32a40df8663103e054494c90c118be326463e8485086e161c253481f872a0acc5b883571792082414a8685173915be5dc82d1068e004c6508a0d141e06441ca85e321fa22bc42b866d0e7a08343aa865111222fe40a8817502e6025463e81030ade317c5d1809f219239ba2b7c65110ae20bc32b8485086e171434684570bfa15bc1f0881f10a52f1e0a88177014e2bda5c7c65324bd2e2e1ca88091db5178e5dc85e3171e2f646568a03140a28dc5df856306d22e2c5e38c5c97b32e3c3bc8b18973b4b0c13e4b8f8bc62ee42b08b510ef20b822f1cbb905a20e5437a834700262e3c65385e3146e2efc1b48b8717e60a945ec8fef173a22bc2fc8605178a21846514b8f97722e3c3bc8cad1406281462e8a37177e0da45c58bc7a3922fd25c7cbb905a21bd438b844b0ef232b464f8fe1146e2efc1b48b8b17ea2e3c7f781bb1ede489445685f9085a3ed422288550e3a15541758321041e2f1c90f4bd99db619e463c4b8f872a3b6c33c8c7a886b083c5c7843505d52f4e5dc8b20977f0dac51b4bb985a244025d5c63f08d52e3e39e867b041e18ca5bccc2b10052dae3b882e096cf1b648e94b65825a490a5b0c6b50a8e28ee39e820d0ca218ca50bd237034d21ae159835710d608345b045e384363292168ca3b06ca0e5415986f5217621543fa87f1146e0e2c2f18b6506461b648e982d305a20be417b81e9142e1ecc82e4a178326285a51dc365146e0e2c2f18a3a96cb0e141c48b6a94770834862867918f928de37a86d5114d289e2fd88968fa7064c3e981a8942f1f6c0d3499b9fde260a2f1c38507161b5c1b285e313360e241b28b6b041a431433c8bec942b19e42c2875893371bd445349238cf2161c3ac48098cf62022453c2b3072a471c3a588a719790906037806d068908ee11d82410c91202633c8bbe8fff1a3c34691bd0e3518362408442887b03bc8fd43ff8cfe17ca131c88b1cc215ac5b78bb8835f1834388867f07fe17ba009c74f05c21de400982b3072a06bc1318b3721fa1ffc45688ab10aa39c421e8cb318ca2ffa3ffc39505661ce437a82e90dae19b487e88ad1076215459d92f50ad61ffc2578e63110a17f4316889102a2171428884af05c21b5c38b819102e603ec081810509aa047c1ef87dd0f9606046858cf10b6243dc68684df1a091ffe50a8a17171e472463142638ef220241318ccd184e2ff2131c395056643f44558e7104c610f697a8c270ad62d9c5f181911fc6029c3ff8baa84c70e5487e88ab1ce222b442a87f5115e20c43f6866d09ae0acc37a86d7147628dc5ff832323a6146c17c924f0e3e0bdc2fc85ff199606fc38891b70be2322c1f58685179a083c43580eb0f8a043c040843d0f6e098c8de847a90132cec1ca856b05664bd457a88e911da472453e47ff98da05d222dc15116e106be3a7801305c21de40d7845b0ffe20241ca87790ffe43f44568855165e47f41918abc90131b5c1ca90fd0ad6) (q (ReplayFast.packedGroup 6 0x11044558e71115e21841ca82b306ae0bac0a884bd086a326444b8c7c86e31bd400988ad10aa098c78582d1013e2ee41b88439841a2e321b8c26308720a7c34086f5002622b442a8f0b115e0b4404f8bb90e7a317c5c683710c0a32a42e186730cae31f21b8c09f177222ac73882d10dea0dc221cc6f5002622b442a8f0b115e215c04f8bb918be429c65643cf8cda1a32131c8ab1ce21d0c0098597072a1d3c15983cf0882098c340919b02a20d5c1048e90886b11043a18a0d141e32a4330868522490f3e2fc88ab1ce21d0c168809f00262ee41ca86f50566098c340829f05aa0834851835702a20dc42b289dd13be2f9c32c86eb0d4e449421a85d486e30e541b883cf0cb20bac3538435888a10a41f442d585aa2dfa1e7c3710cb24b047da4371971a196485185d50dd62fe2131c0130b2e2ee4131434b8c9e2dfa17ec6790cad0b562b28b8c85a30b5436c86d70da6027c0098bb905a21bd4331922305fa2e2c457886110ae2fe45e48fef069619ec2fc8c5f1e7e32a430290a519590bf65248bf885ab027c5dc86f505fa2e2c17e82d5013e004c5dc82d10dea22b442a8371079e3fbc7b786eb0bf210b401a871b0e3a145c1908bc9141e0d2c84b820f1f6a491417543cf813e2ee455e4371915a21543fa88af1062027c0098bb9072a1bd4159832323a60bdc38f85f9037e145c2898bc9193219ec5b881c3097a05446548e77236e317c63e83eb0afe0be217ec09f00262ee416883950dea0acc17e8371115a0d421b8c295042a198c12583230dea1fd442a82f723a61c7c81f81bf0a2e3a2c13e8681195a17ec65442fd813e004c5dc82d114920bf42b28bf886a33b6c33c8b1085ab027c0098bb905aa1b4c36b86d91942156c331922317f2317c1a5ca0f23910bf610a8fe3052a426c5f342f98906432a16ac2d50026165c5dc827285ab1bd45dc8013013e3f8c16a88ad10aa0be451c8a3d1942472428b8e6517fd0be604f80131772156459042d59e362dbc2bc8bcc821719fc94b409f80262efc04f810b0ad2159c5bb41ab8aba15a45bd410b813e28dc1b48bbf0daa004c5dc83950dea042c3a4856716c61bac16a81ab12421984911844105d218b42e1862711220bac5c481510d8e18149528fa51e950b562cb82638e9e310a0d5c1ab1db619e45c041ab88821d0c159873d115e22b444284ad05d610d41048bfb16b9042e0098bbf013e165c5dc8b84813f004c2b4809f05a21bd408581ab04c63dbc524922507a211141758209041e426c1528bba84c706ac51b8369155506ae085809f146e0da4009859717720b443a786f50e2e029c0d581bb10fe1dea0d5c441014e06ac1078b7105d6054426281772532084e0a281068357478c01a8fe30e86198c5d789431eb5042e04f8a3706d21b5400982d10dea06ac0858c5717c6145c7f78a490bf2098c38d410b8cc6029c08586eb0376488c43f8a31239106ae2ae801282771574085c56717e1027e51b83690daa004c16883950dea19b487e864d115e22b42ae85690ace215c42a90990bf219b47f7897517e22f7c4bc87431f8e199c2408f1f0d221904142885a80272ee41ca85e321fa22ac3c480130436027c8c48ca6813f004c10d8bb9194e027c009821b177e2e1a04fcbb90026086c65383950bc643f4009821b013e193445788570cda0b440858151193627f44fd8bf30cc604ec32086471cbd042e1ca85e3056643f4009821b0c9a22ac73888af10ae19b41688357041204ec5f9409f8ac6004c10d82d1013e2f1c01889fd17e6472462c409f85660e542b185e30c9a004c87e88ab1ce222bc42b866d05a22dc41ab820902762eb47f18be480270acc37a83950bc643f445687f505fa21543f88bb905a21cf40c880130216084c0a8815502a606ac04f83230db21d548e982f90e3e17fc2fe844d096e1aec80a83690b8a171c49a878502e61f6c07d81a705a9027e0d5801302160e542f190fd115e19b45dc809f06961aac5c68a3b087631f21a5c09f0356004c109815302aa042c0c882b30dea0e542f190fd115a1fd417e8855115e215c3368bb90e7a2e345058b61079e221204fc1ab04260544085801303220e542f1866d05a21b546148bbf0c9a158c1a5854310e205d40b9817112422d8c5bb8b890206041404f80a50c1239ba0d5c01302160e542f190fd115e215c3368bb905a21cf41a881ab0d561b6422b864f08720dc20d5c2290026084c0a9815502a2042c0c882b30dea0e542f190fd115a1fd417e88550fe20b4439e81ab0646474c17c871f0bfe17f422684b7202a17142e3817301f60b540158a16889b04b442041ab86a2004c109815302aa064415986f5072a178c87e88ad0fea0bf45dc873d08ae193c22686bb0356221222bc35102162ee45078a0d17f2472462f444d8026084c2a386b506a2042c1ca85e321fa22bc42b866d17720b4439e83718c66082409d8bf886a3004c10981510216064415983950bc643f445688ab0f120b4439e86d50c9a42342b1854102ea05cc7f580a701462f7c4e98c5b1fde3dbc08290528427004c1ca85e321fa22ac7388eed115e215c3368bb905a20acc1ab82090c4a18c4226847d04261ab436c854902763d12109c47d089a0acc1ca85e321fa22ac7388357041a0844109862d0c4a0d445b8810b00261bd445687f505fa21545dc873d110a) (ReplayFast.packedGroup 6 0x46ca5fec5170e3d186691e8e788c2f185c30c807897f712f47dc4bf58e0e14e25f9c70d097a2fa25f8c05f00c61d9429c462f886e18ba355c6790d552fbe341870b0fc52fb60198e8897d3010c023850a97cf0abc19184ca97cb1b2475540af9eee02ba5f1c2f303912f860768ff097bf011c8b8421382ea084c0bb4ba18c8e18ec5d04bd982c23f141bb86cf06b92f4e95b863f21b12f1e1b5820d072e2efe33d86a88dfb0db486f46758dfa19d25ddc6eb0e86111c93b4bb98dd61d0c25e858d0e1a3baa5d7c4af0df21aea3acc6f70eb12e2626184c50c722e22272ce7309c92eb62588fac8f1b0a2404f47538f1a0d52354c7530d521abc81d46a99db61aa43a94ba986d647425d2c39521c52e8e326874a87a717dc2f883d322c52e7632691d696f30ac444483690dba2de25ccc21517310d8e103834485870b0c11183628a7b1bac29e46758cea3b3a2e6c2fd0b9a0f625ccc6871d912e4e3a1923e971f471c65e91cb0e952e36375803300620b8a5c5c57518fd2e26223844119892e1e78b826297030e948c74b7b8d062b925bbcadf04362b225b8c21b15a92dbe570821b15952dae616821b18992d8e333928e96bb036c7464a498de63b12359c73d0d6528f60cb8226946f1bc486d4a318ac22cf224bc65b092e118e2208462944730bc10d8c4e942f1bcc7cc4a0b8bf20fac17e499d95d60e5c551499b982a004c61c498380262b1a4bcd1310f7d25ce1cb897292ef004c60c45178a2e0b824b9c20f1ca90a3e148828f2265250e575856715b924e65758ff5154524d62b38b029247159c563491d8ace2c6a44bced30ead22461b588a691070e5c3ab48718ad62bf2435c7d90ff121a61da831a90a719b43ab484d968621062b38b1e905f158458f481fa4ba1a32406c6fb114d150e3408542836b199c0da4809a03a43e472c41b5836a3a723ffc3a1188d1f861d08fb70c821d823ebc6f11f2a20ca3e9c6790b0a1d423e2caa305122a1a3e1c6ef206a4b9a3ddc66f0ce22f023c2c84d0a911e061c2819107911d5621891548e9315f4356c6f910e51aae3778750800b1eec3f080048cff01f40564665858a0d8a32fc1e30fa50e061c092b48a8f4b1485f45438e863a42085c659021513de1c18a4889cb1be4491443987464b221abc589206d0c7621984f685fb1c2c94642d18c3e423210dc21b0cbe0b4210dc31d0a861b5c37a871705661cf416887410ec61dac3b4821b0a12145c2b382fd06ae12bc55e8903120e2d4419184e523fa2d2c44686830cc2220c78f8d29150e0ef41b38d3485a30c7400982d10ace0b843bc86ab09722afc191927f231110d61b38ba485a34b7c168431d863a10e410d85670aca10d43b18afe8a7b0ed416f43578436150c2b38b2e863b0c7421c821b0ace150c21a82b30e7a1da429e854706ae15cc3ae875b16222d442728b4b18062674375866110f62a1c35686510bf212da1abc4350a7a3ee43638fcf070a1b0436792b10a8e0c7421c821b0ace150c37a82b3120e2a8c1c9820f06ad151e21a8769063a10e410d85670a861bd45128a23197e1bac8e48661172619446418489089a32ec35685f90a8d14f618e84390436138e2b38559167510e63b58435802610d410d85650ace10e496f8c76887310d410d8567063a0b4221ac0130a7a15ac58080130a8610d429e8b31070a0acc22084390b6216d47d78a890e7a4b3c1b592d3113d10e621a8543002614f459883851f72439c36086cf098a057c958890b239239bc54485f9259e3e2c73143578cc21bac28884af0e7a3ee487391e70d9e13140a8815f036619947378357076a1ccc2714435802610d410d85590aca159c635831d19a510d600985430e920e1433f86f505661de40c8853d0ac249e46678a41147e193421c862d086a1bac8e48661113e22645cc92631d060dac07d929110d11d2665a85610ab22dac660451580ea1452356c70b251a3e8c2ea46ab8a86004c598467f896212bc65a454385fa150c8c984410cbf1dac3b1821b0aca159c57f456f8cbe488a2a1c56f0a86086c2b382d08caf15ac5804631a45a1d0c629460980da128a2b7c76f0add178e0388fca8a8f151c785456f8a8631122a3d0b9096d150e17e8fa900261dc42a0cb010ad62d6229ec77105a1145603684a489770e240d890608973004c5a9444d8cd617ec22644b78cde122434644838cd61a3217ec2fd0906159c23e44a781021f12241c2fd09062cec3b182fc8907156423ec76b05c1115e5a585fb16a1113686b8f0a886b290451f8434887349e43268a41147e1b5c39e8797113210d684692cf08690bf600982fd167910d65cc91c918010bf696f82fc86e30acc7a842fd80260b52175c43b14750b562b08b5885a3004c5ac4263841e0d3a04fc64f1df5004e00982630ab2027c5e9426384c62ee404f8b3a84c7027c5dc86f504c62e2c1ca88ab1ce22ee404f82d105aa098c43581510026165c220874f23350b5616a820d013e2ee413188af00261c5c39e880906e20bac57f857f10620ba417e8483086e170c23c83eb086a19fc32c86050bde17cc84f86bd0bad10d62b28ca885d7027c5dc801305d631521b8c5970e9e1dea1a8c4890d21098e04f8bb9072a1bd4131835085d7159463e42d585a2027c0098bb905a9098e456885505a2027c0098bb90dea098c78583710872))) (q (q (ReplayFast.packedGroup 6 0x227c42a83af001e23f410486d50dde17e438d828f0a22264c5b38974851f0ef444f885511fa082436a800f0dde17e438d850d0e3a226473088a110ae0b741d782490caa019c006828f064626244cf8997043e0e7c3028711134219b497391eb0ae6076c768428f919a00961de889f10aa228442b83af11fa092432a800f04121b543778033006a0b1c3758ff520ea176c32c86610bf21c7438d8025138626bc336868d090a26c2012c139004a004c4c988b913421464336828f0d1d0ef647e82490caa082436a8033006a1b9a176c16112f50b761d788fd0492195400782090daa1bbc39c80310066170c31488af115a22ac43088550f1239ac3a58365077a20cc38e871b06420b744b5897505da28a2314c8fd0492195410486d5006600d431486e78e960dac3738ff520ea19847ac46e791fa092473588cc8c53003c47e8209075e09243778739113e0ef444f88551142218400788fd04123bc41d786d50dde1c7441982ef11a10ef62e18033006a17e42fd85d90bb6196437589a1140625fc1b68be6875f003c033806500d201ac37383bd11323984786806900ce019403586e70412003c1de88991cc21aac1d7927b13d10ef647e82490caa082436a874b06ca3dec63f88e4875f01a4033806500d61b9c007820925ce1aac4f64249841223f4007806700ca01a40358249123e3d3464183af14060d944d9866d0c9a004c8c386e71325092612483af1189092610488fd001e09241b28c83122a004c4878c7f122109260178033077a092448a43bd801e0824017803300260ef44888249842a0a543318248877b003c47e82090daa1bbc033806500d201ac3738629077a229e336864d21bd0ef60178033114e08547a68295077a275a453c8fd0ac200bc01a8917124a24bc437c441224518a6034806700ca01ac373800f11fa082432991870cda19e4314420991fa00bc0198a07041224c410a82950492199c358c56b13b1082647e8a070db6003c033806500d201ac35882090dce269437d88a7138a21bc7888a3290df23f42b08a068d6323f41b6836b13023fd44e2420991fa19545038209134a158451986b106da0dac4c0928113891ac600786fb11fa281c36d90df0cf227c2104c8fd0caa281c36d800f0e7200bc01a83a312361d2c450889910ae39847868a5320c617e493d8b4f0cda21cc78a868d0d62082431d8647090221bc23389f1086e276248dc36506da31fc4c048fd8ade240a472ce6b0e960dac4b7462993da3d3448d45478afe1aaa23ec57f0cf2437a1d7c375190505c66e482cf1ba1003e007876702e21db40074171942205c40078a6b075e08a4006803524ce19842b589e0875f0ebc49e43bd8cce09221d7c389190505c67a3800f82e2003c018802f02ed05c600783c102e1003e0078a1114d21b5c4d589cb18ee054423e877107460ebc3bc8a6b14c619345d188a11132218442b8e830a8e0ef41df862906aa0ab45b64629805e00cc1048629041a3c5449e8a5b0492179431a8f528a8f0ebc63f8c83130a3f0c49e447d801e29a4508851700ce01ac29c8a4b1356272c63b83af08fa00c4017803318fe37e46a78d971906261449e82cd045e388c1e18e1888fb0e2c2b38a6a875f0d9463f8c83130a0d9c49e400f91fa1da44d588e100ca00bc01a806900d6003c4e1821b134248ac1d7870f0ed627ec2b78a5f0ad2275c47286611cb2488c74686c308ce3c1c74f400f91c211f44d588e1001e01a40358567138e186c2b789a70a8e156451c49c7935623842b38033006a269c83189c70c9617624e3c76300d201ac52b86f1089a239424689dc934f269c10d856f138d269e2b789a6935726ac1bb8f0f00ca00c401781791eba46624d5cf65135629a45088ff5130a0c8c0348067068a00c4017803500d60ddc6c68179032214e2645c19102f131de4d58a1114d2086c4e548ef880a142a472c033006a198491185d90dc6186a373cc7700f215cc91586e7228e2374470857f11de23943b8890291cb15fc477858711ca3ea4643c56b11b1320e14a922c8dcf15cc9158c7700f223a48a3858511b915be373856e971b0ad41998b8c98ff1bac15a92b096db0ac45b64c778ae648ac63b914698fb011402186cf0d8e0c7a63dc0450082191c31f828298ef31dc63cc8e70b0e237a63bc047008615cc38a850b097a02de46f858511d9024604880b698eb411c89b4c71a05247f2637cc6f1c8a11cc7214c6f88ee11d47204c6b884a1012632d16b110d064e0c9805300a21f943ed880f039244a41918602838b07140864c2ba29a3cf43d78c2b0131318e064818698c3103c77f4c5f88263bfa62ec2071e09316e20d848f1e6a147a62cc71718af0b8458c4c55858e3af2629c2071d5131462bf92a0989f1f943d44c4d98e2321a622c13f20352bd657a8b7f1642158c58b4b7f8abe15ac59d4af595fe2bd42b08af096fb2dfc0d58b7c9887330c66a8ca90ab2332a620c6a520e130de21785369827167485645218a3e145c290467f817619fa605c0cb02fd2db65c68984886b2db4628843518150276117809c97bb304c6308c75043630da5b6cb6d06da0dac5ee4c3983f60762617c2cd20fd30b62b3856918c130ae0009064984f10bc2544c198dd64ac47fd4c1581863026097817c980310bc24e853885c30b845a149fb85c227ea5ffc6630c0e) (ReplayFast.packedGroup 6 0x268479f8a50801711bc004c62911f20194035862900161dac2548767001a00bc01a800908ca2762004c8dd00ca01ac314800b0ed612a43b3800d001e019c019803500d2002401885f904a6252c4ea84890bb214e44e886630a2e0aac48b82891c39094e005876b0ece237400480310bf21b4a004c06500d618a4254856f001e019c019864d0ca2258c52289370912002450685390a2e37f2018c8dd00161dac00688cd0ade00c44ee89d5096e21ec43c88550f122d9c7359189092e2632018c06500d618a4005876b09522222006c8dd001e2324006862911f100362b7800d120500260048065001e02c44668031005e00cc1298d5304aa09146ca83c30592363a12ac3b3077e366c12d8d8884a7233416782cd04a60e247104253805e00cc1c483c304890036242864f00ca01ac314844b094a23340188033006a1cdc36e800d0e96094c22a8dfb059e3672129c031005e00cc6a482cf1a950036242864f0cfa10dc032806b0c52112c252800b0012003c05888cd001a01a445088991062215c348868d0bf2095423d8ce507d64b5c17e825303b2358a12ac4850c9e003c018800d006601a412d825504b24b5c68c8d3d19da344c0eb8301059a349a005c6290ade002c032806b14d621f452584a9111215a44f04889805e00d4232487d801618a4531856f14d6193400789670ce200bc01a887d1142215c508856b0ac2278451f91e308ca3b5449e487d801618a4531856f14d6193446686dd006200bc3a58365191521be1c991d68dcf1c3c1d58f488d530bc470646298ed2002c48442ed857a0c7a170cc6f1ada35bc2388d6a801715bc0054213806600d491185db0c9647a2005c00b12050096158903c8017003c464821300161aa417080250cda0bb414486288da700cc01a924c8c531934017803508ca2e84240869110f21e245d18365202d0bb635482130dce2312109c00b0d520b84012864d04260bb45c686d30c522452369c6a90712199c0178033006a4a3a1dec36909b50bb6007800b05da2e344a042ed801e00944a491891142215c3548213121a199c326866d005e00cc01a82ed050a1a442408467071248ba176c3892459084e00788c900161aa417080250c9a19b4019803505122e3447288a110ae19848f485d880171aa4170802500160bb41de8cb70512084c4c443bd85da002c35482e1001e2524124894485db1aa4007803505da2544486856123c6255a176c00b0d5200943268033006a0bb44c48911072e475c333907512d50bb635482e1004a19b401780330732084c8e6828506ca091448a801305f624c2170c6d30411084e35480250c9a19b401780351de622bc42b91f50d21002e00788c9004a1aa4373846f05c21934336800b132625d437d83990779002e01286890d521b9c170828906ee01940078069055600c401a800b1b0e134c70a400b8d521b9c23782e106ee00bc005836d0ac20bb410942e1804a1934336800f121a244448f86fb07321b6c24f82e10ace24a2373c02f006608641ba90e88d63003c46444db872e136a354cc8711c10a3e37c828e8c53243c7b046058df215f486f44db841e2efa265c36b0d510ef636e8a42804b0094470428f8afa1d42012c28f11f21dd4012438386ee405a170c3650995009646882e1077a1bbc3588561004a28ca170c8ab1ce21e242b582e1171a003c4a58971070639ac24bc9af232e245a170c5671d860b821dec0350ad6125c33d875111b223742b0857f077a23a224bc00f006a257c4a5894d0ac2151c4ab83bd892e0b821c1c39711110a3e007803507060a3c4ae83bd169e004c77989c3115611bc3c4897f0ad639ac4eb91e3125d132e018802f19150ef6147856b07790bee018803306ca3d8c487428f801e1bec39c828f0eea257c0098949001e257c17486db00ce00bc019803500d221f4486846f068a2504735836d0646227c17d8fe4851f1dd41c184cb1de622ac3c4856b051e00944b8428f8ad61b6c01880330dd60a3c124902b0ace0d941708ec31cfa26ba265cef311561e242b586fb05d2019c01a8069058e39ac3ba8345099627648f18930899722b442a86db006200d4191871f0a1a36321c1c00f005e00cc1c184cb0eea15844ab897b14663bcc00988ab137a1e2443e8e6b1249132e2b08a2e88df1bac7a743839e8e0a3c32a83830026158451943838df61b6c007838306ca0dcc4a48399255d0e0e3758031006639f42b089bc851f1bac018802f00660a3c00983831cfa245443f89c287070e0c1b98914851f00bc0198b4f12620e0c43f400f851e23842b588d9006a00bc232846f0d12003c032806b0eee12a2237c00f0eea23e21dec9d70dc608221d7cd811b4616ac6d2428f851e240a16ec8af10ae0f3a147c76d001d092637d8890841300cc01a86610bb90426336868e804b00bc01a886e801f0ebc0078209004a004c4684025804a0ef444c8e61113e21543fa82dd075e003c47e82090daa00cc01a828f0bb6176435e86c10d8618d432c8109119a0ef444f8855075e003c47e82090daa1bbc124871f064611ba124c8fd04920db41d7806900ce00941a283bd113e003c10486d50dde1ce401a82fb08df11bc4c442fb8fe20c8c15784cb05a6134469241098dde264c4ff8975140617c419182af25ce06fc38f857305f6143408484db0a0a27da147c025077a)) (q (ReplayFast.packedGroup 6 0x9b41b7c1f703ad0d2692883490f66202c1b74967857a259a470c2c511c128ce388850690f7170c2fd887a80030964000430b89d60c2a517c57325b528a62fd8a3694231bac38990a8921f243c76f414b8296037c23744cb841a132a506c59b0b4a37b2503c655178d280e106836b218927fe7728ef293f7103c8a54197832e06f24fbc0db0852457241ac4312081123e20a8835091d27d6065845311d21f243e587b71e7a413c88649f1a10a43724f6c14d0a6127a639b92ca935f427c0fd89ae86f301cc1bc49e181a601e24eec3971529276602180450629275e02281fb00f123662cb88d893a308345da422d845a27424eac07100ee0aaa4e8cdf7045e35324e5caa707322a2a4e3c9c7138a2a3a4e3cba716b60d9c5d849c5872a2a924e1c39707262b5a46ed1070afe15f458245758aea237246cc8d90af22c1a46ecc4d11ba33223acc8ad0eb1203636e8369101927066fa8e1f059a364a484c4bd121126f60f790ce86a7083c1cb835292ff11144bf46779fb62e922f3c6770bcd26ce36b8bfc891b0c8c37a871e85071b7c1588bae811b1a1410f83a903aa32ac784808d0505120e327848d090505f6094817c936303a461749af800a0b7c15c81d69357117c1f449a7804e031477f49a5825a104426e85208da70da436948e5808a06544a847a58dc61b420e2c37311c902b633191b2800b0ad416f4003805204bc06487868003079400287a5015a000400181c4934305248ad499f81763d0c33f4997843e0e7c13f47598ce61d624c9c0fb06423a9224cc08901510dee1bd849904320adc7ff8663037648624c6c289240d1a8e07086a31f2212a2390c0a7245e3eba078c72101e1262621484a48a2b14542e040f181e247ea4c2c57317f500260048c008c2f002430b498180122ee24bfc009177525ee0048bde8c33002430c48a9801222a20dac009036925d600489f492e300247ce496f8012303a0c1c009030525ae004923c8aaf00242ab496780123dca4b1c0092549257e004924692bb00248fc4957801239ba249c0090925254600491e6929b00247e4494b8012478224ec009093925260048f2e928b002478e49418012472249ec00921e924de0048f309263002478f492f80123e9a495c00921fd24a60048e86924b002472e491f80124252458c00911610a76004829c92370024799491780123cea48ac0091cbd24460048f2c921f0024773490d80123a62485c0091d35008e004802280f3002403c422d846208b46a5487b96ce21ec44549098e824af244bc8971745240e004842f1e310436095810c91fb117c0db913a8dc300fc37048f98e762eb2232c1eb08c923a60618c1291cb0adc60c48e18d9e2f9246ec597171523663a78c5087a718fc1e941698dd605a207ec12701f923460749118919b1c3c5c048c9874e2e623ddc66d0f750cd63758334918b1bac7e948b98dd63212452c6eb212d226e37590aa85bf1bac16f42e58dd60b9244ac58d17e50a6e1d1829b039a09e2226c6f1089918c63308630912318fc5ea48898e2647b243ec639257d21ee36c90b08fc71bac85e4403879a100a3aac0090866081479d40fd81ce03f23a6c5cf0e4f17b47ba423f801208fc043818324351b860658c608da71e2473882b1211a18941a746b182c22252357c6e10e990e1e38887e287031b8402f80470086018c35e86c1170502de48580b711e2159c47140b7816e0e1c48340b7816e241c3b688fe816f237c37788f1008a010c2a388ad10aa241c46791010db202dc286871f06420c8c1d9831511a502de46786d911e2151c45688550afe1bbc05b80470082010c1c08d730e3e164c19184bd0a0e1c544694381808e010c28988e7097a141c364871511a60e0400988d68cfb13746b945db808e010c25e91aa816f16442ed80b711e1192e6e184731b8d02de05b862991da157448340b7816e237c3b6864b0c520f04880464b80be011c02080630b4e14e46b94629808e01046f48d5f08e637922f5c5a51bd1176e5278a410ab2284a185c30b0da10b8e37582e28adf13c47ec44ff89fe145c5a1850f165913fe58c8b150a262c7a24bc141225a415c08d812109fe421205ac0090bd63bda047cf71016a02cc25484a3011e1a0479c447b98a24a842bb8b3c88df00243aa4465845e44d400181a6865704c4166832a867b0f2c20683e08603173c36842fb804e031c3c842bb882a00b406581350f1d095601380bb0f0d094e0a481070dd641dc21585350e661c9c8b983d105ad093619e9038842701c4037861a84130c54804831880d71b5436e889a80d3161c5924067885e3102032c8550fea1bd41918b6705ee17e460e40358ca2082c144823280672d1c566839515c500c637582bb05c900be096810e801f00242498fae801b002402189c0801718d4320824c8013002c00680090dd608247ac88fc801b002401a8f6f001200cc01a9075001200345c68911001e24c410d891e801f00245c68911056600cc01a86eb0bb617e400588fd0e6e003c17d86071255003601780091e8e23f41b586b100122e34018887900ca019c1c98371100e2294006874a80cf19644d0406580121bac3388289042500c647e8e710f120dc43a586d5134900be0048033006a192c83a400d806600d400486eb0bb617e483a865911fa1abc36a8263169e2014647860710c2) (ReplayFast.packedGroup 6 0x30bc5a740e382b628540718b7702f2164c2a789511f721dec62681470aea041a626c6cf212620d40368107182706cc16f4b77942a038c05285931f721b0483788351f21285607184a08d971b2c547494b962a2ddc59640e3925e038a48ac21f073e4642304c3690049038e60c80e3179e038c220874302be164c4a88fb90d3e304c60785990d8228f48bd40e381c63062079c2df213a1b3c4bf8554811319240448a3c81c7038c0ba8743142a182432e82a50d2624540798fbb129503ce0b9810701e63132071c0e31831317e2b3856915e112ee0e9827c81c712ec0af815b0e86164c30491e5142a05e466381068147028c07144bb98320a9432e815f02b61a4c2c98951042e12ec7504c198b26126a38ec6ef211e1c722f5cc1916a9166610e8542893716642f544958936125403c460980ea182250ac6931429310662085a70b5238d2626c5930aa117ae62685eb1bd9314657f85651641304e220865d0e8625440538217182516662cc859d0b36379a626c5a70b52393250ac69901b61262427c43b109e2852620cddd0b4a376a607c693181d288e5118cae985f2b9c0098ad098432d5c5768ad704362c8a60eca95151a086c5474c1995d6004c56a4c1388d21a4c324408f81aa023a607c6990c91302e32a820d0ea530060a4929c97f31b6436b8bf891df201c8ce434f84c60d3c1068a6e8be317c447749c5938a0e645474bfd9cf619fa5f9c40f18c92fa61e5840d07f12f9e41283f897cb115c5aa4bdf8f921f2c3db8f3d209e043a5eac0eb2219155e8d08556977325ac18c4897817a05fa1c6c66d112d06d61c681b483bb07745dc473b8e7649f2470c2bd11c127161c989c4931b19444c64bc98c9a12da12ac03904a901a62c28068865707b41954bc583c6411217ac70f05e919160648644935710a44d54bc383c646d221fc43f25a1019e2dc8066930322544c040b593b202d2498c663126125c6388897092bf1d0c4af496f8e2225ba4a2c6471289291e2718a2b968a2ccc2b08b1889c7138c58b855d164127f65268bc5179215745e146298c5227f4523856114552f3635e929a978f31ac2854a4d949a15642b38bcc977f16a46054277883a180a13ac27704ea4822084cedd1dc204225ddce3b1c7e386a13dc6350c7609ea0ccd0f303320c5a5dcd09f03be0ae416f4bb7a1161a424fdc4331d4d17760d885dc88e311c44fd44c795462a442b58a9487ab0f542634bb5963230845a243d187a2131a5d8cabd14e20dac5544bab8c6a2eaa5d7c1e71c0d2eb61b58ae4972f156c5cb4ba78b52433a5d0c20103312e663088078800304ac0004b8d810e02a25c5c93d1d492e0e3b3876b0a11235607688d497031b547cb400185e600025b6c42b23fd0b8e15c82e296b74794527434982860d221a2c14f06892d0e33190ec964b081439f4a6b8c723f72534c63521f51026212840885eb0eac80f42439b6a387c17a8e00847b090c11e4a6394ea0da45434a5f8052295e0978f0082e305c46bb8d79059235ea167ca57059e36541668df694b70e2448d83c894af0b3c16582c91b090d2e32686510695294e36e8ba294a304d477e42cf9be6363c1678e20949f006c9104a4b949638946df82f31c11292e5258db705de36c2525c2f105ea380a522c2f105ea3732521c0cb24d128fe1778da694731c347e682e70a1519160668644941b057401149e18faa06a24e3c04503ee01e20b8c17105960b346e549b189ae3e8a46cc07d2279234620a83e08e7f01044f04735a28602a2398c18d09511b2e4e28bb68d8b06340c88c268d7f14fc2b640cf8082033c03c447b8852036c23d4645817e357231bc61b17de01e22bcc5a90b4e393a2bac3430ef511ee8a19178886b00fc62f434981ea047a08ec33102390c4627e8122820304c483e8100849f1b8c2ea424b8e5e470a118c231049e08c4125430b8e623e12127c59d0b363422125cd0f0b523512118c2310e861d042cb8575046211ec2cb824f049616946a3424f8e86190c31b873f22c9092e0a6915a846308c41e083111a7108c61188167148508c623d87410e7e165c18583c7078a08c43bd87170b3634846958cf919de0b2c0f788d10262093a118c6cd06160d942cb86cb0d8a2fa451c83c70d7e0f1475283bb0e82191431e86370e8a1cfc3ba86a70462035c63489d703c2080418b8247086a092c6958cf919de350468a8a0d1361092e3a187450af215fc1a442318d9a0d9475287430e82191431b87450e7e092c21a88d904610d264cd8c88846333846908d2b19f233bc6a08231059604c41a4430b938e11ec0bd859706160f1c51c86cb0d8a2fa435f8be1078a0d9436686c5062e03b4083818d05be07d403c46bf8e821b1431e86370d7e1cfc51f86a70ef60f142958734947f1b2c3628433084e14024e3ca45147e0eec1e283c70d9a0d9475286c5063211ec3a187410c8a190c31e87450e7e165c521903f04fe166c1398d4119ce34847d7825b138d290e3a186430c6e1cfc2cb8a42948b1d0c32186370e7e165c0b68a4388d209ca51fc47b0782166c69c4a398d961b1409f814d0a09283617882ef19ea346c09f89d688f73514188c7430e82165c46c847b16250c2e188830b14190c461dd859b1a1d0c2e5f0831106164482506c3bb14190c2e75e86eb061528de16582cf1be1202e0f992648f67))))) (q (q (q (ReplayFast.packedGroup 6 0x2d047869271172215cc5938557194118265d58ba715c62a6c5a28b19168e2dcc55a82b106d215ac57b86090df22c9c1318985148d2dce5d38b7311e225045da4bd197a22b325c8cb33174e2b8c32688f1168e19b484683bd1142226454d88571cc20e8c7aa8b2712de2cfc9508f0c92df1c5478a81d51cb21a145c88221080225bc4b5811920392f460198c29168d2e9e62b876d174d2eae3b38c56974f23c41bb894d148d283663981651fd1119e07a8fd0871f03b408f838f08cd243e2078ba690db0b6487946a3829244845f080ed1d7a3ac427590028c9741cc5ea446d85e604a4817446789d60b5a21ac43113ad0ede0f9843486ff192c6ac418b8b5638b2049c5a30b4238a2007c37f001e3bd41dc90ee801f3bd41bf80a70cce062c4a2800f01262f44151815d00460f9423383b70d823a3421f43b787ca199c351846681273bd40c5829517a2029c1bf800f121e39fc1db816f020e01b423683e500463a04049418b858a05647c1400f86fe251476b821910da3bd40fe80a7001e062c5d5817507ca28325b4c6710bf62da49754cb7899e147a65ac05302fd32ce34282e6995f2c3c10d8b02995b2d2410d8b1a99570dac539485d90ba4baa654c42f20b11fae07384d301fd08ce32a882d0fd608ca4b3c6eb12ce3292653c0431ecd32961b99016994744843654ca18e0e2e4a64fc64f2471327636a86ef254d326609180f7193102467df809098970ccc62547a78f4e44725cdc6dd1cd60db45cd4c4f989e19fa416c6550e951bc6322882c89b31bc426c4c9b948e39dc5da4c87825a039c44384cf20a12dbe5b78b169387006405946cb870a404a2c1c6cb13862bb2140c6c3062d01a61408c87050201a42c18b0499332f8486a8ea4992747647b88f2a99232c7410d8ae6991f086c553439387262a52506c1591419322e37a8d3e897312e45a74c8995b22b0c10d8afc96e32bac5aa8b711641321e0348b06990b1614588481f8de2207a5b7cb6f167111d623a8799039209821e5c3cb07f1320e56f8013159131fe433917c96d72dac5a74c7b9f364542435c86b065531ce1b988c4987b2cd4565808d153130d656583991531304660880131869306e54e839715c912e660d84b91879260e4c18adc92bb2cb47718b0e8e231c445c8895d18e531de55f8b5706462b5a637cae9072a2b4a634c6ef0df22cb25bbc36916ed098e33d8262810b010404241ab8b2e06aa2abc6cf0aad24c63a18930843b1a1410e4bf98daa2fe2308c6850c21177622c85dc8e9b109c3a64bb586862ed2265c65509952f9e5f3878698cb017403184a898c30384217893698bf1dd42544c5180c60174251423d89fa0482044c23d011112460608490947b2c3c51e8ac4989b14240564c4b9d5e001418a8713255130e61998004892311cc2484c2f8bd62d6251ecadb00262c4a171ca3d05c6089a60fc135183d30963a18e94812302443244c1f825604e46d64a6394c61bd437d8b5694c72b4c3778ad68633298c18c4c1d9ba60bcc6e741bd9db23d7c0de802107d11c7e3968c2107320e5c56042ef8dde42cc38f424385de090c6dc82f31c092ebe0f98bae85df090c17882ef1b5d29262f68c388a0f1b3c28342098e2a0822505d0331492282a5ccc22f034d28fe6ad868b1ac1181e296852b00f1093e303824e8c1f183c5cc4a37947e36a2164ca371b060b246c54b6b96d632b260cc41b0f2929262d0859f1bb51236289848c941738dc2d58dde91df282c5244263872e23bc1314c138db21232248c40f09212ee62fd8bb8977b1be45de481f8cde17ec40f4bbd8df62ef225dccd10436309211bc6510512082c11b421d843a12ea308c1cf0c22480a5e0c6d50e352ef63778c1e97672f045de8013176525de4bb8c9097ff06ec5ff4c0590ce180a5edc58721bd217642e921280cb0abc0324bb9a5d621744c64bb1812a11a25b4c85d0d190d4e1cb835294c747dc18f4881888e111463d80228c5f121431744d98c9a1b543368ba321be228444f886110aa17ec44084d90e3527a636e89e88e0b1c1437190ae86a74aac7398352800302fc0004a2b84b609746ff49d393b22ee24d2cb3b15c20da455948dd83fe0c52036c07500d91cb660e8aa08e4b10a47da45dd885247fa0e8c0e317610216042911303a2008a0cbd0f3032d101e21689d686cf159c2b489d284cf066c13382268687317c62842178e5a1c94368418785e20432071ca6306ce0db457540ad81c62e7c056892f01c628aa056c0ad0b26038c52390e7176902b60718a2b015a038c2c98c57068647940af8951127a304a056c0e3015a164c46e8c5716d2479458c8e391bbe2f6c26781371b32056c0b59121020e35446de8075028e030c1f481871f721f348498845080e269471940ad81c6164c62b91e512a2085c37181b10bba02b4436927497b738c458c84cd1c71237646e8b46973f1db462b45dd8cc617725cbc3c906761dea5b9cae3168e2d1453f8a0715352da65b48b9706da2dca5b4cc0517b60dac5b44b97973e0d9c6254b778dba0ac43a944a18942126a036c06d0951038e88080e2835706ac5cb8b7c81c7038c5234a23872e3b02429ca23169d1a8e35184a085bb0b7442940e381c630622bac57516a528561b58aec84fb075418a4197832e09f22bcc5791bd616946f740e3942a038c2c990e68aeb) (q (ReplayFast.packedGroup 6 0x1d7c2c68537002239dc62b8c7d002b23ec5f78045008600541e283630912292c46940158af217ec47b401180be1c5c03187470ef6163429b8fc70ebe2f6402e80610c6e2fbc0228041002209e41e383bf006615e462080150bf623ea00acbad1259004638b87470ef63f1c3af8bd90eba004400a82270cc230921e7c045008249ca1c3c0370ed202da1bfc04700861b24283422b920e00dc3b180b6806f00dc3b88906806f005c1bf83870eee162c1158037079e18bc4f943cf8ae63c344578861144e237a01bc5730c9a3c344568855115e215c43085b70b62165c01b80410086155c36a8a270992493c2fd9213117a0fc460f8f790de20f3a115c01706fe0e1c3bb858b0b6e16c42b983ef0ac608aa1f7c06106fe177c00b83870eee018c2c586890c3619342b98f0d115a2154457885710c21bdc2db85b10b2e00dc02080430b021b54264924f0bf6484c60f871b079e0a1432283ef082216244f288bf08e626f451f43ef806e010446089e707de26f42398d608457193478688ad10aa22bc42b88610dee165c01b80410086158411589db139e22ec36a84c9249e17ec90983ef183e3de438d86450f2908ae2b0859714123c342b0864d115a2154457885710c219cc37b80370082010c36a924f0bf6484c8c38c1f1ef21c6c1e782850c8a316c1f48c190e7608ac45a458b8ef223ea2c0ca350b1228821c3c76b13f10dfe46f838711ee005c1bf85578eee23fa1f4c38920f10dfe5f785b10ae6011c022877906fe396491d91c50bf219041f48a6512d21dc41c18a6d139a1b54326855710f21e248c48ba3130e0dac861893e8aaf26349259239127e0a144f184878712216a1f4c7790ee2011402391c50cd2190491d85f90e26010c1c183e914661b3c4348c7c87d31aac4568855090e0fa44dd44878d5622b442a8487143a398c50244878d5622b442a8487144a398c50744878d5622ac3c488ad10aa22bc42b86ef05d2011401b80430daa19345e0908d0e3a0f3c09683210aae122c243831b22660ad445b437f8ef22fbc2db8047008a16042fc91b7238217d42c589ad1346251c3b8837f1352262c32683bd140e25b47f789128b17162c00985b706fe235a2c5c5b706fe162c4e645818b6e1dc42c08589120e238c2b088ec8b032fbc2b98047008a176c2fb83d30c8219a433e86f50b020ddc35885948cfb1c5c4d68999177a19f22edc5730dda0dfc2ed89ad133219e433ec751115a215473189948bb71bb42c0c58b0b010dfe36386c900be0174030806306ee16548c6837e8b17004c10d8a128b0327344dd86790ea222b442a83e99cc626d21c3c7790eee0fa4473801707d21dc42c088fb0b12176c1c38a2d0cfa28021c3c047008a46dc1c385f90c7e1a142c5467d8ac2241a2edca6d0bb629022c5c0170b121dc42b988e30b161aac457885711da157c2b089df12ca3ebc4c6893a8b17299c2b08a348b032fbc2c58a1a87d323fc00b85b107d2144447143e9808e01040218dc51aae11cc6e0437f82c23f1439a8174802f005c3b5837f11bd0d8e5f789eb00be0174022804100c2018c1dd83c5078e1d9c3b489d904f227cc31b89ef1322253c36a836286ff005c1bf803317de011c02088ed11ee2254473857b07e6391c24488fb0eca2fc427f8d7286ff005c02f806306fe15dc2c08a19194e1d9c29c437f802e2fbc37f805f008e0104019837f1ae60fa42448e470ab2092c5008ae315990fa65f88a610ac228121bfc6ff002e0dfc01980470dfe010c28685030aba28921bfc0330082011c021837f09ae0fa42448b830cfa391a1f4c03317de011c020855d14b229841f98bf11c8e16946b940178dfe005c1f489068bb7158450943e98ac2238a00bc6ff120e005c47142e18bb614e200bc0b711be23b402f80630ad6005c4f181910eee2fec90640178ad60fa4170801700be018c3bb853487d3011c02191af24aa12f47d488d70a16276c0098715131d0b8663c8fa911b5005e0238041002e018c2e08d73099a133c1708d5507d205b457bc66125051bfe3b8876311be1db44fc8c570eda1bfa571c045008217846b284731c212b3602380411c9635d42398e5093f3017c02e806100c6451a37fc0470086017c03185390a0601042bf8d730d531aa4504851313f11aa628b850f14410d8e2fd80450086070c90a86a91b65085e10b836286a319bc1a845e78dfe179a383c4bd0e861c1c3d24ab582ea10f40bc4a9b8dde431c87e4a7f870a30e2517c7c516a102a606d80a885c72314171454586d615124c2c6eb127a1b42478d08d1f16304a42fc6df24dd1cf67e391e30852440c318468f8d0e0e9c42f460980d6127a2ccc769169d155e0f781f30d1d15165c3874a855b16345c14033973e2e9c57188f1168a2c6462b86db0c121d9c5a382ad159a00cc37d854514fe0dac8e88bd1100e291c5da8b41116616645848a2f12a115162a28608855b18241568a7f0a8b3f8c5da42ad98ae0cec30483a3174e2b8c2a282ad0562438455a86cb224240145234545968a2e9c571836b16321b6c41688991cc2227c32a820d18ae1c2430483a30ece2d1c39e87530aae2ad496e918f0d9607548908b3f200a170c37b8f0d166615144424557974e2b8c1068b4516321b6c1b586550ea6054441688991cc2227c62b86090ece2d1c58c8b4511e21b8c8cf8775167e) (ReplayFast.packedGroup 6 0x114c6978d330e4a0b5a024c2e90096012402a85c70b8a170c02b8cf3024e33a404b8d1703921f7c0b286b0812f015c679812b1a46049c67482e9009e012c0248cdb0b8e171418381f902ca05b467b8cdd01d601fc3be87830f361ef43e380972282026408a8157045234bc225856309ae157c436842b04a62c843f1873303791ac667b80eb0efe1aae03f86a982da3372347c16519ed19d60d48d1080af0ba4025804900aa171c2e285c30cea338c02b80e501ea03b467b8ce9010204c43bf8d230fbe0c140e48d1680af0ba402b8055024a336c2e385c50b86437482d8eb109ae13ac698900307f220ac3f281c90d1d19d602b8055024a336c2e285c301a2270c86e905b1d62135c2758d3120060fe441587e50cea1a3e68b83051a463af40988ce88ceb171c2e181c70392094417480b100323ada1cecff50739198e3ce8bbe8ab7133c82e446382a230ca16ac4630ee20b545914463964619d42ac856119ad0f9e112815d06bd0f4e25e91a100210cfe331868e863f156c2af8b1883a7074c1e940f3870a1bac19f81b901e643ac16f815f063d02961c5846325060f9c052804281432aa40098aa680db01b424d40938142024a0ddc6eb1fde06ec733820504891a3634485f48ceb19d4591467d82f6216233ac5590cd31db43b88c568c8b38ec2d48de28c6f07d446e4631856a1bac890915106123a9200bc0171bae37542cf8dd88c5f1c548014629a0020eb405b45e19946233218ac33325ba0c5438a9120873b0dcc1ce423386d60834119439d8dd61d141c18c33073a178419a822318f6312a252c3c5077628320dac1b5001d08860308e590746202484084e908021b0c36682210949186e07a80228c3304a465881128c2f050c2a7411d82860472307c67b1105181e8938a430d2117de284849a802300444c245f580221cf22f9c01112dd003e008800e8bc300444b345df802231820a5c0110295176e0088c4c8b6f004430745958022181a2c5c011179502b600880ac892b004424a40f3802203ca2c0c011171515e60088a5a8aaf004462e454f8022240a11fc011047d14de00891688a0f00443aa446f802211ba272c01118a5002600880088993004430b44ab802225fa254c011171112960088618893b004445441b5802206d2249c0110c61121e0088974830700440c143ff802225aa1f9c01119890fc6008887c87df00444b143cf8022257a1cfc01112ad0e2e0088492870f00444a84381802225321bfc01109390d9e008894486c700444a0431f802224f214ec011126d0a6600889308457004449741c5802224aa0c5c011125102de00889248127004448f407980223c12031c01111610186008829c80bf004448d405d8022245a023c011122101160088ea8804700440114043802201e2020c011038900de01b8a45183900de51b8daa802f024c0c58e2a802b434c6334011802e00dc02f80470022010400a8a61079e0e8c3b98366808300440238041053100560238043002e01141e78391002a139446f4045802223ea00ac011008e005c1d188fb11ae234c05b80608023011c00b80430df200540088481008a01043368751115639c4115864d05c20a1413c839f0746017446b88d300c32ea4463405d80221a24023805d00c60182170c66d176d0a6648a88fa808f011c115c05f120d011e01b87790022017403184a511f6005c326866d0022120400a80430df221cc45788570d1a1a4401b8777008e27cc4a785fb05120a644f54047806e1ddc00885b5002e19343368481002a010c37c8873115e215c34685f90d220a14430822b05120a640238a55125a461c77a8fef12f9011e0218015008e01041f9867504b235c214cc0370eee00442da80170c9a19b4240801500861be443988af10ae1a342fc8691050a011c02285f50be61b1c3208fb90532121c4994299802e193433680110902005402186f910e622bc42b8691050a461c1b2885b124e1584490422b806e1ddc00885b5002e19343368481002a010c37c8873115e215c34685f910c2011c0228961144e256c2fa86c712a63ee42b0895880c33f8c252405f8ee200da00ac015045500de02e801100c6317c01b92df0c5100de01b80170e9e00542c9403798ae004400b805d00c6010c2be803707161dbc2a784aa808700544734037806e005c3a7801518ae1aa402f8011186e011c0228e131c921dec34f80611ca617842b38a00806f005462b86a900be004461b80170e9e011c0228a250afa384c724877b0d3e018472985e114b1005602f80470086018c00a850305320b8414c8629002201740318362802b004402e8063053212a414c876f006e0c7c00b874f120e16440a88573002e058446b80151d462004463836506d20a9405382450376233a00ac01707220e5c00a4037853200da1b3c9a91392004c533431f85320c7a1b1c38107161dbc8dc84aa863f005c3a78037210e164214cc0110b7216d4653422b98f2005a05bc21505321a047b54017802e27e2030c047008a1a7c1ff40178ed61da400b403798a2004200bcc65002100561e788ca8023004400a876711fd005601b80b6802308ac01b8017070e00441b38c5880231c5c62b801100be018c38b85390b1e017c02e806100c61c5c3a3877b0c6e1d6c3af804500860dfc18f80148023017c02e806100c61c5c3a3877b0c6e))) (q (q (ReplayFast.packedGroup 6 0x4940ff81291a3a0034699841b20f61e4466e80c1207e338a006c42901c20032094c0bd024a07fc17485c70b8601c468b81c90f321f240768ce9005202d4697803d009e34d402491bd1a6610a44a4800d1a02036c60a8cdc824b0ba42e385c300e2345c0e487df0faa02d469780bd0282013c69a8d11178608a4092841b083e34cc69d818b040e347423d822f19b9049e3ea8f3d234a457c66e844b08c9049617485c70b8601c468b81c90fbe1f546888bc3017a03b43f3884b0fca33a401480b51a5e050401e80490f2202e42ab8d3b0c020a4409440ed817a01c468b82e90b8e170c0768ebd20ee0b1c68881e3209902d605e80711a2e049467480ed016a078c83b8d10824b013c69a8417017a0c0c69680711a2e0ba402485c70b86134403d882110461f943da81c903960794128825d1a3a338c0698f8d024902f60388d17009e34d417485c70b86348c0f381c90fbe1f7405e8ce9024e34bc096c41700f5049e69180711a2e079c17485c70b8607243ef87d5017a33a407c8d11009e34d43f3884b010a04ba07cc5c7059a06a205ec04f1a6a348c17485c70b8601c468b81e703921f9c42580851a7602d46978ebd000b174400240b585d2171c2e180711a2e07243ef87dd009e34d42e2809d882e13341f040858b861c640f9841f0c0501c61828d23009e34d417480490b8601c469d871903e6107c301884b0ffa0cba03dc5c509a20f82038c3051a460c4c18682e919b6171c038812d06260c3466d86c1016a03e40428d1d00e207ec1828d23009e34d41748049007e104404e8d33019a01ec69785d1000a344475e802b19d20b344df409d809e34d4208803f009210c44a48d01019201ec69792270ba2112c22f8d11013a337205ac0851a3a01c40fd83051a46013c69a82e9009217142e184d709f634c401f841107f220ac41287fb1d2e0b1c75e8ce90052000c8de8d011a6610c44a44085817a046408b818b1a66049c27d84bf1a6202d406080c719c6021466e4127817a01c41828d2306260c341748cdb0b8e18bc09386d0817b01c41828d2306260c341748cdb0b8e02f4096c6d12006049e2e78ebd1a2233a4166886b035102f6189830d19b61b0405e80b501f334c42138726817b0c4c66d80bd1a66032c4f88d00817b07ec21889491a02030c05e8cdd19c609b488940b5809e34d4208803f00e20c1469180490b8e01ec69785d1000a344475e802b19d21e3c16689e080f7013c69a8411007e0ba402485c50b8600b488f805b0ff2206c41183f907c21444268832d18aa33a2038c1fb060a348c189830f061a013c69a8cdb00a204b40f681ef0d8203e46888d1d032a17441378d2f026a1d340938d31113a066409e85cb00f601c430982ab04d202d432484a9089104d60278d350092171426b811703160f74699412784760fc41eb407b8b8a062c59280431a66338c06e80d908e6340466e85ab08a2123a027c143009e01ec0938d17060a348c808812d03e607b40f786c109d634ec6888d1d0866275c87981950ba214d414b85cb049e3bba093c07b19b6079c0f181e9024e348c6888d3b0e2a13ac17f8300824f079c0f481019a461ccc69d407b820201ec027913902e5040603d82e90b8e170c0808d1703921f9c40d804f0b8a135c27884f51a6e34c41fa83fb1a6611dc671903f236205ba03dc2e90b8e170c0808d1703921f9c40d8cdb0b8a01ec26b84f109ea025c69b8d311a760fd41fd84331a6611dc2dd808f19c501ee17485c70b86040468b81c90fbe1ebc01e804f19d200a40a18cdb0b8a311467b80e90efe01ec040807f19c6337406880b123e6049c00f82c109a634bc21592310a6a033c13a824c8203013c67482e9060a0c341898d230202340409a81390856055e2de89ec827334bc6228cdb02721b044f8413999ee04e42d985511a6e134c29f8b168273012466d85c30a1227b438b872308160cbc69d8c050ff104d60808d01060a348c186804f19d20ba42e285c309ae13d469881351a5e10341fc88270fba01562698054826b13ac0a18cdb085604d469d87230b7a470a09bc1f700b904d60148143012e04c441580b90ff6010c19581f51a2104c627a8d31007e012404b841322dd040602783051a4633a40a182e902660404697842b026230243e487cd104a1fdc1958d11012e04ba098c143026214d2080c101009e134c6744133819603246998d1d03ee153a080c3051a46013c189830d19d2050c1748cdb02020b3468881330da21e942e785d321f234ec6978d31007e0cf440c87dd104a0aec04b91bb1a6504ce0a186c109d64542098c71714a104be2e88d3a825b336c0f381f303da345c69d8d11061a0c4c180412987863472093c04920a9049682a8cf6812f17142e184d709ea34c420983f880af07940f48d1d0a0e34ea02ac1430b8a0f841f188d1067a102c20c844b1a6634c469d85bb01be469c27a84c920d1013e66d86a28093171c2e18055009234040978135025233a46918cf3009e0ba41828ebd1a2e412c025404f809234040948cf3025e33a409a8d23026e34d40928cdb071d012602483c51a4604c40958ce917c233ca025c5c700ad012602780550b8e170c17480491a6a04cc096813919d233cc691816501da0c141848cf71a2e07243ef8f3d0095015e16382d90ce9012e66d816d19ba01fc04c91410896) (ReplayFast.packedGroup 6 0x348c0c98d10807b053441087e5009e2064412880f000633cc2e180df085e16ec021853913da078438b84d70c062fa469d8d310296275c01e404f800633cc2e18417082a10642068d351a6634ec698814d01be10d40a5803d97da00e668b8d23178a3442018c8230f6a000c679803120ba33a2018c819005a00360018cf30076171c2e2816d02ca337467b807f01d61df2001c04f00e2013c006846719ee03a40018d2f0092170c81184d70062209c5f48d3109ea34d4268906b025900c600680031a5e1f7409680551a690036680804f17c2003469a912b02e50036006804f17c233a40018d2f0092105c268807b0fba208c42187b50a3e022c26b852f19ed00360278be119d2000c69785c3001a34d420b85a109a201ec69b8819104620943da808b20ca33dc072852f0622135c1e58d30801b013c0068d330b2e336c0a1842f1d6e0cc429c400d809e00c2001c04f000634cc01e800d1a0200c62d585a31a6a15bc69b400d807233dc0278be119d2003468e8cdb027e408c7e880f700a234ec01880971a461f642e887b100e50146027902309ae04fc01e8be119d200a40068d1d000634cc06685c50b8607c420e868b0262180469a88630b3e209469b83f9047a34c201ec04f17c2000c699800d1a3a170c01e813f20463f4407b805110ce1f6404b8d3b03e210743458600812f33a466d80311a4607bc0694051809e00f47e880f7204604fc01c8cf717c233a466d87b100a234ec0188d230ba201ce89b8d108063130410b85d1006101463d8804f007a408c01c8cf717c233a4014800d1a3a000c69980cd03e204c48168d34807b003468e80491a0200f43e78c62807b000c699804f0b8a20a401e8fd90ade135c27a8d3707ea34c201ec829009e2f846748d010052000c699800d1a3a01242e285c31a6a106c01e8d3101620fe469184d721a900f60018d331a6a106c01c804f17c226c469a8ce916ea33da01cc04f17c233a4014800d1a3a000c69980cd0092119c7c4912b0a5e34046918d3509ae16ac0f7841b01b2212442387db101e1b8477f80f9010a34c401e8d111a76345c0ca81da8007013c0018d35007234042338eb717c2007c4d581768073000c69a804f02f644ac75b8be1003e26ac0b740038852003468e804f009200e4680800300a22f8467480730282348c04b80b1234a34c2058c1ef019200fc20880791dfe26f426b87b10a1e048c0729064812f00e40278be102f101e62e285c308222f9a039c04f17c2010c79180db02dd0146014802719d2337409e80db008500761e685e90b92076c2f6819b08461922001c1e100e601bc01c8d010852003468e804f0b8e1714791811b17c233dc00c80e519d200740148d230aae243469d8d17083e00f4059800319c602043be40398852003468e804f0092171c2e2813f1292119c06f81e119ee3f445f0801901ca33a4014801d1a46155c4868d3b1a2e107c01e80b319c602fc0408e6c803b33a400c85c3003a34ec10084351a22345c166865f04a209640588ce2803b33a467b808510ca1ebc816400d809e0074214800d1a4600e4680813f1292062c0f081fd1a7634440288d35010a21943ea80f900e32f846744051827e013c66d8051023e0cc48a24039803a0034691804f0072235467480791a6a185c1a481e103fa33dc0388d1080f30074027803911aa33a402485a7099e01e4225845f19ba030c6154079803a03843528988807300740068d230852014469a85a70071014607081430c2e062c4e381e103fa34ec68b80971a210036101800c80730074214807919d2135c01c80d9083e014469d40d9809232da028cce9003a012466d8059082234c41e685e90b92174468880f90faa1f2c44b85dd04d6338a01cc50d003a10a403c84d70092212442287db101e1f340428d3b196a33a40bd803900a2034e07c80bc80f3135c0708049027a162c0c58043138e348c69d81e103fa345c68880971a6a017638c841f18fe021200ec05d00f2007426b8d011a6634d42d5841b0196013c5f080399a6a34040248f4119d1007600e8ce30072013c46a8ce9005201746808d3300f234d42d5841b01960f0c6918049191a01248d687931a7607b405ec5d11a21007602788d519d201746808d3300f234d420d80cb0786348c0918029009e00743d98d17007a079c52b40b59f4634c203cc05d1a020f0c6918d33009e336c0a1842b016a34ec1028b2500f2338c06c8cdd017a047c3958534817b171426b84f109ea34dc69888d90f560fd205ac1430196013c02485c70b8a07cc20e80b51a2207f4021873f01b2338c66e8039004e41ec03e81310efa039408f40b583e6013c01581310692235467b8ce900e331d407c405d8786348c02780711a6a10ac283805d026e34ec5d781fd1a2e34447ec80978056170c04b8131032620aa038c0dd027e0f0c6918d330092171c2e1841b00e2271c0218d1703c208140fe803d1a763444042802b10c6212c407805b0f320bec06081c719ba338c128910e80e3106c09f804f0b8a170c21684211a7634c40428863104a0fe426b8120809f01240278d3500e2345c05e8141060634b405a8d2f01da07840f481e51a76347403c818b01ba034c06c8d331a02338c66e85ab04ba267a076c0ed19d200a405a8d2f017a01c468b803d009e34d417480490b8e170c0e487990fca)) (q (ReplayFast.packedGroup 6 0x1242e18d33006234d421580511a02032c02d80290056009c0268ce91a2233740a4816b19ee16a48ab8bbf09ae1f3429a881d0e2e09dc097405b9a66014468080cb005a34bc0018cf30092171403d8d370b4601c467480e702fe1f2441287b708e2016c88640719a660144680807b1a6e168c0398cdd00e2032c0168d2f006234d4215800319e600ec0248cdb029203bc0bf89f50f9a135c12985351a461cbc4058d3a80f700c469a85b100a2340469985a9006501ce69980511a0201c40168d2f00e605ac674800319e6039c0248bbf0f921edc8868097222d01ce0388ce300f633a40018cf301ce01446808ce31a6600b46978049177e1f2441287b7221a135c05a840f00e501ee0288d011a6601240b58cdd0cc645da038cd33000633cc67b80eb00f6338c040807080f70144680800319e633dc69980cb005a34bc03d807f19ba16a48ab912f012f135c05a8d3300a2340402480cb005a34bc0188d350856000c679803b121e078402b80cf1a3a444c0a7827104da090a03dc00319e603ac01d85c70b8a1dfc3e580511a02000c6798d33019605f2028c02d1a5e00c469a842b1a66000c679803b0092171c2e2814d00a233dc075807b19ba009c063807f0efe1df43cd809719c6034402181e10f1e103c8ac91a91a61025e0018cf301d601c203dc07b02da33a203dc02d1a5e00c469a842b0a6e014467b807b16da3ed4880855504e602742d9809680f700a40168d2f006234d4215853703c2035c0288cf7029a34cc0018cf3007601242e1846108ba026c04e80970b6627b429c807b210e13b438b86af18863ebc30885b721e22e145268d3b1a3a0a1c8854097805a34bc0188d35085634cc0018cf3009234dc29f8097094e34c467183cd229e444c17384e909e632cc30581cf0be102760168d2f0856135c0ab409b805a34bc225800319e603ac215804901fe1ed440a809b09ae27b42cb85b30d7e34da04dc0030f5a33ca028c02d1a5e00c469a842b000633cc02884d713da16cc69b84df016901460018cf302ca33a407380290076171c2e288870f721dfc0b38cdd00fa014204bc5c50b862fca028d19519c500c60288d011a6600c4674800319e6025c075868e812f34cc0288d01006233a402a809702ca1aac67b4097800633cc01d85c70b8a00bc3dc877f004e1aa2038c0c1005a34bc0018cf3007601242e385c50efe019c3dc8473021e016e4d88d30806300b4697800319e600c402d40678b8e1714057405b800633cc20d88870f8220dc2d280d880b3465467b40519a66106c06585ab00a233a40248059106e015465b405980921f440bf4055805a34bc001803119e5014669985ab0196106c0168d2f000633cc024817f0f9220940278d3122be112c7d184d722ae2f7c0288cf6809f17142e184dd07f100c626b84dd016900b60168d350b8a00c404e402d806217140168ce9009e134c1f0404f80aa34cc21780591a02053406f804303c200b46748419081a013c69d8d310fbe052c5f687d51a4603e46884059800633cc0168ce901ce00c42e280590b2e134c75c805307c1016602a8d33085e01641858d2280b300b46748031000633cc2e284d307c20cf488a87ad083234c417482f309ae34ec7478d1680ab00b467480310b8a134c468402d806200b42e2814900aa34ec20c83df00b234040338d2300e2000c679803b0092170c2ef8d1d03e2032402d884b0117180c38b8ca880cf016468085c50062015469d841907be112c016809b1a3a113c0338d3280f72fd429840598b8a00c402a8d3b08320f7c0b6808a80ab0524018802d0b8a10cc02a83df089601ec699818b1a3a025c691809b1a02037c2dd8059234d026e0f7800319e6032489f409780f634cc2e2803100aa0f7c0a4846f01b6022e22a8cdc80f717140188055089e0f7a038c44f1a650166264853880ab05242e3805900a610542068d331a62062c68e80011a02013c06f87df17da1f5468881a7045e1aa2000c4330092000467180d5007a1e643e481850b2e20d2000c14903163474219800319e6015427289d71a46000468b40558b8e170c06d8cdd00aa345c12c8c4f038d015606d8cdd000633cc02485ed22ce102401084d703b62924174825117fa044a01ec00319e6171c2e1814909ca275c6918be31a2d00c60188d0110321edc0018cf3007a34d40388ce9029201ec06480cb0266015468e8d331a2e33dc2ef846d1a4501ee0188d010fba1f2c001817d19e501ce2e285c308e60fda038c8230f6a000c67980490fd5015e0f781f1020100f60188d0110461ed40018cf3007a33a407384d120c90156061805182d6337201ec02d103200f467b80311a02205c42887dd10861f2c0018cf3009218ac30f86b5099a05ac66e85a708aa23a42b8856d0a461e14633403d800633cc01d85c70b8a03ac3be808100fe338c81f8cdc806320640168031007a34d4268800d19d100f641087e5009e205c3cf8823103200b40018cf3007601242e385c5007a34cc02880b901ba034406b805b1a3a338c66e805703de07ac04d807d1a2e348c68882290efa21b40738ce880a300f4699814d10421f940278819104a00b40018cf30b860144698918317d234dc26b85b30b261d9c2844051904620840018cf3007601242e1842512f6078402d80c1019a338c68e8b25138e0a740fe8d3b1a2e) (ReplayFast.packedGroup 6 0x1dc1b08eb300fe00243a28ff5194a3c8c349869f0d321de41da8c0f05be427c90e84230a0632e42c840778d4a02141dd807f043202141ac822500ee1254054817480ef0adc04287790c76086411180770ede1dd40378c5709464224271407780ee10c42148ff70a79021603f8fe9010a12541bf81610ede09ca042cfe9056e1ba40b2816903fe3a92040ca2b1aca095c6b3407f868204144624009856e01fc37282b700fe3a940a782e503fe002203fc1490eea32a203ec2bf17d501ee5498585153101e681f827880e7075c75f8996808f26dc10c816707760d7a008c7790292011c15382a9053e0a943ba83c7077e0f0c1dc86950ed21a6c28481af18ae05242a7897b0022190c32386a3041201cc27784e70b2212ac2a68bcf09322ad2039c0710e3e23841ad40718c8a166c2ce8de0802310cc21581490a9e25ec00882310d462f3471e406784621a8a008c14909de139c2c88d9f0e86466c0af8011246501766568ae4806f00dc2d48a4a80b708345bb405985160a3477f40579c16386c12c8d6880ab1d0c1e940538cc20292028c3950ced013e3638628809b1ca4078404b95aa32ac56040498b062b041cb8a8c808b2b545538369158100f61b48adc8077159c5574039957e2bb41b48b5880632afc5548397151500be17489c50b0500b64e58bd680570b244e040298d7a0a02013c3a51cad007605382450e422d8c214805e801b03ac178812b12f2061a002d12117c218bc75e4003885e16ec4f64001800633cc0008ce901ce001469a8055005e1ee40018cf3000233a43d780050ab634d2002c001001a00140bc400d801a338c0168d2f006210a466d85bb011d00362e285c7000633cc0008ce901ce009c01d800519ba01f43bf87b90f461df40068d310062012400e8887222e19fc26b83ed05d2094412a81c11a2e427c688805703da34742ef8d22803b000c679800119d2039c013803b000a337403e80bb00cd00360028cdd000633cc0008ce901ce009c0168d2f0076171c2e283cd229e135c0068ce300fa3cda006c01d005a34bc1e6800519ba00c416d8d37229e135c821844b001900760028cdd006200b46978cdb0186031405d90431a02347467184590d8a417c34b400d800233a40018cf30092221c5ef87b911d23cf4680915900b100160008ce9000633cc002881b0f82221c018802d1a5e117c21491a51a62000c67984df1a6e16bc8844005805a34bc01891a51a6226ac00d80051a76104c0018cf30b8a170c1fc84df1a6e16bc4fb4005806200b469791790452036c0008ce9000633cc2e88d11000a1f643d880fd059a348c0a7846e800b000467485c71786069468b890b1a4500060168d2f006210a42e3801d029200a40008cdd08be036c02689ab0086344400f913b23f608a47f781a7209200f2000c02d1a5e00740a480310852000c67980490056000468e85df01c2062c2a789c703fa00e46918d3b1a2e34443ef87e508260bcc3ea87bf1a6244a420182c709ae041c0728110800300ac029802d1a5e00740138031000633cc0008d3b082634c41e6915f05b6112c69b80050f363cf400687cb11d23402002c031013245d403f8ce3236233da000c029003a05240168d2f006210a42e380050f520004021803d04021f7c68887d5173100160158053005200b4697801d006210a40018cf30fca00f406f8d01000a1f240be4001803a00ac02980290062037c68080011a620354671814922a611dc69b85af04950016018802d1a5e10a4014801d0fca00f406a8ce300fa1f6c013800319e600ec2e385c50f421df433f80e504a209648fd8d17009600144d7402b80520074013802d1a5e00c4214800319e600ec02485c50b8600ac41287a10f3200e468e80c50f22203c0228d3b007a037c06a8d0119c600048a98d3108ee0fe469b84d70b5e2682022c029003a052401885c3011500e600e8149005a34bc0188429000633cc2e185df01c2153c4e381fd007100ae014801d004e00c40168d2f000633cc01d80490b86218c3c380c3018a340468e85bb0a0e300469d87170c0500a60168d2f003a052401881e10a9e34740f881eb017a34ea00ecd350052007466e402980aa00c40168d2f000633cc8d2816d02d634c46808cf70822192c027401d806200b46978095003a344401581ff005100ae00e8d11005a34bc691812f00aa009c024805d010a169c431800d1a0100a60a3907701de45840ba401d805a34bc0188429003a07ac0f68d1d1a4603842c5401d803a169c0148d00803b0154018800319e6012400e8d3b083e0174691802b0f9e211c29085bf0b6a34044748d368057009c0168d2f006210a40018cf30076012477f89a70172162c68e401d804e00c40168d2f000633cc01d85c70b8a170c0158d23003a340406f814502ca101c67b8d1701d601fc9248bc4803b01540138031005a34bc0018cf30076012466d80c300f2186469882e905e6007468b402b80aa009c0168d2f006210a40018cf3007601240a3814b09ca062c68080b91a3a01e40bf8d31024e1f2a014c68f00aa009c0018cf30076171c2e280eb00fe2d92013c02d1a5e00c40148ce9005634440138cdd009a34d406d845f0b8623cc214800319e6469447e87250ba234c40228a331a76137469187050e32287a026c0db0852052447e8042806300b4697800319e6)))) (q (q (ReplayFast.packedGroup 6 0x53438786c907420ddc1ae816101de05a62ae8aca829b1b241d0837706ba05a40b0855d029905b6289805b192d05a63b4870b0e061b241bb81691f62037c05880e501b22ee407841698742403a0b2c76b0065056e2fd864d25d62da443088930b4a2f020abc05b169d053e2898af2812302441d180bc8207198480983351872040c0d981b90716110c0c1414d8ace2c5a0a5c2d5167a02ec59181499f52195a08cce5909ea09f200fc01f003204644e94147858648441af835d0c82089416282bd12e1019e0338c56813f2bc4581809f1639012e96f804a828b4b7c64a4141a5be3da209cd2df145d04de96f8c9a826b4b7c5b84133a5be2692098d2df03a104be96f8342825b4b7c0d5412ba5be2672094d2df172d049e96f8bf8824b4b7c3e24123a5be2f92090d2df13f9047e96f84e282374b7c5be4113a5be2ed2088d2df15e9043e96f84c681c74b7c0714107a5be2dfa082d2df1271040696f845681ff4b7c13940fda5be241207cd2df120103de96f8b2e81e74b7c58840f1a5be2a8a077d2df15a903b696f8b3a81d34b7c59040e7a5be2baa072d2df1695037e96f8b5081bb4b7c55e40dba5be2bfa06cd2df150d035e96f894281ab4b7c2a08b2280734b7c01c40d393f60c741e440d1857e495a066c3a70e59032e03582b106d212bc36f80cb0de6033c06980cd01a1034e312862d13d1034639b875306aa187c74240cf85621cdc45688ab110a1e2416840cd819a3084065806b06d20ac42b38c570de6086c06680cf02a2034425789e90c4e170c26b903d230e3b8c2b983870aa2154c5d989770d8e074a068c61d0ca619543268a7301a21d44771857321ce3032068cbdd250e214a067c0cd01961bcc03582b10e6e12bc36f80d10c3e221445680ce81a30334065806b211a226473080cf8ac212ec771899a819b159c3b58c568197159c62b876b00d60ac41b484af0dbe032c61886f918de1aea065c06b101a2d5a064c05b0b3101ae0358aa880bb017456740c7957e0db454440c5a5be30ba061d2df2415030696f8a4681774b7c5ac40b98a261bcc41f889311de138205ac1c315c902ce96685f68147191c31f8447088a45241ff8881098a1b4202ac58d00a9028624482dc81170e548e88e730f1501be39c8e611faa1e5a035cabb191e2aba029cadb195e2b12025cb3b190a2d62022c045167a08ac610404594c6016c36a864d0e8e19b40228acb00262b845238af500d60ddc0da8ba314fa0db455986eb1fea30d454c8edb0512082c45781090fd2215c2fc86910cc2175c24081a1036608d41b38bb0808b016c5318045045619b436a864d0e8e260c38f856b0ace022c64480331fc602446418a3d0b0e01bc05188ad009620f442a92e9250901161158a630cda3b6c4558789115a2154326805b0daa127c02285f91536022c4c1404586ca19b402d86d50c9a1d1c02281d10dd6260c2b3856b011600cc64482ef0322494c1f280f300a60c84082858102be05ca022c7471fde0284022908d18262b74045c5110a2e0244641406fa5ce3b8c2bf8c8300de00ca035c8991cc243f41c892e70ae6227c42a88a110ae19b436a864d06ee2fdc61a8acb1fce484411c8ab302ba056459a8b670bf21c44034405ba5be2d54426805b0ee22d5202dc76b0c9a2d5c336808b016a02cc57480bb15a601ac1c8805b15760e141998c3901721e040d08a85050a08ca02dcb1f0ed61d1c05a8b570cda193404580b301762b4c035839115d20e5c55080bd165a12bc634873906d2016c8c482b100023f7a05ec589097a3b2c1c391a1033d01ae3b58b570cda193404580b501662ba42658a85163e02e455d836905060ac424f838d165a1bb42b9806a81771dac5ab866d0c9a022c05a80b315d2280c4068a85157602e658f836310e102d64178b3881171b6c58f405b96aa2ba48c488991cc20b1c3b58b570d12022c59c838900b60544860895c81171dac5ab838916aa2ba48c488991cc23d545968e831142215c32683bd1542203456982b106d219b4542808b074617cc5a485c30dee27a2059c38124aa0d945968c6917b62c3a058d2df16a902be1c485f48153401404840a586660ad438983a31071007633380a7071205d40c483c7031a00741f48a6b08d610a40db80428147437c2f5409181221de405240918ee249540378fa906ae1dac3bc84b910a62d3c5b5856b182101be2c48fa90b2e02a41ab90c124aa3b2c1c380af0322170429285290ed619a45b6863f0c8e18e40af86890e8601bc1c28389077e0ecc1a580a31eda02448418f09042623942ec40a386ca09fc3dd871f14c630843048b7080df1a245b6863f0c8e18e40af80b1156a40fc05980a3171a01bc12083c9076208740cb82130bb1028e12380a3035a010a059c05f243502c631c91e502be056c1f940af81521a242c48fa9015e063c2dd8ead0a0502be2c480a923ca16e42c484bd12aa140c8d185c081531a24052c5891f524304233912b0a2a3c8a04ec7151725015638691e500a901ae7658eb5097a0544255806b1f41020636987f31915016e5a78abb150a193402d40158c9a005202bc08100ad026e010801f0305026689090131931025e452839e811f13ac317408b841a2d841aa408599222b4203fd0050c6101de24083af0b46167c6bf4009894a1de43b48077001202b203bc769056e) (q (ReplayFast.packedGroup 6 0x5e40b983b900e21da4895871f21de056411f836f02e200dc01640298ed21de42c8812f0cb61a9422187690eea0f1c1df87790bb6315c34a83c3054a0a7c1dc8743210e08ac2209283184a02240b58267044e0b8c0b8819d00d600a404e412f8ef21dd40978c5682e31a740b885a9059d01265448a15017500be017804883332bb455f8a890dba06520cbc0331646159c05d412d8b2a0d1208dc12d0236305a05dc027017506561b58c0a830f0d941b5838115b10316013837b218603120bfc35100a50596447805280070b1c0748559014e03b47e38003156904e61bb90ee814312bc05040f38e7215f442f87588173217c07440a18e721be47c78748809f15fc05040278ed600cc0bf80b9004e215c02780f10ed2037c079898d01b2465c07390c301ba0ac4029876b006612dc310861f193e036c3b380b101d240c461f80f681e71da406f876b0066014c244876701720e9401388571062013c07886710bf2048c17e86831f9a0fac2b9847905f2188c21d80db06a203b414c81388173009c430876901be013c07880ef017203cc7e68767074204d2079c75f030e03bc01388610ed2037c02780f10173039497580f2804f05943b480df004e122402940279126013c3b480b90ae6065401380ef02de1da41d087670fc23f340588123032d065605c819501da15dc029419796ce03720cac573032a065c07b857b00a5065e3b480df097a3ee406d864f074a1d9c7e680b101ca113407441958ece04d205cc17f0ece014c058876901be065406d8c3f01ee03a436b8ee9095e02e407241958b2e064e2258112809f013c3b58112809f1dac0c7804f01ee4b140c5c17f006505b63438769075a01a604d800c809f01a40768033009e05b4074850f01d21b1c26b876901be1d9c7e780c9026a152c36b8f2500a63e5c072416d80d203b474980d9009e039c10684d700661a1c3b480df1f7239dc2b9815100a61d9c0c780b102da1c3c44d80dd02620ac436c83551f2e03a44018c0301c9013e0278fc48297496c07240f38ece02c2034c0330a7605fa029c053006624d4079405381e61de4586864d00d2014c3b58b1312320404556814b15b642341de82b11142227c549885701220e8c2f98b071616170c37b88f91605052e079805318762c1c2b08b0280d3014c0798777161e1b543bc876b162624646348b0d0c9a052c61d839d232e01a455686fd14f1052e0798777161e1b543bc876b162624646348b05161a193456d814b155a0da401290df09b22a4c2b980691616479485f414b95b61de43b58b13123203cc5868a7f1606062c2b0814b160e15cc0d98386831f0e9c34380b680a703cc5818561160e08ac3bb805282971934450889910ae398478687570d5a183c585839102962c120c5cb0315b615ac8c492cf15de2ab41b18a78829717cc54941278aba00ca087c1b514f619543bc8777230e055a080d005018240141c28126811f149c0ab850d01be03a409a86d70e2a023c078814b01ba0ad4087810101ca2a6c3eb8391037e4b720a5c08f01e2149c0ab80e90dae04d407380df0dde14a4292850d0562088408080e50e36170c449888d23e2215c0768fa901b6327c079410f8a1a418c40485f907222a6a047c52702ae037c09a80e70e9e09441cb92e5041e023c45583651ce2043c054812782060442087c0e7026203747ab815121820074088408f8a4e055c0a586ef0316023c0c7807b01e2039c01280dc80f719b409386ef254e19348c3807b1f52043c1cb89b915b901ee0c9839700f5064e52e8adc811f1c5429381570dde143405481930daa0654953864d0cda2e8c1c890df1142227c8c7857310c2215404784f509d628a438d863d1f66306a0cacb1d0ac22cda0c9c0a90a4e055c377850d01da03c406f80e90256039c33d92ab0dae1adc4578a9b0bf23fbc06c82eb01e5063e54f8ae725c22ae20c5c1570e3e04d464e8574830f1a0c05b411b823604b42b18b94830b05648ef407f8e860cd403f4177870a040a049c6671f76024c0114161872242420a6c51123fa12bc4c984d4816f1da4006c76b00661d9c0ab814d0eb6003456880df010a2c7428b8177188e01042c7400d8ece05343b58033030a43645c184ff001a02dc0b08136801b055c0bd86f501ae014c09a82b3043615a4244866f0daa193457888f1180e0a645578a7b070a0dac3a580151c5e36ec605889f0bfe00347f2414d8ed61d847e6870d029a05d20c2c76b018105fe074817d8ab203b20bdcac70ace03ba09dc5fb02f605a409d8b671126223442b87891792462456d417b8bf619ac2e180e701de03cc07680dd08760c8c36c8b67242a3e4c44980f1037e28ec46480d882ef2ae40ab856918262bec446800f0f1239ac541417589fe021402e894b00a604d45c0805a810b02145a7413f9f1219947c3409b9eca009e1d582bd201e1d041bb838318663b3401390ef0c8e08940ac802301360f0c1bc82f50dce4604896917f03ee17340ec409b986605641d5876b06ee43bc766802707060af461d816f01360c6407f858f044a121a04dc383044a30cc0ac83ab0ed60ddc87780231d9a009c61d809b067244b48bf843f01fd026e619876b06ee3b340138383044a05641d590ef0046191c61d816f0dce0f2409f818d225a45fc1ec84070bde3124833809b01fd05be3b5814d8066) (ReplayFast.packedGroup 6 0x63406780530b2a15fc31b84f1177503be04d8579237d013e93085f90eee00cc038806f0176014c027864f0ca2036c34680d88007022405d80710cda1ddc01980f7051e22ac73890a301b20ac4074856501e6036c07280030e0902b63bb8009016e01bc3a1870923161b8c38389f10159030e0a88136816f02241a38009074603c401b80e30eee00cc038806f01d2159404780da815b01bc3a18027023a02b201bc08905621ddc01980bb006e098a044c06f001230ec073406f8eee030201fc43b00a5002600481350eee044c07780bb0012039c1ca803f01ba04d437d80711dba22ac73890a301b23f8c00e845b01e100fe0748009026a1ddc089803f01e2002409a80bb01de1bec03880e7072a3b744558e710eee00cc01384f701b227440a88bcf02f900fe05d80ef0df6002409a807101ce0e5476e88af0eee0944090803f13fe2ffc072403f8012039c05d80ef0df604d403883951dba22bc3bb8251246a0482004c347017603bc37d811b01b601bc03880b1016e22b442a80e9007e03740048104807f0c8c02089b2801301bc0048373017603bc1cc867b04a203a408d80db016e22b442a88af10c21fb403880b100221bec07c837b0082022406c80330a2e26cc07281dd0186082c7858321064a0c9c2f382650bf231cc01f8ff91802383a05bc0bb0df63bcc078821f016e014c3e980ec80df048c3bb80b1017619b408d80db068e03bc37d80e900de1b5c06e86eb056e3fd4082837307324aac45788ad0fd21fb4430885710762154975837b0cc2039406c81250ca2082c4c688750d2217e40df84811ff2175c1ed81a1029a08d407b809520da3fb2037c0e902461ddc058822b01da03bc05d832300de03dc6388f5480df02ec39c822b01da03a425880ef02461ddc058887b01ca0c8c36f82af0b2e19b437d802701fa03e4029804b0fa610ec03787c3115a22ac43b888b0bfa17fc1bb819111f23bb428d861f0a92181c0a88cff076a051a091c22b03150486019885701b20494328817e823708ac076855f01d1042e2b28032815f0c7c06d407984f601e4803408f8d1202ba010c689011d00460088020813f1a2404f400d8d12003207fcfab004103d634481748013002401040e19902008206fd2e30041034e6498020819f1a2439840b78a860082059cf290041027624a802081371a2409440978d12048a044c10b0041021e1f78020810b4764010407390fe0082038c775004101b6340802080d3197401040578cb20082023c769004101063bc8020805b1a9c010400f8ed2003a00bca991f522a42007c00f02da026c00b83a1010d005e1d0876b17ee0482007c01707861d9c1d083bf04a205bc04d800f0dd622e43ff8fbd00823edc45283d513aa0f4431d90ec801f1dac11580ff002e0efc1d083e721de0f1c016817302b209443b5800f13aa440c0c1402d802e0f1c3b383a10ed6315c02b802d087a01b491940178042005c02383a107820214144876b02de063402b876117ee01c40b388910235015e04d83a100ad011e1e08046802f0e840b7801700d21d843208e6902de1d8432082bd027e0222034c0170e8a0ddc1e484970d860d7404d8f88802f04e4010808505121dac128874f002e01a401980bb0fde127473f855d14f901a63ae8068802f05bc010876700b601cc176801700af1d7405b401782de0bb4010808505121dac3a7805700a600cc05d84890af615dc326801716d22b2c9668ac8802f3f345948a8106ea005a039c09b06ee01cc0fc83c881130ddc1e4408581361dac013803300420e8404280878eba0032042c76700b60e843268bf71f9a1574565885d166901de2c2884e80eb1de40ab406786fa061200fc715003d00261b98008807f00fc2484063874a4b32010c0211639017e33083ce806f15fc029402181be159c0104029896212d425991d4804712bc3804019887242fc72c81d511121a1400c40218066037c36d85610ad62cdc57d822b1f522b9c59584af0eee2d3c042876b0de605dc5a98ab9019e006e771805280333e8c00d80210d8647bc31d8f08802f00b400b80870e1a1d9c3b086870c7e19047e6876b0e9e315c0148e750bc6309c059801921de3acc85a81df025a0f240118143006e05a405d40198ece1dac01485e3184e315c059802d002e1c3400c80871f9a058c52780f5178d00a63b5802d002e1d9c62b801925162d7424d4019810e130402f40178ece1c343b0876b14d20a8c62b80171122128200bc70d0ec229a400b84bd0ed60a8c31f8635184e11a407f40179f9a1c343b08a69002e006c151876b0052309c635850b0ed61d9c016801902ba057c033924080531dac3b38c570e1a00a202fc6cf097a3f040b140179f9a00b438687610ece29a4005863f0c6a06ec0d88063002e034c01180750286142c51c84050baa1b0c7e08b5a8047018c15082a300be25ec6cf861b0a15005e03182a307861d9c386802d1f9a1dac282928b01ea3a34173802307fa017c5a18117027a1b0c62b8fc11416005c03582cb075e01dc6d085a11af901c60b78f7c805b1dac78980c0805300441e3849b0a02038474640118eea1de462b86a5077e0f0c3b4812f0cb60ee41e385db088600a45fd849b002205cc0168715003e058c8778182805b04bc1df86a10cb61a9422183c3053e1dd43bc8c57078e00a424d8011012e))) (q (q (ReplayFast.packedGroup 6 0x2436e803300421bdc0138131000e001453e40078066000c00480210dee009c00f81310ace00ac01682b10dba001c01b8151032a29ea01bc033000615a40438a77000b1954002402d856240f454a402b8066000c2b3801f15b9009656f8025152d00a625e92ed21a1009e01086f7003e000c00486dd0066159c1c48add06d20ac481e8b8f0722001c07f8a94800f000c1b486f70dba001a010c003123a00ca00fc0330456047a00dc55d000500460938002801300cc01d8002800f1934002c47d00a5000e00480070176000c05886ef003e00143a8801b004e49540254009800e02ec00180b10dde007c0028edb0ea2006c013812b0122012a003c0bb000602c400280330a8e014a002c00501ce00240038c3b0082062a003c009000a039c15e88ad10aa22bc430801b0e2a000c05880070752023407285e5037e0c5c190839d249e1b6406e4007800a039c4558eed115e215c00f801b0012009c8cb80d9024a1944348805301d2121424480db00663ea4076804b096210ec2318548800b22ac73880bb000602c43778347000a001c076802b0022001c0768005115a22bc42b88610012006c38a80bb000602c43778029072200b407285c30bca06fc96e8020805b007c00d8009087217cc32880d8805303b407480bb000602c437784b10051004600380ed000a0d1c4558e710176000c05886ef002200ae078812b14461ae4014c07700a500460158011000e03b40028347115639c445788610012006c38a80bb00da0e8c014806101ba02941998eaf25ba039408b81bf039a20cc2fc8057005a010404e80ae8053002400380ed115a02ec00180b10dde10e407285c3005100ae00380ed115a02ec00180b10dde18b410680d900530314010c0dd056223e40744007800a0d1c4558e710012006c38a80bb200a03741588a2301e20e8c0108011000e03641068060800f08540034021915639c405d80050012006c80280dd0562288c0788003068e22bc42b8091006600840308fe30872036c07280970905008600483a3003e006c00180bb0c4a08342f980d9012e3f8c85380da800f1d0c042806d016601a4069802d207e028c2e780e0800b006c0a8800701b600ac002853b00820302003c151000e03a2002c021000602c407486d7115602ec37780fd01f20014041834d042200a2010c151115a006c004862b0042036c01b9005007e03b2010c43700a50016074815100860014003c107003615948608032800b054400d80db210e170c2e385c5000602c407483470036135c05d800905d2009c07e80f901da05540a98559000e1dfc019881b0f961ee40108115009606040c88d0b1a1a33c466c8519099e13e400284fd07f233aa021c8af01761ce400f8151115a18cc51d864f01b2036c1b1803781d2006c05d800301621bbc06e82b111f200ae84380ec803f007c05d401b8176006c00fc67900a5006e00d80f70176000c05886ef00120ba407e80f900a6050477188af115a1fb44188857107a215400f80e50e2603a42579285142e47f473180df180603ac1f583ed1e4e04342fc868524761ef407881bf00b20edc055848b1cb6098200fc01f017603dc0298ee3115e218400180b1144e010200fc0c101d200cc0138593003605442b290e701b5006e07b8027003622ac776801f01da051401b401f8e86010c073801b115a215441e883b115e1fb407b80bb000602c4377800905d203f407c801f0e2600ac06e82b5142212b407486d723fa398c19085f903e6418c078812b0cf6083c1a9836500fe0b7c0a6831b01a210640df838704be09942b980bf1e4e44ca015c0f70036010c07388ab1ce222b405d82b1144603c401580e8803f22bc43080030162039402688ab1ce222bc41888ad003e039c00180b10012015c008804f01b2083403080dd0dd61b2c14980e880c30ac40718354809f0e24249816501b501365138052808702ec0a08009003622ac77680f7187603b401bc03f21c9006e05d801b01ed00ae42a80030162002405d87390dae12bc731900b0295007e02080328007002405d87390112000c1b280710eee0e1401980dd0562007c07b86f90e92009445680f1233e02e4072401f8112000c1c480d9041a0e1406e82b106ca01bc00f835502a2421c074802b01b5007e001806f0766002419d801f070a03741b2803701e21c2403e88811d8e15cc038838901b2194405d866d100a201c42b88b30be63c34072402b8eee042a001c00900de000c06e807f0e120cdc15a831b037e02ec80280f70df23abc07487432006130c452808900e21ddc1d183b9006603c42be856512e6036c0498124800702241a380bb0056000c09587770086038c7f18112808702ec0448777006601c41588001008603dc07486df0141010e004802b00060e4405d80890eee00cc03883470256009c029857f09120134021809b050a0a5406c865105c21bdc8cf80e48087002402186150dc63aea021c0bb01120b1c0158003031206341e3877700660024038805309120d1c09583910e12033c0218e17039a0a6c18b8079207e498406c8ba10459013605d80890056000c3bb8033001201c4244857f068e04ac1c8850d0a5614b408c806101ca0f2437b867c80570cec0044003858e01bc3a18009004e02ec05b80710eee00cc05682bf0006013c397804d0a5614b401580ef078e) (ReplayFast.packedGroup 6 0x227c42a851b11422184326805310ae207c64e83910b0e19b400a8adf15ca17cc03d40158006294c45088610c9a014c42b881f0fda1fa41749197187623ac53e8c3d131a0a2401a820b046e17fc2fe8691034611d483d401180a619b437780030c9a1b540028aaf162e00545298c9d114e22841c8858710c2215c58a881f1f522c6c04f85f3152a27741448010802b2abc0018c3b007900363368005001201d4001864d0026003402985610b0a2abc8c3836906da004656e919714f50036336801100262abc002800900ea260c29d800300a61614088810f036a0032009c003000a002403a8013002a006c022853b0cda000c32686ef000a1584088819113062b1c0338ff5036a2a5453d8ef307320a24457810910ae17e434886610c1a0e7a00ac3850029006e0208004802b001400a8041073a2b740018101162a430c53d8a0706d62a5426c802c802b0014001856b0082430c37780030daa001400a88ab0f122e8c08180030222061c53b40159872404c0028edd10e60e442b983150206239408840138dd6000c002800900ea1b54591800f0a7602a4020804516620e741c2901301f6430c0248ba3113e15ac9318661160100462b08002801f000c5188b22801b000c1b6800314f6158453e40098eee0012003cc3b15d9001600480050026001c0068ab0800f004c0038047002219ac3b3805b0bf6003c019800300a6122400a855d00c604ca009c007119a03041c2807e8023001400383a50182003400890050bc1004655b8b5f156100360038005000600cc26b85670bc22aba002c0050066000c48e804700a619bc01984890ece016c00780030bf600841b48014800b00cc003804700a6122400283a50ece016c00184391f9a0e24060858d011e0ab48b6801106d2003471a8513152d00460078020801b122432683692312000471a88990d66053a002c0530066000c00380470ece016c36a864d001e0b1c098874b114614cc44c8e831142215c174800509120d445e485f90bfe17f42fd800d04a248ac831857315ca23cc47a8a810562428c148839b10221e4c194851d1736297c2d6400d800e011c1d2876700b6000c01986d50c9a003c16381310e96228442b8bc90bf617e41a8866f091220c40068a6f14ea2a045ce8fcd05fa096c2b99024801b001c02383a50ece016c00180331142215c5e485fb0bf219341a8866f0912226474188310daa003c174800505120a445478a9d056206548518fcd05fa0e6c2b983eb10261e9c23f40078022001c3b380c8800f00440078007002604c400186d5001a2a9c5548a71105a22647418371031e2a2a006c0030daa00cc38b80130022003c003801f00462b0453982b1032a05440068ac901962b1a006c00f008e00345e98683003604ec6114023800e004400980030066007c00781310dea009c0118a8f008e00340ad8b7a8047008c10d8392804f063c0084023831e0c8c15780030daa008c1a786d30102200c44687f11826123464382d280470c8c15786f5001e000c5478a751cd6227c3fa8065016a0bda00fc00f0262011c1d3839100061b540078ba3113e226442a8e83003e2d9c15780650bf60d3c572401f9582428c539401d80062b7c1b48ab080270e24003800300260044007803300d600742b380030c9a003c5638add10de0cfc54a401d808e0042009c7670023000c0038005157e004c0088ad7055e00741bb819902a22f3c06a401d8006001c0028abf00262a247358899018e004456b82af0dba1cdc000822b033205440c98b01210e2c8c0118b30802700441158007000a2afc1c4801300062bb40c98b011fc6029c552802f173a01ca009c011002606841158005154a001c55f800315da00bc5ce8b7900e231da009c005000600cc7f18c2c802300140084007802600140038aed04560014009801180222cf2003c0050026001c1a380711841004e0238007803a001c00f8013001e03d200fc013003e0e44009800f0006001c02d86d50066193406b80cd0ace15a45638af106c60acc2a28a7a803f1a0c006401d8026003c0038033002200745b7870d0dd62604484858d00520ae420081c4803b003c02d8003031e007437a805d02b6015454c401d80aa2b2a009c0070006049c02240098066000c00285671645001e0028767032d001601980030ace00ac002800300120dac53d800721862b1a003c003005600241b5800714f62e944558e7102263f8c00e8c6d152900260608009097a0014802800700562b1c06180508013000c01580070c9a136c002800909ee2a52004c0330056001c0028b150cda000c326857d230e016c1c2809914f6004c2658161158d001e01580c1000a00cc0018009003e009c0bd8071000e2c7c53d8b150daa1954503836b0c0a2a54339802d814a2c6a003c0070065009e01980050012000c8618922803f40140bd40138006004c36d8b1514f615f41b5808a8027000c124800714f5002600180330056004c0388840800f159c0014005803e0024001800506d20082002c003006615a4002801f0012001c010880d004e2b0c21c8a9125c20ef457e864d00e1009e00f8007004200cc001856700123f8c54a89dd25c22e740388b1e8043035c01940078066000c2b3801f15ba030401980050012044c15880030ace1b7453d8a07032a2a540a8868500bd0016008801f0006)) (q (ReplayFast.packedGroup 4 0x1dac0024001800a0104001800900162c8c0008561008900060058b2300060014006814900a6002c00385c3169a189c316800d00262afc001864d18762bb401c908d16ee0004450815107121fa442b8f2515122a94144878d046e1a44580809509022bda003c00500162c8c0068003000e12bc0074007800a002403a800b1646004c55f800d0022000c32689e9000d004600280030de6003e0a48b30801b003c005c00300120034022800500ea1bbc00986d500a6004400a8ab30016229c2c38ab11f52230a005c013001a00545598005001201d400180450022014c3778365187604c40058edd1dc60e4401880bd0039002e0028191000622b42b58aab1f5219848f180a70532485c0058ab0802b00140048075002600340018045002219b4326801525ce461c456836506d20db400b856b1876064456c81311f5219848f180a70532485c56f800b801603ec2e99262802b001400480750026003400180450022014c2b98587002a0da41b68017187600745fd89b8802f2b848cb8a7c802b014c2c38005001201d4009800d00060114008866d0dde19345298c9d11420e444308857103e00541a383bd003215ac00b801b0be62cd200ccb290032009200dc0030c9a00147d48a910be62be200ac005001201d43778013001a000c022801114a6) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25981 : (runProg 6 (evenMask 217) (s25981,get4 s25981 0) p25981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s25981 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R Z4572 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,Z5396,Z1805,Z1805⟩,⟨(R Z2689 u50 50),Z7578,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u1 Z186 1),Z3833,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,(R (R Z4916 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2030,(R Z5718 u103 103),Z2030,Z2030⟩,(R u117 Z2836 117)⟩,⟨⟨(R Z466 u14 14),(R (R Z4113 u15 15) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1372,(R (R Z5001 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2236,Z6309,Z2236,Z2236⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4302,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1536 78),(R (R Z5138 u103 103) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2412,Z7079,Z2412,Z2412⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z4612,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),Z5481,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),Z7691,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z264,Z3877,Z264,Z264⟩,⟨(R u96 Z1219 96),(R (R Z4934 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2077 u103 103),(R Z5766 u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u128 Z2903 128)⟩,⟨⟨(R Z544 u79 79),(R Z4152 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1394,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1394,Z1394⟩,⟨Z2267,Z6484,Z2267,Z2267⟩,(R u128 Z3084 128)⟩,⟨⟨Z864,Z4354,Z864,Z864⟩,⟨(R u96 Z1583 96),Z5177,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2461,Z7158,Z2461,Z2461⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,Z4648,Z1115,Z1115⟩,⟨(R u117 Z1905 117),Z5557,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),Z7797,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3942,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1277 121),(R (R Z4952 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z5816,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z580 68),Z4190,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1432 96),(R (R Z5038 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2302 46),Z6592,(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z922,Z4404,Z922,Z922⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5267 u103 103),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2502 u110 110),Z7273,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1152,Z4716,Z1152,Z1152⟩,⟨Z1969,(R Z5671 u106 106),Z1969,Z1969⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1337,(R (R Z4971 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2210,Z6020,Z2210,Z2210⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 Z635 78),Z4244,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1498,Z5071,Z1498,Z1498⟩,⟨(R u46 Z2354 46),Z6944,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3263⟩,⟨⟨Z970,Z4510,Z970,Z970⟩,⟨(R Z1736 u50 50),Z5354,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2623,Z7455,Z2623,Z2623⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3598,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z4580 u106 106),Z1023,Z1023⟩,⟨(R Z1816 u103 103),Z5413,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u114 Z2695 114),Z7599,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,(R (R Z4920 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2038,(R Z5729 u103 103),Z2038,Z2038⟩,Z2859⟩,⟨⟨Z493,(R (R Z4118 u15 15) u79 79),Z493,Z493⟩,⟨Z1377,(R (R (R Z5005 u15 15) u79 79) u103 103),Z1377,Z1377⟩,⟨Z2240,Z6328,Z2240,Z2240⟩,(R u121 Z3029 121)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4314,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5152 u106 106),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2428,Z7112,Z2428,Z2428⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,Z4622,Z1076,Z1076⟩,⟨(R u68 Z1857 68),Z5492,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z7718,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨(R u96 Z1228 96),(R (R Z4938 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2081 u103 103),(R Z5781 u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z551 4),Z4162,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1410,(R (R Z5024 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2275,Z6513,Z2275,Z2275⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z888 u50 50),Z4364,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1590,(R Z5198 u106 106),Z1590,Z1590⟩,⟨(R u46 Z2469 46),Z7191,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3730,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1125,Z4669,Z1125,Z1125⟩,⟨(R Z1919 u103 103),Z5568,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7824,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4054 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,(R (R Z4957 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u46 Z2137 46),Z5822,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z587 68),Z4198,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R (R Z5048 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2321,Z6742,Z2321,Z2321⟩,(R u46 Z3178 46)⟩,⟨⟨Z941,Z4416,Z941,Z941⟩,⟨(R u96 Z1653 96),(R Z5275 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u114 Z2598 114),Z7400,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3797,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1157,Z4726,Z1157,Z1157⟩,⟨(R Z1974 u110 110),Z5685,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2806⟩,⟨⟨(R u1 Z392 1),(R (R Z4090 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z4976 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2217,Z6129,Z2217,Z2217⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z681 78),Z4252,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1507,Z5081,Z1507,Z1507⟩,⟨(R u46 Z2362 46),Z7006,(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u4 Z980 4),(R Z4534 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1760 u106 106),(R (R Z5363 u103 103) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2645,Z7476,Z2645,Z2645⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3609,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R Z4586 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),Z5450,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2701,Z7620,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z214 65),Z3861,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1198,(R (R Z4925 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2053,(R Z5744 u103 103),Z2053,Z2053⟩,(R Z2883 u64 64)⟩,⟨⟨Z517,Z4130,Z517,Z517⟩,⟨Z1386,(R (R (R Z5010 u15 15) u79 79) u103 103),Z1386,Z1386⟩,⟨Z2245,Z6361,Z2245,Z2245⟩,(R u121 Z3039 121)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4328 u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1553,Z5158,Z1553,Z1553⟩,⟨(R (R Z2451 u79 79) u103 103),Z7123,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3684,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,Z4636,Z1090,Z1090⟩,⟨(R u68 Z1863 68),Z5507,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z7745,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3885,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z4943 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z5789,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z560 4),Z4178,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),(R (R Z5028 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2290 u106 106),Z6541,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u114 Z897 114),(R Z4378 u103 103),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1605 u79 79),Z5208,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u128 Z2486 128),Z7221,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3745,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,Z4694,Z1129,Z1129⟩,⟨Z1937,Z5586,Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z7840,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4062 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,(R (R Z4962 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2151,Z5836,Z2151,Z2151⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨Z599,(R Z4214 u106 106),Z599,Z599⟩,⟨Z1470,(R (R Z5052 u15 15) u79 79),Z1470,Z1470⟩,⟨(R Z2344 u110 110),Z6845,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3232 u64 64)⟩,⟨⟨Z954,(R Z4474 u106 106),Z954,Z954⟩,⟨(R u65 Z1694 65),Z5297,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2602 114),Z7434,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R (R Z4905 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1982,Z5691,Z1982,Z1982⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z421 65),(R (R Z4096 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1347,Z1347⟩,⟨Z2222,Z6173,Z2222,Z2222⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4266,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5106,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u46 (R Z2374 u14 14) 46),Z7019,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u4 Z989 4),(R Z4542 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1773,(R Z5374 u106 106),Z1773,Z1773⟩,⟨(R Z2661 u113 113),Z7513,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z4596,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),(R Z5459 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,Z7647,Z2710,Z2710⟩⟩,⟨⟨(R Z250 u14 14),Z3873,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1212,(R (R Z4929 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2071,(R Z5759 u106 106),Z2071,Z2071⟩,(R u128 Z2899 128)⟩,⟨⟨Z535,Z4144,Z535,Z535⟩,⟨Z1390,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1390,Z1390⟩,⟨Z2256,Z6425,Z2256,Z2256⟩,Z3072⟩,⟨⟨(R u65 Z845 65),Z4336,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1571,Z5171,Z1571,Z1571⟩,⟨(R u46 Z2455 46),Z7134,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3708,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,Z4642,Z1101,Z1101⟩,⟨(R u53 Z1879 53),(R Z5534 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z7760,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3915,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z4948 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z5801,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z566 4),Z4183,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1426 96),(R (R Z5033 u15 15) u79 79),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2294 u106 106),Z6560,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u114 Z905 114),Z4387,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5250,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2497 128),Z7248,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3758,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,Z4704,Z1135,Z1135⟩,⟨Z1951,(R Z5665 u106 106),Z1951,Z1951⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u68 Z372 68),(R (R Z4074 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1328,(R (R Z4967 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2194,Z5894,Z2194,Z2194⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z631 78),Z4224,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1487,(R (R Z5056 u15 15) u79 79),Z1487,Z1487⟩,⟨(R u46 Z2349 46),Z6914,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3237⟩,⟨⟨Z966,Z4502,Z966,Z966⟩,⟨(R Z1706 u113 113),Z5331,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7441,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3827,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,(R (R (R Z4910 u15 15) u79 79) u103 103),Z1176,Z1176⟩,⟨Z1998,(R (R Z5710 u103 103) u106 106),Z1998,Z1998⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z428 65),(R (R Z4106 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R (R Z4997 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2228,Z6284,Z2228,Z2228⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4276 u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u96 Z1530 96),Z5129,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2404,Z7071,Z2404,Z2404⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u68 Z1004 68),(R Z4556 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,(R Z5380 u106 106),Z1789,Z1789⟩,⟨Z2666,Z7526,Z2666,Z2666⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z4574 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1813 u103 103),Z5398,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2690 u50 50),Z7582,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u1 Z192 1),Z3835,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1181,(R (R Z4917 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2032,(R Z5723 u103 103),Z2032,Z2032⟩,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z472 78),(R (R Z4114 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),Z1373,Z1373⟩,⟨Z2237,Z6313,Z2237,Z2237⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4305,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1537 96),(R Z5141 u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2413,Z7086,Z2413,Z2413⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z4614,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z5483,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z7692,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3878,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1222 96),(R (R Z4935 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2078 u103 103),(R Z5769 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2904⟩,⟨⟨(R Z545 u79 79),Z4156,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1398,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1398,Z1398⟩,⟨Z2268,Z6493,Z2268,Z2268⟩,Z3086⟩,⟨⟨Z869,Z4356,Z869,Z869⟩,⟨(R u96 Z1584 96),Z5188,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2463,Z7160,Z2463,Z2463⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,Z4656,Z1121,Z1121⟩,⟨(R u117 Z1907 117),Z5559,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z7800,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3966,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R (R Z4954 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z5818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z581 68),Z4192,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1433 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 Z2304 46),Z6653,(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z935,Z4406,Z935,Z935⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5269 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7275,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3432⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3793,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,Z4718,Z1153,Z1153⟩,⟨(R Z1971 u110 110),Z5672,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨Z384,(R (R (R Z4084 u15 15) u79 79) u106 106),Z384,Z384⟩,⟨Z1338,(R (R Z4972 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2212,Z6061,Z2212,Z2212⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z651 u79 79),Z4246,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1499,(R Z5078 u106 106),Z1499,Z1499⟩,⟨(R u46 Z2356 46),Z6965,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u4 Z973 4),Z4512,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1737 u50 50),Z5355,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2634,Z7458,Z2634,Z2634⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3599,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R Z4581 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨(R u114 Z2696 114),Z7602,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3858,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1189,(R (R Z4921 u15 15) u79 79),Z1189,Z1189⟩,⟨Z2040,(R Z5730 u103 103),Z2040,Z2040⟩,Z2878⟩,⟨⟨Z509,(R (R Z4120 u15 15) u79 79),Z509,Z509⟩,⟨Z1379,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1379,Z1379⟩,⟨Z2241,Z6329,Z2241,Z2241⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z797 78),Z4316,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5153 u106 106),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2433,Z7119,Z2433,Z2433⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1078,Z4624,Z1078,Z1078⟩,⟨(R u68 Z1859 68),Z5493,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z7720,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1231,(R (R Z4940 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2082,(R Z5783 u106 106),Z2082,Z2082⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z554 4),Z4170,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),(R (R Z5025 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2276,Z6524,Z2276,Z2276⟩,Z3092⟩,⟨⟨(R Z889 u50 50),Z4366,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1592,Z5200,Z1592,Z1592⟩,⟨Z2472,Z7193,Z2472,Z2472⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3732,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1126,Z4670,Z1126,Z1126⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨Z2753,Z7830,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4056 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R (R Z4958 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2140,Z5830,Z2140,Z2140⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z589 68),Z4206,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1455,(R (R Z5049 u15 15) u79 79),Z1455,Z1455⟩,⟨Z2334,Z6800,Z2334,Z2334⟩,(R Z3180 u64 64)⟩,⟨⟨Z943,Z4418,Z943,Z943⟩,⟨(R u1 Z1663 1),Z5285,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2599 114),Z7401,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,Z4730,Z1158,Z1158⟩,⟨(R Z1975 u110 110),Z5686,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u1 Z398 1),(R (R Z4091 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1342,(R (R Z4977 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2219,Z6141,Z2219,Z2219⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u78 Z683 78),Z4254,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1509,Z5086,Z1509,Z1509⟩,⟨(R u46 Z2365 46),Z7009,(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u4 Z982 4),(R Z4536 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,(R Z5366 u103 103),Z1765,Z1765⟩,⟨Z2646,Z7477,Z2646,Z2646⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R Z4588 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1828 4),Z5453,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2704 114),Z7624,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z225,Z3862,Z225,Z225⟩,⟨(R Z1207 u32 32),(R (R (R Z4926 u15 15) u79 79) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2067,(R Z5748 u103 103),Z2067,Z2067⟩,(R u128 Z2893 128)⟩,⟨⟨(R Z518 u15 15),Z4132,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1387,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1387,Z1387⟩,⟨Z2248,Z6377,Z2248,Z2248⟩,(R u121 Z3040 121)⟩,⟨⟨(R u1 Z814 1),(R Z4330 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1564,Z5163,Z1564,Z1564⟩,⟨(R (R Z2452 u79 79) u103 103),Z7128,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3686,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,Z4638,Z1098,Z1098⟩,⟨(R u68 Z1864 68),Z5525,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z7751,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3886,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1248 57),(R (R Z4944 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z5794,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z561 4),Z4180,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1421 96),(R (R Z5029 u15 15) u79 79),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2291 u106 106),Z6545,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3098⟩,⟨⟨(R u114 Z899 114),(R Z4382 u106 106),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5211 u103 103),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2487,Z7225,Z2487,Z2487⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3746,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1130,Z4698,Z1130,Z1130⟩,⟨(R u46 Z1939 46),(R Z5656 u103 103),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2761 53),Z7846,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4064 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,(R (R Z4963 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u46 Z2154 46),Z5837,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z2946⟩,⟨⟨Z618,(R Z4216 u106 106),Z618,Z618⟩,⟨Z1471,(R (R Z5053 u15 15) u79 79),Z1471,Z1471⟩,⟨(R Z2345 u110 110),Z6895,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z3233 u64 64)⟩,⟨⟨Z956,(R Z4476 u106 106),Z956,Z956⟩,⟨(R u65 Z1698 65),Z5308,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2606 114),Z7435,(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R (R Z4906 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1984,Z5692,Z1984,Z1984⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z422 65),(R (R Z4101 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R (R Z4993 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2223,Z6193,Z2223,Z2223⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4273 u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u96 Z1527 96),Z5108,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2401,Z7028,Z2401,Z2401⟩,(R u128 Z3307 128)⟩,⟨⟨(R u4 Z990 4),(R Z4544 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1782,(R Z5375 u106 106),Z1782,Z1782⟩,⟨(R Z2662 u113 113),Z7516,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z4604,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R Z5469 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2717,Z7657,Z2717,Z2717⟩⟩,⟨⟨Z251,Z3874,Z251,Z251⟩,⟨(R u96 Z1213 96),(R (R Z4930 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2072,(R Z5761 u106 106),Z2072,Z2072⟩,(R u128 Z2900 128)⟩,⟨⟨(R Z540 u79 79),(R Z4146 u103 103),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1391,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1391,Z1391⟩,⟨Z2258,Z6440,Z2258,Z2258⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z849 65),Z4342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5173,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u46 Z2456 46),Z7139,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3710,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,Z4643,Z1103,Z1103⟩,⟨(R u53 Z1885 53),(R Z5535 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z7784,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3926,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R (R Z4949 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),Z5809,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2929 57)⟩,⟨⟨Z569,Z4184,Z569,Z569⟩,⟨(R u96 Z1427 96),(R (R Z5034 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2295,Z6561,Z2295,Z2295⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u114 Z908 114),Z4388,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5254,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2498,Z7252,Z2498,Z2498⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3762,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,Z4706,Z1137,Z1137⟩,⟨Z1954,(R Z5667 u106 106),Z1954,Z1954⟩,(R u117 Z2782 117)⟩,⟨⟨(R u68 Z373 68),(R (R Z4076 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1330,(R (R (R Z4968 u15 15) u79 79) u103 103),Z1330,Z1330⟩,⟨Z2196,Z5914,Z2196,Z2196⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z632 78),Z4236,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1495,Z5058,Z1495,Z1495⟩,⟨(R u46 Z2350 46),Z6934,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u128 Z3243 128)⟩,⟨⟨Z967,Z4504,Z967,Z967⟩,⟨Z1712,Z5333,Z1712,Z1712⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7447,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3495⟩⟩,⟨⟨⟨Z175,Z3828,Z175,Z175⟩,⟨Z1177,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1177,Z1177⟩,⟨Z2000,(R (R Z5713 u103 103) u106 106),Z2000,Z2000⟩,(R u53 Z2821 53)⟩,⟨⟨Z440,(R (R Z4108 u15 15) u79 79),Z440,Z440⟩,⟨Z1365,(R (R Z4998 u15 15) u79 79),Z1365,Z1365⟩,⟨Z2230,Z6293,Z2230,Z2230⟩,(R u57 Z3012 57)⟩,⟨⟨Z758,Z4282,Z758,Z758⟩,⟨Z1531,Z5130,Z1531,Z1531⟩,⟨Z2406,Z7072,Z2406,Z2406⟩,(R u128 Z3311 128)⟩,⟨⟨(R u68 Z1006 68),(R Z4562 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1791,Z5390,Z1791,Z1791⟩,⟨Z2671,Z7540,Z2671,Z2671⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z4576 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1814 u103 103),Z5401,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u114 Z2693 114),Z7588,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z4918 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2033,(R Z5724 u103 103),Z2033,Z2033⟩,(R u117 Z2845 117)⟩,⟨⟨(R u78 Z478 78),(R (R Z4115 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1375,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1375,Z1375⟩,⟨Z2238,Z6321,Z2238,Z2238⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4310,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5149 u106 106),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2415,Z7089,Z2415,Z2415⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R u117 Z1069 117),Z4616,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),Z5487,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z7699,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3879,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1223 96),(R (R Z4936 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2079 u103 103),(R Z5770 u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u128 Z2905 128)⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,⟨Z1403,(R (R Z5021 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2273,Z6501,Z2273,Z2273⟩,Z3087⟩,⟨⟨Z885,Z4358,Z885,Z885⟩,⟨(R u96 Z1586 96),Z5192,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u46 Z2465 46),Z7164,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,Z4666,Z1123,Z1123⟩,⟨(R u117 Z1914 117),Z5564,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z7805,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4050 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z4955 u15 15) u79 79) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z5819,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z583 68),Z4194,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1444,(R (R Z5040 u15 15) u79 79),Z1444,Z1444⟩,⟨Z2308,Z6664,Z2308,Z2308⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z938,Z4410,Z938,Z938⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5270 u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7278,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3794,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,Z4720,Z1155,Z1155⟩,⟨(R Z1972 u110 110),Z5673,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 Z2787 117)⟩,⟨⟨Z387,(R (R Z4086 u15 15) u79 79),Z387,Z387⟩,⟨Z1339,(R (R Z4974 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2213,Z6077,Z2213,Z2213⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 Z679 78),Z4248,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1500,Z5079,Z1500,Z1500⟩,⟨(R u46 Z2359 46),Z6968,(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R u128 Z3295 128)⟩,⟨⟨(R u4 Z976 4),(R Z4520 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u114 Z1744 114),Z5356,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2635,Z7471,Z2635,Z2635⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3601,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R Z4582 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R Z5443 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z7603,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z212 65),Z3859,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1192,(R (R Z4922 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2044,(R Z5731 u103 103),Z2044,Z2044⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z514 u15 15),Z4122,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1381,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1381,Z1381⟩,⟨Z2242,Z6337,Z2242,Z2242⟩,(R u121 Z3037 121)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4322,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u78 Z1543 78),(R Z5155 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2439,Z7120,Z2439,Z2439⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,Z4632,Z1087,Z1087⟩,⟨(R u68 Z1860 68),Z5504,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z7724,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3883,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1235,(R (R (R Z4941 u15 15) u79 79) u103 103),Z1235,Z1235⟩,⟨Z2083,(R Z5784 u106 106),Z2083,Z2083⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z555 4),Z4172,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1418,(R (R Z5026 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2278,Z6533,Z2278,Z2278⟩,Z3093⟩,⟨⟨Z891,Z4368,Z891,Z891⟩,⟨Z1594,Z5201,Z1594,Z1594⟩,⟨(R Z2479 u64 64),Z7197,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3733,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1127,Z4671,Z1127,Z1127⟩,⟨(R u46 Z1926 46),Z5582,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2755 53),Z7834,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4058 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z4959 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u46 Z2147 46),Z5833,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z590 68),(R Z4210 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1464,(R (R Z5050 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2336,Z6842,Z2336,Z2336⟩,(R Z3209 u110 110)⟩,⟨⟨Z948,Z4420,Z948,Z948⟩,⟨(R u65 Z1689 65),Z5290,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2600 114),Z7412,(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3800,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,Z4732,Z1161,Z1161⟩,⟨(R Z1976 u110 110),Z5688,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z415 65),(R (R Z4092 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1343,(R (R Z4978 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2220,Z6145,Z2220,Z2220⟩,Z2999⟩,⟨⟨(R u78 Z689 78),Z4256,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1518,Z5087,Z1518,Z1518⟩,⟨(R u46 (R Z2370 u14 14) 46),Z7010,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u4 Z984 4),(R Z4538 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1770,(R Z5371 u103 103),Z1770,Z1770⟩,⟨Z2649,Z7480,Z2649,Z2649⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),Z4590,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R Z5456 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2706 114),Z7644,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z228,Z3866,Z228,Z228⟩,⟨(R u96 Z1210 96),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2068,(R Z5752 u103 103),Z2068,Z2068⟩,(R u128 Z2894 128)⟩,⟨⟨(R Z519 u15 15),Z4134,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1388,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1388,Z1388⟩,⟨Z2252,Z6392,Z2252,Z2252⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z840 65),(R Z4332 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,Z5165,Z1566,Z1566⟩,⟨(R (R Z2453 u79 79) u103 103),Z7131,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,Z4640,Z1099,Z1099⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z7754,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3902,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),(R (R Z4945 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2093 57),Z5795,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z563 4),Z4181,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1423,(R (R Z5031 u15 15) u79 79),Z1423,Z1423⟩,⟨(R Z2292 u106 106),Z6549,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3102⟩,⟨⟨Z901,(R Z4384 u106 106),Z901,Z901⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5215,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2488 128),Z7238,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3749,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1132,Z4700,Z1132,Z1132⟩,⟨(R u46 Z1942 46),(R Z5661 u103 103),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z367 68),(R (R Z4066 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1312,(R (R Z4964 u15 15) u79 79),Z1312,Z1312⟩,⟨Z2160,Z5845,Z2160,Z2160⟩,(R u57 Z2947 57)⟩,⟨⟨Z619,Z4220,Z619,Z619⟩,⟨Z1472,(R (R Z5054 u15 15) u79 79),Z1472,Z1472⟩,⟨(R Z2346 u110 110),Z6898,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3234 u64 64)⟩,⟨⟨Z961,Z4486,Z961,Z961⟩,⟨(R u65 Z1700 65),Z5320,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7438,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3823,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1169,(R (R Z4907 u15 15) u79 79),Z1169,Z1169⟩,⟨Z1986,Z5706,Z1986,Z1986⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z424 65),(R (R Z4103 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z4994 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2224,Z6224,Z2224,Z2224⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4274 u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u96 Z1528 96),Z5114,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2402,Z7034,Z2402,Z2402⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u68 Z999 68),(R Z4552 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,(R Z5378 u106 106),Z1787,Z1787⟩,⟨(R Z2663 u113 113),Z7522,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z4608,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),Z5474,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z7673,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3875,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1216 96),(R (R Z4932 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2073,(R Z5763 u106 106),Z2073,Z2073⟩,Z2901⟩,⟨⟨(R Z541 u79 79),(R Z4149 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1392,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1392,Z1392⟩,⟨Z2261,Z6453,Z2261,Z2261⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z854 65),Z4344,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1580 96),Z5174,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u46 Z2458 46),Z7146,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,Z4644,Z1108,Z1108⟩,⟨(R u53 Z1887 53),(R Z5547 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2743 117),Z7788,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3930 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1274 121),(R (R Z4950 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z5811,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z574 68),Z4186,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1429,(R (R Z5035 u15 15) u79 79),Z1429,Z1429⟩,⟨(R u46 Z2296 46),Z6577,(R u46 Z2296 46),(R u46 Z2296 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z911,Z4390,Z911,Z911⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5265 u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2499 128),Z7254,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,Z4708,Z1146,Z1146⟩,⟨Z1957,(R Z5668 u106 106),Z1957,Z1957⟩,(R u117 Z2783 117)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4078 u15 15) u79 79) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1335,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1335,Z1335⟩,⟨Z2198,Z5989,Z2198,Z2198⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z633 78),Z4238,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1496,(R Z5063 u106 106),Z1496,Z1496⟩,⟨(R u46 Z2351 46),Z6940,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u128 Z3245 128)⟩,⟨⟨Z968,Z4506,Z968,Z968⟩,⟨Z1734,Z5339,Z1734,Z1734⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7448,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3829,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,(R (R Z4913 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2001,(R (R Z5715 u103 103) u106 106),Z2001,Z2001⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z461 u14 14),(R (R Z4110 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1367,(R (R Z4999 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2233,Z6301,Z2233,Z2233⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4296,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1532 78),Z5131,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2407,Z7076,Z2407,Z2407⟩,Z3317⟩,⟨⟨(R u68 Z1008 68),(R Z4564 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1793,Z5393,Z1793,Z1793⟩,⟨Z2683,Z7552,Z2683,Z2683⟩,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z4578 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,Z5402,Z1815,Z1815⟩,⟨(R u114 Z2694 114),Z7595,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3841,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1185,(R (R Z4919 u15 15) u79 79),Z1185,Z1185⟩,⟨Z2036,(R Z5725 u103 103),Z2036,Z2036⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z490 u106 106),(R (R Z4116 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1376,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1376,Z1376⟩,⟨Z2239,Z6325,Z2239,Z2239⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4312,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1539 96),(R Z5150 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2418,Z7108,Z2418,Z2418⟩,Z3327⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,Z4620,Z1070,Z1070⟩,⟨(R u68 Z1854 68),Z5489,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z7707,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3880,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1226 96),(R (R Z4937 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2080 u103 103),(R Z5772 u106 106),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z2908⟩,⟨⟨(R u4 Z548 4),Z4160,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1404,(R (R Z5022 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2274,Z6509,Z2274,Z2274⟩,Z3088⟩,⟨⟨(R Z887 u50 50),Z4362,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1588 96),Z5193,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u46 Z2467 46),Z7189,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,Z4668,Z1124,Z1124⟩,⟨(R u117 Z1917 117),Z5567,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z7820,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4052 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1288,Z1288⟩,⟨(R Z2131 u106 106),Z5821,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z586 68),Z4196,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R Z5041 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2313,Z6680,Z2313,Z2313⟩,Z3158⟩,⟨⟨Z940,Z4414,Z940,Z940⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5273 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7280,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3795,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1156,Z4724,Z1156,Z1156⟩,⟨Z1973,Z5680,Z1973,Z1973⟩,(R u117 Z2789 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4088 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,(R (R Z4975 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2216,Z6092,Z2216,Z2216⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u78 Z680 78),Z4250,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1505,Z5080,Z1505,Z1505⟩,⟨(R u46 Z2360 46),Z6979,(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u4 Z978 4),(R Z4524 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u114 Z1750 114),Z5361,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2639,Z7474,Z2639,Z2639⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z4584 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),Z5447,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2700,Z7618,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z213 65),Z3860,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1195,(R (R Z4923 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2052,(R Z5737 u103 103),Z2052,Z2052⟩,(R Z2881 u64 64)⟩,⟨⟨(R Z515 u15 15),Z4126,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1384,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1384,Z1384⟩,⟨Z2243,Z6340,Z2243,Z2243⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z799 78),Z4324,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1545 78),Z5157,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7122,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z4634,Z1088,Z1088⟩,⟨(R u68 Z1862 68),Z5505,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2734 53),Z7736,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3884,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1239 57),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z5785 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z557 4),Z4174,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),(R (R Z5027 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2289 u106 106),Z6537,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u128 Z3095 128)⟩,⟨⟨Z895,Z4374,Z895,Z895⟩,⟨Z1597,Z5204,Z1597,Z1597⟩,⟨Z2485,Z7217,Z2485,Z2485⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1128,Z4672,Z1128,Z1128⟩,⟨(R u46 Z1935 46),Z5583,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2756 53),Z7835,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4060 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R (R Z4961 u15 15) u79 79),Z1305,Z1305⟩,⟨(R u46 Z2149 46),Z5834,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z592 68),(R Z4212 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,(R (R Z5051 u15 15) u79 79),Z1469,Z1469⟩,⟨(R Z2342 u110 110),Z6843,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3211⟩,⟨⟨Z950,(R Z4472 u103 103),Z950,Z950⟩,⟨(R u65 Z1692 65),Z5296,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2601 114),Z7414,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1162,(R (R Z4904 u15 15) u79 79),Z1162,Z1162⟩,⟨Z1978,Z5689,Z1978,Z1978⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z418 65),(R (R Z4094 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1346,Z1346⟩,⟨Z2221,Z6160,Z2221,Z2221⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z699 78),Z4258,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5095,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u46 (R Z2371 u14 14) 46),Z7013,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u4 Z987 4),(R Z4540 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1771,(R Z5373 u106 106),Z1771,Z1771⟩,⟨(R Z2660 u113 113),Z7481,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),Z4592,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R Z5457 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2709,Z7646,Z2709,Z2709⟩⟩,⟨⟨(R Z249 u14 14),Z3868,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1211,(R (R Z4928 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2070,(R Z5757 u106 106),Z2070,Z2070⟩,Z2895⟩,⟨⟨Z529,Z4142,Z529,Z529⟩,⟨Z1389,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1389,Z1389⟩,⟨Z2254,Z6409,Z2254,Z2254⟩,Z3052⟩,⟨⟨(R u65 Z843 65),Z4334,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,Z5170,Z1568,Z1568⟩,⟨Z2454,Z7132,Z2454,Z2454⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨Z1100,Z4641,Z1100,Z1100⟩,⟨(R u53 Z1874 53),Z5531,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z7756,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3910,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),(R (R Z4947 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z5797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z564 4),Z4182,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1424,(R (R Z5032 u15 15) u79 79),Z1424,Z1424⟩,⟨Z2293,Z6557,Z2293,Z2293⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u114 Z903 114),Z4386,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u96 Z1640 96),Z5221,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u128 Z2490 128),Z7242,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1134,Z4702,Z1134,Z1134⟩,⟨Z1947,(R Z5664 u106 106),Z1947,Z1947⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z4068 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,(R (R Z4965 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2189,Z5852,Z2189,Z2189⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4222,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1473,(R (R Z5055 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2347,Z6912,Z2347,Z2347⟩,(R Z3235 u64 64)⟩,⟨⟨Z964,Z4498,Z964,Z964⟩,⟨(R u65 Z1703 65),Z5326,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7439,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3826,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1175,(R (R Z4909 u15 15) u79 79),Z1175,Z1175⟩,⟨Z1995,Z5707,Z1995,Z1995⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z427 65),(R (R Z4104 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,(R (R Z4995 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2225,Z6253,Z2225,Z2225⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4275 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5128 u106 106),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2403,Z7068,Z2403,Z2403⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u68 Z1002 68),(R Z4554 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,(R Z5379 u106 106),Z1788,Z1788⟩,⟨(R Z2665 u113 113),Z7525,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z4609,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),Z5478,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z7688,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3876,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1217 96),(R (R Z4933 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2076,(R Z5764 u106 106),Z2076,Z2076⟩,(R u128 Z2902 128)⟩,⟨⟨Z543,(R Z4150 u106 106),Z543,Z543⟩,⟨Z1393,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1393,Z1393⟩,⟨Z2264,Z6473,Z2264,Z2264⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z859 u113 113),Z4350,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1581 96),Z5176,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2459,Z7155,Z2459,Z2459⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3721,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z4646,Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z5552,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z7794,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3938,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1276 121),(R (R Z4951 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z5812,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z577 68),Z4188,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2299 46),Z6581,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z917,Z4394,Z917,Z917⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5266 u103 103),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2500 128),Z7259,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3787,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,Z4714,Z1151,Z1151⟩,⟨Z1963,(R Z5670 u106 106),Z1963,Z1963⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1336,(R (R Z4970 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2207,Z5993,Z2207,Z2207⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z634 78),Z4242,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1497,Z5066,Z1497,Z1497⟩,⟨(R u46 Z2353 46),Z6943,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u128 Z3247 128)⟩,⟨⟨Z969,Z4508,Z969,Z969⟩,⟨(R Z1735 u50 50),(R Z5353 u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2613,Z7450,Z2613,Z2613⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3830,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1179,(R (R Z4914 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2002,(R Z5717 u103 103),Z2002,Z2002⟩,(R u117 Z2833 117)⟩,⟨⟨(R Z462 u14 14),(R (R Z4112 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1370,(R (R Z5000 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2234,Z6305,Z2234,Z2234⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4298,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u78 Z1534 78),Z5136,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2409,Z7077,Z2409,Z2409⟩,Z3319⟩,⟨⟨(R u68 Z1010 68),(R Z4570 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1799,Z5395,Z1799,Z1799⟩,⟨Z2684,Z7575,Z2684,Z2684⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25981 ok25981)
