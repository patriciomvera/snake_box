import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s25419 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 12080332852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 1022425977802244128) (lf 5436416071) (lf 5436416071)) (node (lf 7584211023) (lf 8560262115688654241824) (lf 7584211023) (lf 7584211023))) (node (node (lf 1646737) (lf 86869740339207) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 15301640276) (lf 103915728511117) (lf 103915728511117)) (node (lf 132505178595529) (lf 122058407960636) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121131061) (lf 1153049060572987452) (lf 8121131061) (lf 8121131061))) (node (node (lf 5570224147) (lf 117656804573260) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 1144027563506221134) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966972575) (lf 1044957168736731148) (lf 14966972575) (lf 14966972575)) (lf 1720444884832141422)) (node (node (lf 10403094669) (lf 94568603549726) (lf 10403094669) (lf 10403094669)) (node (lf 9224218816401005428890) (lf 1022435872064864268) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66528037642341) (lf 1153006177068728342) (lf 66528037642341) (lf 66528037642341)) (lf 3457325))) (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 8855473082258443518004) (lf 1368227) (lf 1368227)) (node (lf 14564335817) (lf 1022431475628900388) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 1153049058962374692) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 98961684070407) (lf 11476885643) (lf 11476885643)) (node (lf 16040468647) (lf 16643981402) (lf 16040468647) (lf 16040468647)) (node (lf 12544308436063486623764) (lf 1044959921273897028) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800663) (lf 8560262135479863541828) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147957909) (lf 113258758373454) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 1117019159478976596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777825) (lf 6936696425724523053070) (lf 1777825) (lf 1777825)) (lf 3416479)) (node (node (lf 1302559) (lf 126454441230366) (lf 1302559) (lf 1302559)) (node (lf 174830805049374) (lf 1022425976594284558) (lf 174830805049374) (lf 174830805049374)) (node (lf 9150666052579048063176) (lf 1153030366324899862) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522875))) (node (node (node (lf 122887) (lf 3375481) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 1080966172667117626) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 1044959919260631078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8892402629997261095088) (lf 999900284157624368) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892722831) (lf 622599) (lf 13892722831) (lf 13892722831)) (node (lf 62125695672337) (lf 139654620758136) (lf 62125695672337) (lf 62125695672337)) (node (lf 8191327264458147414166) (lf 1044959922616074328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872496543863466164312)) (node (node (lf 2214797335) (lf 117656804884566) (lf 2214797335) (lf 2214797335)) (node (lf 855785096216887446) (lf 1035953265466703962) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1859747) (lf 999903580410855438) (lf 1859747) (lf 1859747)) (lf 3293455)) (node (node (lf 105014032031887) (lf 9371909846634584522782) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729795) (lf 124809469132820) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 999902481704517658) (lf 1958125) (lf 1958125)) (lf 3457357))) (node (node (node (lf 335889) (lf 3441023) (lf 335889) (lf 335889)) (node (lf 1400971) (lf 15435874380) (lf 1400971) (lf 1400971)) (node (lf 122609439662223) (lf 1022431476971077688) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007219) (lf 1153024871048380472) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 15436128358) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 1117018059967332428) (lf 3959840787) (lf 3959840787)) (node (lf 16711885015) (lf 7674566187574735667212) (lf 16711885015) (lf 16711885015)) (lf 9445854497302006923448)) (node (node (lf 14563942553) (lf 1080990361923141639) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280873) (lf 1022395190134030348) (lf 136901614280873) (lf 136901614280873)) (node (lf 9003074083391570215076) (lf 7969714097152671875092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211553)) (node (node (lf 158331889188880) (lf 11543347244) (lf 158331889188880) (lf 158331889188880)) (node (lf 98530627489893313900199942) (lf 846761398985261082) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194661) (lf 7969822190140798730272) (lf 7584194661) (lf 7584194661)) (lf 3408215)))) (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 138003608764448) (lf 5973286981) (lf 5973286981)) (node (lf 16175194343) (lf 1153012775078117412) (lf 16175194343) (lf 16175194343))) (node (node (lf 7379454317793767374980) (lf 11543814188) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 1015892) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948497) (lf 1130531062436134972) (lf 16174948497) (lf 16174948497)) (node (lf 7852564565) (lf 999913479236878398) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013707411) (lf 126452763508812) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 9371972923417646891086) (lf 101716973740181) (lf 101716973740181)) (node (lf 140202699514015) (lf 5682272792713718054926) (lf 140202699514015) (lf 140202699514015)) (lf 14093884496544902529086)) (node (node (lf 1269901) (lf 774706005648179230) (lf 1269901) (lf 1269901)) (node (lf 68723570860085) (lf 140754333827084) (lf 68723570860085) (lf 68723570860085)) (node (lf 108807751456828358694338600) (lf 1153009475603660822) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260721))) (node (node (node (lf 1597587) (lf 3506539) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 12482871354) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 140752723410980) (lf 1663051) (lf 1663051)) (node (lf 132507192074417) (lf 1153022670817132582) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9887797105876965343236) (lf 1116991671687872519) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11476983951) (lf 131956697071716) (lf 11476983951) (lf 11476983951)) (node (lf 12618104419557713788998) (lf 1022435875957178438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130775) (lf 999917877820325958) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517438318590189256710) (lf 9060434004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308723) (lf 139646433460308) (lf 12819308723) (lf 12819308723)) (node (lf 17248755921) (lf 999887087736193038) (lf 17248755921) (lf 17248755921)) (lf 3211529)) (node (node (lf 18144022421519) (lf 139648580960286) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325087) (lf 1044959917650018318) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579047833768) (lf 140752387751958) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567))) (node (node (node (lf 1171591) (lf 3473785) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 1144016568389894202) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551622) (lf 846773493613166640) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974965) (lf 1153025970023153712) (lf 974965) (lf 974965))) (node (node (lf 13892837519) (lf 13825531982) (lf 13892837519) (lf 13892837519)) (node (lf 11216124826914660876304) (lf 125351037141068) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 17181728990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775325369)) (node (node (lf 3825410069) (lf 126452897726554) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287171734) (lf 126452159529050) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 107598678076773038304280644) (lf 1153030365788028942) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077)) (node (node (lf 7010483411371519295630) (lf 1144001175227154462) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55531042021443) (lf 1022401787874983958) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941675) (lf 999907979262738458) (lf 1941675) (lf 1941675)) (lf 3457359))) (node (node (node (lf 598057) (lf 810734797835190279) (lf 598057) (lf 598057)) (node (lf 33538124898341) (lf 17046683724) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 140752723574840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 140752388030520) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 16644087928) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 126452159529036) (lf 12148170899) (lf 12148170899)) (node (lf 16711885001) (lf 1153011673955860492) (lf 16711885001) (lf 16711885001)) (lf 1040507)) (node (node (lf 50031738707979) (lf 126452159528967) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638710399027) (lf 1022405085738827788) (lf 34638710399027) (lf 34638710399027)) (node (lf 108203214782563847118798886) (lf 1153018271562596372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326241)) (node (node (lf 1319065) (lf 125355869110316) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 124809469181978) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389501029) (lf 1153024869437767712) (lf 8389501029) (lf 8389501029)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 98964368621620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 1022408385884373028) (lf 7047159881) (lf 7047159881)) (node (lf 17114718439) (lf 999902482375606308) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 1035922481221517356) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 126458199326806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 1022431477373730878) (lf 6107603027) (lf 6107603027)) (node (lf 16712114357) (lf 1044957172092174398) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161207443) (lf 9060712524) (lf 14161207443) (lf 14161207443)) (node (lf 134702859493557) (lf 117656066375764) (lf 134702859493557) (lf 134702859493557)) (node (lf 2105567) (lf 999881590177972238) (lf 2105567) (lf 2105567)) (lf 9408965512754617893054)) (node (node (lf 12684894349) (lf 102265185058846) (lf 12684894349) (lf 12684894349)) (node (lf 1423205656064114732) (lf 1022405085873045518) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 136905372803303) (lf 1153018271696814102) (lf 136905372803303) (lf 136905372803303)) (lf 3211577))) (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 12482986042) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 846767996055027750) (lf 6107521091) (lf 6107521091)) (node (lf 132507057856689) (lf 999903582021468198) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11611021453) (lf 102263507484730) (lf 11611021453) (lf 11611021453)) (node (lf 855780697633505422) (lf 131956831289446) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122610110881991) (lf 140754334302278) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089207) (lf 8560262142076933308496) (lf 2089207) (lf 2089207))) (node (node (lf 118208171548823) (lf 126452897726548) (lf 118208171548823) (lf 118208171548823)) (node (lf 16577454265) (lf 1144031961552732246) (lf 16577454265) (lf 16577454265)) (node (lf 1153043564894748832) (lf 999890386271125518) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3326217)) (node (node (lf 34636696870935) (lf 86869740716062) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 1022407285298987028) (lf 17114325151) (lf 17114325151)) (node (lf 892971) (lf 999887088541499418) (lf 892971) (lf 892971)) (lf 3260741))) (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 15637881001) (lf 8486529196882861523002) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945547) (lf 138003608895536) (lf 122609573945547) (lf 122609573945547)) (node (lf 974899) (lf 999913478297354288) (lf 974899) (lf 974899))) (node (node (lf 2214731791) (lf 14362386518) (lf 2214731791) (lf 2214731791)) (node (lf 16174686377) (lf 8322187340) (lf 16174686377) (lf 16174686377)) (node (lf 66526426865689) (lf 5903597691702104670220) (lf 66526426865689) (lf 66526426865689)) (lf 141303956185305)) (node (node (lf 5973155865) (lf 139646433181703) (lf 5973155865) (lf 5973155865)) (node (lf 1405154423310975000) (lf 9150621013826612281444) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 134705812644037) (lf 1153040261392826382) (lf 134705812644037) (lf 134705812644037)) (lf 3211543)) (node (node (lf 8191210140627843072142) (lf 9372026940224896368670) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 846759199962005526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958059) (lf 140752387784730) (lf 1958059) (lf 1958059)) (lf 3244369))) (node (node (node (lf 1384583) (lf 86870478979102) (lf 1384583) (lf 1384583)) (node (lf 33538124849165) (lf 125358150811726) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 1022424880169648188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 999906882032795708) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 1015815) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 1035941170838667342) (lf 12550824099) (lf 12550824099)) (node (lf 1558312547387064346) (lf 999900281741705228) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 2056379)) (node (node (lf 10671579275) (lf 131950456045680) (lf 10671579275) (lf 10671579275)) (node (lf 32439015923739) (lf 1022418279878557708) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076870068535266394278) (lf 999903580813508628) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227941)) (node (node (lf 11208532131) (lf 139649520484396) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1022407286104293408) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389500973) (lf 999906880153747488) (lf 8389500973) (lf 8389500973)) (lf 3342681)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 1144013269855010868) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 1022420480512458788) (lf 15638012103) (lf 15638012103)) (node (lf 2089199) (lf 999907979933827108) (lf 2089199) (lf 2089199))) (node (node (lf 11476770955) (lf 12080021509) (lf 11476770955) (lf 11476770955)) (node (lf 12819243179) (lf 139652339056726) (lf 12819243179) (lf 12819243179)) (node (lf 117661905731730) (lf 1044959920871243838) (lf 117661905731730) (lf 117661905731730)) (node (lf 8523817079) (lf 8560181070686570725444) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981044251920580612) (lf 1026933973798649934) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996881045) (lf 1080989262411497556) (lf 103915996881045) (lf 103915996881045)) (node (lf 17248805073) (lf 7010456380421731205134) (lf 17248805073) (lf 17248805073)) (lf 17249018097)) (node (node (lf 1220749) (lf 10603888670) (lf 1220749) (lf 1220749)) (node (lf 103916332548268) (lf 1022418280012775438) (lf 103916332548268) (lf 103916332548268)) (node (lf 132506789388489) (lf 1153024868766679062) (lf 132506789388489) (lf 132506789388489)) (lf 3326265))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 136351925076026) (lf 3825606697) (lf 3825606697)) (node (lf 113263322349706) (lf 1022435873809694758) (lf 113263322349706) (lf 113263322349706)) (node (lf 132506789224625) (lf 1153035864956862502) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961376916589078724614) (lf 102263507877946) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071961176731336846) (lf 136355548954736) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 118211661586583) (lf 140752723771472) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 140752388292696) (lf 2039929) (lf 2039929))) (node (node (lf 14429708439) (lf 139646903238740) (lf 14429708439) (lf 14429708439)) (node (lf 12013854871) (lf 9371972927815693402198) (lf 12013854871) (lf 12013854871)) (node (lf 811043) (lf 1153022669206519822) (lf 811043) (lf 811043)) (lf 3260685)) (node (node (lf 88521357615247) (lf 1144001175227105310) (lf 88521357615247) (lf 88521357615247)) (node (lf 5570617411) (lf 1022420479438716948) (lf 5570617411) (lf 5570617411)) (node (lf 909355) (lf 999895884634652698) (lf 909355) (lf 909355)) (lf 3211591))) (node (node (node (lf 598023) (lf 3506557) (lf 598023) (lf 598023)) (node (lf 11611234467) (lf 688204) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945487) (lf 140749300523056) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023669) (lf 1044957171152650288) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1106010) (lf 3288473613) (lf 3288473613)) (node (lf 1080961228892078224) (lf 8322236492) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103972048106303450790821912) (lf 5903624713299868942348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 9445854497302812360920)) (node (node (lf 14563877015) (lf 1117018059967332359) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 1117019159747559526) (lf 12416622745) (lf 12416622745)) (node (lf 9003074085041039229124) (lf 999881590580625428) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326231)) (node (node (lf 1297054836638023696) (lf 810742496027377708) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125357547602052) (lf 138003608682518) (lf 125357547602052) (lf 125357547602052)) (node (lf 2056363) (lf 8560036935707285307424) (lf 2056363) (lf 2056363)) (lf 3424597))) (node (node (node (lf 1384581) (lf 86870479028254) (lf 1384581) (lf 1384581)) (node (lf 97318390292621) (lf 13825441870) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 936852083230507068) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 8560226102284798001212) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 1026933971449757774) (lf 33538930286629) (lf 33538930286629)) (node (lf 14967038159) (lf 999907978323214348) (lf 14967038159) (lf 14967038159)) (lf 1711436586065690684)) (node (node (lf 837756402512576650) (lf 139646433460231) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178115550791936065562) (lf 1022424876948422668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62129454243941) (lf 5903651740395191353366) (lf 62129454243941) (lf 62129454243941)) (lf 3211559)) (node (node (lf 1351717) (lf 837768492375031860) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 846764697520144416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676909) (lf 999913477223612448) (lf 15906676909) (lf 15906676909)) (lf 3473755))))) (node (node (node (node (node (lf 155655) (lf 3375461) (lf 155655) (lf 155655)) (node (lf 88255274414891845003001860) (lf 125356405981236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1022431475360464928) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 1044957170078908448) (lf 8523735143) (lf 8523735143))) (node (node (lf 1384601) (lf 86870479306782) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 15435874388) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 138003608993852) (lf 16174948559) (lf 16174948559)) (node (lf 8389566565) (lf 999906882167013438) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422773267) (lf 8926216268) (lf 3422773267) (lf 3422773267)) (node (lf 93091568025196665124454420) (lf 8486529207877977800782) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 17114587295) (lf 140752387670028) (lf 17114587295) (lf 17114587295)) (lf 14093884496544902529086)) (node (node (lf 12684845205) (lf 774706002426953758) (lf 12684845205) (lf 12684845205)) (node (lf 9224227823600260169882) (lf 124809469067276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500738633) (lf 6936696430122569564182) (lf 66527500738633) (lf 66527500738633)) (lf 3178801))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 9150620987438333214772) (lf 15503515811) (lf 15503515811)) (node (lf 15638077641) (lf 1022435873675477028) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 999895885439959078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7453250302387237781643) (lf 98962086723591) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819243151) (lf 1015898) (lf 12819243151) (lf 12819243151)) (node (lf 12544308434414017740820) (lf 140752723673156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 140752388128836) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 1144027563506122759) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 126452159529044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2105553) (lf 7010483402019495477262) (lf 2105553) (lf 2105553)) (lf 3514795)) (node (node (lf 18144022454295) (lf 131951999451166) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564859) (lf 1022431474152505358) (lf 1564859) (lf 1564859)) (node (lf 9150666052579048063144) (lf 999913476552523798) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195197))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 102262903504954) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 140752723427366) (lf 1695823) (lf 1695823)) (node (lf 9445818464107209818288) (lf 1153022671488221232) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671480971) (lf 1105996) (lf 10671480971) (lf 10671480971)) (node (lf 1369121227708629008) (lf 17046683772) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9076798002144061571222) (lf 140752723837016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164280)) (node (node (lf 3825410071) (lf 125353251864666) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270054) (lf 125352647884890) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1876069) (lf 999906878945787918) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 122606218076303) (lf 1080950779504443422) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161600707) (lf 1044959918052671508) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 1153024869035114522) (lf 1941731) (lf 1941731)) (lf 3490125))) (node (node (node (lf 598033) (lf 3473791) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 16107044940) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 1022435875017654328) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056439) (lf 999903583229427768) (lf 2056439) (lf 2056439))) (node (node (lf 9731956877) (lf 15436144742) (lf 9731956877) (lf 9731956877)) (node (lf 1482931) (lf 125352647884876) (lf 1482931) (lf 1482931)) (node (lf 14564384921) (lf 999887087601975308) (lf 14564384921) (lf 14564384921)) (lf 9445854496202495295672)) (node (node (lf 14564139161) (lf 1080990363466727526) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280857) (lf 1022398488668962828) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892455) (lf 999887088138846228) (lf 1892455) (lf 1892455)) (lf 3244321)) (node (node (lf 10805829785) (lf 113261241024556) (lf 10805829785) (lf 10805829785)) (node (lf 98531217785703672605851654) (lf 1022420479841370138) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 999900283083882528) (lf 8389533805) (lf 8389533805)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3506533) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 12080611380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 1044959918857977888) (lf 7047028805) (lf 7047028805)) (node (lf 17114734831) (lf 1153018272636338212) (lf 17114734831) (lf 17114734831))) (node (node (lf 1006739467) (lf 11543830572) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 17046683732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080978823360086160) (lf 140750105632828) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7852564533) (lf 1153035866567475262) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 126452897726540) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 9371981930616901648462) (lf 99517816152213) (lf 99517816152213)) (node (lf 1144036915261587614) (lf 5903633721598635327502) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 9445881521099734106334)) (node (node (lf 1548443) (lf 6862999530218191224862) (lf 1548443) (lf 1548443)) (node (lf 68723570860077) (lf 1022398488803180558) (lf 68723570860077) (lf 68723570860077)) (node (lf 108807751488355205353373736) (lf 999889287296352278) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309873))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 113262180548666) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 140754334023716) (lf 5302231115) (lf 5302231115)) (node (lf 141303419363505) (lf 7969840207837843128358) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9887797121270329483268) (lf 1144013269854748679) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819193999) (lf 136354743648356) (lf 12819193999) (lf 12819193999)) (node (lf 12618104419557713788950) (lf 124809469542470) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2040055) (lf 1044957172629045318) (lf 2040055) (lf 2040055))) (node (node (lf 10256777027746147745798) (lf 125353251864660) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 1026938369496268886) (lf 12416606359) (lf 12416606359)) (node (lf 14564335777) (lf 1153009475066789902) (lf 14564335777) (lf 14564335777)) (lf 3227913)) (node (node (lf 34636831121431) (lf 927828389892030494) (lf 34636831121431) (lf 34636831121431)) (node (lf 17114325179) (lf 140752723230734) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052578913616040) (lf 6936696432321592819738) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 9150548933142830039098) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551566) (lf 1022420481317765168) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958547) (lf 1153029268558086192) (lf 958547) (lf 958547))) (node (node (lf 7600770206283894702214) (lf 1089620) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686313) (lf 126450682986572) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 17181925598) (lf 1777753) (lf 1777753)) (lf 136905641238745)) (node (node (lf 5972893717) (lf 136348502523994) (lf 5972893717) (lf 5972893717)) (node (lf 1107989973884518550) (lf 1144040757645852762) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 107598678076773038304280612) (lf 999913476015652878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293461)) (node (node (lf 8191075032088930599054) (lf 8486529181489698734110) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55531042054213) (lf 1022405086409916438) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958115) (lf 999913476820959258) (lf 1958115) (lf 1958115)) (lf 3490127))) (node (node (node (lf 79791760605869320014184452) (lf 837756396002066439) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 13825114190) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781587041621250719886) (lf 140754334187576) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056419) (lf 999903583497863228) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 1144040757645852748) (lf 1532083) (lf 1532083)) (node (lf 16711884953) (lf 999890386136907788) (lf 16711884953) (lf 16711884953)) (lf 1007707)) (node (node (lf 10404224882845061103626) (lf 126452897906790) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638710399019) (lf 1022407284762116108) (lf 34638710399019) (lf 34638710399019)) (node (lf 108203214782563297027211302) (lf 7969822183543728963604) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457315)) (node (node (lf 1319057) (lf 126455380754476) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 138003608715290) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 7969849211738563002400) (lf 7315693645) (lf 7315693645)) (lf 3227993)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1144013269854945332) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 1022413883442593828) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 1153024869706203172) (lf 16040911055) (lf 16040911055))) (node (node (lf 80396297311661228071944203) (lf 1035922481355735084) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709974640019669132) (lf 131955757547606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1022435875420307518) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 140752388079678) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 139646903238732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 136347495645268) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826977) (lf 1153003977508569102) (lf 1826977) (lf 1826977)) (lf 141304358969585)) (node (node (lf 1319053) (lf 837756400431480862) (lf 1319053) (lf 1319053)) (node (lf 12685107381) (lf 1022407284896333838) (lf 12685107381) (lf 12685107381)) (node (lf 132506789404873) (lf 999900282412793878) (lf 132506789404873) (lf 132506789404873)) (lf 3227961))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 125356808634426) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 1130506871703568422) (lf 6107521035) (lf 6107521035)) (node (lf 141303419347121) (lf 999906880556400678) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 774698310208405636) (lf 102263507550266) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176731369638) (lf 136354877866086) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122610110881943) (lf 1022435876628267088) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 1044957173300133968) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429659287) (lf 136347495596039) (lf 14429659287) (lf 14429659287)) (node (lf 12416508055) (lf 8486529212276024311894) (lf 12416508055) (lf 12416508055)) (node (lf 827491) (lf 1153012773601722382) (lf 827491) (lf 827491)) (lf 3391755)) (node (node (lf 34636696870927) (lf 1144001175227039774) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 1022408384810631188) (lf 17114325151) (lf 17114325151)) (node (lf 909411) (lf 1153009475872096282) (lf 909411) (lf 909411)) (lf 3293509))) (node (node (node (lf 139271) (lf 3416479) (lf 139271) (lf 139271)) (node (lf 1400875) (lf 1080966173472718906) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 1044959919931719728) (lf 114912858300559) (lf 114912858300559)) (node (lf 811091) (lf 1153035865627951152) (lf 811091) (lf 811091))) (node (node (lf 3288473615) (lf 14362001415) (lf 3288473615) (lf 3288473615)) (node (lf 16174686353) (lf 1026938369496236108) (lf 16174686353) (lf 16174686353)) (node (lf 12691900403601495457864) (lf 7674485122781442850828) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 141303956185273)) (node (node (lf 10268893333) (lf 1035953267547095140) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 1035953266943115364) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 134705812644005) (lf 1044957168870948878) (lf 134705812644005) (lf 134705812644005)) (lf 3227927)) (node (node (lf 8191210140077751713934) (lf 9372062969021915398174) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 1022420479572934678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859787) (lf 999889287967440928) (lf 1859787) (lf 1859787)) (lf 3260753))) (node (node (node (lf 1646727) (lf 963857187447488519) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 126457662455886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 891816086956720188) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 8560172059089269456956) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 1106044) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 113258019848270) (lf 12550824083) (lf 12550824083)) (node (lf 1558312547386998810) (lf 8560136003903971360780) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 1711436586065756268)) (node (node (lf 12550660251) (lf 1144046255204073479) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665770) (lf 846753702403866636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8781695141208057757862) (lf 999907978860085268) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260709)) (node (node (lf 11476967587) (lf 94564040409132) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1022408385615937568) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315497005) (lf 1153029267484344352) (lf 7315497005) (lf 7315497005)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 1324114368224616454) (lf 8486529193584326639668) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14027399365) (lf 1130506871569350692) (lf 14027399365) (lf 14027399365)) (node (lf 1958095) (lf 1153030367264423972) (lf 1958095) (lf 1958095))) (node (node (lf 13624254603) (lf 12080685108) (lf 13624254603) (lf 13624254603)) (node (lf 11879669903) (lf 15301640282) (lf 11879669903) (lf 11879669903)) (node (lf 48933972369477) (lf 140754334236734) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 7969930296323065118788) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840614172431630340) (lf 1035941170838618119) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 1117018059967332436) (lf 134702322458773) (lf 134702322458773)) (node (lf 14966988961) (lf 7969687072256372719630) (lf 14966988961) (lf 14966988961)) (lf 141304291852528)) (node (node (lf 1548437) (lf 117658348077086) (lf 1548437) (lf 1548437)) (node (lf 1564735) (lf 846754801915494414) (lf 1564735) (lf 1564735)) (node (lf 132506789388457) (lf 999903580947726358) (lf 132506789388457) (lf 132506789388457)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 12483264570) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 122056931565606) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419117745) (lf 999917875672842278) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 81605370651179753903570950) (lf 102263642095674) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071961176328683662) (lf 16107143280) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609976533143) (lf 140754334384208) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295513) (lf 140753059430504) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7895918115861830975622) (lf 1026938371710943318) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819161239) (lf 1035945570361720918) (lf 12819161239) (lf 12819161239)) (node (lf 1876195) (lf 999902480899211278) (lf 1876195) (lf 1876195)) (lf 3293453)) (node (node (lf 88521357582479) (lf 8412679154799943008286) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 1130511268542185492) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 1153018271965249562) (lf 811083) (lf 811083)) (lf 3293511))) (node (node (node (lf 139269) (lf 3359103) (lf 139269) (lf 139269)) (node (lf 12550774955) (lf 14362001484) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967695) (lf 140754334122032) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056437) (lf 140752387964976) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 15301910628) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 139646433181772) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 7674512144379207122956) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 9445854497302812360888)) (node (node (lf 12416393365) (lf 1117018060974129252) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 1144040757646032998) (lf 16711622837) (lf 16711622837)) (node (lf 9003074085041039229092) (lf 999883789603913748) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162395)) (node (node (lf 158331889238040) (lf 810742496564248620) (lf 158331889238040) (lf 158331889238040)) (node (lf 125357748953220) (lf 1044959918186889238) (lf 125357748953220) (lf 125357748953220)) (node (lf 1663147) (lf 999895885037305888) (lf 1663147) (lf 1663147)) (lf 3473749))) (node (node (node (lf 1646725) (lf 1035914782559158279) (lf 1646725) (lf 1646725)) (node (lf 103915728511141) (lf 139651802185806) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226540187664) (lf 1022431477239513148) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389599349) (lf 1153035866433257532) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812111379) (lf 113258623778892) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 1035941170838716494) (lf 33538930286613) (lf 33538930286613)) (node (lf 17114587351) (lf 999913475881435148) (lf 17114587351) (lf 17114587351)) (lf 14020088513050675347516)) (node (node (lf 10805797013) (lf 139647037456508) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124557991190806554) (lf 1130511268005314572) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755045) (lf 6936669408524805292054) (lf 66527500755045) (lf 66527500755045)) (lf 3260711)) (node (node (lf 55528894308389) (lf 12080218164) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093574) (lf 1022420480244023328) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 8560226086891635212320) (lf 1957999) (lf 1957999)) (lf 3490139))))) (node (node (node (node (node (lf 286727) (lf 3391845) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608580) (lf 126455917625396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028807) (lf 1022435873407041568) (lf 7047028807) (lf 7047028807)) (node (lf 7449927759) (lf 140752387833888) (lf 7449927759) (lf 7449927759))) (node (node (lf 1646745) (lf 1144001175226662919) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 16107044948) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595473) (lf 1044938474623098940) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566549) (lf 999907981678657598) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 9060433996) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 9150611994532729618510) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976598687) (lf 999880490666328078) (lf 122609976598687) (lf 122609976598687)) (lf 1720444884832141374)) (node (node (lf 1269909) (lf 774706002963824670) (lf 1269909) (lf 1269909)) (node (lf 1548349) (lf 1044959917515800588) (lf 1548349) (lf 1548349)) (node (lf 66527500738601) (lf 7010483406417541988374) (lf 66527500738601) (lf 66527500738601)) (lf 3211569))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 9150666023434607001652) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 124809469263908) (lf 15638143177) (lf 15638143177)) (node (lf 111225344864161882050265136) (lf 1153018272770555942) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1155085) (lf 1026919677798285319) (lf 1155085) (lf 1155085)) (node (lf 16040583345) (lf 17046683738) (lf 16040583345) (lf 16040583345)) (node (lf 1761367) (lf 140754334285892) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 999913479773749318) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 117656804573268) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1144040757645852756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712289) (lf 7674566188674247294990) (lf 1712289) (lf 1712289)) (lf 3383707)) (node (node (lf 18144022454287) (lf 136350046027806) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325087) (lf 1022435872199081998) (lf 12819325087) (lf 12819325087)) (node (lf 8855486620552901755048) (lf 1153035863883120662) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162431))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 1144016568389828666) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139599) (lf 140754334040102) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464106941382832) (lf 1153024870511509552) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 113810124955787) (lf 13825515598) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369155862660481064) (lf 963883575726948428) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 9076770979996205891734) (lf 140754334449752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466033208)) (node (node (lf 5972893719) (lf 125353386082394) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287270038) (lf 1144039658134208602) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 59930430971941) (lf 1153029266276384782) (lf 59930430971941) (lf 59930430971941)) (lf 3195157)) (node (node (lf 105014031999119) (lf 1116979577060278302) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161633475) (lf 140752723279892) (lf 14161633475) (lf 14161633475)) (node (lf 2056429) (lf 7969849208440028119066) (lf 2056429) (lf 2056429)) (lf 3408207))) (node (node (node (lf 335897) (lf 3506559) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 16643981388) (lf 12550758539) (lf 12550758539)) (node (lf 131406606491791) (lf 138003608961080) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 999907981276004408) (lf 2023651) (lf 2023651))) (node (node (lf 10805715087) (lf 16107217008) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 1080990361923141708) (lf 12550840499) (lf 12550840499)) (node (lf 136903762043081) (lf 1153009474932572172) (lf 136903762043081) (lf 136903762043081)) (lf 2056315)) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 1022399588180606988) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 57731273252903) (lf 6936723450620822208532) (lf 57731273252903) (lf 57731273252903)) (lf 3277089)) (node (node (lf 10805829777) (lf 11543412780) (lf 10805829777) (lf 10805829777)) (node (lf 98531217821732469624815622) (lf 1022431474957811738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 8560118000500578123808) (lf 7584194637) (lf 7584194637)) (lf 3473751)))) (node (node (node (node (lf 548875) (lf 3359079) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 139650057355316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 140752723378208) (lf 5973352521) (lf 5973352521)) (node (lf 16175194319) (lf 7231970443788607258660) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812045835) (lf 94566926090284) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 14362034262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 140752723607612) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 999917877283455038) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403111059) (lf 136348502523980) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 1117005965608026190) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827033) (lf 6936651389728249266190) (lf 1827033) (lf 1827033)) (lf 9445881521099734106302)) (node (node (lf 10805747853) (lf 98966650126366) (lf 10805747853) (lf 10805747853)) (node (lf 68723570810925) (lf 1022399588314824718) (lf 68723570810925) (lf 68723570810925)) (node (lf 132506789404901) (lf 999890386807996438) (lf 132506789404901) (lf 132506789404901)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 12482936890) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 1022413883576811558) (lf 6107537483) (lf 6107537483)) (node (lf 132507191877809) (lf 999902482509824038) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731940491) (lf 12482723847) (lf 9731940491) (lf 9731940491)) (node (lf 12819161231) (lf 15301836900) (lf 12819161231) (lf 12819161231)) (node (lf 12618104419007622332438) (lf 138003609075782) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783975) (lf 140752388145222) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777031044749778950) (lf 125353386082388) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819308711) (lf 1117010363385856086) (lf 12819308711) (lf 12819308711)) (node (lf 17248755873) (lf 999889286759481358) (lf 17248755873) (lf 17248755873)) (lf 3260681)) (node (node (lf 34636831121423) (lf 86867056361502) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564831) (lf 140754333843470) (lf 1564831) (lf 1564831)) (node (lf 909421) (lf 7010483408616565243930) (lf 909421) (lf 909421)) (lf 3195205))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 102262903619642) (lf 12416589993) (lf 12416589993)) (node (lf 12322920480632667160590) (lf 1022431476434206768) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958515) (lf 999907980739133488) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 688135) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 131948912214092) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 140753059471464) (lf 66526426882133) (lf 66526426882133)) (lf 136905641238713)) (node (node (lf 3825475609) (lf 8926494810) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 1144050653250650202) (lf 1515577) (lf 1515577)) (node (lf 107598678076771388835266596) (lf 1153035863346249742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326229)) (node (node (lf 8191210140627843104918) (lf 9150611968144450551838) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 1022408384944848918) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056431) (lf 999917874867535898) (lf 2056431) (lf 2056431)) (lf 3178833))) (node (node (node (lf 1187975) (lf 10603446279) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 117661569302606) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 855787289937690684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 1153025970828460092) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 1015813) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 1117024657037197388) (lf 1466531) (lf 1466531)) (node (lf 1117012018962432152) (lf 999895883695128588) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1007675)) (node (node (lf 10404368998033136959498) (lf 1144040757645852677) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638710399003) (lf 1022408384273760268) (lf 34638710399003) (lf 34638710399003)) (node (lf 128108608413863) (lf 999902481301864468) (lf 128108608413863) (lf 128108608413863)) (lf 3178789)) (node (node (lf 2617548835) (lf 136350985551916) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1044959918455324698) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693613) (lf 999903581618815008) (lf 7315693613) (lf 7315693613)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 98962086985780) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1022418281489170468) (lf 14027399367) (lf 14027399367)) (node (lf 1958119) (lf 999903581887250468) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 94566926483500) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 136353804124246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 124809469476926) (lf 14430134467) (lf 14430134467)) (node (lf 136355885383860) (lf 1153049060707205182) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 1220629) (lf 963883579015348302) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 8322236500) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967054545) (lf 5903651735997144842254) (lf 14967054545) (lf 14967054545)) (lf 17249067257)) (node (node (lf 1548449) (lf 10603823134) (lf 1548449) (lf 1548449)) (node (lf 12685107373) (lf 1022408384407977998) (lf 12685107373) (lf 12685107373)) (node (lf 132506789404841) (lf 1153022669743390742) (lf 132506789404841) (lf 132506789404841)) (lf 3277113))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 126456320278586) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 1022425978204897318) (lf 13893198019) (lf 13893198019)) (node (lf 132507057660081) (lf 999907980068044838) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1171471) (lf 963872580610506759) (lf 1171471) (lf 1171471)) (node (lf 1071953479747289230) (lf 15436054630) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 119311441649815) (lf 124809469624400) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 140752388227152) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 8926494804) (lf 10671546515) (lf 10671546515)) (node (lf 16577405079) (lf 9150611998930776129622) (lf 16577405079) (lf 16577405079)) (node (lf 843875) (lf 1153018271159943182) (lf 843875) (lf 843875)) (lf 3195149)) (node (node (lf 34636696838159) (lf 86867459080222) (lf 34636696838159) (lf 34636696838159)) (node (lf 1597507) (lf 1022418280415428628) (lf 1597507) (lf 1597507)) (node (lf 1007727) (lf 999889287564787738) (lf 1007727) (lf 1007727)) (lf 3342661))) (node (node (node (lf 204807) (lf 3441021) (lf 204807) (lf 204807)) (node (lf 3959791659) (lf 1116994970491748410) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945543) (lf 140749300326448) (lf 122609573945543) (lf 122609573945543)) (node (lf 679987) (lf 999917876343930928) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 14362402902) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833321) (lf 125351037190220) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691760790363645214744) (lf 999877191997177868) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 141303956054201)) (node (node (lf 10805780631) (lf 1035953267681312868) (lf 10805780631) (lf 10805780631)) (node (lf 1405189058262794264) (lf 9371981942711529554020) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 128108474179749) (lf 140752387686414) (lf 128108474179749) (lf 128108474179749)) (lf 3277079)) (node (node (lf 1318945) (lf 1144001175227432990) (lf 1318945) (lf 1318945)) (node (lf 109964384813188) (lf 1022435872735952918) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859755) (lf 6789149504627947126816) (lf 1859755) (lf 1859755)) (lf 3342673))) (node (node (node (lf 1187973) (lf 963857190736281630) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 131955220676686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434573) (lf 1022425979681292348) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 1153029269363392572) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252850316) (lf 17046741118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 963883575995449422) (lf 1482805) (lf 1482805)) (node (lf 12765696388194831515674) (lf 1153024868095590412) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 14020088513050675347516)) (node (node (lf 12550627475) (lf 136348502556792) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 1022420478901846028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870067985174806694) (lf 999917874464882708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861)) (node (node (lf 12013838499) (lf 94566322110508) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 1022413883174158368) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177957) (lf 999907979665391648) (lf 16175177957) (lf 16175177957)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 1335431) (lf 1335431)) (node (lf 1324114368157466630) (lf 8855464075059188760628) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14564270277) (lf 1022424878559035428) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 999917875538624548) (lf 1974385) (lf 1974385))) (node (node (lf 10403045515) (lf 12080021511) (lf 10403045515) (lf 10403045515)) (node (lf 12819243175) (lf 15435874394) (lf 12819243175) (lf 12819243175)) (node (lf 48933972254741) (lf 1022431477776384068) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 999913479639531588) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645284720644) (lf 1035941173053407310) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 6936804533563976614036) (lf 1144039658134208596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777873) (lf 999883789201260558) (lf 1777873) (lf 1777873)) (lf 3162371)) (node (node (lf 1548429) (lf 10603937822) (lf 1548429) (lf 1548429)) (node (lf 69823216705567) (lf 1022420479036063758) (lf 69823216705567) (lf 69823216705567)) (node (lf 136905372803273) (lf 1153029266813255702) (lf 136905372803273) (lf 136905372803273)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 139650460008506) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 124809469280294) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9445818464107210014928) (lf 1044957170481561638) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671497359) (lf 1144016568389681159) (lf 10671497359) (lf 10671497359)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 124809469689944) (lf 135804116066455) (lf 135804116066455)) (lf 66528440164409)) (node (node (lf 1253401) (lf 1026938371845161046) (lf 1253401) (lf 1253401)) (node (lf 16577454231) (lf 1117010363654537302) (lf 16577454231) (lf 16577454231)) (node (lf 1892579) (lf 1153024868229808142) (lf 1892579) (lf 1892579)) (lf 3326221)) (node (node (lf 87421577519247) (lf 8855401012569777553438) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 1022431474555158548) (lf 13624713411) (lf 13624713411)) (node (lf 614443) (lf 999900282681229338) (lf 614443) (lf 614443)) (lf 3342663))) (node (node (node (lf 204805) (lf 3383707) (lf 204805) (lf 204805)) (node (lf 1400995) (lf 737356) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 846777891659677752) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 1153049059767681072) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1035953265466703948) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601361141784) (lf 999881590043754508) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 9445854497302812229816)) (node (node (lf 14563877013) (lf 125353386279012) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 1144046255204171888) (lf 16711622825) (lf 16711622825)) (node (lf 8707908163813707907236) (lf 6789122476433113088020) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195163)) (node (node (lf 158331889238032) (lf 102266124582956) (lf 158331889238032) (lf 158331889238032)) (node (lf 1630279) (lf 140754333909014) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 1153018272367902752) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490133))) (node (node (node (lf 1253521) (lf 1080950781048127518) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 14362001492) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226405969936) (lf 972880880249536572) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8121131109) (lf 1153040264479834172) (lf 8121131109) (lf 8121131109))) (node (node (lf 3422724115) (lf 8926167116) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 1117005965339344974) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038111) (lf 1153035863212032012) (lf 14967038111) (lf 14967038111)) (lf 1711436585663037500)) (node (node (lf 10805797005) (lf 6641602572536254922782) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029098) (lf 1022425976460066828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642343) (lf 7010456384819777716246) (lf 66528037642343) (lf 66528037642343)) (lf 3309863)) (node (node (lf 55528894341157) (lf 113261777895476) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 1022421579755667488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 1153035864554209312) (lf 7584211047) (lf 7584211047)) (lf 3539291))))) (node (node (node (node (node (lf 548871) (lf 3424613) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 124809469231136) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 999890387747520548) (lf 8523735119) (lf 8523735119))) (node (node (lf 1646761) (lf 810742499852582956) (lf 1646761) (lf 1646761)) (node (lf 130303739076749) (lf 16643981396) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948553) (lf 1044959920737026108) (lf 16174948553) (lf 16174948553)) (node (lf 8389566517) (lf 1153030369009254462) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 125351037075463) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 1026933973060452430) (lf 101716973740197) (lf 101716973740197)) (node (lf 140202699579551) (lf 1153002877996924942) (lf 140202699579551) (lf 140202699579551)) (lf 1720444884832075838)) (node (node (lf 12684845197) (lf 774706003366477854) (lf 12684845197) (lf 12684845197)) (node (lf 33539064504365) (lf 140752723214348) (lf 33539064504365) (lf 33539064504365)) (node (lf 108807456308923179341512744) (lf 999887088273063958) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 1892519) (lf 1144013269855338548) (lf 1892519) (lf 1892519)) (node (lf 8560262142083443769540) (lf 1044959919126413348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192074449) (lf 999900283486535718) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887652990688889487364) (lf 1035926879268028468) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040468623) (lf 126459138850916) (lf 16040468623) (lf 16040468623)) (node (lf 48934106488855) (lf 1022431477910601798) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 1153035867104346182) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256524826167014998022) (lf 8926216276) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9002857885867424645268) (lf 1117024657037197396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2105505) (lf 7969714093854136991758) (lf 2105505) (lf 2105505)) (lf 3178761)) (node (node (lf 34636831121435) (lf 10604216350) (lf 34636831121435) (lf 34636831121435)) (node (lf 17114325179) (lf 124809469083662) (lf 17114325179) (lf 17114325179)) (node (lf 9150634525732254580904) (lf 1044957169407819798) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3350935))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 102262903570490) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 1022418282294476848) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818463007429755056) (lf 999903582692556848) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13892706443) (lf 13825064967) (lf 13892706443) (lf 13892706443)) (node (lf 1369155862660448272) (lf 113258019799116) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9076798002144061472918) (lf 127558584352872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775456441)) (node (node (lf 2214797333) (lf 126452763508826) (lf 2214797333) (lf 2214797333)) (node (lf 1107986675349635222) (lf 1117019159478976602) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 57731139018789) (lf 999907978457432078) (lf 57731139018789) (lf 57731139018789)) (lf 3227925)) (node (node (lf 122606218043535) (lf 86869740830750) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 140754333892628) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 999903581216161818) (lf 1941707) (lf 1941707)) (lf 3440975))) (node (node (node (lf 598041) (lf 3539327) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 1015884) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 1044959920468590648) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 999917876880801848) (lf 2023635) (lf 2023635))) (node (node (lf 11879456911) (lf 16107233392) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 1117019159478976588) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043033) (lf 6936714439023520940044) (lf 136903762043033) (lf 136903762043033)) (lf 1024123)) (node (node (lf 50031738740763) (lf 126452763689062) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1022401787203895308) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798918) (lf 999890386673778708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293473)) (node (node (lf 1319071) (lf 11543461932) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 1022435873004388378) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194605) (lf 999902482107170848) (lf 7584194605) (lf 7584194605)) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 98961684267060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 140754333990944) (lf 7047094345) (lf 7047094345)) (node (lf 1974511) (lf 7674692301558441803812) (lf 1974511) (lf 1974511))) (node (node (lf 2885787659) (lf 94566926155820) (lf 2885787659) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 125358687682646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 140754334220348) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 1153040264614051902) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 8926494796) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 1144027563506499662) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827025) (lf 7010438366023221690382) (lf 1827025) (lf 1827025)) (lf 9445881521099197104318)) (node (node (lf 1319061) (lf 810734802667208734) (lf 1319061) (lf 1319061)) (node (lf 1423171021246464044) (lf 1022401787338113038) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 136904835916005) (lf 999895884366217238) (lf 136904835916005) (lf 136904835916005)) (lf 3473717))) (node (node (node (lf 106501) (lf 3408241) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 117660227125306) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 1022418281623388198) (lf 6107553867) (lf 6107553867)) (node (lf 132507057856721) (lf 1153024869840420902) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11610988683) (lf 12483354682) (lf 11610988683) (lf 11610988683)) (node (lf 16040386703) (lf 139653278580836) (lf 16040386703) (lf 16040386703)) (node (lf 119311441748119) (lf 1044959921408114758) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 999917878491414608) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671562903) (lf 126452763508820) (lf 10671562903) (lf 10671562903)) (node (lf 12819308695) (lf 117656066408534) (lf 12819308695) (lf 12819308695)) (node (lf 17248690337) (lf 1153011674090078222) (lf 17248690337) (lf 17248690337)) (lf 3293449)) (node (node (lf 17044242358287) (lf 1026907583170576414) (lf 17044242358287) (lf 17044242358287)) (node (lf 2089151) (lf 1022405086275698708) (lf 2089151) (lf 2089151)) (node (lf 893003) (lf 7969714100451206758426) (lf 893003) (lf 893003)) (lf 3227973))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 1144016568389943354) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300615) (lf 124809469362224) (lf 114912858300615) (lf 114912858300615)) (node (lf 974931) (lf 1153030368069730352) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 1106004) (lf 1140973581) (lf 1140973581)) (node (lf 16174686381) (lf 136347495596108) (lf 16174686381) (lf 16174686381)) (node (lf 66526426865737) (lf 140754334580840) (lf 66526426865737) (lf 66526426865737)) (lf 136905641107641)) (node (node (lf 5972959257) (lf 9060712538) (lf 5972959257) (lf 5972959257)) (node (lf 66524279119913) (lf 139646433460314) (lf 66524279119913) (lf 66524279119913)) (node (lf 130307766132901) (lf 999917874062229518) (lf 130307766132901) (lf 130307766132901)) (lf 3162391)) (node (node (lf 8191210140627843104910) (lf 9371981904228622581790) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926090784102505085681668) (lf 1022413882503069718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958091) (lf 1044957169676255258) (lf 1958091) (lf 1958091)) (lf 3211601))) (node (node (node (lf 1253511) (lf 10604306462) (lf 1253511) (lf 1253511)) (node (lf 33538393350157) (lf 13825163342) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125265038) (lf 882808887701962812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056371) (lf 7674728343549600366652) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 1089660) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 139646433460300) (lf 1466515) (lf 1466515)) (node (lf 1558312547387064394) (lf 1153018271025725452) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 2089211)) (node (node (lf 10671579283) (lf 1144040757645852679) (lf 10671579283) (lf 10671579283)) (node (lf 34638576115739) (lf 1022413881831981068) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076870068535266394310) (lf 1153024868632461332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195173)) (node (node (lf 87650737709102135901454371) (lf 11543740460) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007486173379) (lf 140752723329050) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501005) (lf 1153025968949411872) (lf 8389501005) (lf 8389501005)) (lf 3293529)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 1324080283297005574) (lf 1026919677798547508) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14564270279) (lf 846766896543399972) (lf 14564270279) (lf 14564270279)) (node (lf 17114718415) (lf 1153025969217847332) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403029131) (lf 837768495663366196) (lf 10403029131) (lf 10403029131)) (node (lf 11879669927) (lf 14362312790) (lf 11879669927) (lf 11879669927)) (node (lf 14430134419) (lf 138003609010238) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 999907982081310788) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 1026933973664432206) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 1035953265466703956) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967054497) (lf 6936669404126758780942) (lf 14967054497) (lf 14967054497)) (lf 17249067249)) (node (node (lf 12684796045) (lf 113260301500446) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 1022413881966198798) (lf 12685058221) (lf 12685058221)) (node (lf 136905372803301) (lf 999902481436082198) (lf 136905372803301) (lf 136905372803301)) (lf 3309881))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 131953878499386) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1022431475763118118) (lf 13893197963) (lf 13893197963)) (node (lf 141303419314353) (lf 999913477626265638) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 43432789811215) (lf 102260621656071) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731369614) (lf 139653412798566) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609976631447) (lf 1044959922079203408) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 1153049061915164752) (lf 2023639) (lf 2023639))) (node (node (lf 14429642899) (lf 9060712532) (lf 14429642899) (lf 14429642899)) (node (lf 12819259543) (lf 1026938371106963542) (lf 12819259543) (lf 12819259543)) (node (lf 811075) (lf 999900281875922958) (lf 811075) (lf 811075)) (lf 3244301)) (node (node (lf 88521357615255) (lf 86869740781598) (lf 88521357615255) (lf 88521357615255)) (node (lf 4765294659) (lf 846758100450377748) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 999890387076431898) (lf 909387) (lf 909387)) (lf 3162439))) (node (node (node (lf 335879) (lf 3473789) (lf 335879) (lf 335879)) (node (lf 1417387) (lf 13825065036) (lf 1417387) (lf 1417387)) (node (lf 114912858267791) (lf 140752723509296) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 1153040263674527792) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 737287) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 126450683035724) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900403601495457816) (lf 1152999579327774732) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 136904835801273)) (node (node (lf 12416393367) (lf 1080989263955099748) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 1144039658134405220) (lf 12416622761) (lf 12416622761)) (node (lf 134705543946405) (lf 1153049057485979662) (lf 134705543946405) (lf 134705543946405)) (lf 3293463)) (node (node (lf 1297054836638023696) (lf 98967589650476) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1026930679425286276) (lf 124809469149206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056395) (lf 999890387479085088) (lf 2056395) (lf 2056395)) (lf 3375445))) (node (node (node (lf 1253509) (lf 86867458637831) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 136353267253326) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523155985) (lf 1130512370738184252) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056518695862450) (lf 1153030368875036732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 17046683655) (lf 1204243) (lf 1204243)) (node (lf 33538661834789) (lf 8412679181188222074958) (lf 33538661834789) (lf 33538661834789)) (node (lf 12765696388194831515674) (lf 999903580276637708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1711436586065756220)) (node (node (lf 12550627467) (lf 139646903238780) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1022421578413490188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 140752387735572) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 8338730055520019054755) (lf 102266661453876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 1022418281220735008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 7969930276531855818784) (lf 16175177901) (lf 16175177901)) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 1384615) (lf 9150611980239078457396) (lf 1384615) (lf 1384615)) (node (lf 15638012101) (lf 1130511269615927332) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 140752387866660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 12080701492) (lf 13624270987) (lf 13624270987)) (node (lf 11879637135) (lf 16107044954) (lf 11879637135) (lf 11879637135)) (node (lf 12544308436063486623812) (lf 124809469526084) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800679) (lf 8560226106682844512324) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925139) (lf 1080977167783411719) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 1080990361923141716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2105561) (lf 1153006176531857422) (lf 2105561) (lf 2105561)) (lf 3195139)) (node (node (lf 846764701211852940) (lf 125354929586206) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 174826577149982) (lf 1022421578547707918) (lf 174826577149982) (lf 174826577149982)) (node (lf 136905372803241) (lf 999907978994302998) (lf 136905372803241) (lf 136905372803241)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 102260219150394) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 138003608813606) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464107210014896) (lf 140752387883046) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 113810124972175) (lf 1089612) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672361) (lf 16644014200) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571270) (lf 138003609223256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66527500640313)) (node (node (lf 1677910037) (lf 1080981567373705302) (lf 1677910037) (lf 1677910037)) (node (lf 16577257623) (lf 1144031961553010774) (lf 16577257623) (lf 16577257623)) (node (lf 1859779) (lf 7969849201842958352398) (lf 1859779) (lf 1859779)) (lf 3162383)) (node (node (lf 122606218076311) (lf 9150548917749667250206) (lf 122606218076311) (lf 122606218076311)) (node (lf 14161584323) (lf 1022435872601735188) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 1153022670011826202) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375437))) (node (node (node (lf 204817) (lf 3408255) (lf 204817) (lf 204817)) (node (lf 1532075) (lf 15301640268) (lf 1532075) (lf 1532075)) (node (lf 122609439694991) (lf 1022420481854636088) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007251) (lf 999902483717783608) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 15301927012) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 1080989262411497548) (lf 3959840803) (lf 3959840803)) (node (lf 14564384969) (lf 1153003977374351372) (lf 14564384969) (lf 14564384969)) (lf 9187586568371679461560)) (node (node (lf 12416458905) (lf 1080990363332509798) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 138001326563388) (lf 16711622809) (lf 16711622809)) (node (lf 9003056068993060733092) (lf 7674566191972782178324) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178785)) (node (node (lf 1297054836638023696) (lf 837764094328520748) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 56630687948871) (lf 1022405086678351898) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 7674674284960909033504) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 1384593) (lf 1116979578067157022) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 737364) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448521) (lf 1022435875286089788) (lf 14027448521) (lf 14027448521)) (node (lf 8121131093) (lf 140752388063292) (lf 8121131093) (lf 8121131093))) (node (node (lf 1812127763) (lf 9060384844) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 113258019897422) (lf 33538661720085) (lf 33538661720085)) (node (lf 17114587343) (lf 999917873928011788) (lf 17114587343) (lf 17114587343)) (lf 2089087)) (node (node (lf 1319067) (lf 6862963501421172195358) (lf 1319067) (lf 1319067)) (node (lf 9224227824150620029082) (lf 1022431474018287628) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500754985) (lf 999883789738131478) (lf 66527500754985) (lf 66527500754985)) (lf 3326247)) (node (node (lf 88253503491431971867082756) (lf 12080283700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 1022424878290599968) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 999917875270189088) (lf 8523751535) (lf 8523751535)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p25419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12240444fab9f2a0a327d4c83f0fd53e8e3af8f9f90961cfa7cec83f0ec5306e619876f1f4e198c32d8f9d0dba0d7c2cf86630cb61b741ad8c1b1f3323cc0444c1b8a861bc416b821314761bc41cc89ef14160e1c0fe8c1a9e5b1a8c2548f2d0acd3bc63e78ccf909a1cd2644c16118ef03bc0444c6b809601341a34c338ede3e9c33586630b9a196c31f863d0db63e7c12680f3186631ac0448efb009e15c4622896a986730cc635c03b007a333c6158547194930ce079865b0cc61b6c7cf8c32988b333c6228565196130ce2e6866b0cc63bec2b8824d0112013c37888af11c60b3c445838b1f3230ca3b7cfa70cd6198c2e686f10cb61dbc6358ef10b2e18fc31e85590db6156c12680f3007a022477d804f0ae223cc45788e318660e2c1c4888b0412227a619cc891866159463b4ef19f4e17347788fa3049a167c31f4fa78cc6173432d859d0c7a3e9621086d89f4731ac3b78fa7155a1bc46478fa305ae3e927d3cc6b0ede17642e686f10c862ab46478fa301da0a447d2ca33071627a27d1c8db11be02227d0c0f101113bc6635876f0cc6196c36d859f0b3a323c7d08ef107122ab27d0c6f114653bc6337865b14060c8455680390bb20e2c46f89e901120b5c058829098d71dbc33786630de2196c7cf8597191e3bc436e8c6b02ba0c845e382fb14053bc62cb8aad0b2e3bc27cfc6630cb61b640b186da9de33bc41c48a328edf196c331876f0dba3e762868cca928725144a180889f233bcc394476f8ede1b5c2ce8f91198a2a040cd8bc7093a32941edc03d07b51cb6396811910561d2278ec4dd00d63c743f64f9b8e5620fc3e8476f9f22198c2e6865b0c3a1ae431f863d0db20934079842102c6333c7cd8267050209ec5c48c2b005e08dc7ce858b103221343b7820103da311446d8efa9f3b10142058cb1194a013c01e80889f371bc47ccc35b07311dc641f87709f2319ac2e686f10cb6165c7c8863f0ab609ec1cc4f9781d202227cac19d051d1fee0b180888e131a8424984f10ff620043cf886506ee16e43844f938be227a27c8c66b0cc61a442cb86db061a156a7c7c2cf1f1b183c15b4f8b9d961a142d786f289ef0ddc3d084f68f530d2c1a1810d02ae04ea3d0c7a10f521ff23f1c8470fc51f2e40087ca9f1303cc044485b8f521e82409c83510251c0e42d879b0dd21c0c32883729f0f188c15e82b29e5f14d47974f858d3e180c3804f83844e0ad27c0c0e701953dfe1ef85669e8f192c7a34f7d8b463dee12683649ef3107c044475b90961d6a7bbc7651eeb3c740354f738ec61e4e41f87929ee3092c2d447ef8fde1e5e3ff87969edf15b42d34f6d825e0222392c5ff0e493dae2ff87009ed3209c2df4f678c161c2a428c6af0e151c8639088509e771bac21685ef1e753d9612f85dc8fe7032423647258dd6192c3928f468ccf05cc33347258fe61c043928649109e1bca7b1c85d0fe53d1e37584f309e216dc7a347078dd21c1a1f9c3f31d813d8630387068c971b9c42d885f0e4a1c8442787f509e613c42d7864b0de5199e37882eb074a0dfa263c6b702720d2a260c4c70cce13027afc60d0bb93d7621b843500593d6e79a8f598dd21a7c30187028ad714d42b546fd8bde1a1437e4823875e1c32329c7f3104613bc32985be9eaf1c9441185be9eab1bec2df884f10ba208a391c7230ff53d4e2f78f518dd23d3c3798ed7909e1c943f9885b1dad3d3e21786070dd2192432587011dbe13ba7a6c8530fe93d2e3808edf9dbe1fd27a4cf3110c13d1e32787009e8b14fc2a0802c9e871a8438047c1906a1f027a0c62310a2214c4174f3f9d8620b279ec42d0dd23cee42f87210fea216c392884f0de6192c2774f398bfe3cde37487029e6b3c8c42d4f338cea1322798c84710213cbe1ef856a9e5b204c41a87e49e57123c25447018dd21c0221fc4ef087e3ca63f9885d0f7d3c9e0b183649e4b1fcc791c85d109d3c8608281229e3f0d5403587951e3b20ac3964f1b85de19dc08883449e330eec1fb4f17807608fc0f8820e864f00d40a5849d02390c7618e8661064d3c560a380fb022e076c789c7451e2321343b0410b81ae075a084c10b021219da787c001000605aa786c2e506f93c2e35b813a9e130b8c1a24ec18d6a3b02783c6690cea12fa700cf071c02103c6fb4f07882210346fd4f058072056c0444f0383e20834105869306413c060f8820c9dff1bc412d85dc9dfb00dc14380b29df7013412180889df308e41a84ef7809e10640444ef585020b620c8c18d03220c92779c84d0edd3bc61b1859714051ede42587b69ddf1b9c77584f306ea1fcc3268eed8e4a213c37d4eeb8dce1e6c3cf87250e46213c3fd84f109e6192c2d786fa9dd3096c149818907013b9e21180889dcb186c23844e58d52139425f4ee390ba1e6a770c1bd06953b7e390885e83a704e40e94ed18a661a2c2f68ed09dbb04e42614edb8a76156276cc6b70ced3b5e3748607085e1c0432784ee9dab1a1c2f8838d0de93b4e42f879d90a61e72768c1fd0a993b3e37487f30fea1c94390884f10be1bcc2d68700904b16fc42f885310493b3633d85ef0de93b2e3758ec9892213ba763c3bb08261a3c1eb4ec58dd6059c1bb4ec390ba216a760c53d0c2a089c2ba4ebf87820ff275ec6b10e212c0e2fe86011605168e03e808305b116862d080870b45) (q (ReplayFast.packedGroup 6 0x1bea7c7c2571f1d3d9e3778f6690a31bbc4284f0b80963c2a790c0391e413c660278f189f7f181c7a14f0d8de23c32780c23f1e013bf60768efc87f3013c1fc43fd809e0ff21fbc04f07ed0fd602783f487f7013c1fd4ebf809e3afa386c6ef0e191c3e377870e8e171bbc38547118dde1c4275ec6ef1d79083601d820c87071bc41c141f78a8207da2bac53d0ae904ee025813a8197012406540b3806e02ca091c0390245156e29d855a8abf14ec2af45738a7a15ca2b8c53d0ae115be29e856e841700ec10542138076084a107c03b041d084601d821087ab00f41ea43d9807a0f621ebc03d07ad0df6378837c86ff1bc41bf43818de20e0276ac6e71da9157629d855c8ac314ec2b04edd80923b72652c6e71949307e3738c1e92ef00ec4bb45598bea1562459c5f711653b1e01e8ec69d8b0e2c0b38eeb1d8933a6137826b19d11c7638e80109f7b110c23d4fbb880217327d3c09f0bb93e6e03581171f821ca27ccc3f90a7e0f0c33b4f918cee044c7914f5b8baa099413186771eab125424b802c9e47175479148fb829600d447d4f238ba6028c7a24f1f878a10e401084989ddb180c2b44edd81d2114c658444f889e3b261e083f6998b197433286d89963027c065429785320a5c1a149138a7a089c4894ca58dd61bb45264c778d1e165c36c4c338bda07f41394c1f8dd61ba45a74c1b809e1302607c5410baa083c1474bbb8a6614d45a9448585ae121259dc69f0d422cea5c4c4fd1db91b8e1af8b8889cf04cc5dd41318262139c35484c1098610541e183f68dc31b8432c86e297bb13a463b4bc782b2055c36e4bbb89ce13025c4c35d01112dee355859f06ba1b6a4eecdd31ac60bf46f1497780e2007410744858c1a1214321479b8dce1e6a381c6e70e05253634185e90deb1b9c37a49278a7a244a45cc8b9124d24e6352876e917322cc477803d0ab200ec17a88db11120e340fe88b9064e097c17583a306fa062c1c1478f8f1e1e0641a8780926b384c6b782fd1cc124be2178eca924f223444d49158eb605aa37bc6e70ded244e2c886a70df5243e30684830c85242611e8f1e9207124c27847038dea3c8c38147c9906a1f223cdceed0f3523f63738f5b0de923ee24e8fbe911b1a4444648b98732384a459c03700760b3c12b828e91631744321489587be3a5a447c4f90a61223601c803b05c60d6c191488783fa3062413c22b188120460358fbb01551fae30684830c791f1e307825f07460aea3b7c60b0e191bee30485708dcb1aa427086d88ab314ec2ac46539022211c3e345598d1e165c2ac4327864e00dc01d8c330ede17643f58639051e164429986ef0dca1bc432985eb0df625344bb88b912ce225421682550c0616fc41388350ff23b2449a46fb8bd615dc29986ef0dca1bc434186fb110d202641a88088ca7244c48488b1121e2234481860304aa17a4341838b090623ec2178eed0ca51fae3f58326910f22cc44788fd127224bc493838b04aa180c2168f548df71a0c2f48039006e00ec01e85330dca19bc32d83cd0a922dec5dd8c1f100e211c42a86fb070a09c417f8325110d1fae01b803d117e32ec652843b17111f4628085308e57180c2b3466d907e1cac03545d78faa07643d387688b9b11ec7cd806a864f0c9c32d8fa71866167c2e689dd0c861dbc60d89150b2215dc372866f0c3a175c36b82d30112057439f85cd0c860b3c33647cf80d63e440ff47459e2e0d1a39fc6830bd214cc191832103f20e142a586f50e6b201c42388548cdb1bc41cc89d7191d175e65d865b0cc63e6460780df0d721b74662840d029e11ec3e887cd0f9e20fc425884d0fd61cfc39a84dd09b612942eb83f90776329401a83cd093a2f1c782819901ce2e245d6808b0151175e25286ef0bae17346588047094e2f746658157011203ac0738b89175a11ac045850b034202ea193c65b0cc63e9c619859f0b9a277432189151f32164430e86b9088632ec60780df1f8e1b74662814f064e0fec7de80e71f950c9e65d8cc5081a110c3368663094a136c3f587e9107e21343e8874508fa0c9c7de84c501ce30ae0ab8088864f0fdc78c8025194a10ec5c480eb0166067413e8199191e30ac5e382ff064d3f1e7e384e70112039c7de84b119953f1e22183fb1f7a039c63b4f99991231ac36e474f90961d3a63bc4eb011131ae0af8c76922b17342eb8049009e11ac63586d71f323ef448a483990a620e432b4fbd997632c42238bac922b19b4025804f0cc6131448a8cc5094e32c27ccc04b17b927766198fa71f7a3e624ebcfc713ba0e244eb4fc787160e344fb4f998cc6196c7cc86dd0c72167c7e38fcb86be0222396c72d00d53f260ec8f9d9f3a1d4a7e3c5d90b9a3f16024804d05693efe7df81191f871fa47e0c84d0e893ef67d3876f1866306c7cc86390aee033407680f101d23ef27dfc40909b93ef634185e90a661b9462d8cc5181e2e245d6814f005e022c02086f310ae20d4404854b0a9208cc136840900d6029c7ddcccf0e513ee63f5883f1f671d8c0f04f998dae167c7d98c6b809a012c331866f068d306e619859f1f4e19bc33185cd0cb6306c3218f990dba31ac7d94fb7858e0d547dac7930f0d3c4678887349f6713ac7d64fb1809601341a54f999866167c7d38fb106be3e627d8c5cd18363ebe24486429077211c41d86569f5b) (ReplayFast.packedGroup 6 0x1bca852c6ab06853de601e8f788b9b103406f85cca14715541ed50a18de2427e4eb8a0b13de0e1c51d509d812a02ca84dc7f10d8542664f6838b1471425e249848f162942562d68f368ca319441b9509381fe049a848c0910175423e116821aa11b1ad42ba508b83da0862654cca91872159466047a38e521e8c2c550899eaa130a843c69f1eb23d243955085822600b2841c7f110c142060f681fea0ff09f4106507d97860bfc613507b8be21be283cc6f105d63b62836c2eb20d941de08b8fc10ea1348e0d78d22a0eb097c78650738cf61bda838c6851fa941162f59044a0df1ce43a4506d8746097c1c1506b87861262834c42d0881419e34c8704a0a71aac829506585d60e8c81d5063844e0d2a830c5ef0df1417e086813aa0bb16dc277503b84be40ea7e9c35b1fa5416e43288590e0e1c142d686490de51c3635883a70e19414e3489052a0af1a6481f47fd8ffa1c8c42d886520ad41660fe868b0a950dee2de837aa0af0e7438387050b7219441bd4fd385c63f4a82ac6850ded1bbe35886190ddd414e1ad86dca0a30b8c1ad831ea09f095c148504d84ae0ada825c0d7015541260b38378a08f124427843ab8c320eac3885045879a1532821c20906493c361c98f0ca0830e4c1724fdb8d263f6a81fc6f31e6a1c127adcf5b070140f63498eda8b7716ec277503b8706062c1be5039812a00b281bc5f10de540d63538574a0671a1c7dd50318bde1bd2817c5ef1fad40b6104855a85cb0b941bf464b8c961c12815c6870ded40a633d8685164d409e397884e9eef3ddc0eb50259e4a13ca811cfb5059140861728320902b0e5440a501f9f821c9a80ec209203717e42b050198d0a3eec792884ca02f16bc379501584aa0b741bc5013891e127a808c25b06f9403e39188650e09403634c867b2005402e42f90098e421bca803c5e90d061bca3efc4910fbd40161df83d4a0073b3c27785af0b6e1bcc79a87008fbf1a1441b8ecf09de217c2db87008fb70f342f58689091e127c3ed87d710121f7c2a484a9200315dc1ee856e9fff132c3604ffd9e6a1bd27fdc1f504151f763ee88589fdb0eec1fa4fe18cf61a747f084cd1d960f743fb8fed0add3fe633e8493099a3b127fbc49d1aed3fd67a684ee9fe71a147dd4ff1879e1e9c0354fef90661b0440688409fdb1fc42bb86c09fd71ba41ce82dd1e6e3fa641c885e8caf1c8c32b4ec5879a3b127f3c72110853f9612885a49fc719f42bd86c2902b096c1c047e78d8a1fc43fb47cb885e124c40788151e9a1f2c3f384f5089a06bc2564fe1892613347658fdf89521f8c3fb4fdd84be0df25c4c5eb17113b16762884c9fb7082418f4fd990be3d34426485d90ba3aea7ebcf250de93f562f886f4906f3d3439088369fa71a441904fd182561d3c38f4fcf813a3e027e6c09d01953f2e2a4849f0fba202a7ddc5ef0de53e2e33d8f7f8bde3cf47b4cf250de53c0e2178f031d953cf62498f2d885a13ba385c61709fe1c2a781c7f90f92112a77ac24704253bb612785a49dd310bc2774ec5893e31ae3ec87f6981f10b42794b89879a1522481c24f0b5111a62e7846890bb39a435f8eb890a71334360484d885a3b2a425c0471f75204601788108e7f1b9c39f44f78dda13da21fc6eb087d211e3788ee8908b0954762483f8a76303a098c06f026120f629a8f2c8f533ec43d447098dda1c2241bc6e71f1520d601d8f0290671a8c7bf482b8bc63cf2414c5351dd9208e35b8b888ddf1bbc411472b8a6a1caa410c24d18d5207e3748902903b03ac77a43778dda0dda2a4c5330a91045e01881168acf14d42b3420180660802101c033040507fe01981fe87a300d41e843cf806a0f3a1e9c03507a5029e01780a6815300bc05440ab805e02aa095c043025504a60218128825b010c09641278086049a08dc031023502e602080b88177010405d4219808a086210bc045042d0876022821c823b00c408e42058066081210dc04504350466018811887c7011c1f143e5808e0f921f0c04707c11c1637487048ad314d42b4409390a6024a402c85310091cbe42e872e901b217440647df90ba1f7a3d8c82b0f611dee415877a8ee720ac3b9473990561ce240dc82b10391e2641587888fa720ac3e94801907e206a3d7c83f0f5d1d4e41f87528e8f20fc3a347e790021f9a3eec8010fb91f0e40087c2900f20d47b441ef906a07ba3ffc83510651fc642388448f1b211c3c647d9908e1f623dac847100d1e9e3d387b48fab1e9c41047bd8f4e1fc23d6c7a70fa91e963d387bc8f471ffc40f478b8ffe1e2a3bec7ff0ef91dd63ff8774802321340084777909a1eb23b5c84d0f451d76426875c8e3b212c38e473390961e92398c84b0eed195e41e86568e5f20dc32b45bf905216fa0f7c76b03dd024e399809280d71cc403547298e5e01aa393c72900d51c7e393806a80231c7c0084fc7879a17ac3448441014a0a4c0fc854c86eb0e740b383750caa1ba41bb85bd0ca216e479b87f590be214c3fa84f49ec31ba47b043738dda0dca1bdc6ed06f50dd6376837486f31bb41bc46f38dce1bca37cc6e70df13b363738ecc89e71bac27944ef8dd613ba278c6eb09e113d637584f48a9714cc2a5454d8a661532764c04f1d91113e027844e9963012465844858bee121249cc6ef12711dbe377876e9f0301247c046fb8a7a))) (q (q (ReplayFast.packedGroup 6 0x46be0ac905ea35b114c8d5c45b0bb9185e30b8710a3530efc1ec51a78bea1faa153c45d08c6177214dc29b054e17728d2c1bf20bd468e2538128a34303b404d80b2a33f03ec17e8116a33b08bc1a8519b883215b476451998aa63c5a8cbc159096604ea8cac7290f2e0d428c9c77d043146460a080ff03463f240934fc382323f0c26a518f896e044409d4cb188be32c28c6c23506a1462e23083f4a31308ac0f68202a30f0944124855a9e2707647898118a30b104c2308fec9dcf03cc77351838846122a8c0c03508123dd28bfc091017145f62538bdaa2f702747a251778baa45da8bcc35b226d4296025804d21592ed6151829f21492ec65d88c1518be0bfc5da4ba381a22e8a8bbc293144a0a428bacbaf0296301258bc57d162d45a621d80db0155456e17d8149022d328609f8aed81f2049a573c57d154d287629e8a1d22b60f345768a1f8af22b9a50ec5810af62b941e68b1e943714ec29e8a1b143e15f450e4c9d993a32842038cb6904f45a44138c26a2e70bfc84051718c6e16825dfc14f028e2efa8b7c5d522da19c4339853b0cba013478b8f4506420ccc089516d807600dc149516b81ae429e04680a6944b14ec2a090a6944728945114bb1a2d62ee417c8bb0a2d70bec17e8c18a2d308dc1188c10993b103c2058c9c8f9f07b43e75167a2ce1c9a5bfc0d701be2dfa860cfc12181459e7e0811ca2cb0c4c89b5163808a01045ca4c2d985a314c1168c40985b08ec1188c2ca2af035c0469156a2c303ec47d515f80fe01f41b2515d810a021c1b250fb8bc243ea8adc53b0a7a2c9c590cb1b0af22c828acc579156528962bc8a24940727fc50183cd13f5455e05391559e2207628a9c53b0a7a09442d3808506c944de29d8541226d2ffe2a38bfea2a30504094514f8f621d528a6c6650ce214f429f84c5098611541fb514b999a330c35f8c68a29310942d351478a761504125820e9f9717ac1e68fcaa28b328c24e8cc2a2872ffc24e8c04a2831164857513f8a7614fc1eb513d88360f5a083c039020d44ee29d853d00e601c42d251399e2e0aca7d2c6650cba108c7d251378492083a89accab197a129c5eb502d838e0aea7b7c2cf0c7d041e08380971e893b1e04280830b492eb61ef8cae8a13185c2848ebc926717fc34c8f3691531a4c816431b80860c6c68947ef86aa1fbc26c48a58e521e5c77c47998b121f543cc83548aa317e476d431b808a34cc0238d49175a0ccc69c85510d221a4c4508d51114a10642098d5706363512452c6930d22011469980471a9244cc6a28f6f1aae0c6e35f8959126634bc24e831b1a0d22860ac84b5082e13b22a8c0451a660ccc69c8bad008e35247908d070aa235440ac84b5082e13b4763868f0d96351478b88a51aad15467908d07008a34cc1998d39175a011c6a488a1093a351420985509143011469988a105fa34bc78b85530d1e355c35f89328aa33c846838bad008e352476383bb226615444548d569edf09147b749598d7e151c4ac513387760f5a835c7b10fd922a65d680451a660ccc69c86bf126622a424e82fd1a8a34bc2ab83d6914b34bc17e854711492eb60228d3306762eb41998d38975b0d340228d33008e35245d68bab067e0ce478d84bd20d619da25ec4b9097a19da0efc1df22631d84897cfc1022d42f678590bc9e43054c790512d83e2082a895c56104963b6a883c67d220d18b631a862d0bb944a60b29127892613d2892c3a71d7943fe87f8840a247092410951218c12164431e511f8d560d12817d02f1e79191e7fe87008c8b191c2e08644906714d4419511d82aa04ea88dcf2509e944663798f251dd1445e3798fe70d813fbe30085350afa3fba88ac80d109d3ece3368fb29fef16043604eb99d463fdc75c51138a0a04e4260511181b20b0c0538ccf0f09443e175837c90a31634304863c9017182c42847c390121fe2220c4410f86202a886c41f07b5442e2bb82bd0c4543ee2ff86990b0243ec79b5103a206218a884c2090bf20a3284dd09b10c1441e2c08548900b2014421510585d2047c19051038ffe188a880c6ab06b63c2287fcec30e0143f61c486f4a05b17e481650fb9e7e188287cc6850de522e62cf88b9011143de17e81fea1eb04440878676a1e7056425a813a8237127407c811aa06b169481a85aa8baf037c2eb84788e97045c1a887970e9543c62b28218a1df1cc410b50ed805e036c38f50eb81ae00bc02180f90e59189e31786270bb93ee6034806500c23ee426a50e98626048a873c5f50b4d439628f851d0c85438e3d28758a1c312741db83ce88df045417e849d0646285a234c46908dd437e02380431b3d43763088710a1b70f3c39ec7a70e79436620c83fa8e1f18641d9870ea1af1e9c3a64ebb8c3e3aea7a0c5e31e814356202866ca1a70b8c8524f338d6e04e479984c6a1a31ad430a82270ae1433e2e385db05190d2611a80330086050c7ba4341869219a41a050cd829603e4253812aa13b038c84e50cb8aaa0f5a864c0f90231431e171867683eb07d410750c58aa6083a861c45707f5430608b8009014d42fe19a832b0ced42f619c8676a17703ec08c50b988aa12ec1fa50b7840642d610c876d8e621db23bac7750e9542ce3a7812aa1630bbc01650af812a038c06550ad8ce619941a350ab9e6e42a67698372a14f091c1074f419e82) (ReplayFast.packedGroup 6 0x2f47b64fdb8a6a18144034f578c0a3d5a104c3970d264074454820920863f6c8c3841f051602c4782529189fa04e40e648538cfe214a947c5bd06ed441e1e69106a51b089c1a1528b8d6a089c1a348538d3a214a855d0ab24e14a26351883aa50f08541a68342a50b094c40344f782ce13da3e5c3df0f9620ca941c4ff0c2d4a0630c83af1d79473e1df91cea4ff00a40bc50438d26410a93ec5c70c8149ee07580b2a4f317cc40352779b2e06a469d52079bc6481c6c952758afa188a937c689079a49bc938c49124e149ce40487c11f8d49c621684f4a4df1f0c2a651f5874647d2936c15d024549ae02783f1005949a62bc8b5a901b2034416526782b204ea831c6b520c5499624884f4a4c7012c02481d0a4c303cc16c43c5878a126292fc2b31f020aea92ec0250195496e276815902c60d0292cc0e705b13fbe33f8fee875305cc1d452578a0203240e7512b8ac244ac105525582e641b2929c8130ad50ea617583a88fe7186c3f9525184be0ea61d483829feb3d0c2498ff510bd493e2fb8642a49b089c91d834b068600a40ab813aa217089c35a90d1068615dc1a686c28ae31854159910b0ae1492e05f8468a493041409d52478c1e0b3c2fb863f051a15dc0fc9242a48b097411081f6a48717a4341854aa04b10b481290068c97059c325509b8b02426c49951038bfe178449985812205413e38685d1209d3e1e30a90d1044e15dc7c352418c1e095c16785f705663c5c1464373909e16e41b9510f84b6443a91fc2570bee177291ec1670e0e1c142dc85b70c9e13da91dcec121a20fd620c83f4a4730bac1c04ffd9ffa3cda7d6c4871f592c5e2c08b16901f14d440747ef82a21fba45cc59d11713d6e3788f5a89ab102426a430982b60c228b7c5c322dd48de0a38f128e9705243a545cd829e17327ccc04f1f3110fe216843ea0271a1480951c581fe47128a7c403229d47c634c91f0a1d705048754ec58d123b1241fc5c3107d3c560188f14906b08fc41a51db8822476a90ac1492429483620d920c9f43012c7d0519f8292467a05dc0d5017546c620591b0a34705148d15173845645ca91ac1470231438620190e08237051408d50f1846243c287bc23521ed3f8e34d8fe283df14e40f7522d81d648b21fbc41907ed083e125820e9207108c48150c584964312840c22b2101441e2f09106a2ef170c8bb50e982b643a2869c35b21a520ce302883290a317d442850b9882a42e283fc24720fd20a634f88288e571a7c395481d849a207218dc041063544ce20991328a130ec4284513f883a44fa86ec6ad21b94076349901c9fdb104c7f6444f882a113a193c5c5064d3c662098f189e0300ec78052338c36032415d5207835234da827c3a7221d0ba617492069f87052c7e14713859e413a0f2c6a50e25078e0f281e301110dce7718372a463165c2ac8609239615ba855c7a106f116b62d685b121551fee12687faa45f18542b9522d848e09f416c522b848e082a26bc4230c72093c2d544d389a6019c26b5229881a038438f5227884213b2912c61b244706f47e65221810e020413e907f004602ca81ec20b207a083290fc0870102183c16c455b8462151c100c1ed040102ae347855a80d301a403080ab0e7b1cf41e84fa784c20abc7d343f78ada0fda90ec0e908b2486e0e18fcca433138426050a3883e428a107c555041d485e2fb8640a3b705448ed43cf806a1ebc3368007079d485617e811c9e233c440f05213834a45fa908c01f07a9483e106802b2195483601e80ed0112007c1eb520b8f121d92904c0ed01653b9e1278ee6920718e4481520785ce00b2902c5ef085a10f27d0c1551f41135626a83cea4071abc3b747138e263d9a77fc8151dfe48060bb81751e8947fe215843ca3fb14fc29e86710cca12fc15cc41507ed0ac615c85d1056147ee1d29040a3f3163c86851f79a9e129c6a351f585d63f728f9c0e51f993fbe35184cd1fdd47c633d86469d5f353c75784471d5147be1ef857b10792bb607c8aeca19304fc86451ed897604ea8f5cf750fda136a1dec3d523960ef423351e9999e471a8f3c3f523720fe28f2c08b019e02a28f1c1ed042d478601a84071ee945568aa80a8a3bf105c04440bb812202ea8eec6c90d9e04228a0c1c72281476e35f84dca3b3105422b83f4a16704648598742a3af1d940ec51aba15e3b748d551d5811a47228c6c41d07a9175e17e918c852b10ec2eb428b8516172414a51d38d6a169a8a7c49d076e43348a783d2a2630624089506ba262078226ad06b09a947460b18364a39f107c1ea45518416154410751cd82c61b5c21284eca25f44bc3dc51cb8776104c1ea51c981b610ec05451c7811a02a28e2c14103463f2409447578f2e1d5a576c13f02321d0c3a78aeca38706dc82f51c1a1ea04ea8dfc1d71ee60d528dec76103ad0cde19b833d0ced24e6389893886631d840f0432986620ca433b436584a20d9286ac04721a9005600a801b0111004e009801901110c5618a83070ced46d60df91b4a183333c8604839877a0f5a407c839101e15aa8ddc2570b450c5e12885a68613048c18483170ced46e63098570a36f08d4019814d01be212a85dc1472175026e04c809b0bb946d625991aea197107c865512d847e44b205dc44701751cb6018872ca36700c40a5840d0e5946c61db856507c5)) (q (ReplayFast.packedGroup 6 0xe744ce43118cf21a4c3488a89062217a434c8999073a40fa188c3111459229611c80e111490c461888a889fbb0e6c83a43118d221a6434986790bd2401c81f884f07363b0c7c286611fba0c44541467d8d324c34841867ca50b3cd4383437d84a60df2941c42d0c0e24bc94287f88ca31c8c82d45b98e0e1c142dc8650a24b3f5c49751198b4e191283bc491079a128a3f2c0f9027e41da256c7e50959400635087de965717fc38347cb8d461f2a348c691157e2cac3488a8696571a44550869325661a444268a6496432e2439a86f495ef12442f4911895a7124494a46938d221a4c5558ad30d262a022b4c8550fe2215c409869b0cf2198432c8569250e1b0a56ac3a323ea0c46188928c95a74d04590933f25062b4c3498a9b21ba18448928a330762267c0b3934714bd2b4e99f84fb0cb24a0c3088b210d262b4c595900110aa3fcc56a4ad3a67e13fc27d92830c222c84349867909223f8457b91190bde2b4a7f0c6790cb23f8480085af26494d1e93893459e4a3fca946c6610cb24a329a1cfe71fe54a0e349865926864d14377928125061c5c27d8a71154e2aa47f78a8ea68b4d0499f5343a6821a4c1d78aaea6834d043498a9aa6831a643ef8b20a67f1a4c55751158d36178c2be91169e67178c94f91150de52c9e2178f328e1f140c3874b218d262ab258fcb19164e15ec58f4b17962e2c82989cec326254cf62cb8644a67721343e19044a673088412e82b29ed317bc32786491ed23cb299bc0ef05b14cd60869333813a05e297ec4471b49444e6aa81a91b513cce3038ff48a0b1c6463b42b78d321c020b0c707106e217a050c1390d6e141430d80c9075a074c0e892fd1e66088410f81612112444c26180a107ce19d415b8821068905860b08089082e10842344f33875a141479984c724660fb413090b0a5fb032430d80f101de4bf2998c3e708d11f3e11587cea65f022c05c4f9d83b23e74650532d8d9e12bc33b532b9cae35a424e8e4a9e8318047a05329831e14c2774c4931dd14b1e963884ea64f490c39a9006a64b2154379510984ae0b3c1cb9108a64710b440353218712283298bcfe71299219e1ce8866a60f14ec98352c78dd64b1a7b2c6f11ec94c4e3509316a08b1a24822456b8d3e15aa5c4c689171141662f6905888df0d34237454b8af6152c7f14fc58e2e2a4a772c0c91dc9201638b8804901717dc91f825711660b3c7e2863f0c864c4c867480589f6202a2a5c8050a951e76167921686f71e747a6837a9edf17dc3078f6ea63f1834235531d8bfe188284ac84310821c847619094a59f482c0eb437b86f613d2954c5ef25513fde37682550bce201a33ec67d1fed3f667ec8f36a47b4b3c98b454b8cfa17ac2a54ed3a63a282a433c3751da648f242dc2570c1e0b3c159479f90b6219c3cf872309263cdc2db84f4a63b0e5c4f7531b8c1e0ad298ccab510a22ab298bc6071e6d4c5612b82b484ff09dc13f85dca627092c7d645738c1215ca2b7c5930d6618241f5856ea62305c406181ce9ffb16b47fe530f9e6a401a091c01b0245096612c820e8aeb49ac2ba52538bc61bca091c06f0245409e2999027200d16ee138906883bb2154427883b1ec616ea0edc1db00be07723f2d2530fc9088e12e8222a013402442152798dda095421592788acf15f42b3530d8d323daa7a1cedf1e854c2e2ff8f42a61317b42df52d38dd61c0443092d310bd4c1e29e93058b423332981cf01068d4ac635a92b0a603182435a9000a5ff20ec3fb84ee98d7128463584eea5fb1fcc2ed82b6a5f702d415d52f989224b5297bc5d105214bd62fa8edaa5e708841a15095a12a1bca978c6070e014bbe2bd8828a5db08f43a552eb8bee0a427abc5351ead15ae301856aa02f3d34390901724c94ba67b4892ea5cf08e445250018d3a133424787e30fe212a48008852a5cb3c840cf5071871641c2971c855200d4b861ec8426a5bf3b8c82452dd81ca032a858c2ed2161491e12b9246a5b7132420b8ec8a5b300ec01c8324a493054c92452d79fb21c12942c7c1101214cc2f592851f8d3d2e7a5884c83a70eb40e952d582ce1ff427852d390763d342dd481fa01e207a968c3ad221524ce76189328df71ad437d4f09875a3c22967cedf1dd14b361c991f49ecb183c7b252cb9cfa39d424e8d6ea59305cc8fd523f8c1e48fa963c535085e3d5a827c393209d4b1635883b10edd4b0e1d88ebc8a0f0ec42838ebca583059c93852bf824a12aa95ec2e302420d6419046af883a0f6a1d9c6af0c32141c1d952bb8c320ece1d987109d8b124476252b98a6a18142178806892f04dc24b8112a56f163486846bb8fb21a14373853317120f3441d86bb093d4ad60ab8f7a915322a431b8208a5673c9480351eb882247aa958c6130add4abe0a791568ae3187c7484223844615c2956c6ab0d220d6c36f512b8d1e44aa8ffc3cd23fd4aae353856ea52b0f3494a52a98856201a953c57721a14a96026804f0ae94a8e3bd8754a4eb17f493a52a18afa214a778cef108f14a7e2fe857d0d3615a294ec5f90ab93e8e7d181d8a2ab023406b9154a53703ec08b41df81f6051c0ef52998afa1a6c361480d9066203431152898a6a4a22922c2ed24894a5e23a91fea52b128c8348115014a067a828c69120a14a4e1d69062a30f02f407a501d8bda15227b6c1cf039a) (ReplayFast.packedGroup 6 0x43ea2f0cabd158614ec5578a0d0d1617848838831147a0e245348b21151520c62728abd106223e447a8c3286030b741c483009063283489b91070a762abc29e89f103fa309c2d086d3185120be50681fd184d20366148c5704da2e1a39fcc2918d20bf45e244e5a06e139440685770ce614ec32e8aaf15862834803873f10ae202492181f903360c7a406c57705ea451c2ea853b0b862abc561900710ae202482c8fab13e1139629e853b206e16842bb8abd0cca172c2e9865d057a3bb485484230832109423586dd0ce214ec29e851109ca20bc5aa8b5716122c0c59c85e3101920be4178b5b16161a0c7a0482f8bc217f43118831105e3cc43909007161e20cc59f51078a7614f48838aaea22b14ec55751078af22ada881c61f18ad40de55e90fb0cca197481b86daa1f71c6c29d853d155e2adc2bc9306a153199433982a3053e0d0a827c53b0a8209ec820c247041940de28f86de9867172c2e986730b863bfa3c7c2dd0d1609540fe8c330f1e0c02813d105015e3d12812c10d22f5403e2e485d10c7d273e2be89cea007035c0a381d69ff310b42178a569f2f10847cb456b8bc63d42078cf851e9215aa05fc0bf249603c40e843bd883e0ef276cd0b11db13f86249900c9f9316742cf80888d5b19ec88a42b78c0e0ada308c6110d5a4a92228c60d0b8e114431e4fc5882e10842334ee58fe61f3c7724fb79c0615946fa4fa98b224aaa7cdc2550be24b1c81b4f378096013c26448cb9196233c0444f2f809e477a786c2391f6d3bbe10a92fa9d7b055c8d24ad7a51e3bba26ecfa909b91e7e350879e914b1a1c7bf47dd834a3502220c44110c51f3e20a83f88ad31a8c2b4479b844a42323b8c79b06f11c0e29e853b0b4d1a4e7f987352089193640490588c931c0c324864d2151192679b86490e051a462f186f48ca717ac34186f48b5b14cc376825526110bc6125820c84c70bc413183828b0b36640d48d3c8ad31814797450989261a848014097812e00b2283d00f09e50f2e2b5865308990f261ce8f3686e716b47fe83730de90c4607e803b00720c8a104c5f9041103f617a86790d261a442b485850d3a123c26685070dd60c442f49007204e215c42a884f10121f643f187f11ec60f2c24f84a10d8a1b041e480fd029215ec497848f095244bc1f143118d221a4c18885090b022aea284c6910b0a15a43498679099a1a74360884910122292188c3110e2e0c4428386910b0a15a4266848f0d2619647fc870b158e1dc428445078f9e158c34986910b0a15a4266850715451f3e54e8aa30d2617a433c86910ad21a742c284cd0af6445a283c7dd0a0d14262848ae88ee318148f745078622141c56b41ff8b0215ec558400584660b0c3c387710cda00140ff476f83da42d484045fb808a1f3a2b4c311075e0c442b48a970b0713ec940456986221a442c286590a921a4c803858309f63af486e85fb0ad22ac484d8a608ad31a442b486928b070c4434885850b061a4c80388550fe2215c4048fc50b0243ea2c1c6ef0621152638b876e87970f2c2c1854889e3059c824865509e116162c28a2d14fe19641888f0d1332059c3498a89204a2962786c5032575161618883a70622161432c8f0d0ba214443884585a09e0c46188858515152bae1c589f08e2717dc389458586222b0c2c283110d2629a4562cfc9171116167f086790d261a441888ac50b0a14244b6d01915151aee7b1884c8b0b16142bd858305ea2bac4b7896d164a0f3424885e91fe64d1c42b885510121f043ec86bb240a41a483b849f0206036c0a58f9a9fc30c445524ac586222b0a0dcc1b923e514261888a690a0f29643498a670bd21844348867914ba3f84283850915893f868208994958b4ba47f08ac4a083297452c8a6720821a4c803884f1ec628a40b39046a083299c1888a690d26296452e83a7200e213c7b1904702ca4102395c57b0e5543ee5c4885314b5404e26687dd879a3fcc3ee9012a137441c7e4c7351fe515a62bd85689dbf0f7456ac60d08cd09d613a80d904e526864118a8c89a33b7c978431186221a44349865f09a2299c5448aa31d8a3fe42658823152d04b60a08fc902591346348831109a2296446588cf14fe3d4c7c58a6b014229f2268c6910d2617a434c86790cc2420c3ef8a5d153a3fcc81f885507361342220c80917110c4684d83110882217c7a689a1109a299a220cad50881426e4d08aa295ab26847c28ad5156911064d084411475420e9878f8487db0fb423349a18d221a6434985e90cf240fc4d083110d221a643ef839b153a3e14841886093431a4434c86930bd219e44d0839b207d268634992e30cc21a4434c867909a31fc488544418d221a6434986790cc2110426885e9129a47c442a884f0c061fc4761870507360e7488589a0a1071fc479886910d26198432c92ef250e3f8a7b9c14d03c23dcc1a844418d220c4434c844109a21f7c33ec38b13cd1346268839d134d1346349869106221a644d384d10cfa200c452cb8914cd19f67b18ec31e6e16dc551816724c913462bb857b21a22ad2220c69106221a4c17a86792106110434c89a711da23c455d839d0cfa440c84d90fb099e13444524441a1060e141888a670d260f342f585f70cba196c91f82cf04ae10a4867829103f202942209044a1071a4418886990d2619e42f487df207e)))) (q (q (ReplayFast.packedGroup 6 0xedc5cb8c951752151c03180cd0a7614f46268ba5229a129c1f08b33127a1ee42b28777172a0f4c120849d167202240ad8b8a989b03441ec8b9700c203345aa8b95236215943dd877d21152d5602687fb16712c6633286710f9e294422a8b190a3a130a58cc0d1172e05a41ec8c951752150429d907f1726151c20a8a5116aa2e945d483d9163212745e7c19917152c6629d853d0906148c58c8cc5162d2d0622b8a5082d306240248037012a3d145cb81691f0204d44e54a518a7a14fc15c4169979e012401b80951e8a03dc5cb8c950a8214ec83f844308b2115c0b449cb8ce219cc62741698ce62e5c14f805307b200d42ea853b0a7a30f46128be917ae32ac66381ed189a0edc2a385652362272c5a087b9038a00441c1816914a132562118c9e989b069c1518c94979f025402480371e8a19c43398125189d2e5e06e80df0ce219cc5cb8cc1189a012404a80371e8a2f3c0928189189f06640894bcf979e450462750bb81ba0782837c0d7217641bc8e3510781f6069491b510388023dd287dc4051ee943be08e83319f820cc2616c53b0a8230b483f8826a15b47a439350a581f61cb2842c2511ef1420629d853d0b0215f44aa4eff80963bfa825c1e124160b0a81dc04708063eca660c0dd01ae2dba5eac14f02822f5261ac047008a30d2657c60323e1318e0a68c62974706947d192129447037c5d14a21998245f46574a1b8a7a286c5118bed0b0228822d2c53b0a7a169281cc2f51e4132665f8829f17e607b407b8baf0ce219cc089818721de2fec3a18c98a04f0944782500988ae3c62511c53d1446286a776c5cb0a76170c29e85a1060a190a3a0c77d0e81327e29d853d0c723bb21ecc3d9193d3f8e1c586f491fb17a434188fc9f5f33348818cb8994732d42238caa82ab05548e140978096043404b4c9f9946327a7d5c6650ce23e56025804f09893d0602490389dff04147a2477b8ef61e52418c10510611f3e29e853f0f9d328e2888ca2812f150429f8037012d175e0a485d6996f022c0534ca7851e0e6264cc2ff022d2896339865d209e0c8451245a5849e18dc2d24c2784e24202611c14d183b037496782c2972f034406e8b9697ff236c82c888897db15ec2bc8ab8975b2eb40d181a517192f6e024804d05752eb65e581af17212de60688fa301712c8633983110cba409a585cca7196e159461b4aed96f22e0424e8b62909309349304843a2862eba417cccd1946151c61447519616302a31fc6891e8115365e2916117dd13962ea867317fd0d7e2128305849e1c0a0c1c53b0a824102062cc2116d610ec60e40398a7614f40c1834d155e2b0c55b85e90d0603141c280391582308c37a403991ea23e401c818309ca172c2e1835f1f921b4c1698fae818b23d456188f90a762abc01c818309ca03148bc835b06be3f24506830505ae18fa182c183018a0d6c50680390dae45e4561853b155e0d342ea85c3051a27c41828ed4818b2b0c29d8aaf0d0617a429e8ab703060d3456090091fc500e656180c50306153429d8aaf13e200e489b882e807314f455b853b155e031401c8183069a19cc2a0865d06b60d5c560820d064a3f8c1c29316818b172c2e986730b8623e447a8eff0072060c1a6854d0ce614ec29e865d155e2adc062835b15823f8c424884310121c84921894d03f20e1419240c5947a15349908c87018a062c5f640c58a9a28f49908c87018a065460540c58a9a00e45e180fb02ca321c0c191370a762abc34185e911ea23e41338147184e26a40628bdb1f2a2bb40938fab16421d445c28ccf2095031647a853d156e23e42a685d30baa150429f8139026a2a6401680af014603141fe8bad14f5309e0d381a319320cbc5ed4039833615342ea8673190e00e46138181070240de5618fe7a64228f2613c54d030644dc6138c870baa170c7f340398a9a321c0c185d50b860c4c5618c2700723f9e5c2829304e227c201cc8f90072175433985410a7e041c1c08a3d071627c408f80af00593eae140818720da0e62638cb7518e210ec63d43d98a7614fc1ec4f418bd22c8262bd1451789308e7f38fe291730d7c36988b88307315c0c18c230ce619747a0819b06452f265e48b8f03522f7a7cac6710baa19cc2e185410a7e0a3c0cb80af030e42127a0cc570306308c2ea85c31f2a2834561853b155e15344f887b5a0b21ed442a8ed4984719cc29d865d063e2abc6118ac28307315c85285d50ce614ec2e1865d1672060c18f8aaf158623d45068bb1020a3d147a08c1903fa27c405782929e83283447a85cb0ba619cc2e19321071a28f477f89f0830713941678c57214a19cc32e906507320c441918183023e065c8548f229e6314346644c5783f2153429d8aaf264e2b0a164c23901ba0b222a6c4e50cca19742bb854d1e621c6436d4c238baa170c1468a0d0c7f18fc4f84b558a7a14fc25a83f8910f48041c1454d8a7a44542a68c568c7f0e34443454d8aee170c27285cb16aa1c6431f430590aa1e3442b88090d0617a41c681fd18461534182849d15152d565aa8f318a762abc29e8c57956e15ec5604b5591f223d427285770e322d52619d03b07312ffe900838096ab172c2e1863d1f4a03cc3714b398cca19cc1a2829d21592c2e5ff8bf0961349a45ab4b0385fa1d2a418c1c7232d178606e8f7289cb139455e85e106b6) (q (ReplayFast.packedGroup 6 0x23942ef88e1071a17fc34f8646893723bc4448543002e0e344a68857109e20247618bff0aee1d9a03dc03700f6236c24d88be80f700ec01e807a893722cc47288ef00ea2b142bb85790ea10ece76a87351da10c46341902e806f01d42ae801711de23a434c90830fbe00dc2bb90d1128d00de00b88ef11d21a641d9884f1d861c141cd88550fe2215c404855d0cf6420c299803704ce1ba480e86c30d820d3424d883b05b6442c18887748abb005c1d9884f1d863e141d9884f1d861a442ae92b711c1157647480170766213c761930d0aba15dc15b88550fe224ac4a9891710a60fcc49d43b391de00dc2f888e90cf61bd41c291f507661ed2348c01711d24c34472455d807600f4868895f12a617d42ae4037911222cc4728257002e23bc474867b006e00ec01e85ff0bc61f3c147916d057a0e1434888570ffe188c2bb85810aba236a3e7c07511de23a42fc88db213622fa3dcc29d068d1ed676a86f50716225a3d4c0431fa11dd64b388910f6a229a3b3cf850ea3434447046f984be41b417583f3044e1ad491987a88bc3178c37c44ff835e361a27dc43b23c911fe6d68d231b09005e00b88f50e2a1bba03dc68f203501e60a68d6a802f23d4377801711d101de1ef8f2a802f1c5c4728075002e4a0427d84ff11a248ec4628fef11c101d603d807700f201d446544718d123f2a1f5d34310a50f2e1ce82dd07123ff21d9c0fd05c64b62153c04d0092176c2e782ba851347942238ef080a303a42384005800a0a2466e400580a2099c00280411a2201146c6829f1b1e000c02b826d1b1644b417a830d0632364c3a58d58851306740024051800a0a9c0208d11076633740718095051202ca002c0451b1a0104688829f1b1e000402b8d9707d600148888cdc800b0f2c6c380451b1a0104688829f1b1e0fac153805100a6015402c909d050e06346c58d5905fe00121e5c0451b1a0104688829f1b1e0f2c1f5c0411a22099c137909d19b90f2e0208d11008a36341568d9b053e363c000805300aa015c161878b0ece44440eb8cdd034e06246bf43b3808234440228d8d053e363c000805722210a9e0208d11008a363486f8bd917ae0a9c04082a9055e03042f085dc854f010468880451b1a437c5ec8bd705520a7c1578fa7054e363c2ee80cb2336369c23f83b30c82434422743b3a1be0f04214891f0bc20ecc91d8ebe87670104022804707d60ecc4b089730c0a0f2a2f0d19b21a23b2223fc61f1b46148c6d44471882a115c24543e1a1ee1dd48cf43af847217820b4ce9d088e3a5a083c097020e05a40c98bca82fb1afc3f74169820e0664083818902d2041c01b809700be03341ec83c70ce219cc29d8541022607241d78baf172203e406a80d318062fd4210907f192a2d545f8875117e606745fd82ff022e1dd48c44169820e0f84238817d0326025c02f83d9180a2ebc5c88bdf093a03e406a8bad0232300c3a181690f9e1d3c8d18c0082fb150429d907f07b20f1c32e80970ce605f40c38c05175e2fc45c88bfb064a127417f80d5142e300c64a875088e31504083853b20fe025c02f80610ce219cc0e4811302fa32621f0c671020e025c33983af17ea034c5c8913103910ebe0c98106839300dc2a0853f1e8105a6332867102d21312083c097020e14942918c0c820f041c06d80971806144c65a4169882a4532083c09716d2144c5c1409780c60f6406b80d1172e025c5bf8b61192a0a7c5c28b6d16822df41db8565020e2d940b48b6701fe068c0e483e521c645420e4cb4116fa129c5c18515170105a690e8b82820f035c04b8b9716fe32545c280d116c20a7c5b68b4116fa15940b48049204a041a0b4c3d90a7614f401d816912a5041e04b80d7172e03445b0829f16da2dfc64a8b8516822df42b285d50ce614f45b3810716ea0e0451a836d05462dda0b4c54716d5041e04b80d7172e03445b0829f16da2dfc64a8b8516822df42b283d90a7614f48278b6b0a8e2a9a04bcb9701be14ec2a0803720fe025c511819d1842025463d818917ca041c77f82a3177a324417f81a71e29041e04b8a23009200dc04a89cb1e89025e2a08b970a7641fc06883d90cca197464a816917522e4c2a38b1917420f842388ba5075e013414e8b9f020e025c1998b8f0dbe2e6423f81a70d7e2c144e683df02722cd2083cb9f174a2e840ea83d90cca19c429d8b8d098a129c8a781ab171626ec08381c8875f03440b4847116322e841ec8b97192a2ea42a0853b20fe2e4c2a3806300c2199429e865d172a159423f83af16a2162436c88190c763bcc42482670ab50ebe2e585d50d722eac31d82bb075e1c6a23fcba51752199429d853d0cba1b7c5cc86bf16a111c606881690a2a2e9a237c1ed00c2464a1f0c1691632172c2e984710a2a00dc0b48541172e14ec83f80d117262c641f0804b08862e841ec8c951752151c03180cd0ce619745d2847f0f722e54120833301122e640a9846f17151ee61ec83b70a8e46c43dc8ef30eee46241e982f5093a3c845c5447f806e05a42a08b970a7641fc0688b9316320f8404b844317420f6464a8ba90a8e1754339853d090211fc199881d172a2e741c091b10aca1ee451a8ef323120e1c2ad447f81a205a45d283d9172e32545d485410a7641fc5c985470ce619745cc846f179d0f8622180d1174211fc0688b8d07b2) (ReplayFast.packedGroup 6 0x338667080cf1a49334e06b80df01a2334a6c4cdb31a5606bc6c44c9f8d56327a75fc04901c602226f2c41b1bc93a760f481eb01113a6653c8ab50f962a8a714cd351bba35a43c68dba9bcb03b46f24dbf8c2a4a926cacd951b7e06bc69c4e2185c60c8a70dc5a90c220222209c04f082602220e1c1c32665384601080b2825703e40954e0986ae1a326fec1a91b4d37ce0d48d589bcb004c9044dd9808e43ea6eac14721dd1dd67e087748bf317e43478eda861703f418586769b6b09f493d4dad9c5208b47214dab846208f46ea4d839bb208bc6f24d7da1ae16aa690c15916a91d5e3ab835089ef10b427b4d199a4236ac0d78d829a1f35f46d681a91a31342e68781b3034e06c46854d0f88fe06940d18d0e89ff2f3c27f81a31a212f3e6d884ff1a51003e47d849d0012003c5e74ce99a6a111c7274967846a08e4705400d880e00322b0c56119d2259a6d2c4931fbe3ba2447c4e1111d368e07e853d0d6a431a6c9c2571b1f14ec2fc85dc9b174b6c58247079b16124441b905510be213c3838f6320b9362e1ce87df2002415434f884f1ec63d1c497816520da28d451583f3145d0ece12a83b296ef01245bb4d8583e6082a6b6c23d0062052486a4d5d8296053c0a88d5c9ad715549074d5f81e618e48c14d5b8542107c2aa8f01107209fa6a1d0f5223913fe0d284fe9a4736f46ad82fd1b69336e073808899b3348c66d80df19b1348e06d80d71abd3396025804d0681337e026824501113376138854713d133062e485c117b532ae6bf81a91a390aae1558edd0bb90b9e173820c993f03f41ad86da993336a41978e68992308e47d94939874e24e2644cd6d05fa384237cc61504be0e8c113906d0df2497c04e82ba989f369421d8cde989b33946f9843b1bf930ae77283ad0bb6272c110923292cb4a944b2458d8b1a4bd209ac2270269300620f83bf07ad2ffe06b9190960703ec5814bdd81f2456a2dbc02f01b23dd22d9c5b70b664bfa5e7d1c90876436a5dec53b0d1e19da5d5c2e3063d232e018814701ba1c7a309c0cf1f46232a09ac613211a0fbc06483ad0576098412e8b47005a04d49494ba9848e0c7a59ec6a7093616441ee86d9099612a2586cb3d07e62c325d2d13323521abc25f4ba382a246525cfc42d22363eea04dc09b01652e663759322972f165c31e45058d5213842824b959c42386c2b28e089727106c24547eb89120b5c32244858bee1c642428b610fd520ce4198f491f7d2e4630183df10790426084926c971f165c8d346578dce124432b892e971b124c350923c96ff28a41c489fa96fb45cc17f87730e9202a200bc0171dfd2dde00b8f9696cb005c90044e5802e13925b0c0171f91078e00b81e296ab005c7974b51802e3b622bac0170ae92d1e00b90b09683005c9354b35802e3db2599c0171f592c8600b8fa085d3005c17447fb802e1fea58cc0171dcd2c4e00b8f5a960b005c8444af7802e3d5241fc017107d288e00b8f90943b005c79146e3802e1b8a4e6c01717b9208600b88209397005c7ae49bb802e3d124c0c0171df525ce00b8ef6805b005c0164089802e02224b3ccf504da384a050c0170141258600b84211f11049e0a1812692bf1aa49964887808e221a4a9c397164117ee01985fa928f17ac8ff493b8d122bda495c68525d109ce23a82728f1f0e1c3c7491f8be23f8a1e4c6070791245e115876e91eb1a2483b47cb8c0a1f2a477c67b1e6523a6342901691cb17ac93740a9827e02a2470c0fb22b51d9e07487668df30e8c37c48db8456478a468c0d12425232e067932e892f0bbc24b48c581fa4af245fc0fd204122ce07e9104863f03f418f432581fa0c92190c0fd06411a5607e8694800b010c002465b81fa4312184c65b0cba197c32c830883bb1bac0ee48a98bea22a2325c39d0c95229e35a924c832303f40c8489b8dce4aa244bca1d07b122462f292968c47005c212824f1911045e0d29154815303e408b400d88760f3c39b80a900020034311488d911215b62b68f98911303f48cc488781be440a429c43b060520764d3899107162602262c0170baa221a23bc6590cbe131205bc42b08ee02dc22548199b3e111c6d147ef835a06ac68847c3809e01246fc8d29088e37d2232c84d0f862e221f0c1ed07c1117e232845f0bb90c8e07e83228f9f03f479047b582ae463c85f479b805e42b2094c1a302511e3606891068f0303445d145ab876e0ffc1e94553849219dc18a90c50aa616ac18b86090f351dd6203803501be0534393476788ae032a364c15d083a13b436483d5077e0c222d1c0171dce18e42d145ed8d321a7c5a344498cf61a14589430381ae471a180c407081e3a6213ac031005e3362139c42b0c0211220fec38704aa0b740fe868b0bda215c42a884f10121e043c68ee31da209cc13a830106060de42058239029242923a8c14b01be41aa39ac14502511a4600b80890ff6093c36d40ab8bea165c055468d802e012c61546498d0a3f5c9324623806a10ec2038ff08bbf1a1c929458f8d4a1c5438545619c8a33bc1388e0a82d305a46a1455d909e3b0c595449b8c123ea21d9c38b0c9101ee342912480eb1a142f78fd7109900f67b58f3524a500de1e683b2802f00dc4468016807717fc311401780ea00dc00b803b007a226c346807b1112126c46d85590d1e157c2b0858f11de))) (q (q (ReplayFast.packedGroup 6 0x407e829910109964afa7a7c5351e9d36fe3508fd886c303f41b043e98b260fa2360c67b0d810d861b086dc94971a643508a4a826b1ad46df8134a03b1a843518ab69f4f3e9c31f501ba626213a80bc2b71e6a41ca7d3c577193d3e4e5018e709e931a1434389fe9daf1a1c2844c2b826a30aa6d3c3ad059e3b5c6d34e79929a3e4c37a43e987d24ac272fcfa70c85383630782cf249d342e22391b69913322472f4cf3839e0cbc0e54ce799ce10ec7064ce59a161fca2e3c5c70b9e18f2366ccf31cf11146228931e8cdf19bc3668dec97af2fa40d18bd6955733947a448e18062407c470498d845e08e471240cf9316033c69541ff95562aa40ff8ab8917f19cc0c18324914b269c4cd899d132a22944c6437186e22a22174c8bf18260ba26f5cd9304ae44e26d7c23922211b7e32e86650dbd349e2cd8599011107ce0f9904082db0004001816c9327264c6938dea8e4b1c947024d27932636bc0d98d2685373b7431a829a92ff26048f3497d92fe25f277bc095044200b2337c6cd0cdd1ee688f86ab0f7137be3558fee9b8b0b8c1904d7f873a28a268ec767004a476268dc045008234c23eecd1b034e1f7268dcdc7035a3472366cd1b1dee35fa363c6cd0d8e19da2e0c5c1242d36ce2e485d10c81366e6da827d004648aa69fcdb31a5606cc6f74d1b834e068c6cd4d0d834a068c6864993932637140d28d3e9327069c0d68d1a932326344d38389132125fe4bf8387071a264a6f9cdf31a09335606b80d119a935066a08d9b035237b2778c2391de119be6d881b11b0d198e331866f06893ff607f91a29fe3106c41c4fef81fa431a50bc6850d061a1c50b49f987160e344fc464d8be219327f4c67b20ad3f8e34c90ff0d853d0e2ff8f4309e93f7e4f289e9079a27827ebc2e306b64144355930286e327941c58a2c86c70dc441d436186c60d827e8cb610db1026e076809a9f9728041c689e69f931aac63b4fb99ae2398c17e8e149f5b34a40da8d869ebf17dc7af4fa98b8e173c3214fa78c123e8a4ecc2fd04da27627d1c42122313e862e585c31dda18f27cbc1631ef5369e12b8f6f0c1e369a3b8c5f104aa1dc27c8c0dd01ae33b2210c425084219127c4c3d91706301c5e08be9196a10ec8374f098d6e3c227b8ca8515520f34531428988760a22635c049009e11a2112c22500590b5e2488c6a85a30b44169808885ab0b5416b80889edb150c3d14f5d8c061a7c7ec4f5b873a28ea233c60d24fa119a7a7c6e90d3e3fa47c24ed78c1e02f4826436186c202225b3cf4f1dae1bda2f4c5e900f519362f489e883fb215c0fe864c87c32dc45b38b6316d60f845b6469180921a42749ce051aaa06946e84c338cc203f46194725834e3a4a152c5e30e490a6614c82a50bb932ae3308342979f13fc6558bce825303fc0944ebb9d7630227aad1131c093d265a38344801b036c00646c9a27e1b22144c40105113d1693b8de680f3051c03c44ff82ca13fa375c6eb257104a60a081289e7f069c0ed4f39837a4cd2095c13f025535ae36b91d0971f092c6b5420184560802569c719171d131633984c48bd717ac5694b358dd24a0a405c60f10151e6e1d68b348d67035c3cd428981b60a221e5c687079515d635985749d77325c0d38bea9c3f461c6d3ccdf0565287e6bb8a1f1cd1367e2e985cb08d936366cf8da70aca363250fc2fd1c3d176e75a8ebb1cb507de2ed81f7139516062c08a1e80773ce479f803a8ae33a242b88e469e8344b47fd83429e67380c6ed861f1bf1394679980df01ba3942799cddb01c237e2165c2cd059602226a5c0df01a2352a173c24705cd15e652f857914c10b9e173821295c338146e881a31b51287e50f8ae0891710842454e73831236026fec661068d36766fe8e02922b077c17a8914989f313c6ce448b81d2122a679ce73087633ca797c42d0c912456046915703b2099c3af8915073116162c28de8931f36440d58e489317034406b8cd6922b0d9c48a497d931e25f41c5898a97933cbc72e4a238cba19cc3388a22975b2eb45e44f2f9c4a15947274f23871628d26c4c2391eed36066c48f231a3e06a46c04f23834a068c689469181ce1a42764cec91b753c060188fb29bfb37f46a9431d99be0ab407a42e786420b9c18e49bb8ce619c44dd42e985d20c82773cbb11405021e0438ee69dff01cc03784ec9df7020403e84ec9dcf020c2764745849e336a149c5c30baa0a4a0facfd303ea1d1256ec5c30baa0a422e0c5c125ed16062c0857d15b9005620b83fa80270054009817888d7272c2354e6f9c1e39e42a38e6e92ff25fc1c4898899a705348df4c5380463bfa573c4251ee115462a881f51dcd2aae77d8ae71555304e012927e96df0f641458b6f1896314c66e8c1288ff334c23f4eff804e05e24ddc11313753bee2c091589af3037c021814123c2475a68ac46d1a1711a421a83f88603037c0ec87630eca19b4443830088ff11fc6858d15036a35e277bc1a30356371a778c0dd20953b9e2a086769dcb01144084edb9de6080a76cc04d0482022276acfb91f653b466ee8d3503523642764cddd034636426d5c0db019e35326c1c03122cd01e66ae80789a4b36ac6c14cfd99fa32dc6a64d0f85c60c92684d169014e022c6a24cdb8092336a670c0130165334e6858d0f035a06ac6844cd199a6338406d80d519a1) (ReplayFast.packedGroup 6 0xd404b8fb28ba719cc29d854120fe0c9400583d9015e26ec95a8ee68147288c1ec83c718ae028a2c0c00b07b20f1c29d853d18e22404643854d8b022b7a23ec5d30a9a07843b287d308fa3a6a2e9c3d9006a01ac7d987ad08fa300a10bc00b0a7614f458f40a387b232e45c382170019005e2e985d5002e42a4051497d8016172c29d85c30a7a190c2d08faf22962ae2492d1350529002e00585250016148449249538642084484f8673064245dc1ec83c718962ee460c8b7518e2276462f49258016149c492493d87b214ec6638b8319ba3092492c00b031e064c758490187b230642a38c8691f723ec11e8231185d23ee633822f18811ace1ec8c8716ea2f8c20586b2917303ac67046d5a13e3232368c3d90a763f7a005c6d50016199432e86d10a3e1b6a459cc61188e187c633477590ea0f646068cb918522f145f78c69046a1dd48cf46d180161b44798480d8baa170c14783d9078e14ec40646d580161b54798487597420a7c61a484398061b7e421800c8aa30a4c1ec853b17ed0c361ec83c70cca19c4335853b0cba092418685508af30f645e08cbd17d22e0c24e906e83930f64853916917c9044e1ec83c70b861504124903c801f025c60180e117e9002e007800b0cba1994089400f8392061400741c9801e002c332853b0b8614f432e850f0312148c0c586d91f4a32541288fe5121e122452891fd0d1a44d40e4829587b214ec4808925079a24f20e4c6650cba1b642a0853b15ba0bc45b2883f1919003e00586650cba044c00585230016003c0ad86650a76170c29e865d0db23e9464a82511fca243c2448b3314a21a342878049175a3eac89a81cb10e9003e00586650cba003c089c5230db9003e1ad867100161994339853b0b8614f432e800f0a1e148c36c8fa5192a09447f2890f091229448fe868d022644d40e480491171072650e8cf3175a21d2007c00b0a46002c07691370ce21ae433285d50ce6170c32e86d91f4a3254128868d022607245d6850f033a072c1c08295051a25f2005c00b030a15e2005c65d0cca003c36e86df0e3244ec00585d50ce614ec2e1854111f60c7c1788953052222cc8548a1c91f715e400786df0016451c47d82930da523ee0cc8579801619cc00786df07b214ec19091471dcd003e00781850016003c8b2857905260d6c369c5d50ce60e04790909f028a1692336c3d9006a1c9c7d98ccf18062f7c8ea8b688b4b2fec5f18bd303460f641e38bfb18e22dd48aa8be28af30664007454d97e208ac5f94217985208ac621403f97f6053c63f400f8a9a15e48bc8cc50016003c5df821716d61ae433983250526144484f8bbf09ca00fc02688271d3e32f22bcc54d0da63ac208ecfc107b20f1c8608aed0239003e5df86b907b231fc63d8b75001e2ee22a6c1890a9a331438c83d900162efc35c85d50ce60e0414a9179064a144441f824d01d60b640578579180a2ebc8b08bde8af32dac1ec80350b96175429d853d012e16945ed89bb03c2280c7b883330ec641f4616866d0af223341e688dc8b4b03ac12682d904ce0a74151832f185a458c5e785a4907f19cc19285d50b860a3484f454d83121ae436983d90a9a330a2d2c3d9006a1c9c7bb8ef3175e2fcc8b98bf0852b0f6463f8bb922c22f8a005c19b001505165ea814482a305446318c048017062c0ce883f1e3a1c6428886df18422efc10b913b16d61ae41ec8673193a16945da8419143a301c07b8ba700162ecc14e8bc111f632cc5c0899305292e8602380411741002e005822f0456305264ec6730dbe308419185d50b8641946534c218a7615048a3839705e12efe1ec8407081232ca41fcf1d0316067441f8a2307b20f1c3698c9d042e413c5b58bbe94471994335804d053e0ccc5114bbf87b20f1c64e882700162eca5b5cbbf22e9085e35c83d9012e33646028c03001e2da2005c04507b200d43938729199e1df410b88db001630848e48b6a97671ae41ec8b6d187230dc0078bb2907f06741ae835b107e41941cc4f1d83360674758c3d91986102435c83d9198632e45e2800f170d210e1ec83c710853a864f288451459328e58a8af316462c443e589b69817092c18f4bf797e22fec5b48cdd181505460a8814f17ed2f2e3838a6e974f328c5d34145980a05145e54bcd808a010c5e64e9f87b200d478e849d17813a6e61b822b184120be34c923c901b20bc40689e88e0701cc03887028237046c86b90e09b5b08e41638fb506a135ee2f88fe8931b26346d64d3f9a7e06b40d38d1e9a2f35ec0d48d169bd71914873864285171adc1a34259851609641484de19bd644b250dc2311bb11cfe983873f143522c62e488b0960b13040278b048cb3196432f84c29ac329ac52c8a8b14fe3d4c544440f881e3a7c758840b1d351ea607c87a8881f10342074d5d9bee1afc6fd407980f235746f08149029a3582207c407081e3a8274fc40908223a7a7b5c24b0415136e20684da9eaf408449740778d4601da376c2550dda3d5a539cf851f7e29ca7b4ca7b07be2ada01ec6990cf600f25cbc5f5172d20ae4158f691ed5415e3a2846c9e87124c7a146b587860ff21f7c493092229f2112c6b5256246e41f78224a097457c8ae82490d193bbe30283df0f92204c2268eef0ad13b862f789e085634914110827b1dc20ac2812c43b1d4540863918865056d)) (q (ReplayFast.packedGroup 6 0x356a084c00b0211177e00587b488bf002c22f427f801609fa2a9c00b0aa517760058b508bab002c4af45d38016202a2e8c00b1ec9172e005923e8b93002c8d645c3801646aa18ac00b06290ca600583288b6b002c8ee45b3801618b225ec00b0979169600590f48b03002c85e457f801641e22bcc00b1e35159e00585dc8aa3002c33b453f932a3d4c4cb44d189a224ba267c7f10bc61a142fe927511de1ab494c857d045a0114267853f0c411536544892f14f1150609b8b048a7f03845d1453d95f6214457c453b876e0f92279d253109e3b0c986930b1659139655c8fe11379136e2f18a8d14fe4c2c342900a895b12b44278ec3098b4c2c54644ada4a6177c3428a1488fb17242e8863c88a3183c3ce44278ffa13ca1f0ce99152d0f664cd899f133a0c444ca43b3932e29bc515884513c50eae79a82b686bf41cc82a9061159d0cde4cb89a7202e269218bc9d5062e272218ec5ff250a178214ac69b052900f64e2803d13910c5e4e989b31f162702186cab123f22aa2182ca99154a3cf4534429d9be6358a14ac5fd0acd0a4e14889cf13a50a464e989b313aa27041f589b884ef1a6435089be836709dc3ee8db1036634a213bc7dd1bd9085e005833683ff0e7451641f5873634fa0f9c45108d107260248ef6819f0294067418382723c220a8c27703e5051634485ea823f3cdc6c5411d853a0c72089c6ab03e9041e96985b50b650316342865681471a8c256409788322232045c239184500fe0a68ef0807317c41d94017846a2c0a007cac911fa2b2a005c00f009e012c00586650ce2005c79b8eff1249005e005800f0e06013c02580730a761444286850f1f423eac00b82951442420444b895a802f3eac0058703009e012c29d853d127e255c4b18bed1441003e00785230a1e3322007c0390b96003c28f800b07b214ec2e1853d002e0d7c31e8ccd19722e1c44b843b0a9900e60cc800f0a3e172c2e1819d002e14ec2a0907f0ce60c94005835f0c7a002c7cb873e802f003c28f85c30b964394005853d0a7607fc982400f8b9619cc2e1800f0a4e06540c7819309ca072431e811d064245dc36a400f801e022c0c2819b0ba62efc1ec80170072054404b826722ee047c50e829f11f600fc6018b6917e6036c21d8ee4807f174c045819b030a003c00b8039012e05445df803e812f19cc0c1831f0da500fe04b83d922ee047c50e829f11f619b40228579118100e600583d9078e199433985410a7e45940ad824d1ef60a4c08f802d143a0a7c1518cdb104e0d2c21380c323da24f42a883d9078e14ec638803f1202241c35940178072005c59c403980160c1420c88750a7a14ec2d0861d22e213941ec85410a7e45948ae8293023e00b450e86ef0546030c14f80390146300c5b48bfb17fa10ec6bf881c81470a4c5df80c5007e053c40e8be7034e324a007c08b0336174c2ea85c30522003c2728185177e002c2e5853b0a7a150429f86d3023e00b450e80a30c82041c0fc9165041a0544114866d03fe237499388f0820f170c2e586410baa0a44005853b0a7a2dbc2c086d103fe09bc5c240a38baa170c148800b0cca172c33886730a7614f42a085a105e2190c18f8511062e106425f80c30baa170c1489249028a169440e8bd7180d022e2e980a309ca044c1ec83c70ce6022c1908a2522ee427c5d88c7f18e22ee424e8a0e8117174c05184e50226047410b851101161c4c00583d90cca19c4339866b0a7a197445f8183256a457484f890109863e6463f8bb918ea453c5e9408b96d62efc00583d9006a19942e586710a7a14fc38d8711065e0a8c14e810709862f346cf83fd180e44d45488b0b19520c3404588bf1ef9022e133917705ea022a186c7610fd21c9c0ec84db0afe367210bc5cb0b8618f40e4c00b07b20f1c62b8217260d0476005853b0a7a168438981c8811704741868b6301162e2a186cccf023a029c5b141138baa170c14886730a7615044a985d50b860a442e581c90c82044c41f85808393002c339853b0a820bc4192915281470c34827818b16d6174c00583d90ce614ec29e80a30a2245c423e832303920b3c1cc84c5053a23ec1f083ab0dbd0f8600583d90a7601146208c2f1822256461c43ab812e2dac5df83d9006a01ac3938bc10f7a333c1d58f89093a32cc4298be687570f641e38b8115da2e148ed8b708393413c33983230a7a14ec00591710cca172c38d8711053a072413383ab0731072647d8b6b07b20f8442180971e22072223ec53d0a760c3400585d30316028c8b88511209e2dac5df83d91446209c23e86df98061b7c5b4447d9326011461e40a3a09e002c2e586730b86028c191847d0c7a1cfa23ed04f00163bb420c87748147413c5b580a2818b0f641e3809703c211f43af80c50e62236c2bccb6d087630da186c18b0ba60c342888578842f002c29d853d042d15e61ec8c07196a2e0c21d8578842f2c5c10b430d8016172c29d85c30a7a190c4be85a1061a20322e9c19d0332062445986730a76150483f832509ca174c84e909f0f1922ce0ce819903121394339853b0a8222cc84e878d107e427c1788113064122ce00583d90b961754339853b0b8614f4057828d137645bc4ec8321228e280c3208f7103fe22cc64382fb178527662e585d5065e0aca3c6c3d917f631fc5dc8be3173a12743c6499387b2) (ReplayFast.packedGroup 6 0xd16706860f09ca0d1427682ef05da05744e5846d213a4ccc0cf43379c1a0e140cd818b07320b8c26d8337068b183c77d84ad068e13943fd928b0b760a8c1a244e5884a171c7e243478c1e021c1a344db85c638343078efb074a056493384ad09da1c6c01380210842410406581b3065e0c8a1d2c3a5179d12b60ac88a109da2b5421285c6874b183c043866f05460d1e32284211bd647349454345853e496a19bc33713510a4e924819e8523274414892a705250b2e306846c83fb13944e1411d82a21a8c28f850d0a3a044c83284cb09c213a438781fd023a35843429253109e3d8c1658a9914d23dfc55242cb89b60fbc7fc84ee83fb04d40648ce4823b1b9c51b8a9314c62a1454f8abd091e3b1434280751e7a0c343fb860325120da46df4113a0ca03d60a886a30a3e143428e84e109d213ac08986ab199604740cc926d1e4216d41778345068e1ee410f82ad01ea273208ec6ef02261aac08e81fd15163f9c2f186850dea213c7b1830483fb044c35581fd095a39fc4158b7e83fb0e640c582cb114a2b842fe86cb0bb5047655e811d1c0a3ad436780df0bfa36a48c88dd1031606246098e7f1a0646348128b7e823b04747348d771cfe0bec503411d870a268c5428707153d044e64f811306b60b8c3558199249204748804113993e3f4c0ce8ccb06b60b8c07e86ab022617f408e41dd935a20ac4da4151922605420b9c7190a3a122424386e30dc1054638c81dd09d213ac084863f03fa14340a883a502e6073a0a8c71903ba13a431f84eb05aa0df4286851d09c204240fe85bb02a10df635583270ab202ac2cb868f200a091c64f8ffb0aa107f635580e70d220a7c1be81c50dc637f20a8c2d50c52054432681fc82a30c9c64f865d02a24142314c32703360e64171835b193e197419181518c5218c478f81510acd18fe38c81dd0a1a147427484eb021219142cf863e83fb275c50b86f50ca607f231fc8b10c8a183c3cd83ad0312387a084c1dd0a1a13ac27484e10a3a1c6416881088b77183468a437d8d56039c348829f0dc632aa089c6ab01fa17f48804109a0ca19142cf933d064e383435586cb0bfa443436b837d02263f5c08441139fa6044c4eb8c891f250df61cc819d06fa0b8c08ec11d068d0f7e3288a8a87b30f7c6d2437d870a062c0e6866f07b1077638c86ef0e320df42988489090e1b8c3708b6120ca1c641be86e10d5631dc82981dd1fce2a2c2bb8aaf0c7e29a20eec7190a621b8431784830d5631dc82986c714fe1c6429886ab18ee414c50b83270b7627fc5418a2d0b960b7434f8389089e139c0ee46c78aee1b1c54d8a5d14621cfc31f46c78ca614c42398491142e3fe427787f90e461f0442c86f7070a2dfc2f7879d087a0e24501465393ae1934368807b14ae194c4fe46518fa22a922dfc5bf092201d48068a648b7f2a843638caf15390df6355905318ee0df453f8a8b0a1e16fc1758651072a205480881650736416c3918f468ca3285c32685090de63d4453e884f09f23b0c7c28af08b7f38342ddca170dbe193437a81fd950227fc4668a2d03fa27921bed0530d5631dc50b850f183e1dd43da82eb06fa16ec2fb8395102a211c0b281f914d22394557437d85d6285c287837d072a2054808816507361944823437d85d619341be878d0de90df61c2837d13c20e344fd437d8c9a10b4426872310ca1f7429a86031eb216fc1cd837c8fbb2814553803713d51ed63da8fe70fa301d453447b58f6a1bdc3c6c84f1ec61e3476547b5a0322dfa3ceca2b166a28ca3c6cff90e0e223c28083d88eeb414c3558c770a1e3834368473f8712280238dc5f51a4e18f21f6c9cb07da00b2388cfbb14b91c0e7468e83093a35c236fc9f913be0e244ed46d5a5ca0732329c9e3006e29c20eeca8107de29640ee86528da7172c76e8f8e8da329744f38a01006e2a6a2ddc5bb14d11b1e2f885ef13e516ee03a85ef109a1fe43e089f1155e0f342dd933a8d47109c32486838a064a02324c6491546192455d8649084e1b1c53386830d451b1e3248ac28d67299c351c5ff085a3fd454b46498c922a7c3248427154a136c341c4fd104619d435b8139075a4c4434146498d461922356d00115251a8e21386890d46296480083ad14b613f441181390d6e4c4433a834b04422c12351c82b0d111a0e57b8221069519de0a591ea8c9f19cc3774427884e193c339c5112501193e37784268c932a1480c8a628abb213c7b1892f14ad109e2138aa3084e2a7c324842720ca193c4ce855d073a28c22aec55d24a5193e3428a7e8c932a94213c67720ca19242134507873a4b540b3842d0c9e141a324c6490ce64064324c6830c911a6e1ce90668d1325b453444278d36269c216842709223d6c34492d514a51a26344884c8ce726542488d7f25aa19cc52046498c922b3234dca4315a24be44d84427948e26dc0b384268c9328fc4d68167054916f60b3868505ba0e2437a8649109e16f496f46898e462194595468390562a1233bca691516406456146738bfe0582338c4830fa110d62808435185519b6499882c8cd71a143418b1a86ab08e481183548c4f03a47e6400b8016189a332c00b0d8d0a6e005829a8617002c185465d801637ba04dc00b0135195e0058f5e8c5b002c7f7429980160a622fec00b23810aae00582aa8bd7002c6a145e18016))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc7f98b9f018221543ec87f109421b1407d92ec82e7282434c8a0b13fe1f7c50041098c1e2ccc168864281eb042407a901913f504c60399210822702ac2cb85590d1e1c641938c77231a0a3c5bd801f139a1fac7fd410981ea042480c81130b1e04c452b85e914bd04c649c8b7e8227079430586a50e3231dc28a8b96821329a407a810900ea0b6c38c832705ee4cec1478aae821303d421684910d0a1b9c0078075070a3f9c1c68a99060a27c43fc87f70bee096c40487c125123f1c55b8aaf0d4e48c207ac7190dde2a92007c1130a261384354871902121b9408986e1001e03f43308505094a187435c8659174a03d4790840f065e0ccc0c9817f032a0dfc7069123213e1b3473a813102e608dc2c5881710361cc43f688db1c56359424e84d282e7339c70741318d9a39bc2a38ce681eb138438c81090dc21aa4372865f1f2a03d2089c00f09c21aa438c81090dca197c7ca8505094a1ae4220817309fa04c40898a7911e22a245518aad134e1534476860708ca3b1499d87f90fee08dc3e487d9016e19dc47a417389c21aa438c81090dca197c7ca81730a6104c627086a90e320424372865f1f2a201427e81131585003e4028a6909c21aa438c81090dca197c7ca86e1001e191407ac48707cd003e098844109c21c6408486e501fa19e4370850501ea04e41998927001d03d638c81090dca197c27086a9098613f415e81311f2a1b841af856f20ca03d41f3c4890dc503d627086a90e320424372865f1f2a1b841a680fd0a0a448407a85f714862b8c508878f13e90d7e38c81090dca197c27086a9098613f4098844101fa19e4282800fa0ca003a098c4e10d521c6408486e50cbe3e54370850506be03bc32f80fd02be208c12686790cc22ccc04485c70ade04c4007825f07460ece0bf8382801f003c5dd8ad915d22b444d88a111486124434f86031fd5003e5bf800f07662972007c9ad03fe003a1d9c55d0ded0d7e270871902121b8432284870912146c19186e2826313e41f38ad48213042452e810902620d7c2ce859f0a0a3a7422083b3135e26c44d5893b13590ece2cf835f0b3a3a7408483b302a22b421d9c3b302121644248846d09322ba434f923d073a419452144998b3e0d7c2ce8e9d02a111b62cf835f0b3a3a74220810902a22b1a220c7190906223a1d9c109100a29a2084c59f06be167474e81310b2204241d985050aee2a242328aac87bf17bc50b86f487932ca47ac8b22826313f409843b38b3a0d7c2cf8e9d076613f427c835f0b2215dc282880502122d3c57f8b4316922c544e38b890d3e200c76183c920ca29321d9c35f0b3a167c27087190766196474e853102662cca1d9c59d06be167c35484e10e320c9c36e83b3092a3a741af859f0b22138438c853109062ccc15c84e682630d7c2ce859f0b22138438c81e30ce214c40988b3287671aa427085510656130a1d2c945129224a42208f5886bf14142bb835e86f7257449b894f08ca24421afc8df11b2233c23288c2868f02440b54337978e17f2191c04b18350c761758814854b3ca44a3429182ce12441bd4225a562013c112428f8d561c642ac8bbd18ee0efc8c64277873a3d720fec8af11e60e2c44541f582ca3d0a0eec1670f3d030633d9116807b1bbc01e403f8cfa28c201ec11d007e1a8c28680c1052209dc0fe81dd0fbe00f2060c0c103ea0a3c0b282a5089213ca147c5e31c0a332c6e88ae10e4a069c0d1924924ce0cf418e8fe9193235dc088862d05f628220facab920521a6476781f502ca3d1c54f41f595721a648148e05099637445708725034e228419d8fe9212a3b047568e3f0bde1b042b28ae481832b0454c8a691f162a9201fc03f0a1e419470680c1103a26744ca80751331030601f850f1c1a4194285811d03ea0304147909f062e23141a38323066d0d1e30683e9044e0b4419443238be23b82147cd3d1bd20d7c0d6832281833834285860d08c20304760828f213e231438d864d062e0cde1b886850de6213c7618f85153a1424548431795d60cda0fac50f20ca0e140c5831706be07d4191c84f1d863b8c19183de866f2924527901914890ca645882b486471c142dc8a4a862f383428584611d820a3e1af884f1d860f7c2df8f85150500fe19b85310906047418b860f066e14c4241803f051e17dc38982cf04ae062485782b5209a0cec1a3428f807e0cdc83285310906122408e828f030a0c8c84f8e7e86470b8c19088c506ae2cca147c60f051e49240cf91a1213a02cc0d98261065e0cec6e282b5213e320c2d9428f8c1e11cc3378bcf068e0e6c05a80cb0b8a17d4317802500421a5424c832910ba0ecc5608a871542181c781403f866e41943078531090e122408e819b0316067419182670bee3dbc1678257051e092c1a3868d007e1b4c19d82ab262900fe6048c65007e31421a3c66f179e0aac5ec8c0903462faa191c3991d260b8c07e82f50c1e14c4241848709123b7468e80cb1d820094011802104c20f545708e0902760c8c041820d0bea4bd42b38903181231941d78c50866f419419b4317862e0d1629f899c866f047428e850d1c1a0cdc1a2881d1cfd0d161a28e0d0c1e021c77d8347074a06148d78c531e8a427c1718325118a1c6c10643a5979e49249338e11033d0d1e7068efb213a3f34065819f0042492493682e30749) (q (ReplayFast.packedGroup 6 0x1340258d33045e344c0a1804f1a920c6c66b802f06ce341c09582fb0eaa34f413d810301b216dc6ec83ff1aae083c6a2436785ea048a1afc2fd05f2341c0cd8d3c869f012c689804f1a923554253850d1aa1084e3f2812a8013108c1148403001208b41158d39020634bc079868d1a26129c109849d21463512109c42301e61a3468980f91f8500262018d2b028e033c017831b045e1c9c7798009093a35148518d2f05fa46242a1910c80130c6c0678d2b028e00bc3938777199e3dd43a492150e5a360c697800905ea092c0538267171e084c6a285430b550d2624e83478a3a3542198c2ff01510c162e38ad485d3057492481051e423c2c257862c85cb03e491a42178eba46f20e7c141212506fe023803507fe3dda08bc763069e1372081c10305d23772081c21702060d7c08b8dbb031233bc0df86131a6906fe08b8dbb060a36440b5d0651e71045e081835f042e07541828d910096316c08b915719de06fc0b58d35215e095c0e781590d46120c7d48656839f085c081835f022e455c67781bf033a316c2e9842682d7085c081835f022e455c67781991ad203ec0ce8e45060a3644068809103be076417d875f1c861d6c0b5836d06fd06fe10b8985130e262480c8982822f05940818217060a36440258267022e35a43e7819b020a054c9248f211c8a3c2c1718b131039045e13381bf02060d7c10b811703bd06fe06b80d119de427469a411781f6099c10b81d90ebe1d6c08b8cef033a42747228d35070e0d1a08bc1d90ebe1d6c07d82f5022a099c0b281d5014a02340e7819e8207085c1828d91022e06f46dd81031ad2051c07d81bf033a33bc06b8914839f05ac1b38398837f040c6b483051b22045c0e28e49037a36ec10b81d5009639140cf836d1e7e427478a876104ce0bd417d82ff0ed60e447218e0b023a412a081c3051b22045c0e28e49037a36ec10b81d50096316462a8115033606640828f211c8a0b94677836d1e7e035c0468a31147628b4514875f0ec212447f98685023a1d6c6678855147205ac85387d902061584250883b21d21af4721411783aa0c146c8804b1a6a03440df8dbb0662054c79082f5022e394c287851d039e1a8c599832f04523dcc72141178332066c1d8847319de085c0ea83051b22012c72b86a3029e4abc322811706921582198cd35037e36ec068821703aa35a4714814703b21d7c7cf90910662394c6748e5b2396143499541bf860a36440df8e5a860b0c1472983318a1e396a182c305033233bc18282e91bba037c0a0821703b21d7c3b0874f199e0cc48e48e4b2396393c72d82e91bba085c0c2850d1b763ff472b4331811a06146dd430585d2377406f8141042e3e746b442e98a26396a10dc4551fd9085e10b8d9103aa3b247688e5b131e0ba40d083e7243a394c10d809d071a010c1af83311cba0c147d94331842e36440ea8ec91da2396c0c28d6901f2062c722921d1ca60cc42868e5726561d4417a82ff1c16103e865802b041d0cc60ea82171da23b246c88e5b034202741c6835f066243221a4c43b2146392a182c231065a3892174ce430342075410b8ec91da20f9c6c88e5b243a394c10d809d071a0124021835f060a33bc0c2818b1ad20ba47228bdd0e921ce41a48f751c16263411e81f1225a3974107826722d2392a1f3c031005e35a40c08cee8437103420084071cae393c725846109623fb210bce5b03420ec472b821b0976393c10b8dbb030a35a4018840f0806011c1af83e71f65103e06f80d701a2394c67791411a690f9e0d0821b096e0f9c62d840f1c86263411e89671cba22240998580881f086c25b81a118b6055c2ef8333065603f471282311cba19941b242178762086c25d8e4f096e316c0d38e49065e117c2078d690f9e085a207c1a11cae0d7c220840e88bf0cec4c6444181be00c481d421b8436103e2878e528437068492483e70276055c1d88e5706be103422080250056086c18d8d35035a392419d898d081d086e72b840d01be055c72192491ad200c403e8083010a0d7c62d8cb10196186c22184611c9e3b04023821b05520cfc22f840f047a259c72e88890a9e0cdc2d3421b9c9e011c7608e57081a020c0428c5b1c4a2634394884b0efa187410d88db1792382c76385a90aaa153c6c99053225511060d083e7027601f402584411c92069c0d68dbb1a6a02749129339005911061d88e57081a06841f3813b02ae49241af833b1c4a2634022840f81be3c046b443e78762012c0d0835f03aa0084082810d1ad236ec01881a5034e34d4724838d07ce110c22c84611ca6393c197833d0676263438586490c3a212a1f3c10d020a068424b86ef0a150ec62868e5a871b033406f80cb08b2394a1bfc32f1c910d7e62d814f029a05040a38e571c8636446b48309820a492419a832b061212bc2a843059cb6068485781d508b211847298e4f008e10040c48199033a36ec7648d691c8a069c724832f0676390c4c688e085ef3b742e5909c85e709444b9428f9b5633f46d58d08846f2064688417585e605d440a4173a68e27fa0a8c173141a05445058f4913fe079c44f811d0c92282450089fb099608da0b9ca0b03ce227c08e850302a2281c5058f4913fe226450483b121ba2814929885710aa1ffc267415182a2283438b870e82a3282c0f3889f02a205ca11bc4910d32) (ReplayFast.packedGroup 6 0x74635931f085201344ba894f20ce217c7a6850109f2220c4a0912702ce0e8c45d404d87361834026839b20ce230c79d88d8809b252c4868f3b1f0a1c1434b8964803b007c0b4804900120e6c038807311923d84431885f102604ac0f9801d12ba084c2d3828b12d50076390880902d20e6c0388073003a013410985a6809b1c84027804d0ae625544a68385248e0e8c0fa401d8cf6204c374816900920024027804d00e201cc2b185a7051609ec16c8ea7088a058473c804f009a0074038864d041a27a47ed826917290b6622385651c7109ee13d9086851715ec395827b888e3ada095c8f302d22144471801f025623aa0f9c01f11d504ae2fa839b1ec221843f881690cf604ac3038fe30aee07ca095c169069a0e6c34f85f5009200240f985771066421c09586c084e3462411bc76d11b507ce027804d0c8a31142e3829882c305a4706412b888e132c65d812a803f013c24d839b02d2012400f81f30aee165c1bd82371216241447f860302c108de1d28f3b20323e14498401f803e2484007801f009e126c59d89110736181c4a78fd9126d007e027849b073608dc42f87211e9a01bc036801f00e201cc80383d50ab2250c48c892f125908de7c28f611239088e1758fb083eb3c8c449412b809e013400c801f0096235423b828b0cea04aa0b4c51103ea18444718049009e11a40fa88c900de01b4038871700e61c5470d822304e209ec6a381690352149c3e14169809a013c13d8e35046205a40f3887d0afa21fa0b4c04f1d4a007c02480731bea35e41ea81688447013c026804b1b1907d60fa88d50a3e0c8a0fac8d903ea088c0278049009608dc47c842f0092012c8008fbf060e217c4388f4d03ce44a40e541f5844610bc0278049009625ec11b893709220cc44a082d9060e1c64441897103ce07d40e543318092013c0258237085e129419192190a5a25d43e182b71a9647143fa4307885e013c024804b1f7e124c42f8f4d09ea13fc0d7852d23ed0b664a0893700de013c024807312ea13b42668eae851f0e747b0427b809a01242b28d31088e38da138c04f00923aac6a984471d65088e024804f08d22322109c04f009a1824846420f8c0210ac23a844a82e722242a8414393ee282c0a8899116fe059c0b94131829a0374648412b8d6e3e542ee412984aa0e741c384f68247365c0d18de6823716942579266819f1adc7c382271d821854111826107e215d45a3813720c501a62f78f2e805f1554600830a8013002469e818b001234f40ca8d1f005e335c0258d1317fe34aa017c009033a34f2004c0091a56064c0048d2b031e335c0278d49009a34cc0258d13003a341c0678d2f00d200bc1078d570aca48bc471402f803e01cc1eb8d070096344c17a80a90e92206c0268d33019e34bc0178d39060e04fc0048d2b070a013c6a480710636150c82185551aae08c42b284050b6e161c081861d266d01a60258d13009a34cc66b80cf1a5e0024695804f1a9201b400e80711a8a0ffc1db806905ea03f4054811b0e92099c13787b1041a040c2a183d105b210ec2c6855925ea240c6a640698096344c0268d33019e34bc03489768237013c6a48d4507fe012c689813f19ae00bc05487430e921d343db87390f621ef4147852b1aa2129c24e811b09b214ec2a585aa819f09c45be40699a8a012c689813f01f20024695804f1a92150c034849d0a423542034cd7d023100260278d49009a34cc00e807103aa033c0948d2f041625dc13385430256335c4c581231a0e04c46a283b7028608c40348d570876353400483468287013c6a48d4507fe099c0258d1302820c6c40890eb087612741a38d4c8257033c0948d2f00e20074105804d1a6609f4081822d01ba04ac0258d13028207540278d49063600c40988d4507fe39cc7bb41298096344c0a0804f1a920134699806f00e200cc11581291a8a050c0cc8d0716fa0cc413387491bca221c6a64143809a34cc067804b1a26335c1388b7d04f504a60268d33045600cc0258d130282013c6a4831b07fe04a466b898b04e21c9c5be8ccf1a0e45ac0c28d1e825304a4095c1991a0d04a60268d330096344c037806d00e201cc0a140cf809a34cc0258d1300de01b40388073019e341c094898b01ba040c0958d2f02872df41338ce0825700646da412985ea012c68980cf1a0e02a43a487b10e723f04018814103aa0e140178d39009e35240268d3300de01b400f807100e60c6c50d8d57025234bc183812b0e4e432c6a283b70286150c82185ab07a20d246a68ce10876335a0a1c04d1a6608b4081802f1a72013c6a4801d00e2083483f826719ae0a3c00484d70dae3542095c04f1a92007c1ff90cb1a8904a617a804b1a26033c68380a90e921dcc0188141009e35240268d3300de01c418d822b03da309c10188871eea335c2a18d4d07fe48346a240cf85ea012c6898141005e34e40278d49009a34cc00f8073062634bc067819919ae09c41b385fa819f06644c5402f8096344c1a7812b005e084c683402f82560d3c026804b1a6608bc6898143005e06340c08d2b1a3e1d5c094402f99ae00bc0278d49003e01cc0c780cf06be0d9e1ff83d51a890d7e095804d009634cc1178d1302860c6c8ca412b803a01c417a835f1a5e082c09582851a7a0bec13dc1231a0d04ae03882f5003a0d7c697820b069e))) (q (q (ReplayFast.packedGroup 6 0x34414f8b9a8173004463e8403008e01941998c5d00ba2d7c29c853300ce31bc2f08bab182e3c840198bb70e4e0bf476d4067802231f4201804700ba14dc29a8533006a460403587950f4a1e9c1f283d3099a12741a99039176d0196122833318ba0cfc19c8b5f00ce08d411c8111182e31240f882a10172025c0328835041a054c2a7806f053e0a5c1538f1f0acd02e625b8c8080cb0f1413f401182b2019400880b918620ccc62e8dc5047a08d411c8c85182e31242128cdf059a44b205cc01116be08bc11582310172317460b8c850d6e12bc25a832b0baa10942a940b9845e08c462e91cd190900460a0801117f214e429a80b918620864398875f008a019407281a103b503965fc8bb7006201749338029231a31bc28e8c7901be101c38f4011828214e429a80b9186208643bc804500ca2edc018853702aa2f8407d8011011a064c5b940b9817214845fc40b9867631b41998c5d02b205240728c6f083a05040ac814b017213b2072c15902920ccc62e833b18da01945db80310282052c66980e50d72011c4508c72829706840d3905f17c103960a4805d01ca3ddc2058c848293037c06e8c79189209040fa41418966320207bc51d18f103962128cdf09da033405cc6b919a5019e5af822f047a08d46188c85182e0ce419f817280cb0194033818f17f101960328c5d02b22d7c1148239045e08f411a8c491862321460b81f506720cfc790802f084a0c2c63c8c6f0032336c25780eb1736025c5b9828918e5019e790806518ba01745af82f506a20ba43c981a10ec6076a032c10502b201745af8309065e0ccc0d081391e4230c486986c906ae0c4c0228efb18de2d5460b91cd244e00d411581e718f20c045fc405d8a7214d4032805d17f2051c0a68141176e31745e883331e4230c485a85390a6602e202ec05d18fa052c03340b985ea0c4c05c405d80ba2f4409f80668173080c60b405d80be019429c853500ba06840db81bb17c22e6c04880e5186208643a080b881cb0ccc62e814900cf063c5db405d80ba015403285390a6e14d40728b9b00ce03dc086810517c22edc0488149002231743bc8333043230c2033c06700ca04f45af85390a6e14d488e90f31e1612942578c730c5a0f943dd877d04320aea072c06700ca04f45af85370a6a0394152911d21e63c2c25284af18e618b41f287bb0efa09ec15dcc31066631747908149176d0a960338065027a14e429b85350052008409b810501962edc221814918ba0ccc19a8c3104321dfc3d283e318e6105c179897e84f714e429a821884b700a48c542258592482c85d4177854a24ba0b4c615044e3b0419182bb07e2030c0b4417589c20b52047cda321a23b04191813507860fd201cc39d007100de545803704f61244534842d011e096c1ca817502ee49c40b2831c82ef0f343fc82d10f8249cc44885f716b905d601b808f02ea0e5412d8a69085a12441b0857704f6150c175881502ca05dc93887f905a249cc58785f7044a2c245ae408f811e28f2168c3cd0d16150c3fc87f70e4620243ec8859208a128c17f83de83f710c4219871c811f0d8413d868b06ce15141bf884f011e43f4577408f86fe213c3eb87bf06c20d9c2a3827b03f6151401982dd006e099c3458543085a0dec545849120d223d4168849f087a036c17f841112f21c9c66790a7014e023c855437f95161aec534437b87120f7a1b3ca6926762a2a01bca69151609ec4f8803715850d86545846514d109ee13d8a1285a312441e688f50296127a13dca19109a1c8c42c9007144d0216168808504f50d7e80c8a2c869f06641924349865a2eaa103c357040e2eaa1a3c6b70c590cc612b82cf075a03247c6432382724a4a0b7c3ad03ce120c28080a124ae1fcc0b7832281b33e446ed80d919c50ca6293851f05a9033e289811c80130024067410980120422191c00908690c1e00483ec85b3002438d42d580121a8a08ec009023900f6004803c85a300241b042a7801211aa145c0091a4d09ee0048fd084d30024168422380120b520fbc00903ed084e0048e9c8413002484241fd801212120fac00912c107ce004862283c700242d141cb8012409a0dac00916c105e600481e281430024050416980122d1a0b0c009115104ae004879a81130024104407380122cca038c0090ff501be0048b1880db00247bc404f80122bda025c0090dc501260048820805b00244e5401f80123c1200dc009005900660048088802710e42d940098012012402580130032235400d801f0a3613f46c0886e803f0024027804b0a3a130200dc5290a320c8a00cc01f0026006400485250092012c0e58bcf11e621c480088788027007c037806d00e201cc00d81a1031647d4009401d8a463d5200dc17f10de498c0b2839b00320024027804b11b2147426088d50d42207a00cc8f90256007400485190a5e006430c92c28033006c00c8049009605e45e7886e82571bbc47c401f8a1e0026004801f11ce23e447988c31056236200ec6b1074e088a004c01d0012013c02488c9054e4c7a004c8f3003a05a40278049009600240958161036a4bf46d0416182c221bc962860f198218f42bb88f911aa20cc10988e282c3480c70682a71982174447c88d903fa2d9a095ce8b088e3a1a00ec01d003e23e2026c60f0651007e0b486ee803b01241cd804f003e) (ReplayFast.packedGroup 6 0x53c0cf832f021a038473680671a7903868fa81c281bb037c06b80d11cf633d48a08d3c817312dc64783471e4100be206802f217239ea045d12d05ea0d42036c08b00da116473f408d8312370a036d09d0bee014473b806d0206025477e8e130466038c8578b930916068405c8e748117427412b806d0206038c647828d0b8617240d0808d1cea022c7408f6f047601442458e77017339f40f38de901ba053c0df408b834201b4081909d04ce108c12581791d7e37a409e80dd01160764730876102c6056c0ab8fc11ade4b2c1728d98811b106c5c98f6f0b96155441c406da13a099c04a80e3191e36d413c82831c2617246af82cf053e3a045c980511c5e39d473b81ed0ab61db48784065a33a1dec46d405d9cc2323c1178239047a38bc72285e11d0100d61998e2e8067153c178402f8806102473b83bb1ce900460328c7d00ba00445e880b9176e03e40198c6f005e1cd43ac91cb00da100c639402f805e00d42928bf880bb1294017803318de00445e884a71902086c639402f990200bc2868c7c805f01740178bf880bb31e420680df011a2edc018806d00ba1da407281d880db00cc637801117a21e94036408d80222f4407081a30119038663c80df081a00cc637801117a201740ec875f0f6e01b603691cb18e501b629b8535094e0f92019c06d18fa00cc07d8bb7017300445e8818517c2063c5fc819901724642036c06d01ed00d6008803517a101b601985370a66101c1e8843b16e601b40c48be080db00cc29b8533080e0f4421d8b7303262fe406f801123222f42032c51f191500d60d181a917c22e6c90e8c80806700cc2038c790812147463e403380662fe43d5874f0f4e00d40088bd101ca03b45db806501c203a2032c0ed176e00d43d3806518fa00445e8804300ba01ac114806d189208e411d823318ba321460b86d706263c9a036c01117a2010c02e87a7006a01ac114806518fa03b45db815d00662fe407287ab0e9e1edc29b853503ea31e40368b9b01ce2d5463983e31902110c90d80e9839e2f82036c06518fa03b45db815d0f5e1cdc3d587b7006a03a4639806d01d613ec5b940e98a6e14d407440ed806a1e9c0198bf901ca1eac3a7801119422f42074c44707c503960088bd1008601740d481ab173631b41518c4901ba01ac11c822d18ba0cb4618406580662fe43d3874d00222f440328bb701f2127491a40e181ae06045b940658f5600cc5fc8065011b06145f040658e9e00445e8805d0346424a019c7ab006a01940468c7d093a00cc5db408d8a2e3202036c7a70f6600445e8804300ba14d420b8b55045201ac0708c491db2091c618846f182d01963d3874d00222f4403290c9176d01963d58035006700445e880430a7214dc0c6817b16e62f8404680ff0e3900be2938c8a802301740198c31005e055c1978c6d00ca31bc0088229046208b46428c4900da03bc07380eb17f22e6c5b98067835a184a008c067176e00c40328c6f005e055c0198c31008a004463e805d0a7214dc29a82190efe1cc43be87a501ca09240748c4901da31e420690ed0e522dcc06680df01aa104c5fc8b9b18e606ec857844307c503b620d80f30d1903a601780e5049214e429a803318620864398875f00ce2edc018806518de0cbc6368045002231f402e922918f2106c590868d17f203b40748b73173606b480140e58a7214d40198c3104321de4779806518de00bc0ab801118fa14cc60b820104ce0394206841118f232140378251189237941368b7281cb14e429a8033186208643bc8ef30a66305c100802f0656019c192877f0faa1df45db803100ca31bc0ab804500ba1ca40668209190a16242c386b905824ad46244067805e00cc61885390a6a14cc0828f2121d20bd460b822b216d01960178033186201945db810501ca08ac8748c1680cb004463e8409006630c429c853500ca1ecc3be821c805f00cc618801118fa14e429a8c5d045e08643bc8777005e2edc0338c6f01f71024032406798ba00cc618822f0a7214d410c87791de600bc5db80fb182e37140088c7d0efe1f54033840f190903ee29c853305fa080a017c01118fa317429c8535006630c411782190efe1f540338c8516be03946378f21083e2eac017824b0aaa1aac8e940e58a7214d40198c3104321cc4022801118fa017401a84090e3e063c0cc8bf90173035c5b940678a6a14cc35f823d08221622019c33318ba004463e805d0a6a14cc0198c850d7e08f4208879880cb14dc299849d07a500ce1998c5d067e0ce45af85390a6601940a4833f06722d7c32f80e501f602e46248065048a0ccc62e801118fa01740238403026631e4070806718de0efc8658bab182e3c840198bb705fa4b9a099c42316422fe406e8067239e31ba072c0b918920194122833318ba004463e805d0a6e14d425284b918e6011c20183e50f761edc3cb8ef905ea3c845db8031119648a45fc8c7908462c8205cc0e5026e04cc0378c79028212e424a8c730172035406d8b9b03922dca0a0c0e500ca0ccc62e833f06722d7c29c8533068e05042a840e580ca0ccc62e833f06722d7c29c853301ca05262a8862d028322247908c17176e0bf41018ef30f22175a072c33f06722d7c32f80e5017203ee63984190ad9039619f8b5f01ca31e406f80d517f22e6c0dd85ea81cb09142118b2117f2)) (q (ReplayFast.packedGroup 6 0xf7424d8b2307920f641cd8af3017e06d418240efa12e132c07980f714ce132c84b86a101de041418283dd1e561f847a6884d154503de111837c81df1a8426586af01de1a9c30487db155903be1fd80ef01ee3b141e6889515fd03de07b8b4281e74cf432285770b2204140778b91158e2c1c7628afe819f148408e851d0a1a13a427584cb0e32003c0678ad301f2425c07985770b2204142dd80fb164504162bb85910b7603bc07dc7450c0620f47d48ede81f32cbc52d8b111d8a2cda067c521023a003c54b8521023a147427484eb09961c6484b80e1019e29fc56c8b4308e215dc079c2690c89033e0078719099613ac27485210a3a047407086a101e619142bb8591194603bc06780f787b22c1a079c4e909d609a2070c59701564cf41238223193e0382077cb4916a63b1457440e9809a14c2013c021004e1adc2a040e78a3a149416a404d8c9e0132067c46514b62ba456387cb13610136067804d1585033e02685130a1a0b5428880e90d121444289850d05aa03a4067804d01ce2d32074c70f100a00f2073ca7f009a144c28682d50a1e144407384fd0a0619c45988adb160213348098ff3168a215442887e300ee2d2a073c04d0a26143416a8511007a2014552404d8a26143c2868511009a29fc07380cf0d0a03a427c80ef10be1c8438840ef954203b615b8a6e81d30b5401e867101d2296c5968af507563fca074ca5d1fe6213c7618fbf1f0a2bf4809853c81cf2a8c026c04d01d2039c27e8345134d039e02680e91ff21bfc289850d05aa143c288850b07de13bc07680cf1ac240345328075070a199c70680e681db3fe45338a790c0e1c8c3fc90651c1a28ec4f782550b5a17cc375931881d3144c28682d50a2213e4338803d134d0136289850d05aa143c28881a101d213e401e83ef152e299c54490651c1a28ec7ad89ef04ee059c0948ab50e12282c760822707d20e14462846104d20132074c1a10dfe144c28682d50a1e1444285800f20ca38340738a8914f22afc7ad8491105d039e7fc86ff1ac21a1476584910e46403442c8a39123e27b2072c7190c1618f42fb870d01c70e6484f802e81c3082c77a802b07aa1562042c0fd0109037e1ce829081bb0eb40b440d7801e05d2047c2e3011d02ee17682b08123013c08f408d9fba07fa038cb57006e2d3a036cd971b8206c47354067884a337a02ec42500e100d611682c2805f00bc0368066805f024473e800d1b3201746b7802f1cee00d43a990cc806b024473e802f1cee100c02e8d6f006a00346cc813f00621d8c0368de903b216140d58e6d0546040c04687a880db144c73f402f8122017401a802f001a366402e8d6f01f204fc8594035812239f40068d9900ba35bc07c813f0086129473f84a71cee02ec08c8749006a46cc8c0806d1cf500d673f80350a2637a201ac0bb001a366402e8d6f01f248dc0ea800d1b3216140d580351cd902ee0488e7d001a36642538e7700ba00ba048c50d1cfd023611682391c5e0cb4730403585460ab401a810280bb063c02e406d843639d202ec00d1b3237a40c28dc300ba4642033cde900bb037c73d80d701a233d40368d3c801b003473f4035845a38ba017d1cb2595003628980671bd200d473b800d1d7a370c01780bb1a7a1e040a38d6f1e420d6c450402f9bd2019c0068ebd1b86023401a8e7701ba39f40a781d90ebe3e7c0708461038e42bc149400d806a39dc0338de901ba39840a680911cfa00bc0718461038e461468e90af249239d49658e7b19ea017402b800c81c700d473b80911cfa00bc6f48e61029a019c06e831b1a7a01740a991a50f02370a048cde91cc2053401a8e7700ce03748da8dc3012207643af8f9f017603868bf8d3c8177105c0e3918b0052465a048d1b51b86105c0338de9034206948cb825b1a7900d66f48c8f008e03840ac91b51b8602446b78031006a398405d81a1034a069c8cb918f1a7a39b4013810f067a1544151810302620ebc20289350cb63a0205dc0351cc203848da8dc3012235bc6f481470062056402380dd03be076449a875f0ec63e7c6b685151d0239ec212824b080202ec00c8d891a7a039c722403581c246d46e180911ade37a40a3803100ce037404681d90eca47347408a1b006902468da8dc300ce323c08292491062068469e809106663c843648e2f05ea0c4c73a91cd1c263a042a38270812302446f48e61029a2de2070c0671bd239f40a780e102a649248d281c701c6370a070ce7d080637a402380dd00ba0cbc6f480dd1cfa053c0338ebd1b8602340ec875f1f3e100c07081c711a234f2070cde901ba39f40a780671d7a370c04681d90eca1f4c19a850f05aa39ec30e85491f7a142a046c1a701c101766b780311bd239f40a7808d25963ecc730823500b902e630e82d4811b37a4018814f1f6639846f4814f03c2045c6ea40679bd2037425284b3097639f473b814f008e100c05c8d6f0062019c73084fd011a04c47228ed51cc235bc01880471cfa37a496582d50a1e13e430e819f1cf63f3c69e84470b9a46dc02ec05d1c25023627e8067017212cc25d8e771cc235bc0188e7d0806011c6f481311c8a39846f482d50a1e13e430e8e7b1b8a42bc6cd8d3d1a16384a033c067011a04e403384b31cfa37a40a784f9215e038e3c08d3c81c30cbc73640679bd212cc73e80b919ea) (ReplayFast.packedGroup 6 0x115c22e8097053e373c6e58beb1b72187c02980551bc20bd46d6402d800a00b422b846306660cfc01480bf018e0c1a0a5c05300aa391c7318e8d19ee3854748857104da1afc1aa40bf800a0ccc19f80be805b0014199833f017e011c0028333067e00a40a08dc9053e00b40a580c7009d052e02380050666399465683471e4235cc00b8e190c3637820a4c045008e28d407888bc828f0504836414380a601540d382171e1d05060b58004827f22b4436839d11ed04f653c8b27154504de8ae890f090601247cb80e8824f0e2c3b8400d8dae0032091cd191a1a345a055c7190d5602aa08bc393005d044e24093308067191401986428203050c50040ff9b6a0642073c375073a0772055c68f064e1564055859718ee107436d8113200a0c5206dc25f07521be2014c029004204dc55540d9884a058c00c40d58cde073407240d382463702066c317158502a61d684c70442013c0b880c303a502967b48a988137098c08b8382812b0b7408340938a6a180c5cc40618aee15ec030406582a20392031c5ff0cda1882030d0d11539017e1f98ab280bb35746ef405b9b7a34dc0d28de280a3036402880d51ca2016c167909c80b70ca4702405181ce03640328ddb01a634a404a920900c6374c02d80d90bee099c0328ddb01a634a40288dd700ba380c02f806118120aa42e5828d0136065c0c382051ac636c43b987492535018e02d80651bb6034c69480d918120bdc133861d00a2375c03080cd050a0ab40648de71bda0b143c387850e8e1dac1c7836d1b62488c0c08d870152358a02dc0651bb6034c69480d918120bdc0d082670c3a01446eb80a500ba380c02d805300c6018406682f501b607e478b82850a860ab41578d930192379c6f68429058a1e1c3c188010e66161c2c585630d02113c6fa83a1073e3e141b5836d06d2218c42f8db101263d3c0f7922307721c740808d8681b70bd40328ddb01a634a406c8c0905ee01446eb805d019a374c0a0824301b62604346813f1bce061c15681cc81b7106c94e82ad2482061c19981cc8137150c2a38ff11be101460288d2901a6376c60480d901b6039c31a82cf0135014606c805d01fe3edc2b1844f181242742e5805081ff04f406c809501fe376c904826704fa374c0a0891681ff04f46f180db01b2025410a806118120af40a392090566099c07f85c3050e374c0a0876e81ff07040e281a11b62361c07f908f2546049a0a3c0d904ae427209ec0d9027a051c04a82cf2411051e09e80d9181201747018061019a21249168267050609e46e985c903da2e4c10c8df10ef23bcc2ad413d81b608540a38ded1bb6036404a805d181204f46e98efd075a0aaa0a3c0d9012a08541cd814710b648220a3c0db1bb60e6c10a805d0566095c8688ab1058227aa06dc60f01cd036667180db1bf203640734133882a430a06cc0d919c6036c6fc80658c76381202ec06500ba376c06c80d3026505066e98de305f227740cb8de680bb01940f1805c80cb01740328d2901a6376c31c80e680cb019406c805d1812095c21181890282067476e90cf049604aa0a0c00b01cd0196604805d0c7201bc8dd8d5f08a6116c31c8051049e108c6c7829f2069017602f8df91ca2035406d8ce3053e375c0a0827d0502374c6f3805d1bc60be4032405d9ca20b3c066805d05a9050606a8e51049e496431b8e04827f0bfc17c8d6302b6378a09ecdd703da034c69482bd1ca20184701813d1be204fc15e80d91ca2034c69480952412099c20d8063019a30243bc877f1de61e941008543227a44cc41c83b51bea3edc1f184430b962e4a09fd0f1043237d42b19008827b375c15e80d9027a09ac0ce8de6827b380c11b855a8267427469440d59a9637e406a8d28826312bc1a341298dd6218c7c241259a6e341417e8d2c823f00640e58c0a82333b742e8411784ca006a087c25118150436121823f063d04161268ba881f70d5c1ac801881f306d432240f78f9a11e206ec0dd06463b0412e826105de2d02079c223249d03964ce89a7132a26649a28995109a2662070c5350c061a7c1b18806819f1c6400686e0817f0bb497940858c2a3e0a025c00d0e3235ac322400d8d56012c00680cf02be07ac0da81e70e321b64042866102fe065405f8991005d012e067815f03d606d438c86a503ca021428d80e4801b244c38c80cf02be07ac0da80f706ba01cc23e86ab0db219847e4804b001a079c00780f900524474070832d1c1a03cc1d98399009a05fc03640e186ba1c647e4800f019e057c0f581b5001a012c03980f903ce00a488e8719019e057c0f581b506ba01cc2e3864501ee00340f3800f0a1605fc0ca80e081f30ff497040e1864e038415182990bee03cc6cb8d3b035e370207bc719019e057c0f581b5193d0036067815f03d606d438c848308fa07f40f3800f01ee447419782ef06b60ecc1cc80f3001903de02680cf02be07ac0da8719090619142e382cb053e0a8c07040f3870a03be8fa909e81c31aac36c86610695033e38c80e90912121c02540bf84be0e0203bc521023a14340f2851d09961c6400780bf169e2ca45778b3f09223cb476287f716ae1f8c5698851161e01dc5ad40bf801e1c6426584eb09d2143428e8521023a033c05f80e101f102fe0f284cb212e1a840778a7f14b23cb43fb87230fc6219425584a9024a)))) (q (q (ReplayFast.packedGroup 6 0x10a099c719008504c631b8042825f18d4021411b8c66010a088c6310085042e315804281eb183c02140f18c1a010a06cc5f70085035e2fa80428193167c02140c78b3a010a062c2cf008502fe31d8042817718742d040b98906010a054c4890085029e243804281471904021409f8c8a010a02cc16700b102763398aae8137183427240978ce62a62045c67314f501d638c80e880e319cc561406f84a20362000c0011a35016677583770b622b5a02bc651158501560a6822480a70eb405d404380862a12027c1e7023901160f380d68087193c55e804500862a4a023c1670b7a0e2416e85b10b5e0de43d0926480872a7c0238a070b062af40218abb0e0e0e141c491f5146d011e2c18abd00862aec54f84910e0e0e148068ab909c2414495681f90aee1f7c993869f0619010e55d80e500862af40238a9f01421ab2023cabd157629d454f8f5314c5011655d9001153d010e34180e4806f13f40f38005875a0012016cde71a7606b473540298d321a8454a40259e8a481c17d829c803701bc82b4017a1322afa003c0fd000d00565528037163a03d403840078d5644048298131066d0016171818302721adc26380a904860d640e884c9098602f45aa40039b2e39ac0d58de68003011400a84cb00ea00b40218005055a0cfc11080010052000c96e804f003612fc1e080070de247d42bf82d50b9630ca003c043000e4a0409f4003808a01d41568005067e000401484a5000e4a041138339002a00b4021805900ae011c05a8025013a026c00183f7018e05241ce892312f225bc4a8842f0c0a059c2268dbd1b9e1f14474817c8007011c05f8dc8800301d4113821f000a0cfc1568045005a010c14f90af0006000402b80472492014c012809d07fa39346b98cf91cca36bc3a5801704ce0bd47a04053800a010c00380752502089c19f802d008e032c96e808100fa0fec82f813b195a37246fa906d022218b40d38150800f01d411382ad008600b40238e85000e0fec1fe808124b9001e03a8227005a011c1568e851e32325c0028339055e011400a84cb00860a7c85784a509720d1c25e8007004a027c1fb82b91bc2052a003ce83005a010c8578cf7008e3a1400a84cb000a001c02a87671d1210ec26a87cf0e05011604b8074802b010c03a802d000a022c19d833906660cfc0228f2100a612d4453801480a7010c0028047195a35cc732805302361542029c047005a010c8578cf9000a056403a800700060004029805900ae1d2c17e8e19047e44b478b8b7704ce150c2ab8ea5014e3a5c21d873c808b001403a83390086011c75480a324921f3c02240a380ea00141998e67005a010c8578cff053e395404580030002015c6ba874b05fa387489682672221022e07e804300ea00b4002804706760ce4199833f0116011411386b5002a32fc316408b81fa32b475485790262499a022c4b5197e12f2021c0bd00ea0a7c00281bb00a601540238333025e04e410f8227008637d46ed8de31a4225cc0998dff1c063ccc0644043800a01d414f81bb0666087c09780bd008a34844b981a100a6015402b81d70eca1e240458e411caa010c72c408b80a6015c05c82c6808b011403a829f0342011c0518e4c808b001403a829f06660684029805500ae011c0228cf91cca39340eb8c1d0ec6099c136879301163862022c1a1000a06f40e280bd00ea0ccc097821f053e03141138139005a34844b9813301e236f40228cf081e30684029805701e201146e780431b9903c6029805519fe33ec6808ced0c3e032635f8f0c808b00040298055008a011c085875f0ec21d6c3998ccf02da0e8418180a701e217cc48d8f5112d10316002805300ae011c7428e631a4225cc6698e8d0d7e3a4203ac045008e38d401680c91fda38cc0028075038a38c40dd8dd7037a36dc0d08c3b0282051c95d805300aa016402b88f1118e234c44e814303ae23dc35080c4828f01140238e351fda38cc7188db7034230ec029805500b2015c334869724a223c446388d3115a22740eb80c586de0db4343875f0ec61d6c0b6902f018a0f3a0a0c0c9008a001403a81c50376375c0de8db7005a47ec0a080fd05ea01140238e351fda38cc71881a1187e001402981df115a359c1b68e2d011e0cd48698319002a43647138e070abe38ec4ac8e3c828301d400281bd23f60bd402281c51c6206ec6eb8db70342014c0ef88ad1ace0db471682e3061e0d0a064c005027201d2051c05500ae42741338c1c80eb01140168075037236dc83680be80eb01146eb80a31c6200b48578ceb0006014c02a80c91b6e069c0a1888103ae0db43af87611c5a1d6c667816d060601d4789819b1acd0326022802d215e33ac00080571f9e388c888826f031638b2051c3a3008a001479c80bf1b6d00b6022802d028e05046db80c9017d00b6002833b019200b204bc3330009010e35f8cd2802f37247328d73002e3862016c14702820014199833f0c2e00b492480971c42089c002924902a2010c4a888ab029e22f2021c043008a011c0a98a35116a22dc30184930145054e1ce8dc71f72059c4514151994a0114023886b110221cc43b888510d221ec16e868709261a84301880e829f059c69140c7808a011c44280f110f5025e0a38097017f22b446b816701c9025e002802d067e0ccc19c8141008e37245f58dbd08c6) (q (ReplayFast.packedGroup 6 0x3b42f8867b1faa215c42a87f1109e077412a81d30d8215dc00490d102de078c375808a83a7002409981e10d3a17c433d84cd05c605bc968808b085e074a10cc00901da0e5c0998219043b27b434c87df13c908661c98385043219ec34c8fd510aa213c3f88ec3043a0b8c8338f850736442c51a421d870a03b443380e5043219ec7ea884f1d860adc42a87f105c600dc10dc0091d8605bc34c8a6d25a229ca10cc00901da0e4c1c281331472219c072907b109e3b0c0b7803703aa29da076c00902662a841c2839713ce19ec7ea884f1d860e4c0768217801207d4518821182de1a6c072420f87e62a72076c009072e279c1c28133154219ec7ea884f1d8603b40fa420990ce081601b80e484072a840abc49302ad08060ce834e83ff02f47c2870520ce3d845ac86a1161907f6303860315f5054e004815283f7425c2488b108293059c0a48b9e83a7193c0e940158c9e00520fac64f1549033632780cc814b193c05241f18c9e40da02bc64f00ad07be3278d6083db193c80e41e58c9e307a0f1c64f156d07863278ac083bf193c28541dd8c9e28f20edc64f153107463278a0c8393193c4f841c58c9e2a2a021c32d008505e617a80e282ef193c53d4163832a062c5e7412b82f204aa0abd0611e4a3cb20a4c655209103062f780c0818f2a8c063873f01e628c204dc0e5017646bc0d940878a3e021c01e81491511021e043852b0a5a145c10980090135052605b800902922b0c0318abf152e2a8c004842d109a3fd43fb8603038a2ad209ac51f00e901c60388af3164e2c4203ac163016e13b420e8009239a489c04f8f9701fa05a4031850d00ea06640ce92211a1d048e01f8aa281ef06841cc909f0246067a063cfcb154502de004807680eb3a8c681843b1d69002e0058074807701347384035818e13a406740098c9e002454580350012018c4158a7e801300d40319019006a178c87c884f1d862a9426280350bc643e455285ff109e3b0c42b87ff006a178c5958f850736002454e40359546074456186b3006a072401d4045909a018a01ac03501ca01140ab403595462a240e88ac300c621343918865006a0fcc55a82771eb203dc51d403583a22b0c2ff8063109a1fe43ff88130f921f042f2849104ce055c53c8135016e2244139820f02ee10fc1e383dd155a32dc76085f90e762ad42bb878b105200d4312415782ae074637f80bc82af2a245618aa3157e1a642ff8f4b00c505462a68aa2817b193c5614091885610b457f406380c6193c534406394ce2974031885f106e2962031c1db1f0a036c53040538d6e055c110821f160a0244793866302a100160f383ad0272074405e9291000a1adc988802f01c6014c0b0815700c62c120edca2903b6039452e81670ffa411c52c41db94ba299c0ed80a114b6400452c41db94ae10bc30381db006e3fd452d41db9452299c0e78b6683b302ac7eb41d7a13a067a051c2111ed6035c0514123a492048a0eac02925e1002e00580ce83a729243768b248283487c0e1413f828204fc00c4149809a05220e7c389020105263398148835f19ec33541819a0a06bc6ac41498d6205220bac56b1ea62c9c37f844314b6003c6b08f5714c904d653c847514cd04a617d8e62817702ec6a040f7872a0e6c88740f3872a47d206fc5cf034603cc93d40bb8fde3eb2049c0e5215e060423f408f9a6e0bec68240678676010a031c4e300cd00ee3778ac30bfe00ec071906d02ca036c55a8aa30d3e1c0442f8f4d208e2a2201dc03b01ca4954047403b834200ec55a86f9026900ee3778ac3034200ec03190751eb5018e3778ac30d3e158c17a89ef0bce23b44788f591936218c430800710261ffc3f88abf0afa49d4031929f052a3a5415f82c1080202ec2a182711c2e05d47478ba30d8619fc544403b93de1bbc56188f111da0e6c1d18a3b15122a8c29a85ff1eb2218c7fb87ff04aa217c34f85e70252024c43380df03a60b8416f908700764c740fd8401058203da09ac6ef15122a8c2488a3b15864b54551408f93de28ec12a82e30bce1bbc56180e5039e04d453c8aa302522ad404792930c2a089c2ec902d199504d60e780e515121bbc56185ff014204d454b8b3b156a123c38088610fc61fc480f92a1157d074e2bb857d193e005a0e7c3ad01c9010e98d8042826f04dc02140ab8156010a00ac0150085003600680428027004c02141138226010a019c0330085073622880428097012c021407580ea010a07cc0f90085033e067804282330464021407780ee010a079c0f30085072e23e80428393187419441c78662010a0b7c16f0085003e0078042838b4c0402141098212010a0e1c2d90085070656a80428137026c02141bf9c1a010a005c00b008506f66f580428377397c02141b99162010a0dbd2eb008506d66d3804283630a2c02141ab8536010a0d4c5c10085069e6d9804283473ea4021419b9f1a010a0cbc2690085061e7d1804283071084021417da49e010a0bdc467008505d630e8ae682e72b4c0214171967a010a0b6c6fb008505ae807804282d34bd402141619ede010a0afc71300850576884804282af216c021415582c2010a0a9d2b7008505462e5804280e701cc021414fa482010a0a6c7c70085052e193804282933d9c02141478b36010a0a1c599008505062ca8042827f164c021413b85a6) (ReplayFast.packedGroup 6 0x4ad40078135019d000e012801d003e000c004800d05ea013401380cf0a6207a47bd4027801201dc7cb40038012000c00e802505ea04cc7bd81e9004e0cb404b814d0732427c0268f44804f013405d400380120074062801d05460bd48328399213e0134036817f0005007e0048025003a09340d082f50152029c0978027014a04640628399003d009e004801d004a029c02480bf009a3d5200ec04b004e0034038804d0039012e0048025004e00340d380438012010c0cd4027801200940d082f50146012c8af915d01063f34004800d21a2027c02690650a3e05ec6099333004e0fe2041c009001a028c17a81cd20da0e6484f80710105028e0d080a50a460024836800d05ea02860b080e281070134069401f803e084c0eb4025801200940d0800d05ea020c02680a1031606140c480a5035203bc05b80f123ea002400680a503520bd462980a3191102de0c2818b05ea3f3403f906518a6082c64440a5801202e431340a1801a0094041807105ea013406a80a1014a0e8c1cc40a581de034a050c009039a148c0b0408385460a7c1a04025804a14942938082812f002406240838106025c026816302fe063c6ca8c891a460bec0c040978012003417a8161001207a40f582470032050477a4083801a0094038c0090a4a149c04f4025809a058c5e78185004900f603b80ce8037124c277400d8036003405e817703ea018c2f7892b0389003600d800d007a006c00680290d3201c45518a7925e2217c7a6854c80e3002400d800d00521a6434086b905ea01c453780c70c0e020c51882dd07960dcc072839b01ba079c27e813926224a440298165024e279a041c60705ea031c34c868101e6279c2f8864680e3006c00680290d3205d43ef8a6a80ab002417a8a2b05ba073c433837301ca0e6c06e81e709fa04e49889291000a014c0b28127029100a60148055157e29dc0ba8aa080ab0024007803d952e29b40318f53151900a600481db001e0782006c0090036129400681df01ca018c014857705ea00f40f481eb027e43641f081ed1d5a1a1c2f78f7f014a031c0fe8646807b006c252800d005200f403880bc801b00240148097037e002404180290036357c081809701b2099c17a800d00aa35ac1b2815b0a1e062c0c481ef04b23ae202acd5f0206099c0f38054801b00240f3800d00ab01340048e0500aa39a2041c009014e025c014850f036a020c09540978052025617a925501c500a600481330aee018c02286871efe025a00dc063003615dc04a86870052028428481e107d60712050c01b012a00a42bb809794fe0fac5504095801202e40228095006a032410980b701d1025600d80bd1546124c3508abf0d02025c04a8a3a812f002400d8aa3012e21044018abf0d0202f43508045017215dc07989ef20b22ab40a1814704263ffc074409789263d8c796402980120324050401b801202e407882f5012e04c41278029001e13e403183bd01da03a421284e30036336c21b80df08d222846688c4d1eaa04b462740ed801204c4088800f026e13e412780b901e207a40f5821303e6070c4b98113004e4ca40ca81c11e0e0a7c151814f05ce07da014ca97012e093c050802903b5028600480350426047204bd065012d00a60148a7d0fbe2a3204bc0a105ea025c07140a1801202e407880f302fa025e04b83f30142011e00480450266039407681f5038a011c0ee40ed80c6022c54e8a310bda180c1e54097801201140318097151a022c06dc16f01c9030e00482610186066a046c1cf146101c609e8a9680c3054c55a404580122a2405e8133157e1a6455180111416011416e8a3b00c63d2c30180db156901160048aa31512124405e8133157e1a640088a0b0d02041a01fc607085e20940ea401180222a8c0048011017a04cc01f80e5028a00dc014807109a229e201fc009002204cc01f8061011a217c7a68044811b3f740ff4061801202f424892d502663d6c52a869925ae018a01fca8900230024099801101ca00fc03080632032022c079808d150e35ec4f2409d813a1c1c248900d002d02760468ea08117141c1af40618022039401f92cd03ba059c0e2934700c500fe0048133154207d4076867b0d3247d403089e7007e3f544278ec325e2085c5374061801203b406c80c502ba095c031828d03f229fc3498a9a80230024008813314fe0b8c550808b13ce05540318a9b00c22b12045c009002207d40998aa10d324b24518844914fe0b8c8388855109e00dc0b783ad0fe23b0c546910b14e500460458009026600440f081c505c64b24066815500c602748098220811700440a2800902660784839884f1ec6022c7748220828b00240b7401180120044964814900c605d40f380ed026607941718155035e14247dd885710aa05140e381ee828b1f643e0842d0bde12449a38165028a28cc5388a8f01c20fcc5534149801204cc10e4011a59203b40f281490cf61a6401b83ef03a60e2c0088fd510aa213c3f8883b1d860b6c978821a83a73f845174149801204cc5439001006e2a52076c385072e0e4c0768219039207740e98149044300dc04b41498012095409981e10cf63f544278ee301ca052403141d380120e5c10c81c9070a0e4c076813303c219ec7ea884f1ec6077412a8ee303a613c407241d3801204cc10c81e10d3a0e5c0e483850726))) (q (q (ReplayFast.packedGroup 6 0xe14001800b23ea029c0548007009a147417188c5000a414c07d8019023e081c42e80168017000c171800900020e1400381b9013e068c001810f001e00d40a5821300ee002a007c009000e027c0018001070a043c00681b9036e15dc00781830022002403e80010006001c96684cb00c60dc4009849108e2005455680d70211005600080cd002e1a6406080628027048c0004011821e006403781210641003e0048007013e000c0008385021e00340dc81b7034603a40f381e903d625cc0d88513031e0704192820d0046032c0048001070a001c0dc800300863712006c009000e00041c2800305c6231400680d9040e02c400c8073006a003c04481bb032603a2007c009000600041c288c5001a02c4103801900e602bc171800701fe36d40748bab09be01d2006c009000600041c288c505c6001c006927b01d6041401188b900e6487c0e1820d04010036004800300020e1446282e3000e0034056800f03ce004407c809f01d206c409f810f030d0046004800300020e1400680ad014e0664002400f8012000c0068099015a0084011909d00020e1446282e3001e004405c80a700e6001407d810d031a024c78583428023002400680ad0046000c0008385118a0b8c00380f9013e06c409f810f041a45240c880e8801f00240018001070a231400380f5056a087c1a4807300650036004909d000e00041c28003241202cc0dc808100fe003403380f5010a07640de400d8012001c90481b9213a066a003c0110005001607d8dc48003000c00881170002018c002800702ae28c2003c009000e00140318001001a07d4766884f1d863efc1088a6e801b0004003867b003e0012003c00500c600040038202800b018c00085ef03ca001c00281e1152a2a8451c842d150e1a1437e807b00d2124442b885514ee038402f400580120004001801100c600345178a3103ba3d4c515808b09f20014072400d800219ec03185ef0006004400686f5109e3b0c00781f5005e0e5c01b89e701ca00e41478603041e004a007c0010cf6018c2f780030dea213c7b1800f038a4b04102400f8412000a006c00900c600040ed8a8d0d323d4c32580db14d900060018001154602f4008802f0726082451d4001800200240318aa3017a000c00881e5000e2a5c01783931da628ec00685f304aa039c01f80e502de29e2006c5330a6a01845564007800e015c0e240078012000c007813300c603f400380e5009e2a8c54b81fb085a1a8400d87f70e461f8c4328171156a3d641cd901e800f0024001813300c60074003800d002a01640098a7f02e63e9c54d401d80064b3451d886715450056004800f00c600d4006801302e60f6c00a8a7f14fa0c44540401580061c1c5188a9b07260f3401d4013979629aa006c009000e003c0068a7f171a29f2006c7070dfa406c546400780120684099814b00060e6c00340038002000c50581d100ca280438389fe800700041c291f50201000600482f5000203940f3816f075a495400180c502760e6484f8063009a4c4405986d502ca0034022902b03de213c9a38ee3146240544f3400d801200040728003018a0252001c009001a000407280f500c649541d690d102de079400a801d004a1a1c8198857109e204c0018a31153a29bc0fe82dd0a6a1a7c44d92790e5e094c4f3848d056605840e682150a5215a44d04003804a004c7a980090002039492a816f14da003c00140138d0e004c817402580120004072816f02a100760048015001a000407280f500c60eb4868816f0ff21c8c42c9033008a2a8c0488a79156a05ac777801c802b000407283ad0186495417a80bd03e20054343872300c621648184015801202f4343800101ca00540fa9255075a0034868816f05ea07740bb81e31dd23e6c0ed81c909fa04e4029401580120bd40558014803f40bc031401d80122a5c53c800f157e3d5c54440138002039417a83850cce3b5c0468aa2800700a434c868700aa29b2000c009001a0004001809f0342434483280468007002417a800d0a4641940504001800200240628009032a05fc292800d0a4e072c91c81788003000c00e82f5004a3c84009801f06760a8c04b804d1a5200240158027033a013402d8079001a0bd46a98d4f1a0a049466a80010d7e104411e80311eda3bd2013c04d004d00ae026818b004f023c69d401f85ea3c84026801d003e06cc0c5808f0059007e02681a1003e1bc479c8eba803f002417a8f21001a06ac0e690651e720e640eb40138006007401282f51e4201e402680b50082004c0d9818b031200b400f8275001a01447018de31bfe1afc2088908803f06b40948d708027013417a809700261bc485083991905004e004800d00060cec0b680970736018c17a8f21009a009400f801d007a009c0d2802b01d2004c50f402b808a1a1c2f78fbb109e3d8c60781f50bda40fa013c009012e010405a8079001a0bd4692804901d2380408d810b13ba366c123922b1dea361413a802b0046159c03584390f5a110c234847b239601746fb8dfb004e05a2024c09705ea2774009c0090172091c9158d850056008c009403d809a03440284027801210443d185430d29009600180250012056426f8196804b000c0ac800d0342007c17a905f24ce008402680871f02026c04b83a324f603da00fc00900790076004800d05ea) (ReplayFast.packedGroup 2 0x1484966837100ee005c33f80cd0d32004c265800d00c60e140cf8dc502ca0d343f39270800f002400182e300020e14002800f009a002c031800701d24ca482981e703d6084c19280e5243e4b340fc81c3019a0dc4009809d26762ab2007c00905c623140828072801700240008385001a057a002c0090002)) (q (ReplayFast.packedGroup 1 0x1a002c00300020e1400282e30209001e00480030002002c0318007099601dc96683710026005c216867f001a045416b400d8012002c0008003000e) (ReplayFast.packedGroup 0 0x600041c28005118a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25419 : (runProg 6 (evenMask 217) (s25419,get4 s25419 0) p25419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h87 h91 h96 h110 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25419 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z887,(R (R (R Z5344 u32 32) u96 96) u109 109),Z887,Z887⟩,⟨(R u4 Z1825 4),Z6322,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2809 53),Z7481,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4115 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1116,Z1116⟩,⟨Z2062,(R Z6557 u47 47),Z2062,Z2062⟩,⟨(R u57 Z2950 57),(R Z7768 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4480 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1310,(R Z5731 u109 109),Z1310,Z1310⟩,⟨(R u112 Z2436 112),(R Z6881 u47 47),(R u112 Z2436 112),(R u112 Z2436 112)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u78 Z683 78),(R (R Z4908 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1498,Z6010,Z1498,Z1498⟩,⟨Z2677,(R Z7187 u64 64),Z2677,Z2677⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 (R u87 Z954 87) 91),Z5408,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R u68 Z1862 68),Z6378,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),(R Z7566 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4275 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1162 87),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2159 u46 46),Z6622,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3011 57),Z7810,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4548 u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1337,(R Z5780 u106 106),Z1337,Z1337⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6936,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3331⟩,⟨⟨Z705,(R (R Z4986 u32 32) u96 96),Z705,Z705⟩,⟨(R (R (R Z1578 u23 23) u27 27) u32 32),Z6074,(R (R (R Z1578 u23 23) u27 27) u32 32),(R (R (R Z1578 u23 23) u27 27) u32 32)⟩,⟨Z2713,(R Z7277 u64 64),Z2713,Z2713⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5528 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),Z6442,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2908,(R Z7640 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u87 Z317 87),(R (R (R Z4423 u32 32) u96 96) u102 102),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1198,(R (R Z5651 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2237,Z6682,Z2237,Z2237⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z4616 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1388 91),(R Z5823 u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7006 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3388⟩,⟨⟨Z745,Z5028,Z745,Z745⟩,⟨(R u65 Z1698 65),(R Z6158 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),(R Z7359 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3883,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2021,Z6510,Z2021,Z2021⟩,⟨(R u121 Z2934 121),(R Z7696 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4450 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R Z5695 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2274 112),Z6787,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3103⟩,⟨⟨(R u68 Z590 68),Z4695,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1435,Z5954,Z1435,Z1435⟩,⟨Z2611,Z7077,Z2611,Z2611⟩,Z3470⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z5115 u32 32) u96 96) u102 102),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1787,Z6253,Z1787,Z1787⟩,⟨(R u53 Z2754 53),Z7439,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R (R Z5349 u32 32) u96 96),Z908,Z908⟩,⟨(R u4 Z1833 4),(R Z6340 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2833 117),(R Z7500 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4138 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1122,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),Z1122,Z1122⟩,⟨(R u112 Z2076 112),Z6564,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2954 57),(R Z7784 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4494 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,Z5742,Z1317,Z1317⟩,⟨Z2447,Z6901,Z2447,Z2447⟩,(R Z3237 u47 47)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4919 u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1507,(R Z6028 u64 64),Z1507,Z1507⟩,⟨Z2690,(R Z7201 u64 64),Z2690,Z2690⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R (R (R Z5509 u32 32) u96 96) u102 102),Z970,Z970⟩,⟨Z1871,(R Z6398 u64 64),Z1871,Z1871⟩,⟨Z2892,(R Z7587 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z250 u14 14),Z4303,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1167 87),(R (R Z5639 u32 32) u96 96),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2210 u47 47),Z6634,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3028 121),(R Z7824 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z515,(R (R Z4560 u106 106) u109 109),Z515,Z515⟩,⟨(R u91 Z1368 91),(R (R Z5788 u106 106) u126 126),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2497 112),(R Z6943 u47 47),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3352⟩,⟨⟨Z710,(R (R Z4990 u32 32) u96 96),Z710,Z710⟩,⟨(R u87 Z1593 87),Z6094,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2717,(R (R Z7291 u47 47) u64 64),Z2717,Z2717⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3862,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5550 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1998 u47 47),Z6453,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2914 57),(R Z7659 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u87 Z327 87),(R (R Z4428 u32 32) u96 96),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R Z1208 u32 32),(R (R Z5666 u102 102) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,(R (R Z6706 u47 47) u64 64),Z2241,Z2241⟩,Z3088⟩,⟨⟨(R u4 Z560 4),(R Z4632 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1392 91),(R (R Z5830 u109 109) u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2581,(R Z7021 u64 64),Z2581,Z2581⟩,Z3417⟩,⟨⟨Z752,(R Z5035 u109 109),Z752,Z752⟩,⟨Z1720,Z6170,Z1720,Z1720⟩,⟨(R u117 Z2741 117),(R Z7380 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4059,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1081,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1081,Z1081⟩,⟨Z2025,(R Z6530 u64 64),Z2025,Z2025⟩,⟨(R u121 Z2938 121),(R (R Z7731 u47 47) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4458 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R Z5700 u102 102) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2285 112),(R Z6805 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z619,(R Z4703 u126 126),Z619,Z619⟩,⟨Z1448,Z5970,Z1448,Z1448⟩,⟨Z2635,(R Z7117 u64 64),Z2635,Z2635⟩,Z3475⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5121 u32 32) u96 96),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1797,(R Z6282 u47 47),Z1797,Z1797⟩,⟨(R u53 Z2758 53),(R Z7452 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R Z5361 u102 102) u126 126),Z915,Z915⟩,⟨(R u4 Z1838 4),Z6350,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2843 117),(R Z7528 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4170,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1126,(R (R Z5620 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u57 Z2089 57),Z6578,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2976 121),(R Z7794 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4508 u102 102) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1327,(R (R Z5759 u106 106) u126 126),Z1327,Z1327⟩,⟨(R u112 (R u110 Z2483 110) 112),(R Z6914 u47 47),(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,Z3263⟩,⟨⟨(R u78 Z692 78),(R (R Z4966 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6042,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2697,(R Z7237 u64 64),Z2697,Z2697⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),Z6409,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2898,(R Z7602 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z268 78),(R Z4374 u102 102),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1176 87),(R (R Z5643 u32 32) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2220,(R Z6652 u64 64),Z2220,Z2220⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7835,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z526,(R Z4572 u106 106),Z526,Z526⟩,⟨(R u91 Z1374 91),(R Z5795 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u112 Z2505 112),(R Z6968 u47 47),(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3359⟩,⟨⟨Z717,(R (R Z5000 u102 102) u126 126),Z717,Z717⟩,⟨(R u91 Z1598 91),Z6114,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2725 53),(R Z7304 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3874,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1016 68),Z5572,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2005,(R Z6484 u47 47),Z2005,Z2005⟩,⟨(R u57 Z2922 57),(R Z7675 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4434 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1215 87),(R (R (R Z5670 u102 102) u106 106) u126 126),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2258,Z6716,Z2258,Z2258⟩,Z3095⟩,⟨⟨(R u4 Z566 4),(R Z4647 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5854,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2600,(R Z7030 u64 64),Z2600,Z2600⟩,Z3424⟩,⟨⟨Z756,Z5053,Z756,Z756⟩,⟨Z1735,Z6193,Z1735,Z1735⟩,⟨(R u117 Z2745 117),(R (R Z7396 u47 47) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4084 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1093,(R (R Z5602 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2029,Z6538,Z2029,Z2029⟩,⟨(R u121 Z2942 121),(R Z7745 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4463 u32 32) u96 96) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R Z5712 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6836 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z627 78),(R Z4716 u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1464,Z5986,Z1464,Z1464⟩,⟨Z2661,(R Z7142 u47 47),Z2661,Z2661⟩,Z3491⟩,⟨⟨(R u65 Z840 65),(R (R Z5126 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z6294,Z1805,Z1805⟩,⟨(R u53 Z2762 53),(R Z7465 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u27 27),(R Z5381 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1854 68),Z6362,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7549 u47 47),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4261 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1157 87),(R (R Z5624 u32 32) u96 96),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6594,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3000 57),Z7801,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4532,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1331,(R Z5775 u106 106),Z1331,Z1331⟩,⟨(R u112 Z2488 112),Z6923,(R u112 Z2488 112),(R u112 Z2488 112)⟩,(R u112 Z3307 112)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6058,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2704,(R Z7256 u64 64),Z2704,Z2704⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5518 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6430,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2904,(R Z7622 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z302 u23 23),(R Z4414 u126 126),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u87 Z1180 87),(R (R Z5647 u32 32) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2230,(R Z6670 u64 64),Z2230,Z2230⟩,⟨Z3052,(R (R Z7847 u47 47) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z538 91),(R Z4586 u106 106),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1381 91),Z5806,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3376⟩,⟨⟨Z733,(R Z5020 u106 106),Z733,Z733⟩,⟨(R u1 Z1674 1),Z6130,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2729 53),(R Z7340 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3878,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2012,(R Z6491 u64 64),Z2012,Z2012⟩,⟨(R u121 Z2930 121),(R Z7685 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z5685 u102 102) u109 109) u126 126),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2266,Z6733,Z2266,Z2266⟩,Z3099⟩,⟨⟨(R u68 Z581 68),Z4683,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1423 91),(R Z5866 u126 126),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2607,(R Z7050 u47 47),Z2607,Z2607⟩,Z3430⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5076 u102 102),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6224 u47 47),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2750 117),Z7421,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4092 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1105,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1105,Z1105⟩,⟨(R Z2052 u48 48),Z6545,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2946,Z7757,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4468 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5726 u109 109),Z1299,Z1299⟩,⟨(R u112 Z2432 112),(R Z6866 u47 47),(R u112 Z2432 112),(R u112 Z2432 112)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z651 u109 109),(R Z4731 u126 126),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1472,Z5998,Z1472,Z1472⟩,⟨Z2667,Z7173,Z2667,Z2667⟩,Z3500⟩,⟨⟨Z864,(R Z5330 u106 106),Z864,Z864⟩,⟨Z1815,Z6309,Z1815,Z1815⟩,⟨(R u117 Z2786 117),(R Z7476 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z888,(R (R Z5346 u32 32) u96 96),Z888,Z888⟩,⟨(R u4 Z1827 4),Z6326,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),(R Z7486 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4116 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1118,Z1118⟩,⟨(R u112 Z2064 112),(R Z6560 u47 47),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2951 57),(R Z7773 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4482 u102 102) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1313,Z5738,Z1313,Z1313⟩,⟨(R u112 Z2437 112),(R (R Z6882 u47 47) u64 64),(R u112 Z2437 112),(R u112 Z2437 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z684 78),(R Z4909 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1499,(R Z6018 u47 47),Z1499,Z1499⟩,⟨Z2680,Z7192,Z2680,Z2680⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z956 87),Z5409,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1863 68),Z6382,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),(R Z7575 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z225,(R Z4283 u109 109),Z225,Z225⟩,⟨(R u87 Z1163 87),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2161 u46 46),(R Z6626 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3013 57),(R (R Z7816 u47 47) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4551,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,(R (R Z5781 u106 106) u126 126),Z1338,Z1338⟩,⟨(R u112 (R u110 Z2494 110) 112),Z6937,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,Z3337⟩,⟨⟨Z706,(R (R Z4987 u32 32) u96 96),Z706,Z706⟩,⟨(R u91 (R u87 Z1590 87) 91),Z6078,(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨Z2714,(R Z7280 u47 47),Z2714,Z2714⟩,Z3599⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3859,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5530 u102 102) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R Z6446 u64 64),Z1977,Z1977⟩,⟨Z2909,(R Z7642 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u87 Z321 87),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R (R Z5652 u32 32) u96 96) u126 126),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2238,(R Z6686 u64 64),Z2238,Z2238⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z554 4),(R Z4626 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1389 91),(R (R Z5826 u109 109) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2560,(R Z7013 u47 47),Z2560,Z2560⟩,Z3412⟩,⟨⟨Z746,(R Z5032 u109 109),Z746,Z746⟩,⟨(R u65 Z1700 65),Z6162,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),(R Z7361 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3884,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,Z6514,Z2022,Z2022⟩,⟨(R u121 Z2935 121),(R Z7702 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4452 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5696 u102 102) u126 126),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2275 112),(R Z6790 u47 47),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3104⟩,⟨⟨(R u68 Z592 68),Z4696,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1436,Z5958,Z1436,Z1436⟩,⟨Z2613,(R Z7079 u47 47),Z2613,Z2613⟩,Z3471⟩,⟨⟨(R u78 Z785 78),(R (R Z5116 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1788,Z6254,Z1788,Z1788⟩,⟨(R u53 Z2755 53),(R Z7441 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z911,(R (R (R Z5350 u32 32) u96 96) u126 126),Z911,Z911⟩,⟨(R u4 Z1834 4),Z6342,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2834 117),(R Z7511 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4140 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1123,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1123,Z1123⟩,⟨(R Z2079 u102 102),(R Z6565 u64 64),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2955 57),(R Z7786 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4496 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z5746,Z1322,Z1322⟩,⟨(R Z2453 u109 109),Z6902,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3258⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4938,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1509,Z6030,Z1509,Z1509⟩,⟨Z2692,(R Z7212 u47 47),Z2692,Z2692⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R (R Z5510 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),(R Z6400 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2894,Z7592,Z2894,Z2894⟩⟩,⟨⟨(R Z254 u14 14),Z4311,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1169 87),(R (R Z5640 u32 32) u96 96),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2212 u47 47),(R Z6642 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7830 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4566 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1370 91),(R Z5790 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 Z2498 112),(R Z6945 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3353⟩,⟨⟨Z711,(R Z4991 u102 102),Z711,Z711⟩,⟨(R u87 Z1594 87),(R Z6098 u64 64),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2718,Z7297,Z2718,Z2718⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z5556,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2001 u47 47),Z6454,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2917 57),(R Z7666 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z329,(R (R (R Z4430 u32 32) u96 96) u106 106),Z329,Z329⟩,⟨(R u87 Z1209 87),(R (R Z5667 u102 102) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2242,(R (R Z6708 u47 47) u64 64),Z2242,Z2242⟩,Z3092⟩,⟨⟨(R u4 Z561 4),(R Z4640 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1393 91),(R Z5831 u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2582,(R Z7024 u47 47),Z2582,Z2582⟩,Z3418⟩,⟨⟨Z753,Z5042,Z753,Z753⟩,⟨Z1726,Z6174,Z1726,Z1726⟩,⟨(R u117 Z2742 117),(R Z7385 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4067,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1087,Z1087⟩,⟨Z2026,(R Z6532 u64 64),Z2026,Z2026⟩,⟨(R u121 Z2939 121),(R Z7738 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4460 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5701 u102 102),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 Z2287 112),(R Z6815 u47 47),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z620 u14 14),(R Z4704 u126 126),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1449,Z5974,Z1449,Z1449⟩,⟨Z2639,Z7123,Z2639,Z2639⟩,Z3483⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5122 u32 32) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1799,(R Z6284 u47 47),Z1799,Z1799⟩,⟨(R u53 Z2759 53),Z7456,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z916,(R Z5362 u102 102),Z916,Z916⟩,⟨(R u68 Z1848 68),Z6354,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2844 117),(R Z7530 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z199,Z4172,Z199,Z199⟩,⟨Z1127,(R (R Z5621 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z6582,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R (R Z7795 u47 47) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z436,(R Z4510 u102 102),Z436,Z436⟩,⟨Z1328,(R (R Z5765 u106 106) u109 109),Z1328,Z1328⟩,⟨(R u112 (R u110 Z2484 110) 112),(R Z6916 u64 64),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,Z3295⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4977 u126 126),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u78 Z1532 78),Z6046,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2698,(R Z7245 u47 47),Z2698,Z2698⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5515 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),Z6412,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2900,(R Z7609 u47 47),Z2900,Z2900⟩⟩,⟨⟨(R Z277 u102 102),(R Z4382 u106 106),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u87 Z1177 87),(R (R Z5644 u32 32) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2222,Z6654,Z2222,Z2222⟩,⟨(R u121 Z3039 121),(R Z7840 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4579 u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1375 91),Z5802,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3363⟩,⟨⟨Z719,(R Z5001 u102 102),Z719,Z719⟩,⟨(R u87 Z1599 87),Z6118,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u53 Z2726 53),(R Z7306 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1023,(R Z5582 u126 126),Z1023,Z1023⟩,⟨Z2007,Z6486,Z2007,Z2007⟩,⟨(R u57 Z2926 57),(R Z7677 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4435 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1218 87),(R Z5674 u102 102),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2263 u48 48),Z6725,(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3096⟩,⟨⟨(R u68 Z574 68),Z4674,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1418 u27 27),(R Z5855 u126 126),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2601,(R Z7034 u47 47),Z2601,Z2601⟩,Z3425⟩,⟨⟨Z757,Z5055,Z757,Z757⟩,⟨Z1736,Z6194,Z1736,Z1736⟩,⟨(R u117 Z2747 117),(R Z7408 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4087,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R (R Z5603 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2030,Z6541,Z2030,Z2030⟩,⟨(R u121 Z2943 121),Z7746,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4464 u32 32) u96 96) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R Z5715 u106 106) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6846,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z628 78),Z4719,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1469,Z5989,Z1469,Z1469⟩,⟨Z2662,(R Z7155 u47 47),Z2662,Z2662⟩,Z3493⟩,⟨⟨(R u65 Z843 65),(R (R Z5130 u102 102) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z6298,Z1808,Z1808⟩,⟨(R u53 Z2763 53),(R Z7467 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z942 u23 23) u27 27),Z5403,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u68 Z1857 68),Z6364,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7551 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4262 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1158 87),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2138,(R Z6600 u64 64),Z2138,Z2138⟩,⟨(R u57 Z3001 57),Z7803,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z464,Z4535,Z464,Z464⟩,⟨Z1334,(R Z5776 u106 106),Z1334,Z1334⟩,⟨(R u112 Z2489 112),Z6927,(R u112 Z2489 112),(R u112 Z2489 112)⟩,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4982 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1553,Z6061,Z1553,Z1553⟩,⟨Z2705,(R Z7262 u47 47),Z2705,Z2705⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,(R Z6437 u47 47),Z1937,Z1937⟩,⟨Z2905,(R Z7624 u47 47),Z2905,Z2905⟩⟩,⟨⟨Z303,(R Z4416 u126 126),Z303,Z303⟩,⟨(R u87 Z1181 87),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2233,(R Z6672 u64 64),Z2233,Z2233⟩,⟨Z3060,(R (R Z7852 u47 47) u64 64),Z3060,Z3060⟩⟩,⟨⟨Z541,Z4598,Z541,Z541⟩,⟨(R u91 Z1384 91),(R Z5809 u126 126),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6998 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3378⟩,⟨⟨Z736,Z5023,Z736,Z736⟩,⟨(R u65 Z1689 65),Z6140,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),(R Z7342 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3880,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2013,(R Z6492 u64 64),Z2013,Z2013⟩,⟨(R u121 Z2931 121),(R (R Z7686 u47 47) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4446 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R (R Z5686 u102 102) u109 109),Z1235,Z1235⟩,⟨(R Z2267 u48 48),Z6742,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3100⟩,⟨⟨(R u68 Z586 68),Z4684,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1424 91),(R Z5868 u126 126),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2608,(R Z7065 u47 47),Z2608,Z2608⟩,Z3441⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R Z5078 u106 106),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6226,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2751 117),(R Z7431 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4103,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1113,(R (R Z5607 u32 32) u96 96),Z1113,Z1113⟩,⟨(R Z2055 u48 48),Z6546,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2947 57),(R Z7758 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4470 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R Z5727 u109 109),Z1300,Z1300⟩,⟨(R u112 Z2433 112),(R Z6871 u47 47),(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u78 Z679 78),(R Z4732 u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1473,Z6000,Z1473,Z1473⟩,⟨Z2668,Z7178,Z2668,Z2668⟩,Z3503⟩,⟨⟨Z879,(R (R (R Z5340 u32 32) u96 96) u102 102),Z879,Z879⟩,⟨Z1816,Z6310,Z1816,Z1816⟩,⟨Z2806,Z7477,Z2806,Z2806⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3776,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z890,(R (R Z5347 u32 32) u96 96),Z890,Z890⟩,⟨(R u4 Z1828 4),Z6330,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2818 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4119,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1119,Z1119⟩,⟨Z2066,Z6561,Z2066,Z2066⟩,⟨(R u57 Z2952 57),(R Z7779 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4484 u102 102) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1314,Z5740,Z1314,Z1314⟩,⟨Z2445,(R Z6898 u47 47),Z2445,Z2445⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4911 u106 106),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1500,Z6022,Z1500,Z1500⟩,⟨Z2681,Z7193,Z2681,Z2681⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),Z5412,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),(R Z6390 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2882,(R Z7577 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z228,Z4291,Z228,Z228⟩,⟨(R u87 Z1164 87),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2189,(R Z6628 u64 64),Z2189,Z2189⟩,⟨(R u121 Z3026 121),(R Z7820 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z493,(R Z4556 u106 106),Z493,Z493⟩,⟨Z1339,(R Z5782 u106 106),Z1339,Z1339⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6940,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3341⟩,⟨⟨Z707,(R (R Z4988 u32 32) u96 96),Z707,Z707⟩,⟨(R u91 Z1591 91),Z6082,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2715,(R Z7282 u64 64),Z2715,Z2715⟩,Z3606⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3860,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5531 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1981,(R Z6448 u64 64),Z1981,Z1981⟩,⟨Z2910,(R Z7651 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z322,(R (R Z4426 u32 32) u96 96),Z322,Z322⟩,⟨(R (R Z1204 u23 23) u32 32),(R Z5654 u102 102),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2239,(R Z6688 u64 64),Z2239,Z2239⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z555 4),(R Z4628 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1390 91),(R Z5827 u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2573,(R Z7015 u64 64),Z2573,Z2573⟩,Z3413⟩,⟨⟨Z748,(R Z5033 u109 109),Z748,Z748⟩,⟨(R u65 Z1703 65),(R Z6166 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2739 117),Z7365,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3885,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2023,(R Z6524 u47 47),Z2023,Z2023⟩,⟨(R u121 Z2936 121),(R Z7715 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4454 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z5698 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2276,(R Z6792 u64 64),Z2276,Z2276⟩,Z3105⟩,⟨⟨Z599,Z4700,Z599,Z599⟩,⟨(R Z1446 u96 96),Z5962,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2623,Z7097,Z2623,Z2623⟩,Z3472⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1789,Z6270,Z1789,Z1789⟩,⟨(R u53 Z2756 53),Z7442,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,(R (R Z5351 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1836 4),(R Z6346 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2835 117),Z7523,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4142 u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1124,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1124,Z1124⟩,⟨Z2083,(R Z6566 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2956 57),(R Z7788 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4504 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z5750 u126 126),Z1325,Z1325⟩,⟨(R u112 (R u110 Z2481 110) 112),Z6907,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,Z3259⟩,⟨⟨(R u78 Z689 78),(R (R Z4939 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1518,Z6034,Z1518,Z1518⟩,⟨Z2693,(R Z7224 u47 47),Z2693,Z2693⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z6402,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2895,(R Z7594 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4371 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u87 Z1172 87),(R (R (R Z5641 u32 32) u96 96) u126 126),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2215 u47 47),(R Z6644 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3036 121),(R (R Z7831 u47 47) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4568 u106 106),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1372 91),(R Z5793 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2499 112),(R Z6956 u47 47),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3355⟩,⟨⟨Z713,(R (R Z4992 u102 102) u106 106),Z713,Z713⟩,⟨(R u91 (R u87 Z1596 87) 91),(R Z6100 u64 64),(R u91 (R u87 Z1596 87) 91),(R u91 (R u87 Z1596 87) 91)⟩,⟨(R u53 Z2721 53),Z7298,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5564 u109 109) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2003 u47 47),Z6470,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2918 57),(R Z7670 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,(R (R (R Z4431 u32 32) u96 96) u106 106),Z334,Z334⟩,⟨(R u87 Z1211 87),(R (R Z5668 u102 102) u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2245,(R Z6710 u64 64),Z2245,Z2245⟩,Z3093⟩,⟨⟨(R u4 Z563 4),(R (R Z4642 u109 109) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R Z5836 u109 109),Z1394,Z1394⟩,⟨Z2585,(R Z7026 u64 64),Z2585,Z2585⟩,Z3420⟩,⟨⟨Z754,Z5044,Z754,Z754⟩,⟨Z1729,Z6182,Z1729,Z1729⟩,⟨(R u117 Z2743 117),(R Z7389 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4071 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,(R (R Z5599 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2027,Z6533,Z2027,Z2027⟩,⟨(R u121 Z2940 121),(R Z7740 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4461 u32 32) u96 96) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5702 u102 102),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2292 u106 106),(R Z6826 u47 47),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z621 u14 14),Z4705,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1450,Z5978,Z1450,Z1450⟩,⟨Z2649,(R Z7134 u47 47),Z2649,Z2649⟩,Z3488⟩,⟨⟨(R u1 Z814 1),(R (R Z5124 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z6286,Z1802,Z1802⟩,⟨(R u53 Z2760 53),(R Z7458 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5374 u106 106) u109 109),Z917,Z917⟩,⟨(R u68 Z1851 68),Z6358,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7536 u47 47),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4182 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,(R (R Z5622 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2123 121),(R Z6590 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7796 u64 64),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z440,Z4520,Z440,Z440⟩,⟨Z1329,(R (R (R Z5766 u106 106) u109 109) u126 126),Z1329,Z1329⟩,⟨(R u112 Z2485 112),Z6917,(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R u112 Z3296 112)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z4979 u32 32) u96 96) u102 102),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1534 78),Z6050,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2699,(R Z7247 u64 64),Z2699,Z2699⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5516 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z6422,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2901,(R Z7615 u47 47),Z2901,Z2901⟩⟩,⟨⟨Z281,Z4387,Z281,Z281⟩,⟨(R u87 Z1178 87),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2224,(R Z6662 u47 47),Z2224,Z2224⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7841 u47 47) u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4582 u106 106) u126 126),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1377 91),Z5804,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3373⟩,⟨⟨Z722,(R (R Z5013 u106 106) u109 109),Z722,Z722⟩,⟨Z1659,Z6126,Z1659,Z1659⟩,⟨(R u53 Z2727 53),(R Z7317 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3876,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R Z5584 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2008,(R Z6489 u64 64),Z2008,Z2008⟩,⟨(R u57 Z2928 57),(R Z7679 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4436 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1221,(R (R Z5681 u102 102) u109 109),Z1221,Z1221⟩,⟨(R Z2264 u48 48),(R Z6728 u47 47),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3097⟩,⟨⟨(R u68 Z577 68),Z4676,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5856,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2602,(R (R Z7035 u47 47) u64 64),Z2602,Z2602⟩,Z3427⟩,⟨⟨Z758,(R Z5056 u126 126),Z758,Z758⟩,⟨(R (R Z1760 u102 102) u106 106),Z6214,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2748 117),Z7412,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4088,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,(R (R Z5604 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2033,Z6542,Z2033,Z2033⟩,⟨(R u121 Z2944 121),(R Z7747 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z384,(R (R Z4466 u32 32) u96 96),Z384,Z384⟩,⟨Z1288,(R Z5717 u109 109),Z1288,Z1288⟩,⟨(R Z2320 u46 46),(R Z6847 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z631 78),(R Z4724 u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1470,Z5990,Z1470,Z1470⟩,⟨Z2665,(R Z7164 u47 47),Z2665,Z2665⟩,Z3495⟩,⟨⟨(R u65 Z845 65),(R (R Z5136 u102 102) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z6302,Z1813,Z1813⟩,⟨(R u117 Z2780 117),(R Z7471 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z943 u23 23) u27 27),Z5404,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u68 Z1859 68),Z6370,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2859,(R Z7558 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4263 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1160 87),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2151,Z6606,Z2151,Z2151⟩,⟨(R u57 Z3002 57),(R Z7805 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4536,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1335,(R Z5778 u106 106),Z1335,Z1335⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z6929 u47 47),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,Z3317⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1569,Z6062,Z1569,Z1569⟩,⟨Z2709,(R Z7271 u64 64),Z2709,Z2709⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5520 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),(R Z6438 u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2906,(R Z7630 u47 47),Z2906,Z2906⟩⟩,⟨⟨(R u87 Z315 87),Z4419,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1182,(R (R Z5649 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2235,(R Z6678 u47 47),Z2235,Z2235⟩,Z3062⟩,⟨⟨Z546,Z4600,Z546,Z546⟩,⟨(R u91 Z1386 91),(R Z5814 u126 126),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3380⟩,⟨⟨Z742,Z5025,Z742,Z742⟩,⟨(R u65 Z1692 65),Z6146,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2735 53),(R Z7350 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3881,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2016,Z6493,Z2016,Z2016⟩,⟨(R u121 Z2932 121),(R Z7687 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4447 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R Z5693 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u48 48),(R Z6761 u47 47),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3101⟩,⟨⟨(R u68 Z587 68),(R Z4688 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1429 91),(R Z5871 u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2609,Z7071,Z2609,Z2609⟩,Z3443⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z5102 u32 32) u96 96),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1765,(R Z6232 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2752 117),(R Z7433 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4108,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1114,Z1114⟩,⟨(R Z2056 u48 48),Z6549,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2948 57),(R Z7762 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4474 u102 102) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1302,(R Z5729 u109 109),Z1302,Z1302⟩,⟨(R u112 Z2434 112),(R Z6873 u64 64),(R u112 Z2434 112),(R u112 Z2434 112)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u78 Z680 78),Z4905,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1495,Z6002,Z1495,Z1495⟩,⟨Z2671,Z7179,Z2671,Z2671⟩,Z3505⟩,⟨⟨Z882,(R (R Z5341 u32 32) u96 96),Z882,Z882⟩,⟨Z1817,Z6314,Z1817,Z1817⟩,⟨(R u53 Z2807 53),(R Z7478 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,(R (R Z5348 u32 32) u96 96),Z901,Z901⟩,⟨(R u4 Z1831 4),(R Z6338 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),(R Z7498 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4126,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1121,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1121,Z1121⟩,⟨(R u112 Z2073 112),Z6562,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2953 57),(R Z7781 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4491 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R Z5741 u126 126),Z1316,Z1316⟩,⟨Z2446,(R Z6900 u64 64),Z2446,Z2446⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u78 Z686 78),(R Z4913 u109 109),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1505,(R Z6026 u64 64),Z1505,Z1505⟩,⟨Z2689,(R Z7199 u47 47),Z2689,Z2689⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 (R u87 Z961 87) 91),(R Z5417 u126 126),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1865,Z6394,Z1865,Z1865⟩,⟨Z2891,(R Z7585 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R Z249 u14 14),Z4294,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1165 87),(R (R Z5638 u32 32) u96 96),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2198,Z6630,Z2198,Z2198⟩,⟨(R u121 Z3027 121),(R Z7822 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4558 u106 106) u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1340,(R Z5783 u106 106),Z1340,Z1340⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6941,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,Z3351⟩,⟨⟨Z708,(R (R (R Z4989 u32 32) u96 96) u126 126),Z708,Z708⟩,⟨(R u91 Z1592 91),(R Z6090 u47 47),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2716,(R Z7290 u47 47),Z2716,Z2716⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5549 u106 106) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,Z6450,Z1984,Z1984⟩,⟨Z2911,(R Z7657 u47 47),Z2911,Z2911⟩⟩,⟨⟨(R u87 Z323 87),(R (R Z4427 u32 32) u96 96),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5661 u102 102) u126 126),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2240,(R Z6702 u47 47),Z2240,Z2240⟩,Z3087⟩,⟨⟨(R u4 Z557 4),(R Z4630 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1391 91),(R Z5829 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2576,(R Z7019 u47 47),Z2576,Z2576⟩,Z3415⟩,⟨⟨Z749,(R (R Z5034 u109 109) u126 126),Z749,Z749⟩,⟨Z1712,(R Z6168 u64 64),Z1712,Z1712⟩,⟨(R u117 Z2740 117),(R Z7367 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3886,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),Z1076,Z1076⟩,⟨Z2024,Z6526,Z2024,Z2024⟩,⟨(R u121 Z2937 121),(R Z7724 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4456 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R Z5699 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2278,Z6796,Z2278,Z2278⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z615,(R Z4702 u126 126),Z615,Z615⟩,⟨Z1447,Z5966,Z1447,Z1447⟩,⟨Z2634,(R Z7104 u47 47),Z2634,Z2634⟩,Z3473⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1796,Z6274,Z1796,Z1796⟩,⟨(R u53 Z2757 53),(R Z7450 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z914,(R (R Z5353 u102 102) u106 106),Z914,Z914⟩,⟨(R u4 Z1837 4),(R Z6348 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7525,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4150 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1125,(R (R Z5619 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R Z6568 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2974 121),(R Z7790 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4506 u102 102) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,(R Z5752 u126 126),Z1326,Z1326⟩,⟨(R u112 (R u110 Z2482 110) 112),Z6908,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,Z3261⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4950 u126 126),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6038,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2694,(R Z7235 u47 47),Z2694,Z2694⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5512 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),Z6406,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2897,(R Z7596 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4372 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1174 87),(R (R Z5642 u32 32) u96 96),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2219,Z6646,Z2219,Z2219⟩,⟨(R u121 Z3037 121),(R Z7834 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4570 u106 106),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1373 91),(R (R Z5794 u109 109) u126 126),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 Z2500 112),(R Z6958 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3357⟩,⟨⟨Z716,(R Z4996 u102 102),Z716,Z716⟩,⟨(R u91 (R u87 Z1597 87) 91),Z6110,(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨(R u53 Z2724 53),Z7302,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5565 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2004,(R Z6482 u47 47),Z2004,Z2004⟩,⟨(R u57 Z2921 57),(R Z7672 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1212 87),(R (R Z5669 u102 102) u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2256,(R Z6712 u64 64),Z2256,Z2256⟩,Z3094⟩,⟨⟨(R u4 Z564 4),(R (R Z4644 u109 109) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1409,(R (R Z5837 u109 109) u126 126),Z1409,Z1409⟩,⟨Z2599,(R Z7028 u47 47),Z2599,Z2599⟩,Z3422⟩,⟨⟨Z755,Z5050,Z755,Z755⟩,⟨Z1734,Z6186,Z1734,Z1734⟩,⟨(R u117 Z2744 117),(R Z7395 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4072 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1090,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1090,Z1090⟩,⟨Z2028,Z6537,Z2028,Z2028⟩,⟨(R u121 Z2941 121),Z7742,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5707 u102 102) u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6828 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z626 78),Z4707,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1459,Z5982,Z1459,Z1459⟩,⟨Z2660,(R Z7136 u64 64),Z2660,Z2660⟩,Z3489⟩,⟨⟨Z833,(R (R (R Z5125 u32 32) u96 96) u126 126),Z833,Z833⟩,⟨Z1803,(R Z6290 u64 64),Z1803,Z1803⟩,⟨(R u53 Z2761 53),(R Z7460 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z938 u23 23) u27 27),(R Z5376 u106 106),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u68 Z1853 68),Z6361,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2846 117),(R Z7538 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4258,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1156 87),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u121 Z2125 121),(R Z6592 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,(R Z7800 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R Z461 u14 14),Z4530,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1330,(R Z5774 u106 106),Z1330,Z1330⟩,⟨(R u112 Z2487 112),Z6922,(R u112 Z2487 112),(R u112 Z2487 112)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u78 Z695 78),(R (R Z4980 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1543 78),Z6054,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2703,(R Z7254 u47 47),Z2703,Z2703⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5517 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6426,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2903,(R Z7620 u47 47),Z2903,Z2903⟩⟩,⟨⟨Z290,(R Z4391 u109 109),Z290,Z290⟩,⟨(R u87 Z1179 87),(R (R Z5646 u32 32) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2228,Z6666,Z2228,Z2228⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7842 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4584 u106 106) u126 126),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1379 91),(R Z5805 u126 126),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6989 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3375⟩,⟨⟨Z732,(R (R Z5019 u106 106) u126 126),Z732,Z732⟩,⟨(R u1 Z1663 1),Z6129,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),(R Z7329 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3877,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2010,(R Z6490 u64 64),Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R Z7681 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1224,(R (R Z5682 u102 102) u109 109),Z1224,Z1224⟩,⟨(R Z2265 u48 48),(R Z6730 u64 64),(R Z2265 u48 48),(R Z2265 u48 48)⟩,Z3098⟩,⟨⟨(R u68 Z580 68),Z4680,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1422 91),(R Z5862 u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2606,(R Z7036 u64 64),Z2606,Z2606⟩,Z3428⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5075 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1762 u106 106),(R Z6222 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2749 117),(R Z7420 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4091 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R (R Z5605 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2034,Z6544,Z2034,Z2034⟩,⟨(R u121 Z2945 121),(R Z7753 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z387,(R (R Z4467 u32 32) u96 96),Z387,Z387⟩,⟨Z1293,Z5719,Z1293,Z1293⟩,⟨(R Z2321 u47 47),(R Z6853 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u78 Z633 78),(R Z4730 u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1471,Z5994,Z1471,Z1471⟩,⟨Z2666,(R (R Z7171 u47 47) u64 64),Z2666,Z2666⟩,Z3498⟩,⟨⟨Z859,(R (R Z5327 u32 32) u96 96),Z859,Z859⟩,⟨Z1814,Z6306,Z1814,Z1814⟩,⟨(R u117 Z2783 117),Z7474,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 (R u87 Z948 87) 91),Z5405,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨(R u68 Z1860 68),Z6372,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,(R (R Z7565 u47 47) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4264 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1161 87),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2157 u46 46),(R Z6618 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3010 57),Z7806,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4539,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1336,(R Z5779 u106 106),Z1336,Z1336⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z6931 u64 64),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,Z3319⟩,⟨⟨(R u78 Z699 78),(R (R Z4985 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R (R Z1574 u23 23) u27 27) u32 32),Z6066,(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R (R Z1574 u23 23) u27 27) u32 32)⟩,⟨Z2710,(R Z7275 u47 47),Z2710,Z2710⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R u68 Z999 68),(R (R Z5522 u102 102) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),(R Z6440 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2907,(R (R Z7631 u47 47) u64 64),Z2907,Z2907⟩⟩,⟨⟨Z316,(R (R (R Z4422 u32 32) u96 96) u102 102),Z316,Z316⟩,⟨Z1195,(R (R (R Z5650 u32 32) u96 96) u126 126),Z1195,Z1195⟩,⟨Z2236,(R Z6680 u47 47),Z2236,Z2236⟩,Z3072⟩,⟨⟨(R u4 Z548 4),Z4608,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1387 91),(R Z5816 u126 126),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7004,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3382⟩,⟨⟨Z744,Z5026,Z744,Z744⟩,⟨(R u65 Z1694 65),Z6150,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),(R Z7352 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3882,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2018,Z6494,Z2018,Z2018⟩,⟨(R u121 Z2933 121),(R Z7694 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4448 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R Z5694 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2273 112),(R Z6763 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3102⟩,⟨⟨(R u68 Z589 68),Z4694,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1430 91),Z5914,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2610,Z7076,Z2610,Z2610⟩,Z3469⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5105 u106 106),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1782,Z6234,Z1782,Z1782⟩,⟨Z2753,Z7438,Z2753,Z2753⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4112,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1115,Z1115⟩,⟨(R u112 Z2061 112),Z6550,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2949 57),(R (R Z7767 u47 47) u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4476 u102 102) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,(R (R Z5730 u109 109) u126 126),Z1305,Z1305⟩,⟨(R u112 Z2435 112),(R Z6875 u47 47),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3211⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4907,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1496,Z6006,Z1496,Z1496⟩,⟨Z2675,(R Z7185 u47 47),Z2675,Z2675⟩,Z3506⟩,⟨⟨Z885,(R (R (R Z5342 u32 32) u96 96) u106 106),Z885,Z885⟩,⟨(R u4 Z1822 4),Z6318,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),(R Z7480 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25419 ok25419)
