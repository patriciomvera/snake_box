import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s41595 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260685) (lf 6493920523659648335884) (lf 90117)) (node (lf 1335331) (lf 1035926879402246196) (lf 1044925280483262500) (lf 1335331)) (node (lf 12416589985) (lf 9371873825534146887724) (lf 12416589985) (lf 12416589985)) (node (lf 17114521807) (lf 981902374027870294) (lf 17114521807) (lf 17114521807))) (node (node (lf 1253521) (lf 3506487) (lf 8560181039900245147660) (lf 1253521)) (node (lf 3959775243) (lf 1035947770123173978) (lf 1044943972181000254) (lf 3959775243)) (node (lf 5167996995) (lf 1135002771931463726) (lf 5167996995) (lf 5167996995)) (node (lf 66527500754985) (lf 139646433427556) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940559) (lf 3457381) (lf 7674584206371291693076) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 963864884028997660) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461298454544) (lf 963870383869182006) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 1022405086409916438) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 113254932381701) (lf 6936768489915630878746) (lf 14563877013)) (node (lf 1107986125593821334) (lf 113257214492700) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577650839) (lf 927853680135880780) (lf 16577650839) (lf 16577650839)) (node (lf 7986798647) (lf 1022420481317765168) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335429) (lf 3211543) (lf 6125012663782550487052) (lf 1335429)) (node (lf 99517413531813) (lf 918836587491065914) (lf 972868784883220518) (lf 99517413531813)) (node (lf 55530505183301) (lf 9371954890327439704108) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305049) (lf 9298194958719975735382) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476787339) (lf 3350935) (lf 7674566188674247294990) (lf 11476787339)) (node (lf 59926403915789) (lf 1135030260326170720) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 918833288083767348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638003880) (lf 693631315072991244) (lf 15638003880) (lf 15638003880))) (node (node (lf 10403111059) (lf 3441003) (lf 936830091722735636) (lf 10403111059)) (node (lf 12282388643) (lf 1035923578652311580) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 9371981917422762115126) (lf 5839151171) (lf 5839151171)) (node (lf 7584161873) (lf 1022413882771505178) (lf 7584161873) (lf 7584161873))) (node (node (lf 14698373275) (lf 7516422151) (lf 8560226083593100328986) (lf 14698373275)) (node (lf 1531963) (lf 123152013983772) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374922) (lf 8486511192379956658252) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007675) (lf 1022438074040942648) (lf 1007675) (lf 1007675)))) (node (node (node (lf 565253) (lf 3178789) (lf 7674566187574735667212) (lf 565253)) (node (lf 100617059360931) (lf 1144016568860000314) (lf 8560136023695180660784) (lf 100617059360931)) (node (lf 127008023060679) (lf 9371756733043346669614) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859779) (lf 1135026961187111002) (lf 1859779) (lf 1859779))) (node (node (lf 7527046280383705464964) (lf 3440973) (lf 936826793187852302) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 126451354222597) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1008905280631341108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 1022398488803180558) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 3449251) (lf 8117288050842128351254) (lf 810731505810817156)) (node (lf 103915996995733) (lf 918834384642424860) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832836757) (lf 9298086856935755857978) (lf 14832836757) (lf 14832836757)) (node (lf 2023669) (lf 124805307678752) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521677) (lf 1035922479140667397) (lf 7969822190140798730272) (lf 51129505521677)) (node (lf 1126002723126591642) (lf 139646433361948) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605853) (lf 9372081008709192351820) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523735103) (lf 124807857881150) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 204805) (lf 3522861) (lf 7674638245168773726220) (lf 204805)) (node (lf 7046832169) (lf 113258623959118) (lf 1044936275599540280) (lf 7046832169)) (node (lf 7047028805) (lf 9371909855430677545006) (lf 7047028805) (lf 7047028805)) (node (lf 128108608413863) (lf 1035951067651424352) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13892968591) (lf 3277145) (lf 7674539170375017906196) (lf 13892968591)) (node (lf 97318524477583) (lf 139646433361927) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 8264979114614571089974) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501029) (lf 1022399588717477908) (lf 8389501029) (lf 8389501029))) (node (node (lf 1677910037) (lf 3309953) (lf 8560226081394077073430) (lf 1677910037)) (node (lf 34638441930775) (lf 1135009369000722460) (lf 34638441930775) (lf 34638441930775)) (node (lf 47834326425623) (lf 9298167921729048674362) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131109) (lf 1022435873675477028) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269903) (lf 95666438012974) (lf 8117504229121800667168) (lf 1269903)) (node (lf 139100906021045) (lf 8264961094718503436332) (lf 139100906021045) (lf 139100906021045)) (node (lf 1135030266232520908) (lf 1008919573745631310) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195139) (lf 1022438075651555408) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 90119) (lf 3211535) (lf 7231790286609372577804) (lf 90119)) (node (lf 12013838499) (lf 1144013270325116980) (lf 8560280132286187012132) (lf 12013838499)) (node (lf 12617908384) (lf 9298122878036193493036) (lf 12617908384) (lf 12617908384)) (node (lf 1144037465285902542) (lf 1008923970986836054) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 1646745) (lf 3227961) (lf 8560280119092047478796) (lf 1646745)) (node (lf 11611234443) (lf 1135026961791287386) (lf 990910671452045374) (lf 11611234443)) (node (lf 13758980291) (lf 8264961099116549947444) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738601) (lf 1144040757645934694) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879587985) (lf 3424615) (lf 792714902438805524) (lf 11879587985)) (node (lf 11879686313) (lf 94565516541980) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 981884782378696758) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449731119) (lf 1022418280549646358) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 119855693643804) (lf 8560081968405024210970) (lf 1269787)) (node (lf 66524279119897) (lf 981902372551442460) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769431) (lf 9371873843126332932172) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783927) (lf 1022425978875985968) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335431) (lf 3326231) (lf 693631312589963276) (lf 1335431)) (node (lf 810742502000967812) (lf 981886982274367546) (lf 8560226090190170095654) (lf 810742502000967812)) (node (lf 11953940561512599404548) (lf 1035922479812231212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101272225) (lf 1135024762164019286) (lf 15101272225) (lf 15101272225))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 6936723447322287325198) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 126450683117573) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849485) (lf 8486430114392524308532) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 1022408384273760268) (lf 892971) (lf 892971))) (node (node (lf 14161240211) (lf 3285391) (lf 8560181044298291658772) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 819754091852234780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728659) (lf 1135007169977974838) (lf 1728659) (lf 1728659)) (node (lf 111225344864161882050265136) (lf 1022424877887946778) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 33537319477275) (lf 9060679708) (lf 7231862355198526914592) (lf 33537319477275)) (node (lf 34638576115739) (lf 1135030259721961500) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696388194831515674) (lf 9371954907919625748556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 1022424880169648188) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3309861) (lf 6493992581253686394892) (lf 1613957)) (node (lf 8486322021408760414342) (lf 112159112331340) (lf 972874282441359408) (lf 8486322021408760414342)) (node (lf 7896134315035445444742) (lf 8264979110216524578862) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 119854821408858) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 43433863553039) (lf 3440975) (lf 8560226076996030562318) (lf 43433863553039)) (node (lf 8707655931444491223180) (lf 126452763656294) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 98963563511860) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 1022407284896333838) (lf 1958059) (lf 1958059))) (node (node (lf 84023517546404981246148614) (lf 3391869) (lf 7674593214670058078230) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1008906378532012060) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482309) (lf 963872582892437562) (lf 16443482309) (lf 16443482309)) (node (lf 2007219) (lf 1022435873407041568) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569877) (lf 94567060668460) (lf 7969840204539308245024) (lf 51131384569877)) (node (lf 68723570860085) (lf 6715398563727063498796) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718491165) (lf 963883578008715342) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523849849) (lf 127550328954942) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 335897) (lf 3522863) (lf 7674674273965792755724) (lf 335897)) (node (lf 12416524455) (lf 113258624122958) (lf 8560226100085774745656) (lf 12416524455)) (node (lf 13490512069) (lf 9298140893534214635566) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 1135030259722092640) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731791) (lf 3391835) (lf 6125039689778361270292) (lf 2214731791)) (node (lf 792729753094504590) (lf 139646903238776) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1712209) (lf 8265060179407863906358) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 1022408384810631188) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797333) (lf 9060614149) (lf 6493974574551758274586) (lf 2214797333)) (node (lf 101717107957927) (lf 1008918473160097820) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384979) (lf 1035930176393625658) (lf 14564384979) (lf 14564384979)) (node (lf 7852564533) (lf 1022418281623388198) (lf 7852564533) (lf 7852564533))) (node (node (lf 53328528777241) (lf 1135002772535476270) (lf 8560036937906308562980) (lf 53328528777241)) (node (lf 16980091053) (lf 8264979109117012951084) (lf 16980091053) (lf 16980091053)) (node (lf 15101255887) (lf 1035941170838798414) (lf 15101255887) (lf 15101255887)) (node (lf 3514795) (lf 1044959922884509788) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3326223) (lf 8559955859918876213260) (lf 286731)) (node (lf 1351717) (lf 1035927978779656246) (lf 8560081975002093977638) (lf 1351717)) (node (lf 4765294659) (lf 981879284820557868) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800609) (lf 9298167937122211463254) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1006739467) (lf 3359035) (lf 8117234003248553295886) (lf 1006739467)) (node (lf 12550758563) (lf 1035951066443415557) (lf 7969930296323065118788) (lf 12550758563)) (node (lf 1679437) (lf 8264979113515059462196) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 138546787582064) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3178857) (lf 7674674278363839266836) (lf 1204243)) (node (lf 3691421747) (lf 810743593928343580) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 1008906379606097974) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718415) (lf 1022425977131155478) (lf 17114718415) (lf 17114718415))) (node (node (lf 10404368996933625331722) (lf 123154362794012) (lf 8117414153830718210074) (lf 10404368996933625331722)) (node (lf 11511308765289750265880) (lf 117655261069340) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900407449987383320) (lf 9371909871923351961676) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121032793) (lf 1044959919931719728) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1597579) (lf 3277083) (lf 8559982881516640485388) (lf 1597579)) (node (lf 56628540203047) (lf 102262098051077) (lf 7674674293757002055728) (lf 56628540203047)) (node (lf 918844288368394372) (lf 1135001672419770412) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890896033) (lf 8486511200076538052698) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 80999653353768227677749252) (lf 3342661) (lf 6789194530728616263694) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 9060614244) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 9371873829932193398836) (lf 130306960662733) (lf 130306960662733)) (node (lf 811083) (lf 1022420478901846028) (lf 811083) (lf 811083))) (node (node (lf 29139004497941) (lf 3391859) (lf 6125012669280108625942) (lf 29139004497941)) (node (lf 33538930286613) (lf 1008905279020367900) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 8265060181606887161914) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 1022438072027676698) (lf 958515) (lf 958515))) (node (node (lf 51129237069845) (lf 783720902088310828) (lf 6789149504627947126816) (lf 51129237069845)) (node (lf 94905178124558541550600218) (lf 8053882908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698504347) (lf 1135019264605716556) (lf 14698504347) (lf 14698504347)) (node (lf 139104664395965) (lf 1022431477239513148) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 319495) (lf 3227943) (lf 7969732107153134878732) (lf 319495)) (node (lf 2751782949) (lf 112159112429644) (lf 8560172052492199690288) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 7600977388355065577518) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1144034160576233562) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3244369) (lf 8117243013746342936596) (lf 81605370723237347941498886)) (node (lf 1433647) (lf 1135033558995271782) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 9371981916323250487348) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056363) (lf 846754801915494414) (lf 2056363) (lf 2056363))) (node (node (lf 12282175639) (lf 3506557) (lf 7674638250666331865110) (lf 12282175639)) (node (lf 6936804533563976614036) (lf 1135007169977434140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269854691524) (lf 981886980865081402) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056419) (lf 1022413883442593828) (lf 2056419) (lf 2056419))) (node (node (lf 10805797015) (lf 810743599364210734) (lf 936836688792502304) (lf 10805797015)) (node (lf 33538661785629) (lf 6862999537914772619308) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218715) (lf 981897975176052814) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523817057) (lf 1022435875822960708) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1187975) (lf 3260721) (lf 7969840193544191967244) (lf 1187975)) (node (lf 15637749925) (lf 1008923973335646294) (lf 990895278289043516) (lf 15637749925)) (node (lf 14027399365) (lf 1008901982096457774) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 9372081019704308629600) (lf 1908841) (lf 1908841))) (node (node (lf 3288473613) (lf 3539291) (lf 720657308400746516) (lf 3288473613)) (node (lf 1071953480082833550) (lf 1144052852743716988) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62127843434569) (lf 9371864823832450269238) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906480301) (lf 1022420479438716948) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959257) (lf 98964972404764) (lf 7674566195271317061658) (lf 5972959257)) (node (lf 135802102669463) (lf 112158239719452) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384919) (lf 1135009369001164858) (lf 14564384919) (lf 14564384919)) (node (lf 2023543) (lf 1022424878693253158) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471455658008) (lf 837768495663366196) (lf 8560081973902582349860) (lf 1297089471455658008)) (node (lf 69823216705591) (lf 9371783753541599313964) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843407) (lf 9371981930616901648462) (lf 1843407) (lf 1843407)) (node (lf 3211529) (lf 6493893502061884063756) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548899) (lf 3277077) (lf 7674521151578461880332) (lf 548899)) (node (lf 88255274378863047984037892) (lf 100064484589622) (lf 846767993571999782) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 8486511174787770613804) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 1135024762163855446) (lf 6510288977) (lf 6510288977))) (node (node (lf 10403029131) (lf 3506491) (lf 8117261024846317568014) (lf 10403029131)) (node (lf 33538393350181) (lf 123153356161029) (lf 8560262136579375169606) (lf 33538393350181)) (node (lf 51132458639373) (lf 9371783757939645825076) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638249640) (lf 138001326563388) (lf 15638249640) (lf 15638249640))) (node (node (lf 10134659219) (lf 3309929) (lf 7674692292762348781588) (lf 10134659219)) (node (lf 12550840499) (lf 927837185984806940) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322158224) (lf 1035927976699265078) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584211025) (lf 1044959918186889238) (lf 7584211025) (lf 7584211025))) (node (node (lf 12550627475) (lf 126450682527749) (lf 990876586591371290) (lf 12550627475)) (node (lf 12416639129) (lf 119854284357660) (lf 12416639129) (lf 12416639129)) (node (lf 15101272265) (lf 981896877006602316) (lf 15101272265) (lf 15101272265)) (node (lf 113643491687329514818043960) (lf 1022424879901212728) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 6789122472035066576908) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 102263507845178) (lf 7305757426680649449520) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 9372080991117006307372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 9371954915616207143002) (lf 843875) (lf 843875))) (node (node (lf 81000834017453136398098436) (lf 3260743) (lf 8560081961807954444302) (lf 81000834017453136398098436)) (node (lf 130304007577765) (lf 9060679780) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 981883682867068980) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 1022431474018287628) (lf 1958125) (lf 1958125))) (node (node (lf 10182836931263069331460) (lf 3539315) (lf 6789122477532624715798) (lf 10182836931263069331460)) (node (lf 93091568025198314593337364) (lf 98964099989532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832787605) (lf 7896134307331279798330) (lf 14832787605) (lf 14832787605)) (node (lf 811091) (lf 1022413883174158368) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 837764097751072812) (lf 7674638256163890004000) (lf 18143888187405)) (node (lf 1126003273486450858) (lf 126451891093532) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725987057755) (lf 1135019264605814860) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054572732) (lf 1022438074309378108) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1368199) (lf 3375405) (lf 8560036924712169029644) (lf 1368199)) (node (lf 3288670245) (lf 1135019265344110668) (lf 7674692312553558081592) (lf 3288670245)) (node (lf 5973286983) (lf 9298086850338686091310) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 123153356193888) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 96216999387275) (lf 3490135) (lf 6493947549655459119124) (lf 96216999387275)) (node (lf 34637770711055) (lf 138547391594608) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 1135006070466347060) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194661) (lf 1022431474152505358) (lf 7584194661) (lf 7584194661))) (node (node (lf 118209782145171) (lf 3441023) (lf 936831191234363414) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 1008908577555300380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269451923604) (lf 1008908577824047162) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1728691) (lf 124805576114212) (lf 1728691) (lf 1728691))) (node (node (lf 1319063) (lf 981880385338818606) (lf 7674728328156437577760) (lf 1319063)) (node (lf 12685107381) (lf 810742498980167724) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 9298140911126400680014) (lf 15101305037) (lf 15101305037)) (node (lf 8389533793) (lf 1022435875957178438) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1187973) (lf 3473717) (lf 972854491232059404) (lf 1187973)) (node (lf 1400875) (lf 1008926172358901850) (lf 8560226102284798001212) (lf 1400875)) (node (lf 15638077641) (lf 9371981913024715604014) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498665) (lf 8053981284) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436219409) (lf 3514795) (lf 7969714097152671875092) (lf 5436219409)) (node (lf 62125695688749) (lf 819749693805658140) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 927841586850152502) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 1022435872601735188) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393367) (lf 102263507337244) (lf 6936714446720102334490) (lf 12416393367)) (node (lf 1107986675685277862) (lf 981897974504865820) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14430134471) (lf 9372080998813587701818) (lf 14430134471) (lf 14430134471)) (node (lf 8121147447) (lf 1022438072832983078) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319065) (lf 1008905281503756340) (lf 8560118002699601379364) (lf 1319065)) (node (lf 1432213954964668462) (lf 7896134299634698403884) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1794263) (lf 1135020364117508174) (lf 1794263) (lf 1794263)) (node (lf 3326217) (lf 5682263784414951669772) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 6789068428839538032652) (lf 155653)) (node (lf 2617548835) (lf 98964972896308) (lf 8117450188125295378468) (lf 2617548835)) (node (lf 103366442483872) (lf 8265105209906579554348) (lf 103366442483872) (lf 103366442483872)) (node (lf 1761487) (lf 981902374564741206) (lf 1761487) (lf 1761487))) (node (node (lf 1384593) (lf 3522871) (lf 7969930265536739541004) (lf 1384593)) (node (lf 11745468587) (lf 119855693824090) (lf 972891874627551294) (lf 11745468587)) (node (lf 6107537483) (lf 1144009971320422446) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642341) (lf 1144052852273938532) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715085) (lf 3506533) (lf 8560027921910960783380) (lf 10805715085)) (node (lf 11879702701) (lf 981879282806915100) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461164236816) (lf 9298122883533751631926) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 1022407285433204758) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 113258757996572) (lf 792718200973688858) (lf 12416458905)) (node (lf 1515577) (lf 113257751363612) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 927853680941187148) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 1130506872374657072) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597573) (lf 3227927) (lf 6493947545257412608012) (lf 1597573)) (node (lf 6641602578041397330052) (lf 927843786745823290) (lf 1044926379994890278) (lf 6641602578041397330052)) (node (lf 11953832472922519257092) (lf 94565517000748) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101305041) (lf 117655798153302) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624270987) (lf 3547567) (lf 8117288046444081840142) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 1135030260460388448) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082885) (lf 9371864822732938641460) (lf 114912724082885) (lf 114912724082885)) (node (lf 893027) (lf 1022401787203895308) (lf 893027) (lf 893027))) (node (node (lf 12013723795) (lf 3457387) (lf 990873288056487956) (lf 12013723795)) (node (lf 12282388627) (lf 95665028186140) (lf 12282388627) (lf 12282388627)) (node (lf 1761491) (lf 100063612108854) (lf 1761491) (lf 1761491)) (node (lf 7584161841) (lf 1022418280818081818) (lf 7584161841) (lf 7584161841))) (node (node (lf 981886983751221386) (lf 9060614172) (lf 8560280126788628873242) (lf 981886983751221386)) (node (lf 34638710399027) (lf 1035951066443415580) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765696388745191374874) (lf 1008918474234003532) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2072827) (lf 1044959920468590648) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1155205) (lf 3195173) (lf 7969714092754625363980) (lf 1155205)) (node (lf 127005875364007) (lf 1144016568994218042) (lf 882802288551772208) (lf 127005875364007)) (node (lf 127007486173379) (lf 8264961095818015064110) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859747) (lf 1144034160576069722) (lf 1859747) (lf 1859747))) (node (node (lf 918828891447050372) (lf 3457357) (lf 972855590743687182) (lf 918828891447050372)) (node (lf 130304812884109) (lf 126452763590758) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 9298167918430513791028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 1022399588314824718) (lf 1958115) (lf 1958115))) (node (node (lf 1237015) (lf 3187075) (lf 8560009908611962896406) (lf 1237015)) (node (lf 99517816152213) (lf 927841584031383580) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449541) (lf 9371873833230728282170) (lf 16443449541) (lf 16443449541)) (node (lf 2056437) (lf 1022424878290599968) (lf 2056437) (lf 2056437))) (node (node (lf 51131384602653) (lf 94566926385196) (lf 8117396142730743578656) (lf 51131384602653)) (node (lf 1548349) (lf 138546787581980) (lf 1548349) (lf 1548349)) (node (lf 68725987057741) (lf 963883576666538062) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544902529086) (lf 124808529051710) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 204817) (lf 3440943) (lf 7969786150348663422988) (lf 204817)) (node (lf 7046897705) (lf 1035941172919189582) (lf 8117450199120411656248) (lf 7046897705)) (node (lf 5973352521) (lf 8265123225404600696878) (lf 5973352521) (lf 5973352521)) (node (lf 131407143297191) (lf 9298194964217533874272) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842263877932630150) (lf 3293529) (lf 7969687075554907602964) (lf 7600842263877932630150)) (node (lf 131403519221927) (lf 139647037456496) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 837769594302578742) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 1022401787740766228) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214797335) (lf 113258757996549) (lf 8560262110191096102934) (lf 2214797335)) (node (lf 31339772698647) (lf 1144016568389681180) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788998) (lf 9371954898024021098554) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131061) (lf 1022438072698765348) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237135) (lf 95666572230702) (lf 8560226086891635212320) (lf 1237135)) (node (lf 139100906021037) (lf 819749698234925100) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101288655) (lf 1008919574282502222) (lf 15101288655) (lf 15101288655)) (node (lf 3260675) (lf 1044959922079203408) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155655) (lf 3244303) (lf 7674512144379207122956) (lf 155655)) (node (lf 11476983971) (lf 837769595174993974) (lf 6789194543922755797030) (lf 11476983971)) (node (lf 12349472928) (lf 9371909854331165917228) (lf 12349472928) (lf 12349472928)) (node (lf 1843297) (lf 8486511197877514797142) (lf 1843297) (lf 1843297))) (node (node (lf 1646761) (lf 3277113) (lf 5903624714399380570126) (lf 1646761)) (node (lf 11745452195) (lf 1135026961925505114) (lf 1044953867785797694) (lf 11745452195)) (node (lf 14698520779) (lf 819754096281436212) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642313) (lf 1135033558257041510) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027071633) (lf 3457383) (lf 7674638249566820237332) (lf 14027071633)) (node (lf 11879686289) (lf 94566053412892) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 9371927874227233570870) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 846759199962005526) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738724379) (lf 119855827861532) (lf 8117396139432208695322) (lf 50031738724379)) (node (lf 11511025036863824265240) (lf 1008923970718318620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438467608) (lf 8265105227498765598796) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 1022431476434206768) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597575) (lf 3162395) (lf 7674539165976971395084) (lf 1597575)) (node (lf 810742502202318980) (lf 1008908580172857402) (lf 6936804530807277813808) (lf 810742502202318980)) (node (lf 11953940561512800755716) (lf 1035922480349102124) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101206689) (lf 1144031961552978006) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155085) (lf 3227973) (lf 747675607630135310) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 126452763508836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301381) (lf 927840486801653812) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 1022413881831981068) (lf 909411) (lf 909411))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 8117504222524730900500) (lf 7748434236364146507923)) (node (lf 1482805) (lf 837768490630152220) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 1144014369366933558) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 1022425977399590938) (lf 974965) (lf 974965))) (node (node (lf 51129505521691) (lf 138547525812252) (lf 7674584212968361459744) (lf 51129505521691)) (node (lf 34638576050203) (lf 1144037459110920220) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853195) (lf 1035940071327170636) (lf 14832853195) (lf 14832853195)) (node (lf 2072701) (lf 891816086956720188) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3326245) (lf 6936714439023520940044) (lf 1105927)) (node (lf 8486322024707362447494) (lf 112159246549068) (lf 1044931877553029168) (lf 8486322024707362447494)) (node (lf 8486430125394151096454) (lf 837765195719196718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 1135026961187209306) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43433863536651) (lf 3457359) (lf 5903633724897170210836) (lf 43433863536651)) (node (lf 8707709976289488486540) (lf 126451891093511) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 98964100382772) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 1022408384407977998) (lf 1859787) (lf 1859787))) (node (node (lf 10256777044238889312262) (lf 3416479) (lf 8117315072439892623382) (lf 10256777044238889312262)) (node (lf 134702591025317) (lf 1035927976698888220) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832672917) (lf 9298122885732774887482) (lf 14832672917) (lf 14832672917)) (node (lf 2023651) (lf 1022438072430329888) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569869) (lf 1135001673023848492) (lf 8117414157129253093408) (lf 51131384569869)) (node (lf 33539064438813) (lf 6862972516317008347180) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839366271999406604316) (lf 9298122896727891165262) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8523849841) (lf 127558583386174) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 598041) (lf 3178801) (lf 8117396131735627300876) (lf 598041)) (node (lf 15637749927) (lf 1135020364721520718) (lf 8560262128882793775160) (lf 15637749927)) (node (lf 14027399367) (lf 9371927869829187059758) (lf 14027399367) (lf 14027399367)) (node (lf 8781695141208057757862) (lf 1144037459111051360) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473615) (lf 3440987) (lf 6493974571253223391252) (lf 3288473615)) (node (lf 1071953480082866342) (lf 139646433427463) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 44535523156041) (lf 8486421108292781178934) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315497005) (lf 1022413882368851988) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410069) (lf 94566925828124) (lf 6789122479731647971354) (lf 3825410069)) (node (lf 101717107957911) (lf 112156897542172) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1035930176930496570) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072821) (lf 846767996055027750) (lf 2072821) (lf 2072821))) (node (node (lf 53328528777233) (lf 1144009971790233646) (lf 6789194542823244169252) (lf 53328528777233)) (node (lf 139100905971885) (lf 837764096207568940) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114603735) (lf 113257751543886) (lf 17114603735) (lf 17114603735)) (node (lf 3547567) (lf 5460875833932270125068) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3178773) (lf 5903633720499123699724) (lf 548875)) (node (lf 55528894308389) (lf 1035927978913873974) (lf 7674674288259443916838) (lf 55528894308389)) (node (lf 97322144410151951708749891) (lf 9298140892434703007788) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510321745) (lf 9371954913417183887446) (lf 6510321745) (lf 6510321745))) (node (node (lf 1812045835) (lf 3391803) (lf 8559955861018387841038) (lf 1812045835)) (node (lf 12550758539) (lf 1035951068658057312) (lf 8560226106682844512324) (lf 12550758539)) (node (lf 51132727140421) (lf 837768494254080052) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751488355205487591464) (lf 139646433427568) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1543675923) (lf 3211625) (lf 8117396136133673811988) (lf 1543675923)) (node (lf 3959857203) (lf 819750793317302300) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1008906380142968886) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718383) (lf 1022431474689376278) (lf 17114718383) (lf 17114718383))) (node (node (lf 10404369013426366930962) (lf 8926298140) (lf 8560136011600552755226) (lf 10404369013426366930962)) (node (lf 11511308765289616048152) (lf 117655797940252) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272279) (lf 8265123241897275113548) (lf 15101272279) (lf 15101272279)) (node (lf 8121032761) (lf 846777891659677752) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1335443) (lf 3375389) (lf 6051252709085342334988) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 102263507779642) (lf 8560118009296671146032) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1144008871808729132) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 1008926170815397978) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000833945388945089052676) (lf 3162439) (lf 6936768483318561112078) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 8053882885) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 963869284357554228) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 124803965501452) (lf 811051) (lf 811051))) (node (node (lf 83417800140907063963435012) (lf 3424627) (lf 693636810148102166) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 98962757812252) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836819) (lf 918836586081779770) (lf 14832836819) (lf 14832836819)) (node (lf 974947) (lf 1044959918455324698) (lf 974947) (lf 974947))) (node (node (lf 33537051025421) (lf 810742499852582956) (lf 747685503234785312) (lf 33537051025421)) (node (lf 94905178115550791936065562) (lf 138546787418140) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224362949183415074970) (lf 1035940071998275660) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139104127525053) (lf 972880880249536572) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 581639) (lf 3260711) (lf 8117306059743079727116) (lf 581639)) (node (lf 3288670247) (lf 112159246647372) (lf 8117504237917893689392) (lf 3288670247)) (node (lf 1646665) (lf 8265060175009817395246) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 9372081016405773746266) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961593105863934074886) (lf 3342673) (lf 8559964871516177481748) (lf 9961593105863934074886)) (node (lf 34637904994343) (lf 1144040757645852677) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 98964100481076) (lf 114912858300615) (lf 114912858300615)) (node (lf 1663147) (lf 1022420479036063758) (lf 1663147) (lf 1663147))) (node (node (lf 14429659287) (lf 3359103) (lf 8560081966206000955414) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 1144014369366392860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990910679371776148) (lf 981886981401952314) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056371) (lf 1022418281489170468) (lf 2056371) (lf 2056371))) (node (node (lf 10805797007) (lf 837765197128482862) (lf 972865486348337184) (lf 10805797007)) (node (lf 68723570810925) (lf 7600869300864496861228) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853197) (lf 8486484171881704013902) (lf 14832853197) (lf 14832853197)) (node (lf 8523751521) (lf 1022438074846249028) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1253511) (lf 3309873) (lf 8117414146134136815628) (lf 1253511)) (node (lf 12416589993) (lf 117656670568534) (lf 7674728343549600366652) (lf 12416589993)) (node (lf 14564270277) (lf 9298167915131978907694) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 126451891093604) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957261) (lf 3277149) (lf 7231844334202947633172) (lf 5435957261)) (node (lf 1071952929991475342) (lf 1144052852877934716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192783) (lf 8265069186607118663734) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554371571884) (lf 1022424877485293588) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 5973155865) (lf 98959536390151) (lf 7969714100451206758426) (lf 5973155865)) (node (lf 100617327796375) (lf 1135019264605519900) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 1144016568390123578) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 1022425978204897318) (lf 8523817079) (lf 8523817079))) (node (node (lf 1297089471455658000) (lf 918833288956182580) (lf 6936804524210208047140) (lf 1297089471455658000)) (node (lf 69823216705583) (lf 8265060173910305767468) (lf 69823216705583) (lf 69823216705583)) (node (lf 2089185) (lf 113257751642190) (lf 2089185) (lf 2089185)) (node (lf 3227913) (lf 639588117061419020) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 7969669056758351577100) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1135007170581987382) (lf 8560136018197622521894) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1008900882047959084) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1144031961552814166) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11476770955) (lf 3522875) (lf 8559982882616152113166) (lf 11476770955)) (node (lf 26941055082509) (lf 123154228772960) (lf 8117540284307098763344) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 7600977391653600460852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541313192) (lf 1022395190134030348) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10403094675) (lf 3342697) (lf 8117414150532183326740) (lf 10403094675)) (node (lf 12148170915) (lf 981880382318559260) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 100063612010550) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584210993) (lf 1022405086678351898) (lf 7584210993) (lf 7584210993))) (node (node (lf 14698111123) (lf 126450682527751) (lf 1044919782925123610) (lf 14698111123)) (node (lf 12416622761) (lf 119854821228572) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 9298140910026889052236) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024123) (lf 1022425979412856888) (lf 1024123) (lf 1024123)))) (node (node (node (lf 106501) (lf 3244321) (lf 6936696424625011425292) (lf 106501)) (node (lf 88859811120685952352403462) (lf 102263642062906) (lf 7674692308155511570480) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 6715425586424339398702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811075) (lf 1035947767908565082) (lf 811075) (lf 811075))) (node (node (lf 112711552835723) (lf 3293511) (lf 7674674275065304383502) (lf 112711552835723)) (node (lf 103915728511117) (lf 138547391594596) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 9371927873127721943092) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 1022435872064864268) (lf 1941731) (lf 1941731))) (node (node (lf 10268876947) (lf 3252619) (lf 720658407912374294) (lf 10268876947)) (node (lf 93091568025196665124454420) (lf 1135006070465789980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14161584277) (lf 8265069188806141919290) (lf 14161584277) (lf 14161584277)) (node (lf 811059) (lf 1022418281220735008) (lf 811059) (lf 811059))) (node (node (lf 33537319477269) (lf 918828890909671468) (lf 8117360113933724549152) (lf 33537319477269)) (node (lf 1126003273486450842) (lf 1135033558256893980) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555816989) (lf 1144026463994773580) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548160517701820) (lf 1044938474623098940) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1630343) (lf 3440941) (lf 6936768482219049484300) (lf 1630343)) (node (lf 3825541157) (lf 1144026464464650316) (lf 8560136028093227171896) (lf 3825541157)) (node (lf 7047028807) (lf 8265105211006091182126) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1135030259721994336) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11745239183) (lf 3178841) (lf 6789095454835348815892) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 138547525812336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 1144013269855305780) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389533805) (lf 1022435872199081998) (lf 8389533805) (lf 8389533805))) (node (node (lf 14429905047) (lf 3473791) (lf 972859988790198294) (lf 14429905047)) (node (lf 9002857885867424645268) (lf 102261292744732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269854576788) (lf 8486511182484352008250) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9224480056518695862450) (lf 1022424878559035428) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1319055) (lf 1008901983103090734) (lf 8560172043696106668064) (lf 1319055)) (node (lf 12685107373) (lf 9297969755648862617644) (lf 12685107373) (lf 12685107373)) (node (lf 16980386013) (lf 9371927887421373104206) (lf 16980386013) (lf 16980386013)) (node (lf 8121098337) (lf 1022438074980466758) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1253509) (lf 3522869) (lf 990868890009976844) (lf 1253509)) (node (lf 3154485291) (lf 119855693725786) (lf 8560280145480326545468) (lf 3154485291)) (node (lf 15638143177) (lf 95665565597742) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 138546787516516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731956877) (lf 3375461) (lf 8117288049742616723476) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 837764092583575580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192721) (lf 9298086854736732602422) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 1022438071625023508) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 102263641554972) (lf 747682204699901978) (lf 14563877015)) (node (lf 1107986675685277846) (lf 1008919572671741980) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 118211661586583) (lf 7896134317226884448332) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 1044959919260631078) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319057) (lf 98964972798004) (lf 846766894060372004) (lf 1319057)) (node (lf 12685090993) (lf 8265069181109560524844) (lf 12685090993) (lf 12685090993)) (node (lf 17114554575) (lf 1144027563506466894) (lf 17114554575) (lf 17114554575)) (node (lf 3178765) (lf 5903624713299868942348) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 6936642381429482881036) (lf 286725)) (node (lf 11208532131) (lf 98964972961844) (lf 8560181053094384680996) (lf 11208532131)) (node (lf 12617973936) (lf 963864885774172204) (lf 12617973936) (lf 12617973936)) (node (lf 2089175) (lf 9298140915524447191126) (lf 2089175) (lf 2089175))) (node (node (lf 1646737) (lf 3178809) (lf 8117504218126684389388) (lf 1646737)) (node (lf 11611234467) (lf 119855828041818) (lf 990906273405468734) (lf 11611234467)) (node (lf 6107553867) (lf 9372080992216517935150) (lf 6107553867) (lf 6107553867)) (node (lf 62129454227529) (lf 126451891175526) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456909) (lf 3539301) (lf 8560036929110215540756) (lf 11879456909)) (node (lf 11879702697) (lf 1008900880973791260) (lf 11879702697) (lf 11879702697)) (node (lf 114912858317001) (lf 8265123229802647207990) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523735119) (lf 1022408384944848918) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563942553) (lf 117656670355484) (lf 7674638252865355120666) (lf 14563942553)) (node (lf 31339772813337) (lf 1135020364117164060) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 927853681478058060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 124806381420592) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1138823) (lf 3277079) (lf 6789095450437302304780) (lf 1138823)) (node (lf 774711505958748292) (lf 963872583764852794) (lf 8117450189224807006246) (lf 774711505958748292)) (node (lf 97926681079912863791333380) (lf 94566053871660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304993) (lf 1135024762163953750) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476885643) (lf 3424579) (lf 8560009904213916385294) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 1144037459580928096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 7896134304032744914996) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007725) (lf 1022405085738827788) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 3506539) (lf 1044916484390240276) (lf 14161207443)) (node (lf 12550824099) (lf 95665565057052) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 1135007169977909302) (lf 1794259) (lf 1794259)) (node (lf 62129454063665) (lf 846761398985261082) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888236565) (lf 8926461980) (lf 6789140497428692369440) (lf 18143888236565)) (node (lf 34638710399003) (lf 123152819290140) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388745191309338) (lf 1008918474770874444) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2089211) (lf 103360737296444) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1220741) (lf 3227941) (lf 8117288045344570212364) (lf 1220741)) (node (lf 6715398561535624495238) (lf 927853682484691020) (lf 891809487940730928) (lf 6715398561535624495238)) (node (lf 127008023044291) (lf 819750797746552878) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930430971973) (lf 1035947768579670106) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 918828891648401540) (lf 3490125) (lf 1044913185855356942) (lf 918828891648401540)) (node (lf 6936768500368374268044) (lf 126452897808486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 9371954894725486215220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 1022401787338113038) (lf 2056431) (lf 2056431))) (node (node (lf 10256632912558071889926) (lf 3219847) (lf 7674584207470803320854) (lf 10256632912558071889926)) (node (lf 103916265447589) (lf 963870381587218460) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564237461) (lf 8265105217603160948794) (lf 14564237461) (lf 14564237461)) (node (lf 2007267) (lf 1022425977802244128) (lf 2007267) (lf 2007267))) (node (node (lf 33537050976269) (lf 94566053412869) (lf 8560118000500578123808) (lf 33537050976269)) (node (lf 33539064504365) (lf 139646433427484) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555702301) (lf 8486466157483194499150) (lf 53332555702301) (lf 53332555702301)) (node (lf 17114783983) (lf 124809065988158) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 335889) (lf 3457327) (lf 8117360102938608271372) (lf 335889)) (node (lf 11342766245) (lf 113258624057422) (lf 7969930289725995352120) (lf 11342766245)) (node (lf 7047094345) (lf 981880383795314734) (lf 7047094345) (lf 7047094345)) (node (lf 135805189808295) (lf 9371981940512506298464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 3342681) (lf 8117261028144852451348) (lf 1187857)) (node (lf 131403519221903) (lf 138547391594616) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 9297996782744185028662) (lf 13893165199) (lf 13893165199)) (node (lf 7315693613) (lf 1022405086275698708) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825410071) (lf 9060515845) (lf 8560280124589605617686) (lf 3825410071)) (node (lf 34638307581975) (lf 927853678659469340) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 102262098395194) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566565) (lf 1044959919126413348) (lf 8389566565) (lf 8389566565))) (node (node (lf 87971266216078) (lf 95666438078510) (lf 8117540257918819696672) (lf 87971266216078)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 17114603739) (lf 9298167932724164952142) (lf 17114603739) (lf 17114603739)) (node (lf 3293443) (lf 1022438076188426328) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3260687) (lf 7969660049559096819724) (lf 548871)) (node (lf 12013854883) (lf 963870384875814966) (lf 6936768496512700645414) (lf 12013854883)) (node (lf 103366442483872) (lf 8265123224305089069100) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332555800657) (lf 1008923971792142422) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7379454317793767374980) (lf 3309881) (lf 666610814337318926) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 1144034161046044762) (lf 1044956066809086014) (lf 12550791339)) (node (lf 13758980235) (lf 9371765743541136310324) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 1144040757646000230) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14027202705) (lf 3506535) (lf 8117360107336654782484) (lf 14027202705)) (node (lf 797232803100295312) (lf 1135001672419213340) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573265) (lf 1008906378800791606) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911055) (lf 1022420479572934678) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738707979) (lf 123154228576284) (lf 846761396502233114) (lf 50031738707979)) (node (lf 11511308765289750364184) (lf 117654455762972) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12691900403601495359512) (lf 963882477960216652) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577781943) (lf 1022435874480783408) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3195163) (lf 7969687071156861091852) (lf 1204363)) (node (lf 1368103) (lf 102263507681338) (lf 7231952435987167510576) (lf 1368103)) (node (lf 13758931139) (lf 9371981911925203976236) (lf 13758931139) (lf 13758931139)) (node (lf 123709890961617) (lf 9372081014206750490710) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 42333143965709) (lf 3260741) (lf 7305658328797149446158) (lf 42333143965709)) (node (lf 97318390292645) (lf 126452897726564) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 927840487338524724) (lf 130306155323589) (lf 130306155323589)) (node (lf 909387) (lf 1022418279878557708) (lf 909387) (lf 909387))) (node (node (lf 1220629) (lf 3482023) (lf 8560226080294565445652) (lf 1220629)) (node (lf 29140480991253) (lf 927840484519739420) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 9372080996614564446262) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 1022431474957811738) (lf 958563) (lf 958563))) (node (node (lf 15944730714125) (lf 139646903238684) (lf 8117306070738196004896) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 126450683117596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853147) (lf 112157703045196) (lf 14832853147) (lf 14832853147)) (node (lf 8389369917) (lf 1022425979681292348) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 122887) (lf 3162407) (lf 7231862344203410636812) (lf 122887)) (node (lf 8486322024707295297670) (lf 1035940071326973957) (lf 7674728336952530599984) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 837765196256067630) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 1144034160576168026) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9961448974183116652550) (lf 3490127) (lf 6789077440436839301140) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 1135033558256893957) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 1035926877858742324) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859755) (lf 1022413881966198798) (lf 1859755) (lf 1859755))) (node (node (lf 10256777044238822162438) (lf 3441021) (lf 8560036930209727168534) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 100063074762780) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482261) (lf 9371909862027747311674) (lf 16443482261) (lf 16443482261)) (node (lf 2023635) (lf 1044959918857977888) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663781805736280076) (lf 1144008872278605868) (lf 8560136014899087638560) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 783720901215895596) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441746460) (lf 9371909873022863589454) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8523849825) (lf 1022425980218163268) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 598057) (lf 3211569) (lf 846753699920838668) (lf 598057)) (node (lf 11879653541) (lf 1144027564110495822) (lf 8560280143281303289912) (lf 11879653541)) (node (lf 14564270279) (lf 8486511175887282241582) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 1135030259722158176) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957263) (lf 3473755) (lf 6789122476433113088020) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 139647037456504) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 918834387058524214) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 1022418280415428628) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893717) (lf 95666437472284) (lf 6936696432321592819738) (lf 5972893717)) (node (lf 101717107859607) (lf 1035940071326973980) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384967) (lf 9371981919621785370682) (lf 14564384967) (lf 14564384967)) (node (lf 16980549813) (lf 1022420480646676518) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297054836503805968) (lf 1144009971924451374) (lf 6936768495413189017636) (lf 1297054836503805968)) (node (lf 1135011022429913260) (lf 837764096744439852) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1843415) (lf 1144027563506303054) (lf 1843415) (lf 1843415)) (node (lf 3383707) (lf 5903597691702104670220) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 6124994649384040972300) (lf 286739)) (node (lf 55528894341157) (lf 100064484524086) (lf 8117396146029278461990) (lf 55528894341157)) (node (lf 13356277955) (lf 9371927868729675431980) (lf 13356277955) (lf 13356277955)) (node (lf 53332555735073) (lf 117655261184086) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1812062219) (lf 3440955) (lf 7305586271203111387150) (lf 1812062219)) (node (lf 6862972516324592599178) (lf 123154228707424) (lf 8560262135479863541828) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 837768494790950964) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 1144052852273938544) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812111379) (lf 3228009) (lf 8560117993903508357140) (lf 1812111379)) (node (lf 3959873587) (lf 837765192095219740) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 9298167919530025418806) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040714415) (lf 1022435872735952918) (lf 16040714415) (lf 16040714415))) (node (node (lf 10404369013426366930954) (lf 6711115783) (lf 882790193923866650) (lf 10404369013426366930954)) (node (lf 12416639157) (lf 1008926169741606940) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 981896875664425036) (lf 14564384969) (lf 14564384969)) (node (lf 8120901689) (lf 1022420481854636088) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1597587) (lf 3473693) (lf 6125039685380314759180) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 102262098051079) (lf 846773491130138672) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 1135001672419835948) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013430876934635680) (lf 1008926171352268890) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 792711603903922190) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 8926462052) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 9371909858729212428340) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 1022424876948422668) (lf 614443) (lf 614443))) (node (node (lf 10182728842672787832836) (lf 3473779) (lf 8559982887014198624278) (lf 10182728842672787832836)) (node (lf 33538661720085) (lf 1035926877187244060) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564352197) (lf 918836586618650682) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 1022407286104293408) (lf 974931) (lf 974931))) (node (node (lf 51129237069837) (lf 819749699241558060) (lf 8560036935707285307424) (lf 51129237069837)) (node (lf 94905178124557991190806554) (lf 139646433263644) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 1035940072535146572) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 1022435875286089788) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1171591) (lf 3309863) (lf 747674508118507532) (lf 1171591)) (node (lf 3825541159) (lf 112159112495180) (lf 8560226095687728234544) (lf 3825541159)) (node (lf 4899528773) (lf 8265069182209072152622) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1035951066443448416) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961593105863866925062) (lf 3424599) (lf 5903651739295679725588) (lf 9961593105863866925062)) (node (lf 26941189316623) (lf 1144040758115811430) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1135006070466281524) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023323630321834) (lf 1022424877082640398) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12282159251) (lf 3383707) (lf 7674674279463350894614) (lf 12282159251)) (node (lf 9002857885867424759956) (lf 918836583665713180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854691476) (lf 9298140900131284402234) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1859795) (lf 846766896543399972) (lf 1859795) (lf 1859795))) (node (node (lf 1319067) (lf 918829990421299246) (lf 990879885126254624) (lf 1319067)) (node (lf 68723570810909) (lf 8264952087519248678956) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353243) (lf 981897975981359182) (lf 16980353243) (lf 16980353243)) (node (lf 8389599345) (lf 1044959921273897028) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1384583) (lf 3375413) (lf 8560136003903971360780) (lf 1384583)) (node (lf 15637815465) (lf 117656804786262) (lf 7969930291925018607676) (lf 15637815465)) (node (lf 15638012101) (lf 9371954891426951331886) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 1135033558256894052) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3342685) (lf 7305631310497920057364) (lf 3288604689)) (node (lf 1450033) (lf 783720896249823260) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 8486430115492035936310) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1022425976996937748) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 98965106622492) (lf 8117288053041151606810) (lf 10268893333)) (node (lf 135801968320663) (lf 1144026463994478620) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1135009369001230394) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 1022431475763118118) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297089471455625232) (lf 927840488345157684) (lf 7674674287159932289060) (lf 1297089471455625232)) (node (lf 69823216672815) (lf 918828889500385324) (lf 69823216672815) (lf 69823216672815)) (node (lf 14698602703) (lf 1135020364117442638) (lf 14698602703) (lf 14698602703)) (node (lf 3260681) (lf 7674485122781442850828) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 8117243009348296425484) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 1144014369836744758) (lf 891803990382592038) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 1008900882584829996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288929) (lf 1035945569556414550) (lf 6510288929) (lf 6510288929))) (node (node (lf 13624254603) (lf 3162431) (lf 6493974567954688507918) (lf 13624254603)) (node (lf 33538393350157) (lf 123153356161031) (lf 8560262142076933308496) (lf 33538393350157)) (node (lf 100344827885064449117683724) (lf 8265060178308352278580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108541313192) (lf 1022398488668962828) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 12013707411) (lf 3359083) (lf 8560136008302017871892) (lf 12013707411)) (node (lf 12148170899) (lf 1008901980485435420) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1144014369366769718) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 1022407285701640218) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627467) (lf 126452897726492) (lf 7969930273233320935450) (lf 12550627467)) (node (lf 12416622745) (lf 1135026961187029020) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 9371927886321861476428) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 1022431476971077688) (lf 1040507) (lf 1040507)))) (node (node (node (lf 172037) (lf 3277089) (lf 720652910354235404) (lf 172037)) (node (lf 100617059377319) (lf 1135009369605242938) (lf 7969840213335401267248) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 119854284439642) (lf 811043) (lf 811043))) (node (node (lf 774698310208405636) (lf 3342663) (lf 8560117990604973473806) (lf 774698310208405636)) (node (lf 130304812916909) (lf 139646903238756) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 8486511179185817124916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 1022438071088152588) (lf 2056429) (lf 2056429))) (node (node (lf 12147925139) (lf 3408249) (lf 7231844335302459260950) (lf 12147925139)) (node (lf 101716973740197) (lf 1144013269854748700) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836805) (lf 927843785336537146) (lf 14832836805) (lf 14832836805)) (node (lf 679987) (lf 846764697520144416) (lf 679987) (lf 679987))) (node (node (lf 51129505521685) (lf 981879285692973100) (lf 8560081971703559094304) (lf 51129505521685)) (node (lf 1126003273486385306) (lf 8053981212) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725718605901) (lf 1135019264605880396) (lf 68725718605901) (lf 68725718605901)) (node (lf 9335178535360133824700) (lf 1044959920737026108) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 139271) (lf 3457325) (lf 792710504392294412) (lf 139271)) (node (lf 7046766629) (lf 1144026464598868044) (lf 936849882932035640) (lf 7046766629)) (node (lf 5436416069) (lf 963865985822670894) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288199) (lf 1144037459110953056) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13892722831) (lf 3211609) (lf 6936669407425293664276) (lf 13892722831)) (node (lf 97318524510375) (lf 139646433361925) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730831) (lf 9372080995515052818484) (lf 16040730831) (lf 16040730831)) (node (lf 7584194637) (lf 1022438071222370318) (lf 7584194637) (lf 7584194637))) (node (node (lf 7896026202252887867526) (lf 3506559) (lf 8117450180428713984022) (lf 7896026202252887867526)) (node (lf 1499191) (lf 102262098051100) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1008908578629353530) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1022425978070679588) (lf 2007157) (lf 2007157))) (node (node (lf 10403111055) (lf 95666437914670) (lf 8560181050895361425440) (lf 10403111055)) (node (lf 16980091067) (lf 9371756731943835041836) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218701) (lf 1008919572940324942) (lf 139103322218701) (lf 139103322218701)) (node (lf 1729451534196801632) (lf 1044959921408114758) (lf 1729451534196801632) (lf 1729451534196801632)))) (node (node (node (lf 1384581) (lf 3424567) (lf 1044912086343729164) (lf 1384581)) (node (lf 3959791659) (lf 119855827943514) (lf 936856480001851454) (lf 3959791659)) (node (lf 8560262142083443769540) (lf 1135002771931398190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243913) (lf 139646433362020) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805715087) (lf 3391845) (lf 8560009907512451268628) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 918828887084204060) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553310987325458780586000) (lf 8043744286519220420662) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210991) (lf 1044959918052671508) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 112159112134684) (lf 8560036932408750424090) (lf 10805780629)) (node (lf 9076626847213796245654) (lf 113256409186332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650887) (lf 8043708269816829296716) (lf 16577650887) (lf 16577650887)) (node (lf 8523800631) (lf 1022418282294476848) (lf 8523800631) (lf 8523800631))) (node (node (lf 1843361) (lf 1035926877187244037) (lf 7674692301558441803812) (lf 1843361)) (node (lf 12685090977) (lf 927836088755142700) (lf 12685090977) (lf 12685090977)) (node (lf 1794255) (lf 9372081009808703979598) (lf 1794255) (lf 1794255)) (node (lf 3195149) (lf 6051198665889813790732) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 666609714825691148) (lf 548869)) (node (lf 11476967587) (lf 1135006071070359604) (lf 8560226089090658467876) (lf 11476967587)) (node (lf 12617973920) (lf 963864886311043116) (lf 12617973920) (lf 12617973920)) (node (lf 2089167) (lf 9371927891819419615318) (lf 2089167) (lf 2089167))) (node (node (lf 1384601) (lf 3211577) (lf 8560226075896518934540) (lf 1384601)) (node (lf 12550774955) (lf 119855693889626) (lf 1044949469739221054) (lf 12550774955)) (node (lf 13893214411) (lf 6863008549512073887796) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227497) (lf 1135033558256975974) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940557) (lf 3408231) (lf 6936768486617095995412) (lf 14026940557)) (node (lf 11879702673) (lf 1035922479140667420) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573325) (lf 981884781841825846) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735087) (lf 1022413882503069718) (lf 8523735087) (lf 8523735087))) (node (node (lf 14564139161) (lf 117656804573212) (lf 8117360110635189665818) (lf 14564139161)) (node (lf 66524279136309) (lf 1144027563506122780) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 9298086866831360507980) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 1022424879364341808) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1204359) (lf 3293463) (lf 6936669403027247153164) (lf 1204359)) (node (lf 810740302977712260) (lf 963872583899070522) (lf 8560181054193896308774) (lf 810740302977712260)) (node (lf 11953940559313576148996) (lf 1144008871808630828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101272273) (lf 1144031961552912470) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624369291) (lf 3178821) (lf 8560027918612425900046) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 1144037459715145824) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 8265069185507607035956) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 1022407284762116108) (lf 893003) (lf 893003))) (node (node (lf 12013756563) (lf 3539307) (lf 8560172037099036901396) (lf 12013756563)) (node (lf 12550824083) (lf 1135002771930857500) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1144014369366868022) (lf 1728707) (lf 1728707)) (node (lf 7583965233) (lf 1022420479841370138) (lf 7583965233) (lf 7583965233))) (node (node (lf 18143888236557) (lf 8053293063) (lf 6936714450018637217824) (lf 18143888236557)) (node (lf 34638576115755) (lf 123153356161052) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584816600607743361050) (lf 9298167931624653324364) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 882808887701962812) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1351813) (lf 3260709) (lf 8560009903114404757516) (lf 1351813)) (node (lf 8486285992611741450374) (lf 981896877879017548) (lf 936845484885524528) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 9297978763947629002798) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 1035947769116541018) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3408207) (lf 8560181040999756775438) (lf 1171471)) (node (lf 8707709976289488486564) (lf 126451891093509) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 1035926877187637300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 1022405085873045518) (lf 1958091) (lf 1958091))) (node (node (lf 10256777027746147745798) (lf 3375485) (lf 7305658333195195957270) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 981884780365135900) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449493) (lf 963872582355566650) (lf 16443449493) (lf 16443449493)) (node (lf 2007251) (lf 1022431475360464928) (lf 2007251) (lf 2007251))) (node (node (lf 51129237020685) (lf 94566926450732) (lf 7674692299359418548256) (lf 51129237020685)) (node (lf 33539064504349) (lf 1144052852273938460) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 963883577471844430) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204511772910) (lf 124809334456382) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 598033) (lf 3506479) (lf 8560081960708442816524) (lf 598033)) (node (lf 11879653543) (lf 113258758275150) (lf 8117504242315940200504) (lf 11879653543)) (node (lf 7047159881) (lf 981880384332185646) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 123153356292192) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1140973581) (lf 3359067) (lf 8559982885914686996500) (lf 1140973581)) (node (lf 131403384938639) (lf 138547525812344) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 9371783759039157452854) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501005) (lf 1022407285298987028) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972893719) (lf 126452897726469) (lf 6125039693076896153626) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 981896874993221660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 1144016568390025274) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 1022413883576811558) (lf 8389566517) (lf 8389566517))) (node (node (lf 1318945) (lf 95666572296238) (lf 8560280130087163756576) (lf 1318945)) (node (lf 16980091061) (lf 7600896322462261133356) (lf 16980091061) (lf 16980091061)) (node (lf 1843419) (lf 9371954909019137376334) (lf 1843419) (lf 1843419)) (node (lf 3416479) (lf 1044959922616074328) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 8117234002149041668108) (lf 155659)) (node (lf 8338730055520019054755) (lf 100064484425782) (lf 7674638259462424887334) (lf 8338730055520019054755)) (node (lf 1597507) (lf 981879284283686956) (lf 1597507) (lf 1597507)) (node (lf 6510321753) (lf 1008923972329013334) (lf 6510321753) (lf 6510321753))) (node (node (lf 1138699) (lf 3326265) (lf 7674512145478718750734) (lf 1138699)) (node (lf 11745452171) (lf 123154362826848) (lf 8560181070686570725444) (lf 11745452171)) (node (lf 8043708269824413548682) (lf 7600896326860307644468) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807456308923179341512744) (lf 9372081023002843512934) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7674638256168252850316) (lf 3539303) (lf 8560081965106489327636) (lf 7674638256168252850316)) (node (lf 1466419) (lf 1144008871808172060) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 8486511180285328752694) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911023) (lf 1022424877619511318) (lf 16040911023) (lf 16040911023))) (node (node (lf 10404224881745549475850) (lf 123151744991239) (lf 7969840201240773361690) (lf 10404224881745549475850)) (node (lf 94300641405253634983526424) (lf 1035945568885194780) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297584074776) (lf 963882478497087564) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577650871) (lf 1022438073504071728) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3244315) (lf 8117261023746805940236) (lf 1335435)) (node (lf 30239724216359) (lf 1035930177802911802) (lf 7305739412282139934768) (lf 30239724216359)) (node (lf 13758963909) (lf 94566053969964) (lf 13758963909) (lf 13758963909)) (node (lf 123709890961569) (lf 1008926170010091610) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 42334217805837) (lf 3293509) (lf 8560036925811680657422) (lf 42334217805837)) (node (lf 103915728511147) (lf 8926396516) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 9298086853637220974644) (lf 114912724033677) (lf 114912724033677)) (node (lf 909355) (lf 846753702403866636) (lf 909355) (lf 909355))) (node (node (lf 29139004465171) (lf 3359091) (lf 8560280123490093989908) (lf 29139004465171)) (node (lf 33538930286629) (lf 981883680853491740) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 7600977394952135344186) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 1022435873004388378) (lf 958547) (lf 958547))) (node (node (lf 33537051025429) (lf 139647037456412) (lf 8560027928508030550048) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 7517011996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439131) (lf 112158239916108) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852565098911132447113276) (lf 936852083230507068) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 188423) (lf 3211559) (lf 7674584201973245181964) (lf 188423)) (node (lf 1384489) (lf 1035940073541779532) (lf 7969876242132420296752) (lf 1384489)) (node (lf 8486466157489772093574) (lf 9371783754641110941742) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 1135026961187274842) (lf 1892455) (lf 1892455))) (node (node (lf 9961593089371192508422) (lf 3178833) (lf 7674521155976508391444) (lf 9961593089371192508422)) (node (lf 8707709976289488437388) (lf 1135033558861054054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551622) (lf 1035926878395613236) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056395) (lf 1022418280012775438) (lf 2056395) (lf 2056395))) (node (node (lf 10268893331) (lf 3473789) (lf 6936768487716607623190) (lf 10268893331)) (node (lf 134702322458773) (lf 100063611633692) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443285653) (lf 8265123232001670463546) (lf 16443285653) (lf 16443285653)) (node (lf 2023603) (lf 1022408385884373028) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663780156267462668) (lf 1144008872412823596) (lf 891800691847708704) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 9371729710346070769708) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305051) (lf 8265123242996786741326) (lf 15101305051) (lf 15101305051)) (node (lf 8523817073) (lf 1022431477776384068) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 79791760605869320014184452) (lf 3244337) (lf 7674692288364302270476) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 981902375571374166) (lf 936852081955291196) (lf 12416524453)) (node (lf 15638012103) (lf 1008901981559586862) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 1144037459111116896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 3490139) (lf 6936696429023057936404) (lf 2214731789)) (node (lf 1071953480082866318) (lf 1144052852273938437) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62127843434573) (lf 918834387595395126) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 846758100450377748) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825475609) (lf 95666571690012) (lf 720660606935629850) (lf 3825475609)) (node (lf 135802102669479) (lf 112157702848540) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667287) (lf 102262635364410) (lf 16577667287) (lf 16577667287)) (node (lf 2007221) (lf 124805710331942) (lf 2007221) (lf 2007221))) (node (node (lf 10625756950164750401552) (lf 819754097153851444) (lf 7674638258362913259556) (lf 10625756950164750401552)) (node (lf 34638576148527) (lf 9297996777246626889772) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114603727) (lf 1035941171509903438) (lf 17114603727) (lf 17114603727)) (node (lf 3178761) (lf 6124958620587021942796) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3227925) (lf 675616914080448524) (lf 548883)) (node (lf 88253503491431971867082756) (lf 100064618741814) (lf 8560118003799113007142) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 1008900881242652716) (lf 13624713411) (lf 13624713411)) (node (lf 6510321697) (lf 117655798054998) (lf 6510321697) (lf 6510321697))) (node (node (lf 9597722763) (lf 3473723) (lf 7674521152677973508110) (lf 9597722763)) (node (lf 1417261) (lf 123154362925152) (lf 8560226107782356140102) (lf 1417261)) (node (lf 51132727140365) (lf 9297996781644673400884) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638249672) (lf 1144052852273938552) (lf 15638249672) (lf 15638249672))) (node (node (lf 1812127763) (lf 3260777) (lf 846758097967349780) (lf 1812127763)) (node (lf 12282405043) (lf 918829986595848220) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322190992) (lf 9371954895824997842998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1144045712428351662) (lf 1022438071759241238) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10404369013426299748362) (lf 9060515868) (lf 936833390257618970) (lf 10404369013426299748362)) (node (lf 12416639145) (lf 119853479051292) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 981896876469731404) (lf 14564384921) (lf 14564384921)) (node (lf 66527500640313) (lf 124806918291512) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597603) (lf 3178785) (lf 6493974566855176880140) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 102263641997370) (lf 7231970450385677025328) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 1144008871808794668) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 9298167939321234718810) (lf 827491) (lf 827491))) (node (node (lf 81000834017453136196747268) (lf 3227975) (lf 7674638246268285353998) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 8053882887) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 981883682330198068) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 1022425976460066828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182836929063844724740) (lf 3506547) (lf 6125039690877872898070) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 98963563118620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352149) (lf 9371864826031473524794) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 1022408385615937568) (lf 974899) (lf 974899))) (node (node (lf 51131384569883) (lf 837764097616855084) (lf 6936768493214165762080) (lf 51131384569883)) (node (lf 103916399648923) (lf 126451354222620) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817037) (lf 112158240014412) (lf 53332555817037) (lf 53332555817037)) (node (lf 1139548161054703804) (lf 990895278759051324) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1237127) (lf 3326247) (lf 7969741114352389636108) (lf 1237127)) (node (lf 7046766631) (lf 112159246712908) (lf 8560280138883256778800) (lf 7046766631)) (node (lf 5436416071) (lf 927837188803641390) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 123152819322976) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731956875) (lf 3473751) (lf 6125012668180596998164) (lf 9731956875)) (node (lf 34637904994319) (lf 1144040758250029158) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448519) (lf 1144013269855240244) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 1022425976594284558) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 3408255) (lf 8117396137233185439766) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 981886979388424220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070428668052) (lf 9371927876426256826426) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1859763) (lf 1022420480512458788) (lf 1859763) (lf 1859763))) (node (node (lf 10805764239) (lf 981880385204600878) (lf 1044923081460006944) (lf 10805764239)) (node (lf 68723570745373) (lf 810742498443296812) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766861) (lf 981897976518230094) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389599329) (lf 1022431477910601798) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1646727) (lf 3424565) (lf 936825693676224524) (lf 1646727)) (node (lf 15637881001) (lf 1135024762768031830) (lf 8117504244514963456060) (lf 15637881001)) (node (lf 14564335817) (lf 1144009971320258606) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498697) (lf 1144040757645852772) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436088337) (lf 3318163) (lf 7674566191972782178324) (lf 5436088337)) (node (lf 26941189365777) (lf 810742494416699420) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 927841586313281590) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 1022431474555158548) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780631) (lf 100064618266652) (lf 8560009910810986151962) (lf 10805780631)) (node (lf 828762948696850582) (lf 963883575726948380) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135804250415255) (lf 1144016568390189114) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 1022435873809694758) (lf 8121147479) (lf 8121147479))) (node (node (lf 10625756950164750401552) (lf 981883683739484212) (lf 8117396144929766834212) (lf 10625756950164750401552)) (node (lf 1432179320012849198) (lf 918828890037256236) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 17114554583) (lf 1144027563506401358) (lf 17114554583) (lf 17114554583)) (node (lf 3293449) (lf 8117206980551277395980) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 5903651734897633214476) (lf 1204357)) (node (lf 99517413499043) (lf 1144014369970962486) (lf 936839987327385638) (lf 99517413499043)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 6510223393) (lf 1035945570093285462) (lf 6510223393) (lf 6510223393))) (node (node (lf 10403045515) (lf 3309887) (lf 720654009865863182) (lf 10403045515)) (node (lf 33538124849165) (lf 123154362990688) (lf 8560280156475442823248) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 918833287546896436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541313192) (lf 1022399588180606988) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14161191059) (lf 3391851) (lf 891794094777942036) (lf 14161191059)) (node (lf 12550856883) (lf 95664222879772) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 1035927977907241014) (lf 6107619411) (lf 6107619411)) (node (lf 7584194641) (lf 1022408385213284378) (lf 7584194641) (lf 7584194641))) (node (node (lf 14698111115) (lf 8926396444) (lf 8117504225823265783834) (lf 14698111115)) (node (lf 833265998702641304) (lf 1144034160575987740) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398212635) (lf 1008918473428697164) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007707) (lf 1022435875017654328) (lf 1007707) (lf 1007707)))) (node (node (node (lf 303109) (lf 3326241) (lf 7231844329804901122060) (lf 303109)) (node (lf 127005875314855) (lf 1135009369739460666) (lf 8117414165925346115632) (lf 127005875314855)) (node (lf 98531217821735768226848774) (lf 810743598491795502) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 119854821310554) (lf 1892579) (lf 1892579))) (node (node (lf 918813498284261508) (lf 3375437) (lf 8560136005003482988558) (lf 918813498284261508)) (node (lf 103915460010125) (lf 139647037456484) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1008905280094470196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 1044959917515800588) (lf 1941707) (lf 1941707))) (node (node (lf 12147957909) (lf 3424633) (lf 7674566193072293806102) (lf 12147957909)) (node (lf 101716973740181) (lf 837769590141796380) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443482329) (lf 927843785873408058) (lf 16443482329) (lf 16443482329)) (node (lf 111830139851395718072385586) (lf 1022420480244023328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477261) (lf 94566926286892) (lf 7674674284960909033504) (lf 33537319477261)) (node (lf 9224218816401005428890) (lf 138546787516444) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398229021) (lf 1144026463994839116) (lf 51133398229021) (lf 51133398229021)) (node (lf 2089087) (lf 124807723647038) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204807) (lf 3506477) (lf 7231916387398939181068) (lf 204807)) (node (lf 3825606697) (lf 963883579015348302) (lf 972878680487870520) (lf 3825606697)) (node (lf 5973286981) (lf 9298122879135705120814) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288167) (lf 1035951067114553440) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11745222795) (lf 3227993) (lf 693635710636474388) (lf 11745222795)) (node (lf 97318524510351) (lf 139646903238768) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448463) (lf 7896044233139708969014) (lf 14027448463) (lf 14027448463)) (node (lf 7584194605) (lf 1044959917650018318) (lf 7584194605) (lf 7584194605))) (node (node (lf 1253401) (lf 3539327) (lf 8117504223624242528278) (lf 1253401)) (node (lf 34638441930791) (lf 102262634922012) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 1008908579166224442) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 1022431475628900388) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269911) (lf 1035923580867362862) (lf 7969930276531855818784) (lf 1269911)) (node (lf 103916399665325) (lf 6863008545114027376684) (lf 103916399665325) (lf 103916399665325)) (node (lf 16980353229) (lf 8486511193479468286030) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 1022435876628267088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646725) (lf 3473719) (lf 7674737324360576057356) (lf 1646725)) (node (lf 3959808043) (lf 1035947767908483077) (lf 990899676335603774) (lf 3959808043)) (node (lf 5302231115) (lf 1144009971320356910) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243881) (lf 138546787582052) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456911) (lf 3424613) (lf 6936714443421567451156) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 927836086473162780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901283135817486237712) (lf 8486466144289054965814) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735143) (lf 1022401787874983958) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 112159246352412) (lf 6789194537325686030362) (lf 12416393365)) (node (lf 1107986675685179542) (lf 1035941170838618140) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14430036119) (lf 8265069198701746569292) (lf 14430036119) (lf 14430036119)) (node (lf 7986798679) (lf 846773493613166640) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813457) (lf 1035926879268028468) (lf 936838887815757860) (lf 15100813457)) (node (lf 12685025441) (lf 927836089292013612) (lf 12685025441) (lf 12685025441)) (node (lf 2089179) (lf 8265123247394833252438) (lf 2089179) (lf 2089179)) (node (lf 3244301) (lf 6124985642184786214924) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p41595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x250c40353af91be4eb649d883aa757242c44b53a987de34b246bc77f0ac6235c32953a7928a1ff29d2c185274704240465399821602329cbc3c9176529f653e8a7b01194e562c887f580de1fd4470538380de140c9b7d36f0fe54e0623181710c361644281937b91be4dbe49d88d0a6a301541794abf9016211649d8844957b2af455f808ca68b04040465339830e0232477c77b0a3e168c47788f9113225741d886af0f85156e383877b2671154e2a987470ab54cd620d84150aa14cce193832509114b763d292dc9137226c45188f0a6631e943c2870b0f8d25263d3933492471e8c99843bd924632541de8cb9268a33649cc8cc1272e2ce246ad37b0f8d1af64a088d4877b248c64a935119b6179466083bd26de33621dec923192a1b0435e83dd077a16b44a4491f8df613bc35b891f099d233647c88cca59304340464ca18f42062c2df92c89247334c4918cb92666248c2ff8cb892474d1466c86ed19424e0c4914c3f9146226a491d34519b21bb465084830dde2f6413e8ccb0c6e334c3d086d7187e336c37c87d30d6e3304491892d11da168428f9380987f4d1466c86ed1942120c3778bd904fa332c31b8cd30f421b5c61f86b7124624b447693950b4130fe35e86f70dfa333c61f878525b94e8618182eaa73f21fc485c92d12154d169a28cdb19a61f642f98cc0a67b1adc99e8896a73b4b4c4a3539b8a3e16829ccd35119b617ac659851f0bde32b4242879f0dae1bb43778ca119a62f642778b390b7e02bc99753978b761e7c9a88cdb0dae1bb43778ca119a62f6424184f7015e4cbc9cac51f0c0a32ca9a1c63926854e4e36587550b654e4621b8652a5a3171437580af25a14d5e3d49356a71f0c7c99d538d88ea02329c5c48b0a4a174c2d9482b928620aa9c4c83d270f1fd403753859076222649d8888a70716fc59c53818bda32ca48fc91f1296231a9bfc8e3111b23dc446537d8cc21a723f6c7ed10b14dee3a783b8a6f3176c9bbc3dd12914d6e49186b692931ea43dd87b90d824d6a3f3c7e712914dd618f8868a6e71ea414683bca6e30a3436a48e792aa239a961c7a925854dbe3ec8cd2a6db1dac2aa536b8f520c7c1dc53698f520c7c1dd45278a4e14a401c53678f520f029b2c78f02b60e0232bc6390cad4d8e31f8643048d24763f6891d0d6d4d863d786b7128e255448e535f8f520ef29aec7a90f6e4d6e3a483b8a6a34d4466947e98fd223ba474c94b11d1122624684890071145e28b88e8a6b319cc32a5357863e0f029aac6410c8600e2461c92d11854aee2ee92baa6a71b7c277847f015e127a9a8c7a90f961f4c66c8cc107ba4d441dc87490bb61ee29a8c7a90d82176c3dd53078de24c1a9a7c7a90ed60f743db534d841a0c7c12648698f1e056c1bd47eb8fd621a2431c86326972504484534984fe0b6a9a3c27b05f20b6a9a2c7cb19a54aae95586b6a68710dc32b48d7921624b446b495b8f86256c16d53418b4a4cfe35b88ed267b24b4491533b8d921b141dc53398f3e09fc1f9818b259b4b343e153338bce4ccc66d533784fe0c541da53358ed617543da53338fa63302998c5db0ed61ed2997c5a1093e239c4aa88bea65b239c4aa894690cb24b4432495b90ca24b44ad532b848a1c3c124532980b2091438792e4a64f0e44037888b0feb24a43fa465b882a112a171c0590cb60b8c123435b808e0994102822686a30d443a4835a817b010c15d80bca64b20540cac9451071064e0ca800f03254c8e07781eca643047c08e875aa63f0c641dc531d862e0dea98dc045062e0c8c0a052a58f1a4a9298cc5690ade1d6a98bc04502fe023297cc66108de4be298ac20504494c4e138869ca6231dbc1aa530f80b610642438448a61b099c13282c6a6134c248ed845d23c54c2e7a284571e8d4c26232846123b14c1e3d482870da94c160c3847b26014c0e38684870da90b0602182c1096a030297cc05925f14c0602c826901194bfe08d8140a5fb097c1c552fb823605fc0a052f9849200dc22645798afa15e43ad52f789ae146297ac05b08de0232979c7230e4e478a978c04325d94bbe31f87a50f0a1d6a976c11b06920502975d2e9017e1bc416352e9808602f2421c94510854b9613292e4a5cf10041fe9234a5cb01641028248a5c70164133824a9167250c45952e18f364b7c2d283af11ce1cc43f689470f5d4b7e3cd889111321fb43f4894711de168c2d2872f0d4e1eba96ec7130f8d07363d08483031607343f6889111ce4b261d9873d0b4d073641988bf2592073296dc47901194b6696b87af128e1fb4448892f075a1acc39f52d78d461aa439f83ad1266250444a52d583424b3a969c9551121145e3f389568a2314440428516a5a313b423f849ea59f1ea414383db07794ade37592b6a59b4ae41d852b18c6e1da437292b0a5971ea41ee87b70d820ee2964c61f093d4b1e3d186ef0ed60fa43db52c586320d62961c3bb077a1d2436087bca583208c49d880aa57f1e3c3ad52bd8f461bb424587bd0e8e16ca95dc6ed0f754ace9598e84a573255c449c94b11254ade05782a8a56b0c4c1d652b38fa23a22958c2150c994abe4038943119d4ab635b89572557252c48f52a9862a0eca953c31f064a09224a9c95512a54a9631f870f048619ba951c41908a14a8623f8437099d1a6613f827d17991a5e34b808b0d31) (ReplayFast.packedGroup 6 0x506e1838305011924be2db8483125d506637685d70f6925062768940a82f1e1c96e54158ed61ee2a09c8cb11d94ffe37687b6a7df1bb43dd53e98ada166a9d1c76b27454f5e4498938a74714449cdc6ed0bbe1ed29c8c51f0b7a4e0624185a0a6c31e6c13f83cf26c14d6e136822aa68f1ae43e35337890a1682997c30b06120232180c7f110e60c02976c0fd01194bae37087aea5b309d434f48c991921af42b152d784f6246a954c41508994a8638887c6839b16fc0e650e980764f5a48fc47f123d256e3ce895a99431e7c99749618f364b6246bc63911ad25562418ca091df1e84477494b80864baa352c6a525ad251607b938092871dfc9c848d58f4a23524a0c701254124fe0de93fe87831ea41e0493b83764fa249cc7a121d11ff602787fc926f09cc9d149358f3a4fba497c79f273524b637e934692530fbc99b491782fe4bb21d8c7a10761192631b8648826700f409946538c72194a10cc03f0431086e01f821a842f00fc10b4429808210a2212c0410849108e0208422884f010421340b5807602d205bc03b016d02c601d80b0816700ec05940b9807602e20a4c04f0291051e0278146829b013c0a6414b809e052a0a2c04f028904de01e8136819b013406640d1809a034206ac04d01a9034e02680d2846b014411a423780a208da119c051046508ee028823a827300f409c442b808210aa10ec03f043908e60288238826b00f409a49158f424aa221dc053087510f6029843c8873014c21c443f80a610fa32ac6390ca923f64a588fc914b2554452401b9252006a456c9291159214e4948852908f24a442348019252200247cc929122d21c64948870901b24a440648b9925222e245bc93b122922ae49d88aa90a324ec42848239276208a40bc93b102d228e49d88b69107228c441487b914621ea430c8a310c1236647c88d8918b23e4462491b925a4d6a209c941082523fe4a0893e90ef250443b48f5928223fa450c8a111e922c645088b09233228448d48e591422392469c8a111a522f645088bc91ef23dc48c489f91ee227a439c8f710e5215647b8854909323dc424492791ee25823f0c9450fc122a64a288a8905b251441647df92861f7a44ec943113921364a1884c8e7f24e439f4925926e1cfa490c9350e7d2296497873e8d6f249c35b47f9924a1ada3fbc9210d6d104e452841280df1fe403747f18fee01ba3f7c7f100dd1f8e3f7806e80371f8c00d47e58fca006a3f0c7e100354b361f987070f3a062c13f92cca6b31bdc31c9358875b1e841d643b58f420ed21d7c7a1075d0ece3d083b28f5f1e6c3d747c38f3a1f0a2d2c79f0b4916a63cf85a88b431e7c2d045a38f3e168a2d3c79f0b4d192e31b864a8c9b18dc326441980b610629a6c05926990b8e13382e2a6530994994532b80b24caa05ec1050179196e02d865aa5771e8c95d531f8f524c7a98ac26526294bee02292faa5f309ac97c52ff808a4bfa160c10705814bc60bf92f0848b0164122424780b2091a124c0590491093602c824c889b016c226445180b61142225c05b0895112602d8448889f016c22752a380b64a8a3e3c7a50f8d092e02c824a844b011c11252a780b24a9a2d9c7a70b654af62eb92bc8f731e8c3dc40c38086030a05fc043017d083e321820e883b190420e4141808a0502071c05501c519be31f866e82bb015c0ae40c180860302062c043018919b631f866c8cd718fc33546698c7e19a2333c63f0ccd088e02382228457011c1154227808e089a114c047045110c6024843087731ea41dc43bb8f520eea1dfc7a9077d1ef63d187bc8f771e8c3dd47b78f461eda3dac7a30f694e2e3d3938aa39f011c8e753938f4e4e4a9b1c05926c51f7e3ef801aa8232344281540f8e461c9c94340a381461b52a06c75b0256502a93ac6cd05260a443ad852b8a5614b401c51c7a4ea471c30c91c8a4eb187c30e9274a8171b3436580a926a95026906922b06c6453a269c035005a123a20cc4d30832112aa03c6e5042a0a92a02c31f26c9500e2918556a80341ec89181b923a94ffe0d281b9205d4ff687b908b099643d28e7c0750052089a88fd03d21e2071c8ea508da11a4484265911ea13f473c84f84cb23a14fee02b805907014fe61f983ef14394fd631c87030f024fd29fbc1fd08154fd61188654912305ac99347ed8fda22429f9c86305b54fc643c885d925a217295ac1ad1e35459e8b490eb035a40da874c27f256940d68b39035035a43a29f7c51f0b45232e49688caa7db449483e81b923ad4fae9f4903b035a45b29f4c1a50372409a9f3c3290eb54f963d0827f07de0eb29f1c337120324044968878a7c30a949efc8ff1282216a9eec865112d24ce4a0851d12654f6e10a8f56a7b309447bd53bba77601ba1e0c2df07814f5e03793bb01714f5614682f2921324244a088c8900f24b448040cf809a250c40380cea7a7013406747f392761fcc03753d191a607bc450883ea6df4dbc03753cf91fe25044a653cd82f202329e5c8db103f250c40f53c9921623b29d1c183274524c64a589310e7d4f1e265855f14bd4f160f793ada75a208a9e1c8dd102b251440a53c1a75e07da9dfcbdd07922fc29dec45f0b214eee9d387f0a77320ec0fb47fd8226051a0cac1950ff921f64a0887ca76f1da49dac941126724cc39f48df9276237a9d9c8372763)) (q (ReplayFast.packedGroup 6 0x2c469d3886c95eb1dac5919447283a2c5c36e8b252bb20f0c49186ef15ea2c7c34183dd162a09f41f38b1106260854325890510c221ec152833705ea4fde1c193f6abcb247442c55e392362482af0c8c51205577e138822a914b0c4445255dd87ce1ee2aedc8cb099d576658f87611649235e21b88d6abaf1e943c495d5862e1d6aae9c27d0759574637694beab9f09f457a55cd8f1a1d6aae5c20504895726291859aab8f23f449e55c5859e0b2c10f8289007152ce3d494b2a5674acc72f55c3836a5502ae0c2d9046553fe1998216a61f1134224930f29fd56fe0ae95bd824a048c3ad55bb917a2042adcc0ed01661ffc45184cb087156de38782eaab6b044c09b44c78d721b1c26044bf898e1afc25f44bb897612a436a53d181ee4f4427e55b3864a0a441df55b1826656be1c5888d103555ee22a8411026a55ec21155ad909222baad5c651046956a607b93b8ab4f05e4134836d073d56961b28651046d568e40f8144ab4300ec07987e2895b12b421845738cba15cc226559f81de00ec02781130fde2054acc559d8d821b4c261559b837202e2accc1b90269565e08a81a502695656036806900ca4f069e0858aab2701b403484cb0872052cac8c8bd1051563e208842290e704b42ab42fd8fe221cc17e558d884622c4402558b8d3e5626043859aab0f043428d55858102166aac1c145002a08caac0c7410e9a1552abfc6b90d8e130aabed3a7016d55ee458881caaf306142cd4e1f8ce6387aabbc08b01061462067c095019d55d622d87f2aae71e3438782430cd112d63b687bc894b129425a86d486ff096c01f804f02ca4e1a1bbc37f0e9e0ddaab8c27729a555be0b681130abe0522ab6c5350a861d6aab5c161022604d4ab193d2aad30bcc1865567824e02641db81a2aacb0c8c18e839eaac7205c4055561824e1d6aaafc113026955761048226aab70d0c0a0434f84e200cc990834f044d5566099800f0161555e041869aaaab197434e5553873e55461b8836b0eb5200e4248802aa9f53bc09a554d822a06b409a554b89ae15fc22455478666551aaa4c099017d551e035806d043604e4aa2c8491035550e1b18203046d550604893d301664e9c404553f826654040a3553d81220342a9dc7570e960df2a9cc09b2a6f041c05f553584da089aa99c26f044954c62de85c116d154be0b19521022e54b64058823028d4e36024938c802f4e1c0378825117a052400b8438aa571ddc2c48562aa531dbc2938556aa4f4f3c3245525822e0512a91c0eb01d246e2a90c09527a5547e07b80ed2139493e231845d249d54761298238aa37118c7f155199fb23ddc3288fe6aa2f058ca4455158fe223dc34a5513825600e2954c469255154461018216aa1f0adc112550d9dfa0cd47b2550b8866159aa84c7a9063e4afaa83c28d26ad4bb697682eeaa0b040c06255038266540640a8820a9ff1c3436a54fd84224adaa7dc7070f8553e643b8338a9ef13b46c654f584ba4e1aa79c28d25ba1d3c9b354e1863e5384a7154f187764d7c3a786c90f8d53be4008818a9db0a349b354eb997e395c10a8c1aa9d31bbc1f187b6a9cf090c1c054e59a7a13b469954e38f121f1aa70c6c926cd537e37787b6a9bb0c7c3ad54db8ede1d6aa6cc6ef29af0fa43db495b8e0e256aa6ac2110c95111e386878b088e199aa69c47b0d41534610a87690c95533e18893b4a99b1ad41da54cb872a532618b9310a98f0f2449c54a7872a529aa62c395080d518e1ed9462a9871db43db533b8ed61eda46ac3dd267623543db54c18f124b72a5fc76d07ce1edaa5ec321048d52ee35483b2a9730a0c17754b78a461d6aa5ac215066d52ce18c9275263d52c6242870909a152be1db875aa90b0f3c0c59484a9231f24a4854ad879e2f02a4dc7670dd2526aa55c097007152a63c087791d09529e1ec8406a94b0c0c20454418ece5102a51c6e907ae0a92a12c6e7284952863c087831c39527e3c58668a93b1e0411893f5273f4e7c1b3549b87a61ebaa4cc6390f024ed2a4bc319077552563e687d71d25524ea4987d70f9239aaa49ce9329231f3473352d78e124b5aa47c6751c890a4e149935ea91b0a34a2d548b914a251a9c4d38903d952263f9880aa907520c6ae5487862a0ebaa42d2df075d520e3eb8d6ea903520466a83c71ae152061ea83cf19251cfe43d873e91ab1ae436088d4a6771d043a4933b0f8d51e6a3c8ba4a8ff1c4c14688d4a8fb51f41ea83d1186151f666a83d717ad51ee1189218a8f32efc3eb8bbca8ef11ec34f5475810a10c2a39c5230aa94cb699685a4a8e310b42a8546f8102146aa36c31906a951ae13e8313076551a613e83b0a8cf1564a32c18508e6166aa31c28707715186143945aa8bf0a441498526a8bb026c974545b87b24c7aa2cc8a311a1515e0178328a8ab14942a854538e1e199aa28c2090445513e08082eea89b1054224541d8bba5072a25c70b0f0a11b423d8666a893148c2a840d9851e036417754478bb61ee2a22c26b0489510e1e187b6a8830f543d7543fa67e24baa1ec423116201baa1dc5d50f7150e63f48924a86f09dc34f543592a21ebaa19c2ef05e20a2c12454318ac61af4475542f82fe0502a16c28d077150aea1285a4a8534c840a054278fe221cc17f5425a65a1ebaa11c7e1101150860a4941f903e1f8aa0ec6ed0f69) (q (ReplayFast.packedGroup 6 0x4bd2ba2c4770c66166aba1c0532ae95d0600f802701195cfe00e802501190d2e1a5833d0eb555669d39558ae7b020404295c8ae77013c9c4573988ee042c2894417882e10c2b9bc931120e195ab9ac47709ae15b42245733801e02cab98c053082250f2b97c33d044d5cb63868668ae570d1ca17559782d2565ab94c1290a4a068ab93c34725f55c9604d809d0da95c8e01e81f7107220ec40a87f3001604d29bfc59126fe0e4a2e6c7ad0b995c8616c80ccabf70994afd571f89964f4ab65c03d2d955c7601e816d08c65b2a9cbcb5b272e2ccab8dc4110ca210eab8cc5db28295c5e07d92e889c3010c081808c89ab135427086d4ae2b22a445a42df85be0b9436a571388a60214453958f092202fab88c55f028d5c3e03180650f2a0e449bf93bc900702dc4019510ae1b04541998132ada70a6c05a42ab84aa5b4a151c2a30d520aaab85c4750d414ebe9d7858aae131fc4446838aae0f014422d86510fe25c1642a8236a9eb00fc0b3804f08ce53d2b81c25b06c20e2ab80c4e508915bfe128820304355bf6a808134adf722e49c38007087158ae07a962a8143028416f80e2adf306f4b7bc1ef264a04d2b7ac46909ca513296dc10d25b55bce1708247005e038ab78c04108be4e1ab77c095019924ee49d8ff903524012a6bc6ef0e8a535ab62d6c5037e06a475156ed8abe3c62b75c64b11fa241a986d30d2dd30dec124559b81de566ab73c09f26a958b6b168ba0adcb3cbc30d8f2cac275a8cb0956e380ae0164a9d56e1ad663d4c7ca83351dd95b7e0748ed8adbb1d543a2841f0aad32a63288ca8adb70584b6cc11302895b5e3a5875707024fec0aa940aadab1d2c3ab81d707015b4e1af838aad5f19cc6da4ccb8c7e331c665867b19915aaeb558fd508ba3f8a9ecd6af27b23d92b68c3352a215b3e0b881691df15b361b68248ad974e1cb64c81902695b1eb408efcad8b3c9c0d38eb0ad87011c02182ccad731b343ab86430e8a0b2c16396152d715b0607796bf812602c2a9ac6432a695af607c80eb1db15aee2ef8430ad730d5411356b786c20d8c7b74e1f8c7e388c70f8e16ad6b076c1795689ad12333ab59d6b31de20cbc77356b386620ccc7ab56b1896602fab57c25d04ae3d3ab56c041007e3d6ab55c46508c23f3ab54d6a9037606a477156a99de2069479356a781de03dc75c567facfe2e9aaacc8152ab15a965b6867516d55a5eb4b8eb103723bc2b4bc1bb2d2d5a8e0128071017d5a86b228f32ad3f0d24b0f569d9fc6186c7f3569b80a201347655699812e038ab4bc1bf1d390bf639282fc9ecf3d9c7c882531ef53d9e13082571ecd25d62368974ad2b3be430d8ef6ad273d0c0d28f28ad233d1c0d28f2cad1f246c44b83b2ad1b0b5476f568b8e4a3e3ab22c63f2c89597e0b181691e2a5a0477c53cb828e4f2c2c55645ac8a597c5d6c67b0d062eb2b44c67319a55a1e4708590ad0b4bfc0399614ad0305d4b405683a76203320cac19503dd5a0608c8140ac3f190cb0f567f8c7e2e8c33a8ba0acfb3e843cb8fe4acf759e472a86831cbd59e633a867b1cad59de01680beaceb3c8c78e83331dc559ce26d844aace3191c7a1566f82c6051ab36c8ad104959ae029804f1e2159a605f802d0281599e30e8f4caccb1d2c3aa863f0c82161426b844aacc35984b31c7910f263e7ab30cfa30f2a3f9ab2fc63f176e19d45d7565dacba186c30a8fe4acbb3f843088fdeaca325c4b28565b8c8659661388226acab59547a156578a3e168ab2ac61f1f9d594e30f8fe2aca33d1c30c8f4892eb18fc320856d08990bf616a82fc92e3187430f8fde92df25c44ba808c92db25b44b7808cac9f12acb26c4710861592e1b18f00ac2b0114b0a56498e961d5c1bd56479eca3bf41998fa2ac8b18fcb21cbb1177a19cc5dc56418c0e181423b95850a3158fe03788b1085558f631f8b37166a19cc599563b820e12bc28d563991260ebab1bc63f00ee01d434d56359fd23d340d581bd2c2e3ccc77e807325fd58ceb198ebd03723beab19c1bd03823a72b18cf530c8e3e62b17d62f1e963af40dc81a71df657c4798562fac5e3a940d581bd1d4657c474e562f838206d40e38f1b2be23b92b16cba30ce62e92b0bcfe90356585ab15c7f32bfd58a67f187271f21589e0c3808d04e609bc1645625820e144ab11c84d0fc558860cf819b26a9587e1378226ac3b05a412b959eac373cec79a83331dc958661338246ac2f3ccc7f481bd03823bf475f96158236584e04c9354ac2318fc04480870d35583e3a287b4ac1b12142d2560b88f2582608685188b0711bc2c156078fea162ab02c6b90d820bbab01c8b911c14df60bd857502b9160e135937c8af715ec2c1875aac0320e440a8132abff20ec0fa55fd84d20922afdc20504454e6e3b5939aabf3041497450a9a1520b5c16c920ca15342a416981e1216542a60f090a8aa57147ca9555f7844e0d6c1388668abeb0c94a22c291077145e633794450ccd314627b84f318a143fe8bc904b035a43faaf9c6f1059957c60c092feabdf09bc11555ed8c7e1e2ca1254db8aae12dc2aa54c387c2530aa12c52329b54e469c885bd2849250e31c8942abd71c8426753b98fe64ee2af4c5df0f75579e04c935eabb306841dd55c787ba4daa981c63f260553763d494dca88f0f941a94b17848e0de258ad5c70c95) (ReplayFast.packedGroup 6 0x13821a7c08508a611bc23c847b08ea48e491d923d246e05b41a7914f02425554bc19180869f11ec91e816d08de48e422981112f4e0d3aaaac03d069600b40909181035a416c0eb80bf21661244bde414fa20e00f41a5802d004e59b48a78121230255940a791b702ee5dccaaa81ad0362416c91f84e10206075c05f84b32f2611bc8598491247648dc91c97bd81da5cc2aaad1072cda453cbb997b9029e46dc0bb9565069604440168027003e5554b65923701ca023497a8479247248ecabd80f309225dd2bb9cf811f0605b40b5923d24565dccbddc5772f315ee6019803500a60144bdd9239241a0564237866108995556b36914f029e46dc0bb9565220e0d2c08880271f023e0caaa938d24720394bdbc0532d95053eb36914f004e007cbdb97b9247611e40a7808caf77014c02892392f424832bdcd66d229e04848c0910701ee5eec91e817b08f65ee2bddc0f7034a05a408897baaf6f441cb36914f024246040d281692aca0444042808101ca5edc91d97b9247a5eee30d96f6af73441cb36914f024246040d281692aca0d2c08897492d96166c029857524715ede0728121230206940b4834b02220404859804d2d9555967c08f832aca5eda286c4490a1a166ab36cf811f0659b4bdbd55524715ed60c2810b2e815ece0c291b7030e5ec608881432cde05142ae835d25f25022bd7c08109c2042c82d8495247512962528514aa5300b4013801f006654a2aaac46f005a009c00f80330a4e089c18e876f2aaa1d6ab36d1072cda4ebc91e57ad81e648ea9d7c16100664ebcbd5c11110265e9e40f9710acdb00ccb368226af3f009c00f80e5011a061c915977986c248d2ab2c45908aa48f4ab29236ae270524ac8843cacdb0c7423d8f830ede0d54bd69798aacb11ec0198f811f06089c18e956d26225594ac9c78d0d394ebeac995b4869f0584027834b005a11e423a923b246e5684b89905a869700cc1279779229e0d2c915825b04c647b492093af08de11ec23a9239247a48dc1a791072f3e564e1958226869f5de48a7834b2456098c92093af08de48e423d923d0abe11d491b841108f248ec12d91ed04aa48340348065049e04440198f811f060d3c32f824906ba052440f9593106e42cc0ed91b70c3607d29d7c34b2456098c920825b23da0954906824f1f023e0c9d7834f0cbe1a72ab7c4112ade59b421355cd830a13829d7c34b275e0c7498853af80660d2c915825b23da093c11345298066091412383232b990d2e9d7924104ba47b4019824f044e093c2948033275e490412b920d049209748f68027003e00b4293806d00d204447c08f8306560c7409e834b2bda441c33281372472204c40c88ad2f4e48f40c397490b3602142398477246e48ec208842309225d84bba57a7903e5de48a7806902225c429d7c027003e00cc01685270a52093c7c08f832f4e441c9d7923908de5e84906825123da089caaa834aaf4f04f4bd353af8a525de48a7824f2f560cacbd2923d0abe093c294806d00d20194bd2923d073e060c9d791b6af5714a4bbc914f00d2093c08881371026207cbd592372aca5c4491e556588ea3e0c0c395652f315eb6af6869caf5714a4bbc914f049e3e0cbcf923d030e5e6423d9565af4a1a74ab295ecaf3f157c03680692b6a204c40c881d116622b4472979f0b155ea60fb955910715e9e0bf839eaf4b061c1cf57a3887a5c56b8a8426af4319841245601ac0207ba9d7c61d1c334ebc0fa45498c3648ec23584d7089114ae122920c8a5314a48f68251241a09749208583247214a48f68251241a0dbc12e924106460d74bbc914f00da01a41278111005a009c00f80331f023e0c2a4847b2f32157429581490eb620942a188b9246e104421e864f0d39152691c852923da0944906836f04ba4904191835d2ef2453c0368069022200b4013801f00663e047c1923d0abe052441088251052205445488b911ca149c2c5875b0b0a1dacbcf92370a9e1524883923f026e04d410985c71c315e7e036824f082210e421e84230c9e13b434e847924755e760d697668a530d74bbc914f00d2044401a85290f1a0dbc3c7920d04ae4904bcc923d2f3648e42af814910422054bce832b069204dc883579d849e00cc113579b88de1132bccc18708f65dc6ba4859a8a53093c0198f811f0614a4bb857978f221632bcac7210a055e4e0d6905b2f23040cbc3c4b7017d5de61278f811f065e1cbbc922b06da0dc490682512ee647b2bbcd77904aa096c906835b23d95e1e1279787245605e4bbc839eaf1f009c00f847127315e36211905b2f171244bc4c103017d5e1e12780331f023e0c12a825b04c648348f692410492197cade97858ede0d6abc1c1a5236d5e0641c977f902a565abbec10325d15de61958119220e04848c081112ef25dee0ec91b6aef301a403281a50266205441c81ecaeef124424a9775817e416abb9c12500665dc61a58226aedf0924906576d895e144abb5d4c10e264cc4afe82eaaed303cc24a80b2aecf024c059574f82d25d3a9e2c163278a051abb2c27701195d8e29285b2aec3125c24a923f2ebf14f491b575d82ca098c0a28391111a209ab6cc1612dfa5b62badc0912eb3039c9e957578c3e07babaac18726015d4e40a9751907207daba7c1132df15d3604b80fb017d5d2e25780beae9307f4204574784e2)))) (q (q (ReplayFast.packedGroup 6 0xd2c0888033028a0d7426b9701247642cc07687e32762034c1688245056348341b2923481bb053c00c9241220e00f41a58111006600d429091b7056248e423682c1247603dc23280dd2aca453c02787e32762207c0a381450aba0d7422484c9069e091416880d301c242ca1a7d409030e5dc206ec01924820b0491d84650a4246dc07b82b1247211b40a79107007a0d2c01a856d089213241a7914f024205ec8c0974101ba1296859804d291254821a7c0f70696044402796ca85830ac491c846d0a42009c00f82c1020202340c384068583441c29091b7056248e4236814f004e007c85982c1011a061c20642c18582453c083905b012203a401a802d2a6e11b4088956b099211242ae82e7adfa59ba160c08108da00d42ba850c856314848db814f00324904883834b022200b4029845b118248ec23b95370562453c0bd834f2e810ac601691070a4246dc460923b2a6e11dc0a7801924820d2c0888027003e00cc7c08f830cba0394077979f01d2023482d81452166061c41388212456215440a813306560ccc8f682c104460ac426a969905a2129417390a8894b11dc252465d8a4246dc460923b005a441c32e9537837206f482d923f249f041cb5850a9a41a194411c48c186960064920814f220e00f429091b701ee5d0c41d88c1229e04848c081a52ead230602980192482116c883803d029e0d2c29091b701ee1f8c40f974310160444019814506ba19740d2918103c242cc91a84cb01a60b4412290a88cbb014c1a580192482116c0a79107007a14849c491b68b0706940f74521829e00649209107007a0d2c27f923b090248e40ea81db230242cc076809509965d0c40593d2890311b40c2856d0c52166a1a7c0e52d95053e883815f00d605a40b0816d236e453c91e81212302053c82d81ad01260d3c91b848124721044150923b09ff11dcbda448188da126a1a7c1231f023e0c239956d0aee5dc2150c4952b1a5da20a7d10702c2453c0b5922b02da48f40b491b700c601ac0af8019248200b4013803309c211b42398477247248dc91d814f2f160a8445988cf0e4213fa150c4112e3610ec906864f2d99053e26581e3216500668838027054200640b4816d236e493c91e4019854254dc1a7814f23da441c01e834b0222009c00f8019247a11ec240808d2ee2039407d81070aba42cc91d96fd0ffa453c0908575230248e404a845729125c7a240c11102f6061c8a7922b066604cc40d888d2cd900661509537069e441c1a58111003e04d44098819109a22b4290865d0922120491b845f2de2563c2119239003211bc97a85830d3a48343278235046e0b4446091b701d203dc859923b09b65a62460c1770306502232ed107069e54dc15096770a430d2c08880e5020e5c7491d4481822204d440e88e52a6e0d2c01384b7095e48fc91d971d08c603b430680e501ee42cc2c5938d236e15740bb914f0abe5bd491c42a1a20e0d3ca9b905b0542120491e816d0d420d2c088845308f25eb4b654481aa6e0d2c0888027003e11ec2a192370902453c0b081351026207c290808d2ee203942ae96cb08ba48ecbda966f236d14860b0834b030a5ecc8db923908aa567a240c47b2a6e0d2c0888027003e05ec04680e509025b2c22a9239093715d4bb8448182424604049801f08f6009c0bd808d00d605a40b591b724565ed4bd780fd2f3248ec859855d0aea48e420895b88543441c7c08f83054205840b6816b229e48f491597bb2b790a8682d82a101de039c8db841383b642ca150d05b069e0444883813510322004409881f2a6e053c8f6803d069600b4013801f006600d47bf8f811f065b2c22995392ec2161cb8e845f08b248ec91c85270aaa16d432e95bd0eb6453c093832323025e84049920d0162080c150801b0902126c46084130a42051a32ecf811f061d3c32e844d089615ec26484db229e42cc048956aaec3441c0a791ed069e416ca9c953702220d2cb658453026a205441c8813103e48f4bb992372ec214f491d923f2f6a46dc30b81f6aee7114c08880351f023e0c22a845d247248ec2b997b52b7a46dc8a797b12cde1574bcc57038922114c2108431246d54e6a9b811106965b2c22981351036223440c8801004e007c01a8f811f0602cc0498091230242cc0908129024e453c3ad9539247a15cc91c845724760404046818724560cccb36d703246954e6088834b2d96114c09a80352e3a5eac91d923909b619742255537809e5ee48a7524f88f657322a4c107096654e44a5434fa20e00f41a58111005a0d3cab2914f02c2493c8db81a5037206f48c0905b247e04a4093966d247a5dcc91c97830a92118c22f923b246e12aca9b454982c2013c01e834b022200d49c3883d104a59bc2ae854903e95e0e07280f72a9212cc91d5773809e11642af9711104a20a49c388e503d6162ab36d1b702c2013c01e834b022200b429e92372cda48e422a9773017e020407293872e9220942cd855d2cdd5dce22a849109665cc407b923aacdb3e047c180350ae614fc3ad524fa20e0d3c0a791ed249e07548c042cf895618c428d42c5858a1b04167524faaca453c0b0834b005a009c0d681b120b648fc270810325d202fc2599793030a060c14b8491247648dc915924f066656d440c8847115a085c00c8422aacb009c0909181034a06b48db905b02ee) (q (ReplayFast.packedGroup 6 0x47b4199813685cf013c1a5803502c613fc8c08129024e046c883803d05ce48ec07b80190a1942a641287fc85cf13fc8c0811b220e058c088802d2a6e0b9a27fc163009e0444b378825103e20dc85490b309fe54bc91d954b09be03bc82d81632aca07c2ab5c2030465559630580070106022c28984b30c2e48faaa5d52f2476013c0b181112cde209427f90a9216620849d3800706964f14305954b246e01049c384552472136cabb554b8c16001c041808b09be144c24884af2ece416aa97c04f02c60444b37882509fe0d2c07b93c50c36185491e923f2ebe4f0e020845d270d13fe0038083069600b401a81a5034e06ac883905b247e047408f84ff017e48dc2598041247603dc9e150a9822259bc4128163009e001c041834b005a00d407490a9034a069c0d5910720b648fc08e811f09fe02fc91b84b3008248ec9e1c019270d42a6074952f09920444b378825101a208445493a702c6013c003808301160d2c01a93c50c1642a491c84490ada48f430d96f10c2248ec91b923f0956144a854c60b012a020c04582cf2476144c24880b320b612bc91b841108aa108a460c49108451a4e013801f030211dc0464573832a02ca27fc1ab2f0e48fa209c46d0119001e0038408859f0254b8f401988a6119422b9241003248e20a7c1a7007603dc06ec1632e7500667c08f8308ba118c91b82cf2479001e00c811f023a009c01a8f811f0605f406e923b000e5d04270905b029e119422e846308ae490491b923d24720b3e2a185730eb5053e08d91810232453c07e90b3012600ec072804f06960b3c91c84cb2e3e053c405923f0fe6059c2a0923c859f046c8c08119229e00ec027834b022200d4240923d02ce1f8c9d8881f2a42051c264855d0891053e24b95c2800f053c003923d08f64904167879324550b3e0a78007247a11ec92080dd247600640be811f023a3e047c1813d2e9215042a3839f247e1d6c3c687890e42184c160d6792565053e003923d08e648dc236923908f64904229808501ba48ec00c8119229e047c08e81111f023e0c160835d2eba48ac0a786510a8e48341b7875a8583001c91e8473246e11b491c847b2482114c04280dd247600cc167814f88220d2c01697770e421a4c48988a90845001e22980dd2476006408c914f009e046c8c0834b022200cc01a8167000e48e423492370082053c2ae834f0fc64ec440f814506ba076c85992352dde0b4412280952e4248320a7c0410232453c0b3804f069604440a3882508264e1a003c0190232453c0b380dd247604440a780072f4e04648a7816708a60b020a7c01901ba48ec27f923708ea490408c914f0abe059c2298085009e0d2c016814f11b6568482d9787247e183485444ff8232453c0b3845302225e9c0208119229e059c160c04f0696104c3f140dd803205f408c914f004e007c27f810b2f1e48f4046923702ce114c23c846b248248e42af8411029e229c06e414f803204648a78111006622cc40f843d02920d7416740dd803200cc213864723da04f41134019869604440168027003e441c01e80192482053c06e923d08ce0b0409091812786552c0bb88c12476042cbc7808d246e11ac91c80532e625b2c24881ad2ee92306aa593c3058204848c080192482037491e8467029e441c01e834b022200b4019956b2aca06b40d8808520b648fcbc481d72f0e12448599237009a4e1c3f788191152230409b556b8582552c0bb93c30032490406e923d08ce053c883834b022200b4013801f2d9604d4029804d0012003440c92392166200445680fd011a11a491b97692f19552e9e182c10242460400c924101ba48f4233814f220e0d2c8db81a52a9648ec30d9722aa97441c1608121230246dc0d293c30582006492080dd247a119c0a791070696044401a96cb00a648e4a9cc46b2a9552263c88590a7870b049d7c1e3216622f6074977a8cbb15fc1a742c18032490406e923d08ce053c883834b022200d48a7804f05825b2c32e855d0abe48e41a7c34f08d6522491d465d88ce1e44295c13527861632290c8bd00dd0b3e32786512edd0b068a7804f0032490406e923d08ce053c883803d0696044401982c12472157c32e91b70a4248dc16780e5020603f408597430fc6416c859923b101622cc40f84cb2a7a10fc0a482d10ca20d74295452181ba48f42af80192482119c0a7910708224ebc8f68647084e22a446e9796859f441c0168521247611c4ba5905b038e0b3c91f45218032490406e923d029e441c233834b0a4142a63c8858e8cbb490491e84670cb90b068a7802d058202142358469247648dcbbb90a9291303dc20991b6a153037491e9107009e00649208467029e00f41a58033270e1fbc40c88a92b6a2306215832b0c8e089c8f64521809e00f429088c1236d148607b85209183013c01e84130a1b1f8c40f87fc882703b420942c1a29e013c00c924101ba48f4233814f220e00f41a58027003e0b042ae865d236e14340a787fd220d197601e834b005a06940dc81bd2a6e460482d923f24765e0c290c61b2c0d14364128829270e2394072850d01190b068a782c1006a013c00c924101ba48f4233814f220e00f41a58825069e4e1a286c183245613563cb858c869f112426b9701247603b485942c1806a1124264914f009e006492080dd247a119c0a79107007a) (ReplayFast.packedGroup 6 0x55be22c956e8b07058c2c1559f82c6567ab7ec27728ed562e23d958aa90b1704a425181862a4602a97c1672a5d48fe233923ea47305ac91c523588e248d2859c0572165416e1ca905aade705acb8642cf81da0b3ab69c0f12da55bc6076971eadb31184b8d56d182ce5c42b66c2512da1597e0b8965eac27010cb0956c181fe5bcaaccc1692b3155060739540ab57095cad554ff84b653faa98c5b92a6152961ed94a4a92b1f64a4a54918f965242aaac17b2aa94e662379398895b11e425644d988de1362b58c1852e890d2e246834aaa5304f4a94569984de5cbab41c2772f4959b623a8430ac0709acbd055e98c665ce2a88c2512a21572e0d396c092871c044a1553d81ce54f2a87c26d2a1d548e0769522aa3f03e4a8f47fd82c21ff2494c7a11251245e0228916ab8703ac17f968310d556f604b9716ab730994ae540a181fe0282adac0fb2d3156b637695e8a89b11a4a26441988d61062994c2052651196e234865aa62b011c98a518184fa0fc41d6431d863a4602ad2c89b0765563628b87c2ab0b1e3433755659a4a35c41f78c7ca67309cc99c556184da088aaaac57702b9552e23180f90fc54ef608380c48857118432380bf25d2124414b842b2b5a4f0a34ac45f0e42186434a93bd2a6f23e4470453b8a76153c3ad552f8abe045c0a4548bac06162aa23c78b0cd9005e00b96fb000620940a45409809e059c3f953c384ae191c9d7c2030431028e07f80e30142028a9ccc66108954b9e38a84e6a5b706c409a52af84c649060b987f2a47f05cc3cb8590801b010445587f3001a108a91ec105069d48ee95784fca4730ccc09c5237820e12ccaa448f3900223ca91ac049020e12bc046922b805610c2906c2712e15030608380c08cb309d496d40a5814e029436a44d98cb2136422551ed8216146a8dbc1072e95460618d8038a29f09d435051078202144a859c17727311ad635a86af1196242c26787210ca5416e18b94469f075104188948a996711ac225465d8aa615443b792fe85e30214ac242e985e21b24174458f8f9e39a2173c2e70979152618f94628a570c7ca1644ff872a4c72252c3c7075d126e081834f81324ba21a5c0bb05130a2405442e78de24ba425f42b183aa16ca091c1132db1047e0b0955e803323842c7400782461574003808b010e0d3c08f8459003248e208fc2b1023e453c08c910706960444173923900a6126c9d796ca8937047c8a78119220e04848c081a52ef50b9e091855d0562047c8a78119220e00f40909181000e022c1a580350892132417384a5006a001c04581230aba5c02173c035023e19748a741238562047c8a78119220e001c08884ff24720064091924104e209dc2a491ed245648f41998137103a23943ca858c82470b9c91b849b024648f427f923900320ac408f914f0232441c01e80070696044401a81350a5620643cb922b04d24834028865d270d126e08f914f0232441c0909181000e020c01681b1035a48fcbc3905a85cf047c8a781570246047c8a78119083e19c427f9239024a001c045803509360b9c3a085568937048c91e811f229e0464883800704d2099491591ed06a21e5c1998cb2824713fc2a492388033047c8a78007010e022c00c924108ce126c91e4019806a047c8a781250246006491d80670562046488381212302001c041834b022200b4135827104ee48348f6922b0666152491e81371032200442395112dfe0a5cb81979d08be416c91b80c1895e03022a4c11f229e001c043808b093513fe08f914f000e021c0458f811f0613fc22c8455247a48dc2a197710aee56f227fc2b1023e453c08c9107024246040038083005a13fc9068265216606940d881ad236e48fc82d97930a9248dcaaa923aa167047c8a78119220e00f41a580530562001c27f920d04ca47b4134922b02424604b868819275e4e1a854c675072522f614b822889ff13fc859811f03c6453a27fc11f229e22f408f914f0242460404a805305620464883803d06961fcc405972124690ac608f914f0232441c0038087011605b491e81572ee1047e00380870116047c2ae82b102ce0d3a158c11f0aba001c045808705620d3ebb8923c85cf1124b96844c825304a4ab042b1823e1574027800701160d2c08880350abe48e4224834f09ae48ec23182e72302046c883803d270e20940a284ff04d20ac2286c497038e0536048814c89ff48ac08f855f247200d4003808b0aba112426b923b08c60d2c027834f05ce460408d9107007a4e1c41281112ef20512173c11f0abe48e401a80070116157422484d72476118cb8090b309920d3c027814306960444a90880b10461fcc0a2803f23da09bc1329408823f047c202414d81ce02ca08fc2e7236e4b9c0038269241a09bc8f6820304ee490408f808b069600d41b2814d104e215411b95a52b82193c91c967321650536088814c823f0b9c8db8007022248ec08f806b02c205940b39107245648f4134920d09fe4b9c1b2814c89ff001c13b924104de47b4041802d104222a42a292370c8e5ddc215411f809e001c041834b022200b401a84ff220e047408f80190a1a051c4128829103e4f0c47295a1246e416cbc3923f0a8a48f4306858a89ff00f4027800706960444854850d0ffa4e1c4108465102a4904138827709fd143607690b305ce076c8db44ffa456))) (q (ReplayFast.packedGroup 6 0x2efc3e487cf1bea179c7258bf5309558e633d894297eb255c0c596388a3b1f3c1f3851d0ec21d8c664451d87d21f3c3e883c3309e14747198c1b174a46049cd889930ae368a28ecbf50a3a0f9c3e783c307e20c54c2883872736176c3b589230dae60146078b090a3e062c60283af0b2622542aa88772fad60163e783f12302601444c8e3d175e36b4c2bc7e930ab062c2df84830b49614659b8bd7196e4e6c0c59181193e22642df84832f571fa42d24bf58ef20f0c18a83f10d4a0f9c3e79851273661546078b0917ea062cbd558558f9e0fc48c09805113238f45d78dad0fd2614e0c59782b0a32cdc65b939b0316327cbd5d7ab2f0716fcbc1584f87d21f3c3e883c3062a0f9c2f38c1b197e4604c26ce572e2f08543729716a90f1f3c7254c1387e2521c8c0818b1825612e38287c2b0930e841f64c598e0e3162c23d74d05d961160418081073d0ae63649178855b0ab415c86d4854f1fb41535843a0da0a6c8fd4c598e0a3162ba4c3032e915dde1c19776b08305d40ae574b84fe0f2c05782f9075a1fb4ba5583f84fe4e72c1ec7cf18dd60ee3e58e32a73b0eb49ce87aeaeef08b41b3466faeee19bac1cc6b92afe13142388518b06f09cc98b583581020c322c7d8230b1e39c2c19c05700aa0792a7cd4f9129960c63779328b05f0f2c8c0532986064ca2c16c6750dca6032c15c231112a21f41b341f3873e102a0f8c1f100c607caba2c7012e89607ec0f8d60b05319ec49493ab27e9609e174826b2865609623c8512b0471f54a49582184fe5ff2c0fc7c91ac51aae35587c2b03b181c6f2579d8f4209f423f979cb03708c432a54c38f9e357298fc3e1263e1b04a6158198dca1fe2c0bc0a5034560565d298138f9e2eaabcfc3cb04fa1b7cbcf58118db20be4a6893dfa7be501abe8c78d2fa15e2604c9788b01f0bd41c1840ab01b0854a68890106752f561e383cb17a9602e37787bab0131b7c36e8bf2b00f1b4c177580586260f14ae982152e2d600e98a8376b0030ecc47dd2d311f55ffe18b839506f15ff6384847f12395f2624297c8a75b4eb40a557fb88fe4aaabdec6392f795fe633a94d0afef1e241ec84ff03be4da2bfac27f076539563418e54ab6f0a0c18195b6afe713bc93b57f18db2246ab60c2672d815fbe133830cafdb1d14bf4d31506a53276bf48c9caf770c84bdd57eb8eda1bbc1f587b6afd332fc2778ca6813b030cb9c809d0b655f9e023804506b14fbe2eb93eeafcb1f3c5d257e3834253b2297d3930a5e16cabf0c265048d145e28b9336af7f121496b40b58122039c05a53718f4a1c4c9b845318e8a1eda297c52f0a625efc36a57df890e1302a81c11302c2540abd9c0a52f655f760e2901eafb7308c33a8c28914b1de44525601834a5802becc48b09855f5e0968338afab18e43808485123514b60ac852d02554d5e3a5831f26ae06749fd819926a949d63c79274afa75c94061579faf3e0ecabe8c70d0ccd5f3e9dd814caf9b1d1c2d957cb835a4112be4c709123533d637d8cf4af8f016402d866e90a708cc4298824af8b08c449657c3831209e49b346558dee19ec3ba8654af834ecc0f74573812603bc0d38572aa07540c0a25601822a05a4b0048d98efe18e4242843711b21fe29f3c035006e4f9abdfc28f051600e2bdec70112395eee1918038af7302640d15737aae65cdc95257b581ee4f12bd9c12903455ec647385a6a6530a0cbb7976126520b1abd7c8f50fed5eb638587850cd15eae3d088eb11e24ed461f86b3076956a63f995a8af4f011c02182c4af43141c24384c2af3f1cec48d54cf8ef2533a884c0af0dd60a9a82ed109230606b482e511ba23641cc0dc91caaf3b1bac48d5799838a071c8e543df850e0c641ef83beaf2f12142d457939d225e3e73d86751d0d5e363418e8aa30f44348c381ad20c9129e25384b90da9462e8c591c3034e41aabc5c1bb037e4042bc1c4830b4d5deeb9280bea80304140624d0b8d721b1c25e4c6b9a1614ac6355169aef65e0c0de9783036245a288fd401223e06f40e09006af0743640d590eaaef746ec88681a5230d5de6889918b035a41aabbbc05b088a00e2bbac269048d5dce99f85a6aee3041c1a755b7848656daa73c78d29cd39de33d8e76814f029c04c84c2aedf0b2cba682e8aec30b2cba694b8aebf02bcaf2574b8dbe0a9aba2c7830c7210dcb86892506ca236646c8566ae77120c35b891b187e23b44aa57398132030ab9bc27708de1a8243fc27f062a08c41b382db10ca21fab8dc28d263d192e37087650c954fce11893f32e355a3e3d0968eae631b8c31b821504f60f4448e8859256d4e3e9c794e2ae5f19d49fa572da54a55cc2378448a857120c2de942aae47120c0c585a4ae3f1e74383827f07e6246c44b88ed076a1cf42d355e585f209ecaf282a6abcf02bc1e8904a8137030c04d95e6ae3b1bbc143935cadd71b6433996eb2e354e7e3c08231273e5c6e33993f4aba70c4c1e295d2ae2f1da444b8895100e21dc32583378f260cdab88c38308091a563c88694ae1b18e4b9b570782d25c8a9bfc17326fd005e0278016a5ef189c97b56f782d25bdab81c4552e61200e1288802ae03095cb8356b98d765ae2b7dc0532df55be60b496f8ab6305acad852758f5249d248fc6dd123d32862418ca0a55f119c95753c5822e4f12294d3630a51) (q (ReplayFast.packedGroup 6 0x3074660822907a61cae10a91fa8d5b062482586ad1cda0f749cd8da50b7e120c2d287e912ba1dac3db8e670d821be4ae397450f851ab68259271183a1ba41eb85c10d5a251c3d7949b0e5e1cac66085a3291a1fa4638895d29f51ab647389530b4a168c35687350f8549d69988e60a0974e84660948d18e2399c37e9271183a0c648258e6d0dd2628493a8ba71c6a344c1eb85c107ea39bc3028e0f268250d63038de2a6830c643cd848530f24d043f4872d286949d65d38319314238d42e0989b0312516c13c83d90ede49c460e8a9f15365fdc1ca92751cde0d4c7078211126a23b4202885d05ea528a9d0d04b1cda4e84aecce350bfe63129d0cba724e230748258e6d0dd21e6c2e0949b129e251c47394911cde181c9a693371bc54d3628f8e0f0e72505c3008c712f7e378a994c6051c1d412e1ee88d51cde1e748258c710e0e0fd4689831f2bb24c7c66095ad24e238d46d28483183a2e9cb988e58a0970f74afa9271183a5c6c6608ba707a256b46d2809b015e330460e8e59045208548255271a4e23962983c5c90dce510296ac713274149c61ed934d1cde4c1c2a48d1325aa4ca49388c70a6534b5471a8549260e4ca437797f31cd949c671a8da5174e16fca308cc107ea5a6473685e107aa49c2c62ce6f0f96399abf9c28726be06249838da50dc65184660876928560f545d3534da60e369446a8e6d174e1724a308cc107aa399c96a86070bc2378c28897f2a60f4c1c73795ad266752447365307974e518466095ad1cda0f54143936b1a261bc454f8a9b28c61d5c999930726e2399c3858c71269a398434b86730462486ac61c09900715d163be8d12a6970fa4a0a48d98f424cc473085ff0c0a181c71a8e0f1bc6147cc618d13062a5d143ae88d91cda1d9472c48d98e0210dc3bf851f090a18e43d094d9183a09f4c6287f711b24d2c1b28656b18b536460e86df1ccd630e3038de30bfe38d424286051c1e4cc473087a1298231c4733827f31821b6472c58c18e0210dc31c87f725564d2c46395ebabd6250ac5fc76f008e01141ab5899862e6262c5ec7db1c494d8638485c1090a4d82c5dc46f089562c631b98b0b0431e84c1058b987b20efac5bc6d3097962d6122839b080d488e1189222b1671f3c69258b18dca4b5a9c2c16f03ee4e141c558af84fe256ac56c27d12294d06a2d989b04f206249a058ab879e2e9ac54c6250b65311662283f11899629e13f97c8a5c317041e792e0b14b0f9420258a3908e222ac50c3d92bb1627e1ca8404b13b17bc2fd8e34b1370f641dd5899872a21a2c4bc1652e11624e3e78e7aab1b563449a57658cf619cc73f4d6d88da11326b5c4792ec935a62df8d6a9ab735a46ad98930be635b26b5c6eb015e32826b4cd6b0fb635a2c4ac5c130f105460a8839906f5624e6b487cf1ad5624623c9436b11f14f4263588d805e00cc0d142dd84ce082c16e8244ab07208c4289582b117024406645af8eb604a42d781a2b11311cc024805501fe4ce2c43c2bb2479160e074858327665bbac42c17d25fd45a606180c52e725004a82802d010205048b45883a072071c87658818f3e24bc28f9438b0ff0f449f1587d8a3e328282cc67504624162c3dc01b1062063ac3cc51f266d5c8e44c87e90b8a5c8ac3bc18b30eb16ecb0654438ed6510ac23d84705954c969928138b0e7044cb6558718906246abfcc6e52ff15fb63ab97ecaf3306e4bcc571d8ef6612a9abc6cd26ad534637294d0ad330f8cb8e420984125a627c1c7671f0561be04186a0b0db120c2db849ea7c71b94a68821527c561ae33a8e7cb0d336e42768df4b0370f1c1e58bdca7574f949d5981ab0570c54c1593e4af7b4b44bde88beb0cf1e1496e586587ca5d22a4cd4990fed144e23b8512b0c71ae43db55cf84fe573a9dac7231efd1ace47588f1276a30fc35983b2b0c30f1461c585f8cf619d466455dd8dda12d23b6c76d2bb961763f692b6896b0f9c25a54fd84fa0f2ca7e585b87de3102c2cc6831769615e1cd9316a7cb0c549f2553f822654fac2ac27f0759614660797eb196d1eee35f87bab09f105421854cd912623a4a664b1196220bea9e5c167279513d627a84ce92bf1dbc2a88555085e257a252c18b094961362aa85590b3210c2a66d4cd0b515eae10296589b0313cc27b8d80993713dc64d4c1388e6156228bc5173095147660987d10f7e14742c7495f827e023228ecc130f921f3c28e83f1177e179c725818b2f561f243e78779187e257cc2585f11be95eaec17892918625d2463e543b8906062cbd58898982761343b694d918261f3c3e8943b174a0f2c60d584d98261f3c3e8943b197e0f1c5d257d7afae2f5c1e38b08afaf0f141e58b3698271f3c3e8851d18265f5c3b694bf29b21bb4b8c8c1b1c662e946d1918111366152bebc7cf0fa25f5ca1d92c718355f5e3e787d1062a4604a1d984d197d50ee28e9718982714745fac76b287514763e8851c8d57038418187152971147628e87bf0b1e1aac3e487cf0a3a0fc43bc8bf50bc6521c5df8c1303165f5cc02cc3f12be22643f4851f0f861ab42d44c13878646041f28c1316191aae3e487cf0a3a39a43e787c90a3a2fd42f18e4b19aa1d8c1e183f10ef20c543d08bbf03160ebc35597d78bd23892355cc3f12be225428f86ab27692fd628e87c90f9e0f0c1f88779062a) (ReplayFast.packedGroup 6 0xf5c3d748c58f7e175a440d48d19a61704b0687e9294a2544a4d8c2e90cf1d9473c485f8f9a0b6a357c51f300a53341da89570d5e1f0a39bc3ef062a4d249f2836705ea0f0cb8845d78be63a4a24ec5a30b4a147c2428e230c0237ca17bc51f2f2d0b6e16d8e35043e17fc737421f8bae39b49cd8ba705ee357c39b8c1d0796175c73682db1c6a087c4628da5015e1bac3b585d50a4a17f46f1847f1cce1444277849d083e154442f83e70bf241bc17880c490bf217c17b8d5f07e2344c16d8e350bae39b42ea85250ed62e9c39b8c1d1b4a02bc10f88c50dd617f46f1847f1cce13bc24e841f0ab215440c0931b0a220fcc638968125fe0504a7385f90b6600b473092a31c1e030c21b907e90bf175c73682db1c6a217ca0c85d70ed639b242fcda50bae39b416d8e350e6e307442f8cc10baa1db242fcba705ee357c1e5827d2ba6225c42e89268e6f175c73682db0cae38d2398c46b0899195e37789488baf0b6caec43af8f0260aa1d1d5d325725c7216dc3af1cde0b6c73685d707d22e9c60e8e670df21b7c1d193408baf0b6c73683af1cde56b46d28e670df21b745d383a389060ebc73782f71abe1e8410f87e90316614c2df83a30e72307413e83cb2e75167e31b97f0875f0ebc994821f0fd20bdc6af851f0cae16a21d7c2db1cda120c9a043ad8e721cb4399873b12c10e8e10f87e905ee357c2d3960d0e72378cb8f86ab18e10b6ec628ba71cb2170417b8d5f0c6e1b843b2860705b6378c7079361282e31c216dc21f0fd261e4a1a42a58c7e1a7210fc2f71abe0e8c73683ad079233043b783cd183a524473782a505b6344c18b839520b61e241bc821f04424cc412342db85ee357c1528c7104fe0e8c73694911cde2364733890d10ce49d437e93f504621c8c16d42a585ee357c1d18e6d292239bc46c83ad079a30741e182a511020c0c14192dd2982101496a87712eee344a1d6c3a31cda524473783ad183a0ebc638828325aa08b4733890d25ba4cc43b88e6126b239621d7c2a511320bdc6af859f30a90eb6152889905ee357c13e83ad075e31c42cfc3f320950ebe44c82a505ee357c13e83ad075e344c8c0904a875f0e8c73694c131890e8e5d383a31cde0a94733889912060bdc6af83af07e60fc46388d130b3e33041e385d71c6a062c1d982790d5209f460e86ef07d256dca6c83031cc21d741638e590ce653522ebcba705ee357c2cf8cc1078e0e8c73783af07e631c415288990e620ecc0c487372832122c2eb97cc8e6f1cdc1f48c1d05ee357c5d3859f19820f1c1d783a31cde0fcc638873110be3694493d2b7042a396239bc2f71abe167c1d783a31cde0fcc63887311cce1be43d093ef1cb2369449685fd1bc51cc617b8d5f04f209f460e86ef07d20c0c9f787308b3f0e8c73782f71abe0ebc1f88d13174e217c2cf43af974e0e8c737885f11320bdc6af83af2fd6167c60e982f1a250ebe5d382a511320bdc6af8cc1078e1294ae983ad075e615471a8c1d04f2062463886ef07d20c0c95e8731858e0d6cbb7459f85ee357c3b783e7062e0e54bf595d106a63074a7e8da4875309f41e592b687472e9c17b8d5f07523304bf58c1d07960e8a1d4c2f71abe0f1c1d1c2a511320bdc6af87a12662398430285ff0c72383c71a877f0316147c49283b30eba09f4a6c8c1c854b0bdc6af830f06260c546608d13054a0e8c8fd8e6f075239b41d3d7eb074d0ea617b8d5f31560a9617b8d5f0b3e0a94736949120950e9e3c4876f07ce0e54bf497fe854b167c39b8c1d05ee357c1d383a90e620c4c660876f062a344c187885f11320f9c1ca835304220a9417a8a9c8e6f0bdc6af83132fd63302398c2f71abe0c4c6608e670dbe1b6c60e97eb1cd9167e17b8d5f062a344c8fd8e6f0f120c4c66087370e761cc4733890d113225443d094c118e209fc37e83b1124e39b436d87af0ff2167c71a989d26625ffc2fb8de31cc208b49a18e0e924f399c17b8d5f062a344ca608c710dfa09fc1898cc10e761e84bf58c1d0dbe1fe44938da52bba175c5d3818b1c69249e241847f124d47ee39b8e6712ba1be43e1504b91b239ba54ec2f71abe2454c4f8d1295370f34374827d113225442e0818b0f5e1cc41d94a998c6e1e8413e981892a70e54c52492d8c6e1b8c23f87f8924f62746f1465783162e9a1c2c3ef27ca08c49ee82da85ef254c17b94970cae33044a982f726e631c49b48d131cc208c4ad9824d209649c460e83852431219613b839e8fbb09c411246579cb2254c17b95b3209649c460e83bb26be1d3c18c86c92bee330410a91fb070b0f445d342f792a60f7473682f729e6631217bd333129a21f44a7890b10ca0f646608953209649c460e8a9d153231c413d8a9b1cde53849988d131cc20c44118870327ea1e0449682db06ce195c130845b0fba0bdc1c289270fe14cce1ec8cc107ba39b45d3895324e23074983949b1b4a17049c58e3485230c941489366953f5c9405e4a9b87ba4cca4a9c6ad034238d2356c6ad1cde06249388c1d11aa39b45d385c112a60f64660949b129e251c47388d51cda17049388c1d0dd21e7c9a686070b4e12146f1495391aa39b49388c1d174e0f5c8258a9f153657d49d0895306325fdca46945b1a2631c4a2f92ef1cc20934a3d53a18ede254a9a0d39b1b491ab63568ba692a73964afa904b24e2))))) (q (q (q (ReplayFast.packedGroup 6 0x8f473e8add15c22b7c31f8e890eae036c1c183951c920fec0d0961f19ae1dd43b086751eca084c7c8821501ea30cca3194d71ae62f0474a83132c6a1b842da87af12a6253c4a68131100e23fc180864908be1e6206dce6701b6022c236847708e639f45718adf0c7e3a243a586c30d961b343ab88692c920de4713815526c64d5406f82ef09ce0c0c6fb9315086e3d747ee86471f99399eb3081a09c470484b7340db95c62b7c3a586c30d9a1d5c7118e6726c60dec0bd808d2836036c1774e678e961d5c1bc4e23847a1d2c3ab837904ce102a11ece7d15c62b7c31f8e890e961d5c0f38e491cce0ffc1bd837902ee39b40d086751cde39e411e8c7f03ae388a73cc6c30d9a4bb49b14e6f87fe1b0c366808b26c6075c1774e6d8c7e1a5a733c1a10d9a4dac6b98e7d0c7e3a2435d87450cea1a5c730cfbd0f6e52b474a4e499cfa18fc74486cd0d760e5434b81a12c3e335c33a8f651e9a08541fe84011c6b0b1c6194e239dbe3f2c16b8f909c1f3b7c7e582d91ef537ceb468f7a9b6f11dc28c4da584f660426b7c4790549348e691861f0c3a4a6a6afcd5f03421f64bb28e8a9abf1f5c3ed978e9a47479430c91e09a271dbcbf394b299a72f143ea8bc6998333743ea8cda8a5717b42954c7b81de05a40dc81ec8a5714ac9ab8a3f177b18145d3cc7b0b1f2e9cc118bbd0b1d2e9e5d382da98f73074638c2db185f1f4c0d04c1d8fa2163a5dec7db1d292e9ea4a8e96953b11dc9a246ad88d60232295c52b153a1ab40ad831f29ce505c03d807900fe50149ba8269291a15244b08ad5135a282457489cd157a1704a4d93cf2ff125863e487cd0f960d9a295c6ad0a56505c1ee8af112c22b9254ec6ad0a56505c2fc8a8d153a0f745444a9d8f922a1a356c605153a1ab45d38af10fae17b45524ba78f9225863e885ed15411ab654e860512c217e45728a8715d21f342f686ac953b4dd4a02826926c628fe291876b2a1125869ba831f02b653b41dd83fd00f20074301895981c607924a9d4f90f5d24b6bdd92be924f2504484894291e71f3451f48ef91de23cc51549038a3e235a479ca3b0fb628da385c70b0f0a5f1a477c5f3148628ec3e78a369103011cba345cb838e02cc47985ca90fb09a41224867826e005410d47c194ce299401c472ba8464f4a190c78f06421d6a373c7d10341175e1b182368827016c20945a5820a0434ace44a58632626a24ec3dd2b590eb630c928483430eb46b7828d1c920d9c2ff81a1292a3a441ee85d525850eb61468e490a4a0eb474885d512924e6ca0a86bf0dde36dc73c83c307ce16cc6178bbd19a6062413e821530ba1caa1d6c87d051a17fc724428d977a0a3424e88d51ade062c99883ad1d0a23c461f86071be61c042d2449d9d2212743f4895111da242c14684a51c46175c6b786e726624e3ca3f8e850c0e348c63d877f1be61c2411893428baf12743f4895106ce2ef42dd83cf0bae1b8473c44a58c0a0a3224ec28d06ce2ef42dd8866875b0a341b38bbd0b761272146cbbd051a35bc0c583671d26525474883ad11e230fc25287c10b491cae1e183e907ce30bca358cd28b4b2ef40c5879f1cf218dc9638c2f079609f437283b32e760c4c6db95d119a512965de818b0b4a30bcbf58cd3062612922d2c3cb28d10a365de8367051a525474883dd1cf257d498f969919a630bc11483d10e550a36749828d18f60fd4691831f06ce5254748876b25950a361b38e93177a52341468cd311021694a16935f0e920784a4a8e9126ba53641d68e790dda581461788ed042a36dc17a83d110ba02bc15145a58b4a0d9a440c36703124dcc2d2c3dd0f9a3a421d6c367177a16ec2d28483075921f6a4a836690cf18143038e2330f237ca373c3c307ba0f641ed8e9119a630bc5de86e90ece17043d745d790ce1eba1c2c70307090d9e16d836717790eb69cd8db686cf175c2f38e4906ce35bc0c5887d185e22046db84830b7e23bc74883cf0dce0eb463d830325c250ac3b383f119a6254c69143ad87e60eb4b8f48ef8bce392424183671ade0fa4ba48e7918f618dc371971e910321f461788811d220fa495d488190fa30bc2f38e4906ce35bc0c585c1079e22041f883f31a4631ec2f883031be6583496f87e912a2254c669831329765102440c5e71c920d9c6b788ef120521f62f38e4906ce35bc0c588811d22170454d87e92c1a21f2440c88119a623161f3971891034e6c6db827d0796179c724818b06260ecc44b885d256e085473c47c384fa0f2c3cf98530dd61ce4b9d43678bce39241b387c318f617c46f98bbd03fa22042a48c2f04f61e7c2e086e9294e334ca4d894f128e5f244738739266d22069bc8e908f870d9c4628e930bce3924295950703122ef41ee948d0a923a446698c2f0b82526c4a388e7126a583471186031be50d9e1b393791d2207f42f38e49177a1f0c9b98189110221f23e1d3791d22179c7248bbd0b821f0c66983db185e526c4a388e70be237ccc3c89038bda388a43ec5f11be51f0ea4683678bae0d9c74881fd07ba101c204931f2d321f0a1b3c36717791f0e139984506190d9e43385e71c9231ec69183f50e0e1df40fe87c30b820fd43be87a912b2255c43e88e90fce2364617828707b6518c9679461080e0c3c0c48cd307060d9cb069307288208c46f98db70dae4c0c74248d98dd2) (q (ReplayFast.packedGroup 6 0x254cc22839f1e9a022c28d96529cc3036c9ac8e6d0d7618fc4a98f7b1cc239dc1fd83fd280a3e449ee8fcb28320b4c3ea8c751246321273bce611cda1d144a980db26b23dec35d863f0f6e163c73b94190faa3a3c6968231190950667468d2b0462320a73bce6d1f7a036c9ac9419260639dc2ec9423285730dc3ea8c38a8471b0c36686bb0606611a73bce6d1f7a1d543a285551fd25a7c3d68e7718713986736874512a6036c9ac8f7b0d7618fc7448d27046231fca0c8d731cc2501636186cd2809506636186cd0eae50b4a02c3fb05d54fee6698bc0a7df18747e853ddacce3f9a9edd3691fad4d869b08f44a79f132432d495392a618fc0d0986b1d114efe9df846708ca3f7a9dfd51b1fcd4e8622d84591fcd4dd6320964ea6d33f8c3288f74a6c33cdc3288f4ca6bb11842338fd0a6b318fc32195fca6af3f343238f5ca69b4d14a764ad7943e2b5c11889eca69307fc7a65345833206749aa5343a85e1764b3b53418d76248a324ce7d0c92335a999d85b19314ca636682eaa64f18fcc48530781b61d5c31f8e651cba31d468b8cc504623dbc7a783ef042a358ca318c20a6074c0c6bc83d716c54c0e1e683cb178d218643082a891f7534447d95d2a5db11ec96a5181a3024b860dc81a71dc54b5613a82a4a587190c47f52bf9d6a125c7e752bd815e073273cd2bb1cf2337295dd3bf07a60f3464c529b8c7e09dc94d52b5a9b610c2951ceb11f5212547d8529b88ea1a7293acea51e720a6c79a5271844a0d14165521984d6091a8fdcf1d1e420a6c75151e59e6a3cec1978f3ea3034ad4772507f84ce4d8a82dcf8f1ec60a6c75e504b84b6097c7a84e9188ee1d5c3a2835503023a42749cf690ca23e6a748c0470d9a1aec1658221020e0232742c4af086139be7ed86151fad2c5e31f86410aea11322e7cf4f0c8e3dc20a8c74b0eae21a40a8859a8a63176421841fface23cd206dc0db12a63a1473681ff06561d2c3ab837b06f20d6cb40964683ff39b474296e30e961d5c29881ff07ce2cf458b83ff1e9a0dec2e796c6962f190c0ff94d70a620f9c1148f6517ba036c36186cd1f220be414d8c411d7e56f417741ff8a6207fc06d86c30d9a33741f28c39162e3e4417c8c8505d60bbc98a95bd1eca0a6c75f4b1783fe2f1c5788e852dc61d5c3a283ff129a3d341ab8e972c2e1504b3045319d0a07fc3a587570c7e190c3a2853119ba0d4c74882211cde0c0c58b4e6f83fe1b349b58d791f7a3a14b7196b91cdd3a4674287570e965fb41bc45318d7614c2742c1ff01b61aec31f8745072a1a5c4a98e8519ba336c3db94d717ba587c7b2874507f658a47c887db0536331475f941d27793a1606d89530c7e1a5c1ca961f07320e5c0ff874b0eaa1b343ab86bb0e8a3a141fe83fb1e9a4fecb148f911d26535c1648bc715e2163c91a96170c5a3a442ab4e9387f63e441fe8f4d2c3e3d9435d87451cf21ed47488efd1d2606940dc8f33246e3afa749cb0f042a2ed2748d61f1eca096401f85412d02152c7f3965f1e323f5422f861d009e58aa742c63f0d2e036c4a983952c3e3d940ff86cd0d761d149b58fbd2a1a39dc3db8e799d06085461c4e779f7a1b3435d94d7059a2bcc6bc96151cdf3f2c1d28f3295d71f546bb488f866656c22e7c6430c8206940dc8f331d7e0264090804300710e360dd81c31dfa15047f441ff83fe1eac06d863f0d2e254c2c78fe70b9e1f541c686291e990e364a9838c8b9f1eac66980da871b2bb457486212c2d07fe3d580db0c7e161c575838d0b9e0e5c1ca83990d2e163c73780490c82223c04281ff08621764b1a488f8d961d544478efd0a964beca178fe90b665d042e485c1085e3672447c7550e8a04b444785d90aa939be3d58cd2911f39bc79995491d7e07140dc888e9cdf06bc0d2888f9f7a0ff47a645cf8b9e0e342c38aeb0f56036c3aa863f0c8619043a286970b1e39dc2aa8e6f0bb2223c1134e6f8f56591c66045cf871a161c3d587550eae190c32087450b1e173c1ab83550aaa0f942ec8225111f022c21845cf8c7e1a5c575838d0a961eac2c796e30092036c669961703fa3d321c6c0db0faa173c1ca832b15d61eac1ae8e6d1faa3e8c2c7845f02e60e34305888f11ca16426f8c6f70df637c22e7c0db0b9e39ba73bd6812c9139be3ea8e808b9f2bac3d58e6f0b9e163a737c5870e961d543ab87452c3e0d6c1be96810aad2bae4a980da8b9f5ab4305858706ba18fc2e786971f463d94b30825b15d63f540b9845f2e1e4c9a2e7c7ab01b61d5431f87450d2e3d943ea8cc119a608541ea85510aae30dc7de85cf2e4e15247288f33031635da724c0fb011938d6b458fe895c318fc042955695bb18fc32098ba92a718fc4a986830ce63a324a9c63f1cee3a024a6c643056a23fe13682248c93085461943099ec6191c7e9423d8eaa1d14109c4730aa904c6007959881b739f431f8e890d9a1aec321823d01b64dac6b98131081a0e5c1ca8213044e38d2098c1310d9a036c9b58d731cfa18fc74487570c861d141828303044a30cc109835319ae0f149ed41318d9a036c9b58d731cfa18fc744874b0eae190c0988c33042658641bc421387060e540d08cd70ec219d41e2831327c504c673686cd01b64dac6b98e7d0c7e3a243a594d706123a549b197ff19ae06841e486751f79036e31f86970786) (ReplayFast.packedGroup 6 0x2134119800504064e1c7ad826d2a1e3ad40738ed500aa027c54e808d1e523f44235952f1f990e46116930326663e54690867704aa01443218391110a222c4268233000a080c9c38f5b01de543c75a46ada60605d402b822d26663e54690804504aa04247a78e59071e19644428fd5109a08cc11c82030ca23d6c7e6826d0d593e5669083830e961d5c35d874502de05cc7a18fd10a823f4c3da83ff1f520de43d68d289cb33f3c1c187570c861d147ca832b1cb203cc0768eb51daa543c67383528cef0e0c116863f1a424fbc787953b06c64fec7ea8d1b0cee347a9fdc45325a94fbe229935d25aa3f52981c383260e4ccc98153e19a420e4a9eec6751fa94d76229935d08b64d3658b8fcca6670d7c7df53078eae1d144a683552a694c0e779816b04aa3d6c10183330466213497ac88507153e5612a95351eb6080c119884d110a3e547a18f4f25ea3bcc0b5838aa5eb54d47ad8f951e863d3c12a82030466213444296811e1e0594690838e9f2b3f3c07b816f1eb6080cb56825500a208cc42688850fc65aac73083909e9f0caca9a8f5b065e39fe1ff8fa89a433484730d2d508f61e547e84e599f9e0954028838f110a222c4268233000a080c9c38f5b2d56115c023826d25ea3f326b3c0972bf134863c98fd499cf025c05e4cd18a824fba63cc94d25863ea414b81bf016131de12a836304652b5636186cd15aa3106179935105dd2b5676a8fbf11fa024407389531016214400a863f0c8609347b88ad51e1e045c08983651e523bcc119825504a23e6448b8f5a95ab0444055805703be3ca4a058115008a3bca47ec63f0c860b4416c88fc92a718fc32180cd2e420b4447ec24d1ee1192607480f51d9916662cc81a10fa2395a2ccc7cf0fa63962201c961312639fa1c6c26b1add0c2e33a86730341055e39181a081b718fc32180db071a100c0ab8599049248d403e934d2869055e201838d02ae4f84673930706161b0c3668757045a0d941af82f311fa3c240ee93668807339c983830b080608b473693fa88074f84324815707420c2c9838ce71cc2036c2cc93510d860e3436682ef12a6100c7ca81d706c23c324a9c1570c924f84c2445999cda254c7bd438d8c864f840ab822919ce4c1c06d863f049a16647a7838d07420fbc98193328b33190c9f081570452339c983830b06be3d4c620863f01b62b5c67393070d9a1d5c2cc823126ce2b549a2438d8c7e190c06d824d27c2055c1148ce7260e0c2c36687571ed23d3c1b08f0500ae0e349b39681268a3ba41998a08871b4ccc63b821517e1055e9f08ce7260e0c2c06d87570c7e190ca318157049a4ccc63c838d1ed20e1c6bb4c79a60e339c0ab863f0c86036c126830b07de31e434b93dc98f3055c63c4c779ace0fbc63b4157a60e4f84673830b01b61b0c36686bb0c7e190c320941928560c0c35594b905d60b2406f8249246a010c01c808b089634849f08ce7260e0c2c31f8cd11962254c7d18fdd06c210dc78c8157196950d606d930727c25064673830b193234864a98d2098834c0c620542b8d861b34a11c05500b20bcaa0cc6c30d9a18fc972953505d54f86736830b260e18fc32180db27c2093467393fb92a64f729f0d3e10c920c2c20581fd0b1d4f86324830b01b61b0c36687570e8a4d4418182f327c24b0c02a83ff06ae56f44a98e6d1e9a027c9fd8f33034e3afa324c6bb297e192432194d70452339c983830b12a639b4690cfa32c8e0d84b408f188c93190ca6b8229260e339c35d87450f6a0c2c06d89531a42336c32487db0bb63312a02c3651e1123f65f88d670616190c11488fd19314f8636186cd0eae1d14bf6835325860baa9eecfa306be3dea690cf531eca0d7c91a8f4e99cf036c68e93dd29ae2f943728d2128320bd435d87450f6e52fc1e183dd280a323467394d104fa4f829eec0db27b9348606d863f1a42347433a8d2aa833036c31f8d211a3a34ac33a830b0816349c34b87db2c5259843198d16a80b036c68e94d707ce2f9410a8c8ca7bb34b406d8d2b0faa349a983c63f12a64c1a9a8c63f0c86099c124534da69a01649a8493d927a3cea9a8c6c30d9a4d449a6c75726992bae5758d72813f01143218641013e046c01c53298db61b8473e53078d2e3f2a981cc77042a2f3a95dc1b91d4d48d631f86431cf309ac1244e779cee0f541e38d789cef2f1c1e48b629cc34aec6bc986119b931fe7828f190ca23c42616c6c3265124f6b258f3691fb08547a9464bac2a01c41a7459987de0e366ad8231189d0c2e06d8e61030e192c139839f18fe39b44a98fbd1cc2192c2008f4d071a1d5c36683b904e6036c9ac8f7b0e8a1aec3db81872fce0c2c9818b0e8617036c31f83030616163c56b85990119192e63f8e6d12a63ef43a286bb0f6e39842c3838301b61b3431f8f91185a0e6c2c78e77058e084473c8e7d1d2a06843b2864b11fa24f469394a90f3139e635d86cd058e5a7c165839b030e1d543a296290c5a48d42ac4e778c8608947b28299285630ca616ce6d12a63e4463f8fbd01b64d647bd87450d761edc36687570c7e587c7b282c7053239e46168be5285a08c45e74c7f81b64d64a0283fb1cda39dc4a98f7b1f223f2c1698c7f190a1f546414e778d7652fc491939b1ced31e631f8c7918fe19cc63b4e77ac3e036c9ac9405260e0ff47368e61030e))) (q (ReplayFast.packedGroup 6 0x4d347e8423984723ca408a80d31f3205ac17d832b0266206c446812d0eae1d141ab88710c7e56c41ae92e51ee20aac7df42fb84723ca408a80d31f3205ac17d81331036223443893e111123d6c11c8f29022a034c7cc816b05f604cc40c88011f0e23f475a829b0d5923f609687550e8a23f49de84b30ab123f64448f5b04723ca408a80d31f3205ac17d81331036223440c884710e218fc14b821d2a223dc459a88fd071a3f5247ec0d31f3205ac854488984723ca408a80d31f3205ac17d813310362234438965b1faa1e4c1c946ad812603c405842fb84723ca40698f9910e205ac096803d0e961d543ab87510c7e190c320874506660cc47ad8fa9008e4c1c113965b239e08a41ad82bf1f0e022c7ea82971ee23ad407880512d7e1ffc3f9974326ba3f34b39940c8473034c7cc823906560ccc7ad965b1a4108e611c8f4305f63ad444480d31f3205ac3a5875712a63b540e8837b1f7e23f435649538472074c7a1488981ce074c76a42fb825a1d543a282fa847308e407481e11da908e60698f9902d608e40f648718c7e093c1318fd508f21a6a17dd2370ab108e60698f9902d604b401e863f107220ec41e8815111221c411c8f5b260e3e1c12f82fb065604cc1c9800b0f261fcc7ea845326250bee0698f99025a4c1c7c3825f02d600f431f86430c82596c114835b044e3f5414b8f7101165d0c17d8fcd05aa112c26d8ed4847320e440a923881a7034c99382391e86254c690d6451fa931e613097428473075411c49538472034c0dc81bd1d6a48dc7e9423998f23d0c11c93a71e52254c75a81ad1a4210047c34d2181e23484b5f4c799e52254c75a8239274e05a4ae594351a4231e47d449539e5204547a780d3047220549818f432d2605a4099832b2c3e3d6c72c895304ba4c9c7ea4e5981a618fc320845300ce4c9c7ea935d08b639647e688250896203426484db2a423b527a7c0511e9e4d647b8530388023e1ca0c9303286b045411c8815035e04cc19583352c3e3d6aa0cc18301a6041c0218239108605b40b08fd11e1e11dc98090b31ee209bc7ad83fd1f520a64b6649539e52045411c88151e865a4c0b481330656587c7ad83351f52254c63cc3fb1f0d254e01e8f4302d203d4b49938881a708e4421803d1f9e254c0698f7115ba31e47c394191e8605a47df825300a21fcc43782d305fd506663c8f8701a63dc47df82d30d861b341758fcf0eae1aec3a283fd1f520ee43db872718fa312c1e78b22a7f706c40e38f292a923ad2981c3fd1f5134863218297053654cc7ad4c7998f234826b3d409101531e66b38ed526063ad404882391086034c7b88add00a2254c7e793a7007a05a463c81b91eb6053412887f31076202c9e984ed03dd4c0e1fd9302a6671fcc40580cca607190ca878f5b01a63dc411c8843102a3ea419a96cd052e57e404c8f29022a06bc09981691a41359e11c884301a63dc456e881500aa4c0c7ad84011e8605a46b38043012e4d540888ce71f520cd40dd81329acf034c7b8823910862b749818f5b1d6a359c1fd8fa8a60701541398239274e190c023961f044a543c1a2832b052e3ad47d481c52ab25afc0b08f291c463c3a6b3c29f2d992b767e7864301f203b40798f871daa3ad4673950f1ace3ea47ad82972d99034e4a98fcf04d24d8c06980f901da3e1c1708ed492a7114c4a940d381a64d641b68f0f02c209a49b182d11e9e00f43f9938710de209499982ff1f0d034e134936305a2190c9818825101a4fec7c382e11daa622c0698eb50992132ca878fcd1eb62b7412e8fd4a7f718fc13093ef8d2e3f5211cc82104724c0e98193589cb33c3c31f864108a6254c9938fd508b63f34226855d0ff9254e31f89529a37039cc4542399f7e3dc411c8f0f10420d94b6d423984723efa4a9d4372d5508e668d823911fa5062436c74b0d861f1a11ccf7110da08e47c3825312a63f3c17fc0f90e4e0bfa4a9cf7104723e1c68d863f12a662447ea4953909e2024320953903c63f3476a95ab01d600444a942398e961b0c11c8ad58f8e036a11ccf71109e20e436687570c7e190420083fb1e863ea41dc81690376396456a93272a7208e47ea4ad59f9e03dc56a42399f9a194411c83f11ab5346e7b88d1b27dd35be07b81ee9a37346c0b481d91e85346e7df835d109e00f43218e591a363f549ae8f95286a080c7ad80472c3e09bc112834528c23ea46b78ed501d6039c9fd4d6f80ae18fc3208e231e520e946ad86511f9a13942bf84509a37346c7df817900ae0d74028884f1ade3d6c1019435ab8250660f18ed49adf09dc3218047011a35bc2298fcf0fde03cc07c93fb9d6a543c7c34e598c860194128825304ae3d6c7c38fd5129a543c9938e591d69346e31f808527f6095c68d53fb81ca0214028863f0fde4d7468d53ef8e961d5c1c0533384e618fc321824926070db41ae96db1e1d3e5602882570fdd3d3e028804f1ee20db47874e599f52071441c8ad51a4310047a14d1ba86e3f5256ac1e72caa07da356ced515aa622cab18132800b3bcc1ae93511ee21d5c31f87450706001498382311eb60d5c1998b348cef4ccc6908383045a1d2c3ab8e6d06f23f5431f8d1f07230c2c68d423387fe1eda002c255045a01443219303008a19dc9998d211f2a0e447a1810902fa3d3c3568e59071e3c3c442888b103e) (q (ReplayFast.packedGroup 6 0xc36584bd2e992cbe0698627032d25ce41b81f08e63157c9e240d38472000e0cb80030c4a3d0a001c0051de618fc2a08fd10006119c9f74003832e000c3118fce8007001477989731e52150406980051de6085c76a80e91fa2065c30581df1e1e000c3988fd515bb1e4458d4003800a3bcc10b8ed5165e236c56e881f0006051a597cfd1032e182c2c54add809a18fc32188db11c24ec440f93870296051c127835d001e0924066822f1ee125ce06981970c16001477986230c423f3c7e8846301ee2b745978f991e9e05fcb4f8f5b2d5a2cd478781192d020d1c2c58fa90aba06a40ae93b906da25ca59acadd032e182c2c8858b0f221cc47ea4b2f9fa23f3c23181970c161e542c84b1b8e420d9a56ec1970c16237caff40d3800a034c7794a798e961d5402b805b0b09262e5408a930b722b42442c0552955192e0028ef3038607047d48eb50c960f94b4247318c7e19042ae855f2f363f32146d4f52d0d065e0cb8f43051a1cc416d483185ae570a146c86d051a001477985f9106208e42ea88849063011436587550302166c03b85412c4216ca417c18108ee166a0cbc86d051a262c2ce863f0c8217f40ed81d503b217e42288ed51e523efc7878fcd012a045c53c8fa9074a065c417883110462034b6882cf1fa25ac47e74a799f7e076c76a80db0d861b341ff8f8705de1f443e782d718dd262e43682db185e036a398c6170e623f4a4b9c2511ee10a36436863f01b60a3434b8fd50fa223f631f967a910b307406d438f82324d5217ed531071e0bf2438c63f2d491ab630a81c116d10e3e2dd85bf1b4d0c0616d85b90b762f0a17ed531175216dc5b9428d81b60bf416d87d305190bf617e874b0d861f1c18080db307638da180c74b0d861f1c06d87cd0fa6392a17ec6bb0e8a0bf43db94d707ce0c0217ec2fd1fa60014779838f0e623d0c2a08fd129ae1ab475a874b0d861b343ab81d503b23ca40ed81b31f7e4d9c76a8fa907fe0ff43e38f8705de3e641bd80db05ae1e546224731800a3344779438fa9ae0bf47e98c0d071e3ad405785df1b251ab62ef9504871f535c17e8fd30bbe4ef4a008fcf1f0e1c9c71942fd85fa0e3c53c8b950b6a001477986c30d961b3435d8e370b92364c26296151e5206ac0db8f431f520ffc0ed8fbf1f0e0bbc76a82d718c50e3e2da86cb0d760bf41c780ab098a19dc2e1cb9d0b862d9a33bc5c50b8e366a1c7c0051de60bf436186cd1d6a0e3c2e38a8b2c2a3ca40d581b71e863ea41ff81db1f7e3e1c1778ed505ae31a21c7ceb5000a3bcc36186cd0eae262cb0a8f290c2e3d0c0ed8fbf26ce3b545ab83a51f520ffc7c382ef05ae2c6a1aac6bb2c1d0c065818b970c862cbc11482151eb50bf635d85b52c1d0bee6ff8b890b8e3812155c4c50a3508e63aa87450aa1085e02a809e829318fc320873081a705c42a08fd0800b001406982170815001611c82fd1d6a040c0a480050d961aec312862b1fa612f49fd42399f7e0bf475a82fb042e3e1c0698f9902d61d2c3ab82ab06ba0de41bd92fd0472075c4428f291daa4ec407582d72ddd0aae17e8eb50086085c069812d0d861d5436687570c7e190c32082ab00b208e412682ef012e075ca8942ab842e3e1c0698f991f7e0bf475a82fb02d604b43ab87451ee230b4169835f0556310c61d888506aa0f9c44e8c470f9a0fe217ec149000a06b479481b903aa3d0a11cc74b0d861b343ab863f0c86074c0e882ef06f6093210bc149000a085c75a81b9038a39fc7a1421781a63e6431f8643042e19dc7b8826704920764b244217829200147a196930376621c7d4414981a63e64096825f04b63e1c9838f5a800b08e47e780d31f3205ac0028f0f0226085c75a82fb026620640a4884701f22b747c38f712c924d4217dc0d31f32190c195833306623d6c7d482bf0451085e0028f0f0226013c11c8fcf01a63e640b5812d007a190c079814902660cac1998f5b260e596c1148f871faa5aac14b872506010526089804f1f9e034c7cc816b007a18fc32088131032207c9c384532d56115c7e6844d0aba05241ae8363246a3dc2002c2391f9e034c7cc816b025a00f43ab863f0e8a015c17d88711116206447e86ad1daa01343f7884305fa3d6c1ab83332de604cc7948111002a085c10d89531d6a0a6c7c38b35000a0e3c73093dc92a7190c320804331850bf611c8fcf11fa00f417d80d31f3205ac3568ed5009a1fbc9d388711032015c09686c30d9a190c3208047260e3e1c17e832b02660444007811500723ca404c8eb501620a5c3ee93151faa3dc4176872505aa2c8a17ec0d3025a4c1c7c3804d1f3205ac01e864306b6596c1148f711faa0a5c17e46ad84723f3c47e887110320bec02b80d31f3205ac01e864312a63e1c4b98f5b008e388c794811502660cac198835b2cb608a47d48f711faa0a5c15f8f951d6a4e9c356497390e220644a98f8704723f3c47e82fb00ae034c7cc816b007a0cccb7981331e52002c00a8e230fde010c4218eb50536085a4a9c0d31f3204b49838f5b2de6077479448fd81da03dc76a81d71e8521c611c8fcf108e21c407c80ed15ba3e1c76a8f711113099c170936290e300f411c8fcf05f6034c7cc816b270e01447b8800b01a63e64438835b1eb60ccc4b94871825a1d5c31f874506560d5cad8835d25c90bee229846308ae) (ReplayFast.packedGroup 6 0x507cb6848ef8eaa1d142aa86bb0d96190421884c3021612d431f83df0cb616cc02490b3188e0234b3288ef11e63f6c7f28f170abe30bc537818b144d23ce02c81b7036a3ac474f8eb71d763aa41a3855f1d5a5b8c1b18a0c91df1d5436585b3009a3cbc7518f2b1e623bfc22c803b01ce072c0b3855f1e4e29bc1a3834d0b763c8c78e825b2c0d12d602487550c820224043807301020614690843087bf031c36186cb0c820f7c2738471021610c425a81851a7112d636586c3018e0f7c2738471021613240ec88ef096a3cbc7518f2b1e623bfc22c803b0122039c0e597591e4e202c1fe83ff28123c8c12f8f20896b031c36586c307be139c238810b0c560764477860701b61b343ab93670c0613243aa85b300921aec3a28095096a502c0468111049e23cc0da8e9f1d6e3aec2af845927961ed42dd82fa91e73f6c75e8fe51e2e00ec073975908b2359a25ac64108621aec03a8c47096a27640c588f314552766a15963700b201d431f89d891df1b343ab93670eaa1b2c2d980490e961d4431f87450a8a503403a80592c6e50ac4778b2f0316276654289d914fa2a043398e0e965f3a8c79881c71dc50f7e31f83de81a7000c31f80d315bb196c1efc6032551034e001801701a625cc06386c30d961d5427383df1e562b7425b85b31fb606c477a854518750f7e00b86cb000625cc36180c709ce034c08183df0c4a12dc06294d70bc217fc06d8b2f1bca1f246f14b2f8f9a1f446fc43df8d9625cc36180c709ce034c3aa86bb0c821d142d983df0a8a11cc314843103b22cbc0768d9b0aba2e743da8cd11b9e17046f24b9d9e623bec78b952125821ff21efc7550d9616cc4b986c3018e139c06983df18d22e726cdc74b0d86361e3e386089a7301243aa808700e634864af8c4699a3171c2dd8dd898d31b2c4b986c3018e139c61dce6d02061d5436686bb0e8a10bc2aa817d0f6a30ecb30969f07fa10044a5802d2e7e0e6c0a04c3b9bf217046eb4b9d8c7e1a5c5ce8c3a988f1d543a2842f0aaa05f4ba0814098773f943a587550e8a1554b408585032d2e7606986cb12e61b0c06384e7173930be366875731712e7679887550d9616cc366875731722e721efc7550d9616cc08186410e8a10c406280bf0aaa022423a94d7005a05041ef8b571e622e763a58755173a30b60ec858496af2d5c6c385c11af92e767f28b9d031634e42af81d91e2d2e767f4863f1ba2374c33a8dd696af16fc2e48dd8966b48ec1674b1b8e8a1d542aa40d38c7e132432d89730c822c6c597843108ea11cc0698fe2965f25cc79684b71fc206c477b854501a639b47f140d39fbe1e447eb874b0eaa0764789858501a52c6e31f84c90cb6013407684cb1e562b7425b8fdb036e06c47d68ef50a8a3f64306842f163639b43c88fdc96373f64231817d020618fc58d8fdd165e3e6c0b9859111c21a6c1278271270e00fc7ae4b2f84ee5d04b954add8206190421880c5017e022423a8473005a3f7456e854b02823f6c0db83e51f592b7677a81af022a3eb41fe81d92cc63e6c7888fc106c25d724b9c64108e23a122b9c641013212dca3a9786814f015c0908952813f1904238937508623d2c25780a6802f005c0018641013e11c49ba8431095e07547728f4b014f071c752409f83aa005c02680030d961aec3208ee51e8e03b404f84730a7a25d40ef84311e964c2c7a28f010922130c05381c9099605840898f3f017a3ce41bf88d10c2613f21bfc03d0c86205c3f98137049e096419582271e69027e7a380ed002e3b9406380030d861b2c3aa863f0c821d147a4816d013e13242738469255210c42ae857f29b63c047528113012254b49e9409f9e8e3d2400b837f00061d2c3aa863f0cb63d14265857312a604842c28f010abe370c6e2864b013e3d32325c7550c821d1423a92b48ae73d1c31f80030cb63d1426580171dca190475281c5038e3d2c2b996bb08621764b2884d51bba379433886e10eca549c3d7457388ea13567a68f491e8e594456e4017818e000c02486c30d961aec32085450236152c00b81d51e923d2c7a3837f26aa58540538ea50862072c24b847508d23cfc7a684e71e8a5c9c2658f3b0f2e36121bfcf471e92031c36186cb00ae016c53c8f0109ce4f1c7a241979fd23c5c3c880d38abe387a00bc54b0a8a18fc3208471086212bc00b865b0922013432181d51e923a947a58f450122039c0e584591e7e5c9c79d817301a6021c0ba813f044e3c0479a855f06fe0a9447084d51e99034e0ea97271e7605cc22c803b25fe077c1a68f011e6a157c12d837f0fe623843ff858d2da61e5c79c914f1e99005e3208471086212bc2a585450992135c30181d51e923a947a58f450076024407381cb1e7e5c9c79d801702ea58447808f4d0abe1e5c70f4017ae4e3cec0b98459009a18fc32192ff03be0d347808f350abe096c3f9801710160d741b180d11e6e0b44126409f8cea3722002c10b0a31000e0028ef3013e3ca408d80d300063f4c0cb86cb0d7618a43138f43097a192cb098572813f027c76a80d300063f4c0cb860b0c52189c4ba8f431f9e3f340d582cf276225ca2b9ceb5013e3b5406980031fa6065c31389751f9e4afc7e684cb2a81027e06980031fa6065c30580051de6015404f8f29165e078c78786291e86058c59a8eb5257e15ca59acb2f0d76)))) (q (q (ReplayFast.packedGroup 6 0x140c4688817026a047c0af816b1e02023479d8b1704d24d845db437f9e8e015402486cb0d76190c3208e6d1e9a135423287210a8a14f477284e11e96130c0d881c90922184c04b8f1b1e7e00e4711988702223c0479c816101f2013c1bf9410896b000c53e8b2f163639b425a4b778e4258a259acfe11fd2034c7f24b2f800629f49ba897303b63b7474d81b5165d2c6e2a2853d166a25cc0ed8b1a966b14f42a284e100921b2c35d84c315ba3b0476e81b1165f07547624add8c86190456e4b1b9d823b740e38e9a94fb39b40ed8a7c9633136c32d4add80aa025c01c87550eae075c0e9812a896b076c25a4a818c7e5a2466548fd91fa0b6a298c4690a6129f6b228ede941b598416d44b59dbe3b6c76c80d38e4203463c881a0802f000c00b80d1096a000c069863f0992196c34b964512ef3f8c2658fdc91e726a428e897681a7000c069875526ea1d142aa84710216132447940d3800625cc063804901a6015c08c81d12815034e00184c90a8a18fc32d87550e9616149ba86c30d9618ac0ea80d2896b18fc264865b00921d2c3aa86411e8a132c7a3847126ea25cc2188ea5092200ec073814d0ffe205c46f84b50a8a3d2422c8a0d1e0216142af940902ce2e3c127858d0d020a947a64a0d818e015c08c893783be502a25ac74b0d861b2c3aa87451dca155408f86271e0215c40ef80d38b66361a068c01701a2000c069864108e210c431f849112e6550434b8433ac8a3afa069c0030c7e2b7436586c3018e139c00180d30866000c23a82a48867031c36186cd04ea09ac7c48f7305da0b5458c40d3818e1b0c36580d309ce3f7431f80d481a718fc56e40d1802e031c00186c30d9618fc21980d3141a39b406884e71fc603565bf84b516f90346320847108621244aa089731d7e035475581d501a1208e0b0987281a303ac238897300923a8c0688e9f2a42202c40b882314f90346751809504c203ac22d810b009a031c02b90b302ee502c08881191d3a5b2c0b58ead260209bc7548ea705aa080c06895ab101f215440740d592e611c4063804903aa3a8c04a80d500c64f4c4058817104629f474f8057281624dc08c8ead02d63a7206ac97301aa0b4483f8ea905b23aca06ac973018e0124751809501aa202c40b882314fa3a7c02b940b0222046409a8e9c94fb047c08b8e9d2da2151475d4a6f88b24902506c6411e8e11c44b984311d4a1244aa049d986da4d62069c01709d21b2c21986c3018e139c06989d900063d2c29e8641141a11d421885d92ca22dea506c63f16fe2df425a8f4c93b31b2c21986c3018e13a4273801700061d2c4ec8a0d0f8e036c35d87450f6a25845c24a0d896e2d943128b7b09ee2e024ecc01701a6075400184330d961b0c06384e909ce260c024940b13b21d2c3aa87450eae1d440ec940c93b310cc3a587550a8a04642c28b770a96065e7f2855f1e2d034e2198457002e000c0cb80d313b126066478caf079a2f4a270c7550c821d14109c2130861034e2da86cb08661b0c06384e909ce000c35d863f0c822df45bf80d3098610c45b28475092e3afc25ac6731701034e00185b50d9610cc36180c709d2139c22b80ed009a1d540818a0d0b662de453e84b50b6a16e406944b5896a260c21784e1049e12444c0863f16fe2df427e88d10fe629bc771816b1e462e0c94d86751e6529be2a28a6f1e5d29f65b280c50b7a535c5c24a6f82060124248842f09fa1384468824f108a1fcca0481731dfe3c8cb40969f126e4c0419583471e3a3c8478f8f2705325442506c6cb08661b0c06384e70936535c5c28b830faa2e024ecc6cb0d86031c27484e701da013431f8f1b13b2029c7808b7d16fe260cb0a89531dca04440b08a0d08e65b2c12786790d363d32506c5b5163527662da80ed09d21b2c35d864109863a942188091092e02cc23988051e92234c30684fc87bf1eb479f41978c261b2c21986c3018e13a427381970b6a1d5436581890b660f7c5c2934116f50f7e2de8b78832f115c0768b3481a71aec3a287b51709005e00186cb0eaa005c0698f1b032e25cc7a380ed07be3d2c2d981b11dca15147a4860d08c6276424880cf1e8a132c59a48cfa7620b3a067c0ed0c7e196c26484fd019e233a4ecc9731e8e031c36186cb0c8210c40428469018a139c7a294d713b10f7e4b9853d0a96192c26a41979e363a948c081b50a963d2a069c0170006034c0cb854b07bd23beb308c7087bf000c0638197047a0f7c36593750d86139c024874b0eaa1d5c3a886410e8a18940ec940d00ee10c49c58d8687bf08f429e874b0eaa30b217dc2fb035e06b475842fb9d3a06cc778423d80921d543ab863f00b64aa4a05854b0afe04aa0cbc0c7009218fc1ef865b11de01dc229847508e211cc11e940b0222046417d860b0d761b2c26187450f6a28340cb81b51d3e3adc75d8a278abe4f2a17dc7550e96161435d86cb098616cc3a287b5141a065c0da82fd1d3e3adc75d855f05f5065e3aa874b0b0a3f6c0cb8fe4941b1d5436585b31e563cb479889d989962d5a477c3df0d961aec32084310986042c47788f38c661462477c63f07be196c3aa804d018e01243a2855511de01d4127940b022204644ec8f2f1d463cac4798efe93b327640da8e9f1d6e3aec2af84590c1e4f2a4ecc04d1fb63af47f28f1711e700ec073845902ce) (q (ReplayFast.packedGroup 6 0x10dc9e847318d761b2c261873104c6097449b89451f42070424b887190e22dc24a2c63f0c865a7c9ec8f5d0492157c1b68f02926f3a9cb4f8eac8e631aec36584c30e625974321893700762f4cb4f82271d5a0cac3cb937e8e63014c7ed8eb70e6207044d3493782e203dcb2e87f5a70e2384a4447319fb63adc0e0849710e1192e00186410d760a3436584c3086211a423a845300ee138400b965d00923f847ef8eb91fc63f5c0b8803b038203bc029864b0fea581c2af8731126e3c4a3fac26304ba3e74b4f8f5e8e63157c0f18f128c97046c08c87311e590a3600b8003009225cc14680e501ee03d45408fe11f16015404b9355017a3ec40e1864b12e61a26b228fe28c97192c13a813b27190a363aa8745051a1552340c6811e62069477d4681835606f4771437f9fc206f477b428d9cda000c4b980170d861b2c1468217014e585402d8a792d46139c248837f0d023b7c2e6897714bd1a0602d80a7195e4efcb2e87f5128a1a0446988e50a063f7c7eb8f130abe162a340c04b0d1219d4340896500dd1a26025863f155a259c344806e928b18fc341867b15591fd602d80a7195e4efcb2e87f511a623942c88fdf1db63f6426584fc8feb1b2c361805b09ce016402580a7195e4efcb2e863f0fea3d9c037896312d2259c63493da8feb029c65786432a1e621c9ec8dd300de070c01f8f5686ff29e402d80590c7e26744cb89872a324f6c2e686750ce62512146c00312e639b400b965d051a5a7c3fa96811ba2005cb2f93bf2cba079c00180492c6a0dfc58dc63f1e5e3c7477f803f04ba013cb03855d0abe4aa479547f5851a005c1a387f5100b378c0d581a91f711fd673696a1051a5a7c00189731cda005cb2e96450fe90e3e02b838e8feb000c4b993bf002e012432186411fce20140b8805702322e7401c80971dbd0a3600189731cda4efc00b965d009218fc3218641185e0a346e8964500ae04647998039012e3b7c58d8b9d05a2543c7c897e11be50a3600b800312e639b4146837f83562cd2146c28d002e30bc736800312e64efcb2e8f331e5e3cb47988f2306fe070c13181a11e4e1c941a68f211e3a02f401f80971d8a01343fa923e851b005c6178e6d000625cc9df965d0c865a046e8828d1bb208a415f8de39e62070c7934dd19ba25a826ecc017185e000c4b98e6d277e5974321828d035606a411482bf1f713746b228805802e000c31f8f19100a4f142ae92a8851b005c0f38003009258d46e88dd303563cbc78e828d1dfd374e7f28f63051a3c5a6e8c37f035659f26e2c769301936d623184fd26f6162a398c7311e25369e5e98ebf1d763af475381710c22369a6c3c01701d218fc00184712cca4aa46658caf2cd625cc5e98d871d7e3aec75e8e9f1d6e3a9c308855f1b4f0974b034d87800625cc5e9801701d219042388431092201243618643029a1ffc3f9824f27b22e3c02c8039011a043406c4d678c7e000c23896652552332cb358641086212443aa87450aaa25cc00b80490c865a7c5e98c8f00aa040401c9317011e093c1398d211a7303d40778eaa9a4332bc9dc87ef274e02cc668cebb0c223af2665d3a11fb2119c7ee4caf82e2058c78a4c8f97a659ac76f8edb1dba3b2474d8ec31dae119c0b8861104ba03bc2af960698d31c9476684cb1f11311e02980511ee530ee7f184971d7d065e0cb8fda985f05c4616c16f1f3d2f4e01f803b1d4d2e760268017000618fc58d81ef05a220dc41e93b12a42132432d8b8f270e00fc7af82cf1eb92e3e127936327b12c6ebe096ee950303dcb6f4a7d9d823bd477b8a6f89964f42450c03d007e3b9a402cf331fc63c642e697b490031d2c3ab863f0c865ba22e6cfe72dda3f7226acf69280a3e5a25ac63f1b6636d43418daa86ff3cbc79987971e45055e31f8ccb15020c2c3418ccc816f3d0479a88891e6e0444772874b0eaa1b343ab87451e0204ac1c08365310e568c79f83590772204c42083352d9a04cc1e58c86813f015402486cb0d761904239853d030e10c472484c2802f005c00187550c821d1425a8ec700aa0dfc238937512e604042188f4b1d4a124426a8f4d013e02dc14b81571e92155430782172d3e3c6c79d81b50126173491f4157816e3d3402486cd0d761514b138f3b260e1e4c0ab8f38816f3d343218225258609bc79c8f3b0e462c6a04fc37f09aa3d34238810112e61d5c3a28f35100a1514772809f016e49d4c448f3b2c360d5c3c98b38816f15147728641086212447528049114220644008847017202dc07880111e7253fcc448f3a91433b9402a86cd0d7618fc08f92391e023cec58b817b2c4e4c049b08b06900b0dfc26a8f4d12e63a949ba8f4b0eaa1d142aa82171e3606d4b2245cdaafa237226ac9731d4a00ec3208471086212449ba8f4b020201543aa863f0e8a4b5479c80f109aa29f47a485550c1e085c78d81b52d7e1ffc40288a10b9a3cfc26f865b1e8a014c5978f3504b229bc79d8b7f84ee4c5a597c34d2cb529f64b9847125aa13547528f3901e2190421884910a8a4c9c7728f3b013e05ac05c87ff102e04e4195965b2c35135632182970fba49d21bfce6d06fe3d1c02a80490d961aec32186411e9a1354390854508e614f477284e11e96130c30980fb012e00e40888a7d1e72622479d8b1b8f26068253ec4911e8e3d34232863f01f2) (ReplayFast.packedGroup 6 0x5c001863f255215fcacf8f128157005c0dc800302b24dd407780ab0c7e5b941468fd70cb6139411e428d822a5eda0cbc0030a96056600b87550e8a0a342aa81590a1e33440e081a7037e3cc47dc9727071a056400b850f03d207ac3aa87450006155431f803b0382069c7f28fe91f423cc4233879704c6085c76e804d01224abc03793871016239444597590b1a0e4c264832b0cb65a040cb450f82b21d543a28555002e143c01d80ef0382069c0df8fe51e623ee40b882172e4e3b747d0804d071a3fa4233879704c64e521c6c01702b207043aa87450006192c2388555034e3cc410b8edd012206fc7dc97271f4203bc320843109224b541c68b2f1f1e3de48258f6305aa0a6c58896d28a1f05643aa87450aaa0a3400b8ebb1d7a05c40d581c31d463ac410b97271d3601340748e6d1d5a3aec31f8ebf08ce1e5c131939508672b1c1858ab282b339b40ac87310c82000c325847108620a3400b863f0c8610cc041810d0202143c124896512c510ce0ac80170e6205c432080030c9611c421884910eaa1d142aa828d0c7e190c33c8d39132a0924127843312be259cb3292a9199659ac59a821714bd259e00b828d0c961904001847108621cc43a28159132a10cc31f92e517a6190c124824f049a19e469c817109221d542aa8049071e023c06f80b3163e259a4cac679051a10cc4b2cf67002e0a3469c873102e21904001864b08e210c424887550e8a1554024863f0c8600ec4b296652552332c62387ef21d24e9c14b80b3029a023c049899526aa04f408d822923f52656321807500aa0894647467982b21cc4146863f26a2265402b805b14f226744cb898718fe17342af867913363ada4cac15926a2000c32584710c8210c41468049132a10cc4cdc15926a2005c39881710c82000c3258471086212443aa87450aaa0a3431f803b01de2594b3292a91996311c3f790e9274e0a5c059814d2586024c64782171e623ccc3088b1a92cb005c077803b02e2000c024838f011e02cc9d3883903de18447f48f7908ce3e520acc7310eaa1d14001864b08e215543208431051a005c024874b0eae39b44b289a70a1e10cc077815912be099c98b808d02ea0dea4afd6451f21143e31f810d0a1e3e447c786112c59056600180490c9611c432084311cda257c4d380170e6205c4146863f086600ec4cd8b19163e05644b3c9672775266e00b828d0c961904001847108621cc47368049134e10cc01d895f02e2332c623899b0fe61ffc0ac49a79cda1d543a2864b0aaa015c01380732dc6359cb4f8d8682b339b41ae80170e6205c432080030c9611c42188491051a012431f8433134e02cc954808f2cca05649aa495f8eaa1d142aa8643049e4f647b3969f044e592402b810d12bd269e01d80b3029a004476f8ecb2e023b5a4cac7550c8626524cdce6d06ba005c39881710c82000c3258471086212443aa87450aaa0a34024864300aa040421980ef1336265612793d912be089a4b2ce6d06ba005c39881710c82000c3258471086212443aa87450aaa0a34024863f01ea25a44b28b191996265462384331337085c01d87f30fc61ffc059808f001e024c1c795a31dfd2656736863f0006192c4b28b1919961d543a284710aaa085c4b4801701ea1cc40b88641086212441468433166a014c4ca899b134e19d47ee4b35807643a43f9829705361ffc98a97671e3925963aa87450006192c23885551cda25a400b80f50e6205c4320843109220a344b28b1f0866259c52f4b218d7618fcbd0962c963f18fc026899513363b7c33989a092cf119c4b38ede94bf00ec3f990e90ffe0a5c14d814d262a3b224b4c26104b2097c7b2969f1f45259e320800308e210c4248863f1996196c264954092cb005c07a82f51cda1cc40b886410006192c238843109220a347b3969b12c600ec4b28f7b1d96119cbe74965802e0a343258641000611c421887311cda258c01d969b05ea3d9c07a81710922259476f8edd08ce18449dc4965807618fc0a682d50ffe1fec3f993b119964f3ca9e49638d9a1b0c17a82ed0c7e3afc74d8ea905aa2c7c590867316451cc67368730928b09dc9c647318eaa1d14001864b08e21554320843109220a3475d801701de25949d3873100763f9c4a28ccb2a323ddc4b18f9492cb02cc0a680931db6085c79749639d761b3435d863f2cbe30bc1a3969f059a3ed47b0829f160d2516325828d1d761cc46658fe71fb2014c00b80ef007619040018471086212443aa87450aaa012402c89631db6040410b88891e5e3e340498261016634843ff9681128a257a4b1c0ef007618fc321814d0ffe1fec9d88945048e0b44c454945849e09a461797428e63190400184710862124431f865b16321324aa08eda8d5b1b0c366863f0c8609a41239301021a513a325c28d002e079c36586bb0986192c3988fe51d76125c31a86ac8e63005c32580f70006190435d828d0d96130c218846908ea114c04484e12cba05c4398858b11c2237c41d89451ade258c0e081ab03863adc7518eb100a64bfc1a68da692c73af47ed803b034e06fc0298f311f724e1cb9382631f41251600b80f70006190435d86cb098610c423a80770092585c0fb4731802e05c432580030c821aec14686cb098610c4234847508a6022c03b84e12cba012431f87312c2e3fa47ee8c3b16da))) (q (ReplayFast.packedGroup 6 0x3dd41af8fc2847b000c055819702b2005c0b486432a1e1514b7097530271065e00180ab0a8a190ca8788a1020a25cc0ac853d08e6005c0248efb1dee185407b819700ae05ec58b9339011a3bd4776824f00a6115c0b793b8832f005c00180ab0a8a25cc77b80f70a7a3bec30a86432a1e3b9c0ac8ee1032e5924b708eed26a2096c77483632709065e00b8163000602ac2a289731dee14f477d8615020a0564270849108e60124c44933900b63bd422b8a7c82b3000c055853d0a8a005cb1980b1310e056477d81c31de1056600180ab0a7a005c0de81bb1f7102c600180ab0a7a15143408016815739b400b86430162065c0558fe7047a098412e8f8d2a1e12d2055c1970162093c055800302b24dd49df80170d861b3435d863f0c861904146825d071a12dc21884690a62091c4ec85732c3e0894a8783452ec115ce7738f5f1e063d7430d8113144d14c63218f672a1e4f621c6c017032e02c4146825d0156093c130838d096b5914b4b894d25763b9a1c6c6cd0d76190c7a892712c3d0a360cb80b100d2019412780ab000605649ba80170c865a7477e828d2c3e08941958345052e3ef40dd838d2f523afa1c6c1971dfa005c0ac80ab0162000c9ba969d051a587c1a28fbd0376190c32084b72a1e10c47b3846926b256541b685cc851b019400b800327b22e3c7b2935905a209641ae836d1f223c6444496db1dbe20942c1880d1e66622c2b98ebe847b3f9c12e8f608163000c0ac854b01623be400b96cf01560a34219800302b24dd47ef80f7277e143c797823d0ae63aea11ec0b1002e000c0ac93752d9e3be47ef80f7051a00f47f38fd92e8620ec11e8730851b08f400b800302b24dd40588fdf01ee02ac1c193bf0c7e190432d8469099210c42a585d9092212dcb678ef909fa3aec32581b911a2263c3f9423d800605649ba8971002d02c6001815926ea005c0f396510156000c0ac9375277e08f40588017051a12441c684b5086605c41c1864b0fe912d60ac800326ea4efc055823d0c820a34248854b071a12d42188085086602c400b81710ae65d3405f808f0a6200f428787f31e563b1440596f08a6305c477a8ee31d820b3c2c6880a896b10cc00b817100064dd42988ef7007a581a1c6c00326ea005c540974d2d4d0a36001815926ea005c1c6815900064dd49df80ab016208f41468433002e05c41c184b5117a192c47087ef274e19e449b854b1de924de9ba854b1dee3b8c26581e11d812386219801702e20e0c325806f11a6238245ec00326ea152c25b8ef71dea132cba68ec0896b05640019375277e02ac058823d0866005c0b8803d00de1fcc469883b117a238425b9607272a14c4281867b0969238600193752f2a3ae245ec0170e6306e40fb4679834e5d9a325c03d007e00ec49b8e9c8867311c4ec966a851b005c0b8800326ea0a34219853109fa23442c6c8df291114c600b817100064dd47eb80530abe3c4c0ef8f2d0a1e152c77b450f834a1632219c00326ea005c1c6c0e515025a9c04b9786851b05c42c588db11660a3407b80f515023f5c7c5843f11124da2146c58b11c236d4b7d8fd6847b000c0ac9375002e18fc320865b08d24aa426484310aba152c24884b70bb208f4b53828c847b0564001864108d210c425b854b26ea005c30d9695047a3ae2146c1710b1636d44728eb91dee00ec0dc898f00dd02c600b8171000605649ba863f0c823f8cb4e80f70162196c23492a9099210c42ae84911b6902c600b8171000605649ba969d01623afc1468fe301ee4efc7ee805300764ee2058cfdd00a6005c001815926ea3f8c07b969d02e24efc2a58efd007a10ca055c00302b24dd49df80170c8230bc05880ab071a3f9c7f18ebf2d3a03dc2a584b71dfa10c401e84691fba014c219d6070fde173440a80a72b2e3cca1c6c00302b202c40558017185e4dd49df86410a960e347cf8f9d1d5a3bb430d80f7096e00f421884691f36014cb0387ef0abe20547849597014e3c8a1c6c00302b24dd42a58433016202ac00b8c2f277e143c0ac80030a964dd400b85311fbe3be475d80f70ae60e343f7977f2dc914c60ac80030a964dd400b81e70f2e14c430d96951d7212dc2b9974d2d225b94540858d822a5b2a298c1590006152c9ba8017071a0b6c07b8a810bb25d3475c44338c7e00f477c87970865143e0018159016202ac31f804d0a1e1e5c55b830b1595143e75d8edb096e5d321c6c159002e000c3f7806f102a239491f8ef91d76565c2b98f2e81630e34130826304ba3df40588f52871b3e8c12f825b1f223d94058c54b260d02ae055801701de000c0ac9375277e02c4146854b2e0e3bf2146c017000606e42a58efc8163056400b8003051a02c40dc854b1dd902c6001815926ea0a34055801701de00ec61793bf01623e6c02993b8851b02ac00b8c2f000605649ba93bf051a0e342a58ef8871b005c077803b000619043cb82db0a62152c9ca80531de90a3600b81b92c8902c6320846908621764b3f40ab802e30bc001815926ea4efc31f969d032e5a540558f9f04c602c47ec92a90afe567c78a40b184c6005c0dc80ef0076190c02997430fde1ffc40a9599027248e4007832b1ec222f405840ab802e000c0ac93752d3a065cb4a81b901de00ec61793bf0c363e7413180ab047a3f5c02987ef102a047c0ef8f12847b) (q (ReplayFast.packedGroup 6 0x5c07b80f51f15031e4ba80aa817302ac4ba8017000602ac2a286bb0a7a13843658ef50172130c0a680b1014e3b840b18491019e3bac07a8ef708ae3bec30a80c70a06234c41f81f4829b000c055853d0a8a13842488017019e3bac07a8ef501723bdc22b8efb0c2a031c28188d3107e07c2063c0cf000602ac2a287271dd502e600b80cf000602ac2a28eeb01ea14f427084910c8625ccb198e9d018e3bf49938eed02de065c0fb8839274e02e414b829b0fba3b9a063c003015615144b98e9d002e14f4b1980cf1dd603d4270849108e601240ac8eed030e1ab40638ee902023b040a682d50ff64ec4c454159819e000c05585451dd609844b98e9d0076005c29e963301ea1384248816f2e861ffc0a686791d82078477140c7819e000c05585451dd625cc74e80170a7a58cc23980490d9a1aec31f818726023ba432880c71d82015454e962704de3b9c14d8b06818f000c055854508e6061c02493011dd2194474e80170a7a58cc0678eeb09c2124436186cd0c7e031c0a682d505da1ffc4ef8851011a56ac13782031dcd033e00180ab0a7a1514270847300921b2c35d80cf0986043496a81951dfa056477a823d04c6095c77697551dd105660678003015615140ca8e9d0d7614f427086cb09860564248863f0cb62c6426495411d8108f600b8195000602ac2a284b51dda05bc0678e9d01de00ec23992d51dfa08f40ac805308b64ee225ac017019e000c0558545032a3a74077803b08e61aec29e84e10d96130c96a8efd021a0564248804931124ce476080570096016c0a68ee11dea1ffc0b19574832b000c05584730a8a033c96a80170eae1d140ca80ef01d23afc74d9889260e0d5c7568ea70666055a0cac159096a005c0b4823d032912d611e8003015614f42a284e1019e056431f84fd096a15cc75b8b210cb515ce27e84b5002e000c05586bb0a7a151427086cb019e130c0ac8491051a053405580030c7e15cc58c81e11e5515ce4ba8ed689fb000c05584730a7a151427080cf25aa056424880171d7e0a340a68f3303c23b7a25ac053002e05a401e86bb000602ac29e854509c21b2c06784c3021a056424884730092116c25a88230fde5b2c40a800f027202cc1958e9f2a6a015c753933924723ab225ac6bb000602ac29e854509c21b2c06784c3021a11cc024826304ba095c25a8ead2eaa3aa225ac003015611cc29e854509c24b540ac8491002e0534acd829725864f644448ec8847b033c00180ab0a7a15142708491002e065c1c68ebd01de13f47ed84b5047a3cc227ec003015614f40678ebd0d76151427086cb09860564248863f0cb62c6426495411db912d600b8003015614f4067838d1d7a03bc239854509c24b547f4819702d200f40ac849108b612d476e814d0ffe4e9c40b97431f2a047c1318f791e2e27647d044b5800602ac29e8473019e4b541c68fe91d7a065c00b804900aa22247118f792c3a3c5a1c6c617002d0a36077823dab2e53bc33c4197800602ac29e8545002e185c77d40cf800602ac29e8545002e25cc06781971df6185477b4197819e065cc43800312e602ac29e8017047a0a3430a8edd1e62565c4ba8813119e39ba146c017000625cc067838d015508f600b8169019e065cc438105000625cc0ac80ab0a7a11cc2a280490eaa1d5c02a809711124d54088812b02f62c5c0468c471cde093c13a823d2d96115c22d8fe2847b005c0b48159000602ac02a8049012e4d54088813510362234c4486432a1e25cc07b828d1ebe0ccc7ce40cf832e621c00189730156151400b80490eaa1d5c0678a8100aa025c9aa81e30255033e0cb9887000625cc0ac80ab0a7a15142708491002e08f477b8ee3096a3b042b988112762234c41b81ef00d613f406784cb1de915ce00180ab0a8a18fc1679521279e3bd225ac6432a1e000c0558545047a3b9c4b98ef7032e621c450815908e6005c02487550eae015404b888931124d547748eed02560144128816f162e3bd422b95a8847b000c0ac8017009208f402a809726aa0444b7b423d832e621c08286432a1e000c4b98159015611cc00b8049047a4ce42c684b50ae63bfc321950f000602ac2a28105009211cc99c8197310e59d44b98f2d0eae1d141ab86c30d9618fc0bd8b17011a139c13a82671e3e3cac79984cb195115ce08a96f6896b005c0b48003015611cc7678ec51db23b24761825b162e3b5c02984570a1d08f600b816900ae016c2b98583000602ac29e854509c2124400b8f111d86115c5374197820a190ca87800312e6056405584730a8a005c02486c30d961d5c3a28359032e08f4c4493391502015c02d84e7096a15cc2c68f111d863c0c78684cb066a27d22c6c0170b0705a4ba9811e8ae7005c5408003015614f47f0974f1e2512d636586c300b6139c02c804b00ae005c5408169000602ac2a287450eae0d6429e863f1cde12d47af8fb11e260cd4a9f8a01086e27d225ac003015614f400b861508ae3d8c78b8f7904a2208a11ec017032e05a400180ab0a8a190ca8788a102b214f4b7081391032206c446823d051a12d430a8f631f42096c4ba8fdb00a6115c9c344b5802e000c055823d12e60e3629e86171fc10a360018973051a005a11ec0030156065c0ac801702d2190ca8785452dc204e440d888d12e608f4146c06501ee2a047ce88890716) (ReplayFast.packedGroup 6 0x3d7c54088891eea0154021809726aa044467380631082211c40c80a71e26064c7e140a79f62010c053838f2d523bdc19a81328327018c1b295a280bb190c00b950f01d2000c05c805d1dbe3b24323818d1dae064c0cb8edb047a01649a8835d05da276476781f10f2e37ac21b815b1c2d0bb676d8ed703ce000c761956f1d8258540f2423d81d201740cb8edb031a3b5c001801701723b7c321950f1d92191c31f8ecb0ca239cc05c87911dbd07c676d8edf0c7e3b3c0f5c7971ce5065e074805d031a3b5c001801701723b7c321950f1d92191c02180e50c7e11dc0cb8ec3031e3b2c3288aad2672592476783631a31065e23b800301d201740c68ed70822005c05c8edf0c86543c76486470086019c072805702f64ce40468ecf04ce3b2c3288195115e109a0cac20300ce019442a884911ee08dcb7f83870d21064e00180e900ba063476b8411002e02e476f86432a1e3b24323804300ce0394264819300ae065423b817b011a109c13388a71d9622ccb6c41958086017432180172a1e03a4764818d0326015c2648ed7000602e476f806701ca107c3aa8745032a065c7658267011a05d44398ec0832f000c20886472e2a5b620cac04300ba190c00b950f01d23b240c68193014e132476b800301723b7c32386cd0eae18fc285819513b20fec7658ed3077e5b6432888b51ab6210cb7f83c527850656074805d1db6000c00b80b91dbe190ca878ec90c8e3b3c47e879703d62ec20c9c4c901d23b5c001801701723b7c323874b0eaa3b0c0c984770a163b6c2c2855f1c1207ac5c6419381d23b0c0018411002e02e476f864700ce064c76d855f2e2a10e20c9c0e91d86000c323801700ca039431f818f1d965b6432888bb155a215499c95431d9d063e02c9351267259220c6c4d702b1053626d815880bb01743a292370006107c02a9615019f1d542ac40ab8006107c9ab86510b9d017602a8043012e4d5400b88890172190ca87805d01ca1d5c05584df01c60b441e0814d02b2078c08880030d961d5431f8eff1e063c147888c7f249e080c20895ab1ab616cc067884e82b318fc3208cb2829b005c05580b903c63c62067c003008218fc10186470fc2063471d40b988f24b52055c09701ca02ac26f80e28163104421c40ab8c86005ca87809700aa010c9aa81110eaa1d5c0a1812b249e02ac444806505a2033c41380b110aa3c7c78e80b92ad5033e08880171112015403180e52cde05142ae8149019e0d941b18fc11f2e5b44139817f153a3f12067c1111ede3dcc1b096d11ed23ddc1398692816306ac00b82d1012e02f402a804326aa044444486432a1e019c0328003104e208440f8855105a22a441b80b101723dbc7b683a503e2064c0c785b70026108a05cc6432a1e010c03280e506ca0d8c7ac8f97040609cc993817f046a02347e5846b0ca23f02058c89f10aa02e40588f592ad63dba05ccf6d2ad63d5a058c3a507ed02ae00b888900c601940728f631ef2080c26f80e305a23f1c1b2809f90a6051200bc0f501ee192469c8f8b012e005c9278f8e802f03d469c864900aa16d407b8f8b002e010c04b93550006107c36587550e8a15642a89615027616ccba6849108ee010c04b806300ce039400186c30d9a137c313897501c63e2417584111f0a1ab42118f7d1b36229c1b0855d103e052a00bc1e31e0d000e0018017019e027c69c89730299027e0ca8003015614f400b85450172027c75e9633016205a4991409f800625cc04f8017015614f40ac8195871a027a0acc61f1fc102c604f8017017205a401e80cf000602ac29e85450c8620e441e881502b258cc05881bd12e6029c7f08f17009e044c09b8975065639bc22b9387049e089c7b182591f1d056600180ab0172005c40a9597013e14f42a284e10922031c08f815912e606540538f130c2a3c5a0cac09f000602ac29e80171e5a185479841599d46077c74f409f802e02e40b4803d019e000c055853d0a8a1384248809f12e634e4b198159032a065c41c883b018e3aac63c8eb6832f005c00180ab0a8a14f404f89732c66033c69c80b902d207da0cac159013e000c055853d0a8a138431f865b0a0e23f20acc017000602ac2a2853d013e25ccb1980cf1a7202e40b4819502b25d4400b80030156151429e9633019e34e405c816909c2124440a80c702723ab419583332cb63a9a0acc017000602ac2a2853d013e25ccb1980cf1a7202e40b484e1092205620cac017000602ac2a2853d013e25ccb1980cf1a7202e40b484e109224c9c0accebf02635d44063d3a7102a04c4059409f819e000c055853d0a8a138436586bb09860534736809f018e3f8c7c8819504be3e8a063c09f019e031c0ac826304c23df2063c46508b6031c7eb415982b2053405c9707002d0566736814d0d76000c055853d0a8a138436584c3002e02e40b4803d019e1244058837f037a029c2328f8f1c6a3c5c1308503009e4dba04fc6bb019e39b40a68003015614f42a284e10d96130c00b80b902d200f4248863f02b2027c0ca846511fa59142c981bd255238d42199382832b02e400180ab0a7a005c7f48195037a014c22b8196813f033c05580030d861b3431f8643049e3d9c04f82ef048d065e00b80b902d2143c4118f33014e3c620cac0ab12ea3f720acc0ab1cda000c29e8545002e0dfc344414d819e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x493c2d98f4b083e1d140a485c70b8238bc313855082933d2c001841f0eaa1d145cb85510b72189c5d040b9805a493c7a58f1b0006107c36687570c86543c05c80bd26923cfc1df81b7027a4e5a099c133002902de00a80170006107c31f8643016e3d1c0a4895300ba016402d8ec701d63ce4a8780b926924d8455641498006005c00a80b71e8e48dc08d80cf883e1d1406740b7802a005c0318643016d02b600a801700c6190c05681491e8e02de07680f91d8e3ce402e82172a1e02da0a4c01501ca02b41a794d70006107c3aa8745246e052408d85588293005c31f895300ba01dc02c805b15a23b1c9b080eb25aa3ce2056c015015a04ce02e81e4815b1d543658015015a00b43ab812b249e16cc00b8f4b01ca4ba4a6b80271e36000c20f874b0e8a154409e8693029204cc15f969f06b63cfc1be893d036e2d42099c0e5002a02fc24892e9022e005c03180670006107c09982bb1e7203ac763814d1e8a104421188a726924c9c135893d2b4505265d98e410b76189c72d413388ee039402180170d9a252c79f80b9267206dc7a691e52c7902b600b8f1b002a1d2c36687571e8e03b407c8ec71e722224ade8ce71e6e535c79f83bf1e820e041b283a519c902ae00b8f3511123cdc19595111082064c7a0405d8086190c3208884802b017400a80f101ce3b3400b81db1e71005600b8159002a0d749a884011e023cdc1b28f40802b056402e80e7002e005444484011d8d00560ac80ad017202ac0998149002e018c03380650006063c2008f491e6e4d847a284110abe10f4b8988bb002a5c120c7c159002e10047804159815a02e405581330292056402e80e7002e18fcb249351031e07c40c88f151e323c2463f81ea83e33cec31f8f491e9a4d840f5c7971a3d0646b249351017204cc0a4863f2cc2347c68095190abe076c76b418fac924d4405c8133029207c40c792c32cc20b6cb5b94d70c7e357c78c418f8c7e063c78a8f1918fe0bb40f5418f8322063a0f8d64926a213520c8c003083e0d8c7b98f7b0b9e157c3cb8e1682671d2c3aa81330b09063e7cf83631eed02b6055815900ba03c407380f3002e3d1c7898ed91f1622247ba84011f3a59241b18f9d1fbe1aec3a283ff10da1edc06d879510be34a2055c05d01e203cc00b80ab1e8e3e2c200818f08da017407980ab01e23e2c0738ed911123dd47898f9d2c920d8c96a8fe3015a1e4c1c8418f80ba03cc05580171e8e03c47c5840125da017407880f31f16039c76c888927b602b602e80f301e23e2c0738ed911123dd47898003083e1b2c35d84c10c7e3e74b24836319d602b45a540ab82b2039423b85190156017407880e709be3b32055c191030a056402e80e701ca000c35d863f0e8a02e4055814d1d863b7c20096491d9e4d447658363031e104c1368ec90c8e34341ff87b71abd063e001804703e2283a055c401031e02e4b24935118fe02ac1558edf1dae194476540aba6a21d5c0238045317e08f40558e9313f60ffcb59423d8eae62fc02280471ef6591c7d1836313dd063e05c84770eae18fc0c784012c9208f41558047008a2aacc5f8a1113fe591c176c003083e191c2e7963106c63c0a155c05508ee4e9426f9576847b5924001863f1d863b7c7658ecf06c6284c68c8a110c8e4e941368ec8831f000c31f8889031e3b7c0238aab03e3191c764419188ee017407880e7002e0394001841f0c7e3b1c79c8055029a02e44448f3726c2064499c804726922aaa0c8cf4d1e0218fc79d964906c61e4c68f415980ba056431380f3002e18a47a3415980ba03cc00b8003083e1d2c3aa874503e216142f4815903223d1a0f8c05d002e000c20f87550e8a07c411e82fb05da0aac78042fb8c563d22176c60b01e2039c00b806300ce000c1768ec71e723d1405c88890822157c9b0948b08790bb6001841f0eaa1d14155c6310aa108f60f8805d01e2039c07980171e8e3c4c7eb8ed91f163f7c444855f047908e6001841f047108f67ba86cb0eaa1b343ab81d32daa3f0c9b38f2d31520d9466f8b45031633f20f8c05d01ce03cc31f8641029211442728ed8832f11b42c9844c832318942a8405d80ba3adc00b8ea512ea076c74d80ed1d720524099c46b2cc9029eb6e800280bb005c752805d03b63a6a02ec05d1d3e029c00b8ea501d63aac74e806303aa0ffc7518eb105f654fc19583352a6a3a9a053c0ed1d7203ac75580b91d7e005c7528e9d0226000c208806300ce107c3aa87450ac215642da81d507fe3a8c17d8095023e55ec4098819105622b40c884270c8a328202ece9f002e3a940728003083e1b2c35d80a70abe3aec314805d1d3603b475c84770a820aaa053c0a71d7203b402e8e9a814f005c752800308223a7c031806700ba3a6c0758eab01723afc0ea8ea3022e051c41288b9087a194475493510802592202ec01703b63a9200bc06701ca000c07780e9002e0174b538e9b0172222475f8ea9029a3adc2088651014e3a7c0f08ea3022e04cc21e95912cdd04ce0a68eb70abe3aec26f86271b6d029e02e80ef01d2078c74d405d802e03dc02e8a8119ce01544448fb11eea029c0cb81e30265065e321950f1ebe585477b96cd052e48f2099c0f700ba3c4c00b8a8111123dd46738fb10e961b343ab8f2d077e06a47e1838106ca0e9459f40a781ee017432180172a1e) (q (ReplayFast.packedGroup 6 0x28246d289cc89c31a0c33a8ac288471e7cb9d41f18dca07c210fc42312c2087c56c4423843e108c96389c2884713842118aae89c34e6c5284423933e1b9431b838d050e09ec383879d08462a0c241891b11da1f0c50184b31465108e9cd838d04f61c1c3ce82152e620f4495b848310b2108c96983f312710a1e0f589e0843f07ac3e789e5043e25843e78ae4843f087c27097eb0ede1f3c1f3818f096657444e397e7143228e452a830f07ea5d2c4d2421f8fa61f3c0f5807900fa0c341f486ef26962ad410f96c30b6a17742e886370db20a1c52a89a5150e28e4241818b2e3d13863e7850709c21f3c4e3450785f22ad450282150a0e4e6c52a4507808e010c82480af134913f6198910289c30fa4bd344d593e61b8c4fd40b9865e02e2261c043008e0a1c1ed95f2896b218435b44b3808a011c3b783d9258911ae1f283d9136d113618883c08873189c25f443382b60dda211c043008e291c51483dd2bcd0f7e027882283d70f7c226843903d50f7e226842303d6176c1ef934b0f9e270a1efc42303d611342198049008a176c2a988c50f9e2abc501899f042a02bc1ef444d8866108c0f5879d089a0e34b8c8923156a068454383c30dae1bbc31b86f9138e0f744d28a3904fa5cea226c44d03d510ce0f5843314aa4e6c226c96115c910ce0f58433273610e63e787c915b110ce0f587cf14a110ae0279420884707ac63881eb0fa21f3c54a42ed8cf62aaa0f5c2ed15d22b7c2118a5b273607aa1fbc07b008a012403f83f688470bb45748adf0846007c00e807d00fe10ac1c686a1151a1f6c55285db26f229044d681a30b7e062c8d1442b85da06460c88ade884701ec03c807d00fe1a0c55e43f78aa657242ac43df8086011c0249053209a124c313904e871b149402280490ed60e321e0c637276d0e4610a95e685db0bb496e837d80f60114024807f0e820df21c6c5d50ab10dfe87c9043035a45ca176c04500924b743a0874d05da18842ab437d8e9a1e1c2cd855686030114024876f317e0bee3ac855885db011402482ab8e821d342ac42a5a356478c32391d8847b43ecbe591748467401487781a721b907c631b891d10b2501a0f5c7d515e106460c88af0832753441e293de83231f54574418f862e0e54c5f415980b2015436986c705e5055e07f97ee82a311a4c27414d83320c9ca7641498e4a1194a1340d38a6e151c3ad40b986664472056c7db16b102ae055876b16c102ae5ae87d516bd01763ed8b5c802b39b4055805d002a02b478980ed1d8656f4a6b8f19016f18fc6af88fc815b02ac00b805d1e02005405684b32a0a535c2f085fd0a2102b602e8f190156005c78086cb0eaa3c5c1588355016e3c24056879305b60c042e38b9a816f005c02e8f01002a052420095bd1e0e03ac76140ad9e323c243c983011c9d02ae00b805d1e02000c20f87550e8a02dc02e8015002e3c047368f190006107c36586bb1e2603b4761974d097a18bc0698f1480bb000c20f87550e8a02ac056805d016f18c40a6405d802a02b402e93bd096603940558003083e1d543a2855108ee146430196b080bb02e405680ab002a010c001841f0eaa1d5c321874502ae056423b81850ab20174a8782bb265e0d4c013814080bb000c20f81570e8a1d542ac80ab02b202b405c801500c65ac42ae805d028e20844548975015a02ac033800303b6180c0c795e90822230202ec18508ee05443aa86cb0562535c3ab863f0e8a044408b805d028202dc1f283531d220884972805b13160a940c781d51e66194478f418f9f1203ac76b41598472055ea6b80ad015600540728003083e1d543a284b30bc202fc01681590aae055c0be83e5028105662fe95e882af005405684b301ca02fc01687570e8a1d5405c80ab0006107c321855702fa05041a9950f080902e605680ab002a000c20f87550d9a1aec3a280b929ae055c31884b307fa178420085fd058e57a4b4f855682af02e40a480aa829b18cc2a841498006107c3aa86cd0d761d141fe8401058e5a7c2ac40b98156060c056801501ca000c20f87550e8a4ba49de8025005a12cc2ac8551028211dcc2b40b79f1e03ac76e40ad8156005405680b70172010c56e40cf819e000a05bc0ad0156005402187570c861d1456e80b72a1e0ffc1ab96e10c7e1a5c0ab8edf01da3f8a099c6bb0e8a08ca056c0ab002a02b435d86cb0006107c0728133005a02fc25e863f0a82176443680db0d2e23ba099c17d0eae190c3a2805d028202dca8783ff06a502b60558015015a017405cc401016f5af476680ed1f1502b6b4f80ab002a0394366802d07fa10044a540ab802a005c0728003083e1d2c36587550d9a1d5c35d8643015a02dc78d811701723d1c07680f91d8e3ce402a809711120174ba695bd2a1e339c79b812b097a0a5c79a8f3f077e02ac2a08f49026609cc98b842b1e9a11bc7a083811e8a16141d283650abe337a099cf3f2c92479449e8c87079e2ca205cc017016e02b400a80e50eaa1d5c0998027005a04ac9748159029211e45bf8017002a02b405b8f1b022e04cc3aa87570256039401692e90f5602e479c80eb1d8e05640138149031e000c0a68f45082202fc248806300ce24f4ad188a70845052600b8003083e4d240a4418f88f209ac98b880082b300b49278f4b057e0f7a0a4c003002e00543aa86cb005a) (ReplayFast.packedGroup 6 0xe362088455084d0df622e804101ee05bc3f743678076039c3f1432d8f520c64af643018f1e056c2c242ed886e54aa153c7770df610dc33d82878ca62424267421f86ee52f41bd41eb81c21c549ea419188ba1194947418f88fe1bec26740cb86220e1c1fb40c9806200d40d1407f82ce051a03ec4f709de34ea03dc3e12589012600e80572799011e1b096da808b4a1483d849524fd010e5b885c11b31008e13e82a727c90086020849508ba50f200ec21f003a01ec0c780450042290418a8a1c80430074022830f317e1dbcbf383fb00fa07ac010818f048a032c03d8043008e01fc998869d00460c544e98a3908d6356c33a823120b247a414d9210804700740c78a1905da008a022c01d031e008c02482ed008a064400e818f0046032c3b286e1043e07ac06489eb27f209fc9ce83cf1359032602480450322008c06587650dc207ac06483cd04fa4e743ea83ef13c1032602480450322008c06587650dc207ac06487af128e1f5496993e513c103260c8802307860f3c4b5801d0ede5f9c3a78043008e1f1c35c86c9059901260c880c9070600740c780cb043e07ac57489e514320fbc0d0939f26622b22022c0230f5a00740c78023060206440648383043e07ac0228ae913ca4cc41f783af159101162da80230faa0a1c0c887790046032c3b286370f3600743b7804500924f941b38894832301ec0118a390faa28ca064c01d031e008c06587650dc201ec10f81eb008a011c1a883c3032229044e98a0b147203243d7894f12165cbc9988d5a8193032400e4191803a011c022835107ca0f0c01180cb0eca1b842b9819103d6008c2e7801d031e008c1f7830194320bb63ea8a14832303249ce40cb80462abc3ea8ab4819316d4180407b8966007203cc27b079644243f693e4804701ec56c807b03d627a400e802305ea0be44e583e52f4d008e03d8abb00fa01fc350807b03d627a437e821f15e20074010807d0966063c51e8245143609fc1f797ad27e62b3a00fd0b924960b64908401d80f607ac00f80230ba20cb42dc801f0faa007400f838d00f2130c4e3850b156901e62c68a548047064499882ed003d007601181912662007c03e807f0d360bb400e807903d60df407190c5004201f40f581912662091c00e807906fa038c1c68045008e42bc853909305a60cd419990b9217e0fec85e4023803e0cb436d802100fa07ac0c89331048e16341be838d008a010c03f80231446298c18983c90d36298433984e1224a41f406481c72a81008e0c88605003e0cb436d86fd06fa01fc011933108960e3403e869b01960bb61768ab50ce62b22065c02100fa07ac12384cd145e289421b80cb244d13363cd83c904fe13849408fc9298e133499e44e1808a011c16b82d9243647a4882921106660fec90b432d86fa01fc01181912662112c010807d03d6091c00f801d00f2038c03d8a6b159e2aec34d86730c0a29dc21b9227218e032e16c928081931d9c312401f803e2abc0c8933109c2068200fc07b15b22abc37086370042007400f837d00461f040f589e1032201f403f862b0c164cc4225869b1586068406485eb14e503263ba838d0ece1e6c2c6801d00f207ac1be80e3008a010c0238943086e241c48590812252431c90287e7065a0cd406580c912421ebc28f85ca8c5701ec56c8561152918961e4983e8b1b16341be8a6500f629ac3ea8a688b9f173c4f045d193d2173e3ea89e48b73064403e807f26621a7a2c6c58d032201ec2f986050bfe16dc5508a77151224bc47688cb2662250456745b78fb21f5416d458d83220e3403d8ad90ece18142ff8a7315064e441ea899e8b071b4c2604191843e06421bec21f06fa064603d819086fb17bc1be92a08ac31f643eb81a08a0f1e0443f438d940601ec50387d514090d9e499855880f701ec1c6836713f2280c3ed8a04871b141c3b7838d2fce1d3c2b0407b86560e34283807b00fa1dac3db86b90b06538c1cf4583871a1dac3db86ef00f207ac03e830d080915869a387b6871b0f9c1c645538372069481144d58c8e1a521c2c27f07090bb627082ec87ef1da4a5a438d87d20f0c1fb85b50a0e23541b381eb00f601e403e807f071a4e6c2a9896f13a227e44f889b313ee13544f9827f2579154e28388d5071a0d9c1be939b0aa6163418985730b0629542b08a868b1b141c0f589d3145a288451489b709061e7cb9887092542288a2c1c3130ae6160c524856114f5160e2b987a10a0e0d9c0f586370b06275c4de8a470dca085495b88590f8e5ff43888a830fb6373a2c1c5730626062c1d985612e2e26ea2b9c1eb04fe09f44d84561831650ec1d945538a0e4e6c1c688d506ce264c4d2898d12fa26244bc86370ed20c4c28786051309143e3bb988087ef0d9c3b583f6817302e492d83352229142e0f58079008e01f414b82f9042a0c348f84507843e2ba41b38aa50fb62b7a1b3c367132607ac4ee821f00fa01ec03c807f157a010c557939b1492248c37785ef061a26fc530851505f202bc277906086cf07ac03d807900fa01fc1b389e512da1a84283939b13a9141e0f589e10d06087c4f585e513ae010c2df89230bb61bbc84480af13610d9e28386370c160d9c36c86fd043e2ba42f28a870f3e26949cd89232e32295437783c309065d7c4e34507843e17cc56f876b2e32231434194d90786))) (q (ReplayFast.packedGroup 6 0x40a24d9c4f7136525b64b68bf0870b0be41c249d9835a069c87849d784fa1bacbce84a11b9d275607f808c87c309641b283e093a7274c8e08619237d274e30f861d24c91a9e13e86a693a3144408749cd890e1c3427349cb80ae01641bb4329805a0ca24e3c31119c1270e02c826b01192656094875b28ae068a14ec29d132901e617c8078938331bc2778c54937f18240ed85ca937b13dc2768b8093772e945b484ef16f526de31b8972936713bc5fd490187ee240495849b1853e26b6323894e934f13cc59649a584920bca4cfc08501160c324cdc07d29ca357203ec07d1a6213cc697499993321c9c39191a0933346143909188932b47f414d906e93270c5413e83cb0d4d25ce1e58972931b1b0435c942292db2f2c1fa8bde92d725ac4b6498ba066187c8274989808200fc01d904c930b26146b18d1707de31d24c2c98518920fd4670498587e60fc4621497dabf608ac18282ea9123096c448497b92f6187430f928292f7474c30c91d092f35cfcba081a292e709f4375842292e34494199926092df191c230951492db2f941f78bce92d70fcc1f88bc892cf1b049af494f929e309c61287cf18452596ada81e492c70c6c112495fa62a0d5a4a7c94f0be6305a4a7cc250fb6308a49ec58911410ec613f83f3076124163ad8551083e000a43dc3d117e11f0e3ed8cd6888f4de446a931f088e331466b87db19b519c619381990775111eb4c893d11aa0f744af84471c8639445cf83d110f63932287c7db1c99111e46a84471d02235473e88d507ba5c64482444792c6257c19588d507ba0854b8c95ad088e36fc5e295f5013608a4af3444786220e1c2238e6b129e2eaa223c3870ed218dc18887db1b762f0428783d10f86389c06586710cea21e474488c3088e4b446fb496391aa25944b18d1c92cb257c9bb85b511aa0f74372937912c634ac68b95ad19e22d4c2418d27015e1a0c27b94d12bc2127a4b1d5c70d824d3a4afc8d5186e257c9bc8c2092bf23543ed8c3292a71e7cbb949058fb6397243dc68329a2241443d80cb1b4a31aa4a7c6830f85252e288906e928330cc3ed8c36927b0f745fa493787a2124414b91a72a0a579a499c08928dd24b622f842682ab090c0aa49219826155248ec59305b5246e1a39680911f045444744b38b6a0bf46c98491096617241c749098c7210dc48f47ed87b21fb2479c8ed11e230fc34e4149862e0d4a04fc261029100461299583101603340078011013d23be3c9975c8887039cbe08d1a82ab1c34ac2844301c20bcc147828b10fe00e40aa94e691c30fcca7d48d3890616fc2d048cf880a09b41a948c98ada18221dac31503160ed2460cc9317d653446b248bd8fa61b9a45cc3dd07ce324a41ac3e7166d20ce17c81928f331dac2ab473d8ec22c543cc46a98cbe4b92353c92f03165692326c18b2e460eca250c79f30e10cee293841c855309f44aa41cf958e073c56987cf1581073e5638ac1039e29fc2f287db1521073e45c8acd039e26642df939b1499073e4cc88b9159a073c1e182a91ab62354b8c8ac115a61f4c54842a991722b341e583c713825fac4fe41cf807600f415486a90d4e0cec6ad818b039e20cc47392d30b4e1cf41d9433b85520cec4e086e515510cee15486d711722b341f1933a85530aa4397803b00820cec5268483094222fc47385a0867722e49cd8acc855300ec01f8041007a0aa40e78835100e193455442a98312062c6ad88b9159a00ec01f803d07ba0eec25292cf26be0c3c4fe89c104f20cec9f882a891732b043ea8ac687c300fc028962307c114b616b852c914b0d8ca8148a18efe10dc38084850a3e2324267438f85fa19dc71b401d803a0e3a44fc01d1539223600e9344882700742094885803a24b2337c01d0cdd21fe00e97ba8a5f00742974873803a42ca18ec01d0639218600e93388cb3007432c485f803a585a429c01d2dad211e00e95c4907f0074a2f482d803a506a415c01d2815122600e84888a4f00742934827803a4d52411c01d2601206e00e93048073007401c408d803a02323eec7070fb90a7614e8299209d205e62283f507e6338a408c76525d5200600e847725911fee0b281448feb059c2af84cb1b691a6e37e869a818f03bc06347ed8632344a357c77b0d5d1f9e0b781f68fbb1decac647cb8f3e629a3e1c76930fd1f063728dc48a0f0fbc283418f89de063a0c9c27d03251cc62748b768dc71efc60e46778b7619da190c64306410ebe1f783ae81631154058407b8ede01ea0abc2e102ad14b607496ee89ff1e2427f43a7862e0e9a191c3230a591b863b7946c8d5b1dbcaeb43538ede0d4a1acc76f06b11a7e3b796588d3b1e84bcf469b8dbe579234ac79b1f051a4e3b1982c8d131b1cc1c46818dee4fca27ac6fb09e919e63b493e28ca71d8c452464b8ec6533a324c47925ed004e0209702801b007423d82752749002624a800d0ffe02cc00480130041191615b923c8c631f2c551462ba636034a312c78b2f8d17463e782da8b9f1f6457945cb8d721afc27345b98e821d1c2c2458d91e625ea2b9c92f282625021abc76f06ad142e0d296f289c305c40d5861103dd133600e97bb26c911ae18b846a898700746b544b385fa5d8c5ca446b8f1e5092021c0431786393c2df8dbc8087010c2e485bd17350e2e0b5833307150f8612c82d32ad5) (q (ReplayFast.packedGroup 6 0xccc8fe4bf38fb62fca609d269240e0ccc89643d382d65b2a198c33506620cbc88040b981722aec5cf84f307920f4c5f344fd8666298a05cc0b909fa47e25efd10b24620ccc8f74b9faeca5e3473a4b219ab6352c6a088a11aa90cd68fa9111066a496258cc05300a201348564addaa6a09b415a94510eb52b4e01e804100764022342c2272aba2c8233ec3690eb61b3434243df95a62e7a0c8c67d03224a5c22a92928013002456e91bf16320f7a5e9c1e115992a060298a8094932924865816521d92f2e5638ab522aa0ccc8a24bc9993a13cc64d4b1d96522c7227dc4fb1d4d2b4e07a8ad2973f2b4c07c80f120812e7601e803f00763ff25cbc32901c50b1600182c51d563e047c889b11ea12a0e541910e8d1711b49f4468585de4d8a0c8c457032119f6342868b0cfa39ca58dcb1b04b6098c9044b8f971e49748ac8363243d2e3e5c7915506be45225c7c36106ca484a5c6c36106ca48525bbc36106ca46c25b6c6072b690bee3a482fa96d71b04c5b4b538d2e2c6434391c496a3058c0b7915496971e2410f4b478d2e2adc03e911d21ce0e948924b438c824f9a59ac99f13ea166a53dc04101ee29ea27cc04f09f12af607a8abc95232a4455e4ac7823e204c40a881f107207b407b80e9158d2b060b48ac0965f058c9d681ec952303e45484b2984c2096412f8a4d23f12c7e87b854123c12bce58f8af2963b293458e4b218c861d6a526c35b14992c7e22e846524a12c7612d826323e129ee22e93b894c3000c7f0849909f700fc32384612c7d0f7e98483df227d13e60298051228d00260048b19238a09748d2400989d24c24004806309f213ea004c4e92612298456e8a4914f60f7c0044b1ba3ee09749364009801244f227dd033235203cc00444f981e613ec27c9047207e191c6cf4b1984b6098c8d74b1780b2099c0464a4589ee13cc522431bab720c6cc5a4b158b6e32043ed8c729623077c2c2428385160a0c11242a1854243cc20890f4960f180451c46318fa618c255bcab715772aec16d431b86360d62150d0f71ff643cc845809108ba0a82524c16b02d2058489c4a479492291a452c45d084d1a36452910a8d0f1a34343867f1ce5275602a89d495e74954230924c95e3402c390901095db410439090468407080c63b4adda1ee4c2487690cb1ff643f4879816515b92ba62ac892124560232452d23122a222949074ae581ce03cc85b4adf8e42454a56ec26300112b66833872120c12b4e56980ef01ee4182569d03701e646e2567c6f305bd2aa6554909d01ce40da566cacd159e03cc0768fec959f410407390a0959b03bc07b80e91fe92b2e8bb872122e12b26850872121492b1e85d9097008e4302561d0f70e4243f2560c16f02c6433255ed5232a3e42da55dc67b1ca92ade51486831b012ad60b4932503d92ace8dc872123792abe887872122152aae136827306ad030623880c0955303bc0748ff0954b09f44844aa388f6166a550caa115ce1f3c57940c1820e0302550c9610faa2bb254ec7d3186d2a5638797c6938331444e08c52952303ac8504a8d895e59b2544c457253111a602d8469011929f68968a7d210d2a1e0b481ec9007439c8089103220a024c14d8802950703d48699103224e44a40b1825900252a060269094935b0a6c4d64a7f81d603c47f6441b88361562060d73f018129f60b4932518f529ee809903f08c20f7a53bc12102b929ce083851a86fb20541be4a6f8e4e421a535c2db0ac234a251cc58f14721742534c727225929963c4831706f1298e0b595af0271298687e83df2285297e2cd855d14b71ff4a80811e94ab182c45e858e919f10041a9950f056e00bcbbe44c18736233a167c6bb0d961302058c4cb059e56ec05840b381e61f8c3f993b10ffe5d6c27680b294a3410c0d99172949b2934528826104a6485a528ca4d2416095c9194a4d84aa098c12f92109493095c13191b0948f46d412a91c4948307b49d980cc947b046cc0b4a398c161f4c2c74a33882611eca294a2f8fa60b6a21fc55f2da2564421f4a2d84ce0912149c293007124ee11981bf127528a60d084f709e63612513c78b0b0923ee34188fa944b0c4c1e28193301e19e2511c1af03663fea119d3eb0465004616a801091230d8444843e1a036418c806905720a241e40b083e09443377c69d8c55075e33ca50ec51d1781286e216803880bb01745af4a198f9e2d8a46bc70111ad28565c98a138fb62e42508c7db1735283e5a18b49169a2d145a38b4b09e62282505cb2516461f6c58e4a0996a20fbc5934a0788e2146a502c33f25f5280e28f943130f128063b7863f0f1a5752261c1830216130a4ffc5c10b7a2daa44fc055113d15463a487590aa11b3e36286cf09cd27f636586c309cd219e0b5833310cd27ee25791b7006259324fcc10708e25db24fbc1712781082610494b6882f043423c851485c70814171805908ea4c541568489082d27d6043983493e713bc6b446af83161aba4f8c18b0766226c49a49efa1be45bc0dc902892db1ad4c604329805e0ca24b5c96b12d90836106824893d7022c28d49e9834660ca339c573124e19cc60749df8112050449049d784fa120c28f85a111da275c31c873b13be2e8a4f2c5d512921afcbb140e183ca038430449e189ee35a24efc18b2b4a614a4e3c313138d27768ca9197092a) (ReplayFast.packedGroup 6 0x14dc69c82f10f4a161c3b69433018a05041cf852919be06d4537cad90e4629ba609ce2305fa060455185411bba17fc5f9c38f18812f7e3919160969753045a542fd97be0bf43108e551be627941ff85b51c46161c3038c1317e6078c99896c107f60f741f383e906ee2c6458f8cde99a32bb456581ad15852fce6f989e51a72161c1fd83dd07ce0fa499881e5166a4b74a6095550066092458c8b1f175a35045074b19984e2f2455b8cd100fa28944d98bf2948f1f6c53543d380ee01cc2cd42a1963206445668a4705420f4c2db8b9f238936966d285c297bf2f7c17e86211c4616d43038c131332170c6e8974d07be369499889bb175a0cd48964dd185fa188469c8e231bd639545ef85330a7e1e941f3840b03ca061caa94c138c4238ea5efc2fd0c42395469c8e23030a076471a83fd1546512c30381db07ce0fa41158c130e262d2c5ef4c13a9c650cc5efc24b1ba22e3c6348c130e462f7a6e8c7271ba1395617e86211c9317fc2f04e3ba662562a17ec5f305f9322e11e8d870e42322a17ecd3905fa0ffc71185870c0e17fc6f98e3b0ed61ed4a6986b90dde538c59a812525ba0fec3c281e502ae337c11e8c8b156e361a71dcdf31c7631044dd90852256467c08a85b71786478407787db2ded38ee1c7823c85fb0bf43b587b50d7239242f982f11a7239543a68e3b15d1395617e876b268e1ed2724ce3508e6390615587c685fb17cc17e87410e9a248471a859b1c77061c2054e358c5255e2711c4770c4e387e499859a9c1f4cc4a1b840a9c131b1cbb142fd8be60bf2534caaf0e4629a217ec5ff05f938162db8de397861f6c5d442fd85e237c43e393310d8e562c17e8ddd9bc637726e9c36124cd361e6e98d8721ed37ce15d94009bc71c9c6f14df188ee146a6f5c63f28ee1cc26e9cdd31bb137a685b8723219137466e889c09bc71c8492b4ddda4a61c8c94f497798b610dc62a4725955e1c94534423d92ee08f26ecd19f225606948f04dd3837a06ac8704ab39332170c55981a50e4644b2346cbdf0d193746390801e8e6358a439887231f152ace8c2910b034a46e22e1d2f315650bf61c782fc8967517425d42fd85fa170c2594d1fa0ee06e48904981a24a06e483e412582f605742cd8125124100460b280108b071b042c1448d891a02a205cc9810172330c1e78c9099f733ec68f9073034e46426e2c1b70396407a67dc1a9038633ea106d2e5041a0d5a6d2c553163e1c946c04203990e44bc0dc908880435684010884d22ba4894901820324c5366e6598ab71966366c55d85c7173d27fe4ff8da5038206f48004d41a50e48a41af926896ef35045bb4d819a5e371487345539b02154c0d390009b8b06e48184981817213cc4c04db5a32644740d690749b570be457c4b1f963e369c80581a721c1369e0d281b920552c7e8b89041035a2c7a63fcc7f2121369683281b922192cc635d86cb0979131635d86cb0989258e4b193109437122450d833a852757d43388292934f269c598496392c60d426cdd1e124ee06fc8424c4185fa170c5ca46778d9a31020cfc19f10fd17262d685e0871f19dc1c785c90b82364a6c3c1b122e133fe08c98408ef31ddc3bc877519fd00461b180109503013c5404b29a22206e48344b1d82f629da511cb1d165247ac12e923292ef24fc87281a7201d24ee4bb8ede846724ec1198a232fba43526c0c55321b135ae81281b921b5359e16d84f31bae062c69f4d41af1641d40dc911c837706ec0df900a9a73022cac44d2f834a069c8084d21a3023a949708e9d034a3a8a68fc1c10356409a689cd1301a534663d2863f0f0a4bbc689c341191d33f613a89d499f706fc8174ceba08a06cc8ba4ce5a03a06e48684ce3a082071c8f04c799e963cfc0db8f1a976725d44fe4b51a016070489549ffa37631e487544fba7b259ac25f8cdf09f627fa530c6bb0d9a0b3227dc511002a217c5308cd12c620c240b784fa94c3005475c8f5f16a229825d0cba117661f5c5d84cdf93762e3c5074cd19b0237746c084ef1b3d332e35d86cd0595331e0c093212ab6034a659ccb3198e41d40e19088998f06fc0e0927a9967411c8e681cb23cd0b9e17380be995332a40dd81c3225d32a693d81bd223907266598ca903923fec0e590fa96af2d5c659ccb3037e06ec0e1900e9967446c0de81c120092d5e65481c927fa2d5c87d41c983925e648224ca9a0765e648774b77a39a43f40e2904695831a0c33d8daa94932b045244b65a3ae2ddc8a149bd8f4a04a42ff9816937726ec4de84f316c9322e6458ca1a1fa411c0d69176975b2eb4b21444f88da113a64ec1a50669326e0d69040991f0604a1444a7894e0aaa4ffd36126923d2c73a89ff1c7513ee00181c1092613ea645c93f225e321e0de81c1202131fe0dc81bd1fed31e60e3903698ef071c8234c7384fa5a3a635c6f91be10a3e17482ef00b21b4c145828f067530be6178c5198a24a1a634cc8b0fb63222629c71328653146934836122c125c64b89200988b0c9c01c4c439a2a13cc67d4b21874a2c8261dd1fd24f2191c9394b438a6a2d0c2184c2fb0be1a0c6634c2794520b6a612c16927110cee19d8038911f481c896926924aa468412c888e98472aec341867b09e637a260ecb9f16424a1c8d083a524f1305e06682d505ae487a19ad781150d0cc619883352232)))) (q (q (ReplayFast.packedGroup 6 0xbec96e946316690c6e01093312b1617fc3038d391c46077c5a588d517e617242db82010a524a14933836122bd0bae203988708150aeea6b81288567347c8e840218be60082157d3312982314a150c6f105661b52146c55322cd0a0e2e189991566069439241af905e151425f40b9927e08f40d581c11ff1028e07a8a7e812f342c72040218146025cb20860700424e2c9cd933129e202e42a285410a6e342c25f8b6b081e538c3e3874f035e07945b683032b7906be2a081812b1634e42c381db0802233c0a0803304925ad42db8b15173e30741508529051a184c5d440b980424cc4ac58607012e53c4b208d3927164e6c3d285870172101c1c181870b6e2e7c60e871f035e4b74a6087130e9e1dc41cf835904220a0c092823317421cf45e141af8b0e00849cd938b0c0e5904998958b0172028c04b840729e216dc60e8719173e0e0c17a81af162a532c18d8201055e2d842838bba855f2c54119828d16da0a820d7cd39098e538cbd240b980424cc4ac58607012e53c405182f52c8234e49c5939b0b0e07640ed8401035e0c0c4b1935b0b6e2e7c60e82af01720a348c942af9742269c586819316c106be69c93311696562c22794f107a60bc49c5939b0b0e0c3497181af10560adc1a885b7162a2e7c60e82a1051a269c5b08a0912e10a8684d82a123350a362db8d670fb635840c58e36835f0d2c998939b0f4a1f1c3a7874d0256286c14281250b6e2e7c6f18db5035e439c0e29030835f06bc0d98af0824b1d2c25d84a68147025c69c933101465304389943303b61022051d6412662562c010809729e234e4303938b2736161c0928789049610240ed80a285171bc4165412580424cc4ac5809729e234e4b208deb05e2181c9c5939b0f4a161c3e3882b16da10242028e3508e6342c29981250a7e1d6c1b480a2824b53c4998824b014716dc58a8b9f1522307204bd6411a72008405185450a8e150429b8b6b1a1612fc68c94e3024a02f415d802f012e269459a41258146151c01096410a82151468594e303022a8c29b840f1a3212fc69c939b024a50cc0ed95bd08160f941cf4125ac82092c5b68abd03c9028eb208d390c0e00849c5939b0b0e2b2c3a0874f0e961f143c287892b160a2c05194f307fe0c0c1fd83ed06ae0834112802f006602f4aaa8125191633442da8b1f04021c846978981226a0d948be4125941e2eb45c78b650c3e16dc5d440a3ab16113c1e98d3905e24e6c3d2824b061a0ffc1fd86f105760abc15a80a3091a083c0f28a1b024a044429e85b7162a2e7c1468de31a5e260484d82a185b245f2146ccd105410a2e0108acb0f0a562c303844f0f121f143a6874f0e8259041e98d3905e212444cc83452866076c0f180df0b8604ac50d828b05d64b942058187073e208c1f28473124256f42da8a6f1b4a0a345d68a82868b2b2c3c2958b2c8200843c487c50e961d343a08d3905e24e6c24887a504962b3c2058187073e0d142cd832b07ca24842da84b30b8626645378da5051a2eb44018aae959f34e4125958b2c8207640ed8abd87fa2af2565c02115964b74b208d3905e2181c3e3882b16da07940bd8acf098e102c15d830c9057623c34444c78d8634e43d28187073e166c23984c71a162db429f853310552b3e3b786c30f4a166c23984c71a162db429981e50d5a56fa565d2dd2c8234e49cd81851c6a07640ed83fd1546512c5a583ff04962af62db8201162a2e7c5c78a918e4e007a523cabd152120aeaa881e4840316dc5238d1480430084100882b0c420bc4711853f0a82181c2ff89bb0bc24cc4a6c958b175a03148f191a1210e44b4077833480430804415862105e214fc2a0802104660314a6c8e48840320ac31083d31a72388c29e85330a7e150401081851c6a0764551868b2896181c2ff81db15021784a7887b729b21ae435f86c12a0a538c3e380a915a61d3c095833b04022b2c4dd8bad22c2468493c9287210e4a4c94b811701260e94208987a95972b2c200896304562b3c19883bd185e31a2567cc2700fa308c5e483c71b692b2e4cc8a6f159606b45a34acb933229bc0d981ad223120ae2f985ff004250547028021282a20ac5f982f109f25d3405f802d0042388ca0a87a50c0e101c99881e5030e5bf40ae85b729c61e241b58b9f159e1b0c0698ca890572fcc69c8e230042161c0c28e3503b22a8ca2586071bba53c42008b4b0b6e14a4942919f164249da294c72118864594946836124d913ee6c38dd889f333ec67591ca881f33fcb4094e30d861ab217ec72715bd07ce0f990310382468a0f9c1a703564222010c1f31c460bf430385ff0be60fec1ff81810b36512c55183d31a7214dc2a087a50b0e37cc29481e32d822d2c66f802126961db41ee8b19081e13e48cf81c1205513e60d381ab2109103e8f08aed036a2b2a010c5872d82078c1fd8e2319be060434584f91be60ffc2cd845315460f4c17885410a8a0e3c8c5882b069a0f9458d8b350de613ec16880df05be123c2078acf02de2b6407781a70042467a56cd089156e4212567d1e1156e479a415c54103020504b17802d09a6038c1818ace8a53079467f9681023220ac35641f38be6304c17e85410a8e1ed435c81811a72538c29481db0eda07ca294c2fd0a82151c60987b50d72538c67f86070dde27947118181154637744cc859b2896) (q (ReplayFast.packedGroup 6 0x13c01e853d14de0ad40d6899903a603c43028583270e2bcc51c80b50e460fa405782470842253a318c631018d19be0d689988c63177c2d7458387fa160a05ac727016a37a217ec8371072207c9d39733028d06ee17e81ba89df045cb37437b90fe0dea25fc0d30e9212fa24bc79f2fa90d9e02683668717096c1c5425184a2550a1efc5b729250f6e3618676876f09449d742878e020a1a04fc0f9013d0cd63c5866e8587379c2778da8818f031c2a3856f0d09031e06383fd0585031e161957105860f6c3188595030e377453485c3037a297c1db8a690b8606f41ef8a6f066a2a1c4cc883903ba031c24b81ba8c6304043188df087b70b0c1fe8671148e1a1c2e785f9058655c404c85c31bba29a40de8ab5150e0cac41c881507d604440d1852b07b661141a746878ce20b0c0c38595021e208c2b89571148e0ad42e18ddd14d229bc63d8a5f106e20e49d88815018e566424b800f1bd2305c8a842c38ade0b0c2a386858b5e1e8c1aa8d128b634e6c1f480c4876f16bc9cd974c858716bc2ca8523076e4e6c3b587b50ab20b0c218803101850ede2d783b70a8e1e8c1aa85b08ce318c42bbc6030a210ede2d78631076e102c0fd86850b2a148c3b583dd0eda0fa42ac8431006e08a4291876b0ab21e8c3b685770b2e2ba42ca86030ade19c41ae8377138608fc15e8bad1376223a342c603000915de2ca815b0aee2d0a338c7a30ed61db45a185588c634e6c2d7400588ee0012148c41d0521173e2b881e4876f0edc0e9840a876f17e41db85af0ed64e6c3da82c32e710ede30181d50b5e1dac3da86bb0f460edc2d8c56f1a250ede2d7939b0a22043c3b585950b2e148c2ac8ae9086201d4064856f076d16be3028a388b1b26ec5c7868d1b562c4a1f1c1011b6d0aee3d183e30575154e2a987a307ce265215dc2bb0345160e5268a228aa71ea4a5743b78f520edc446875a8a5f3fb40e3908a816b1ff44108825274e203405a82f91a3514a61b0835f2295141e16a9054898f18546b744bf8ea61d5c68944bd9cc6170471844b398420be463a44a98c62173c55344a78e2a601c9734487b00e14ba21cc817087235dc1f78d2a8873205c641440f8b1a26ba166cac105990fae0b4813486a305bc0b191568697121c2e584bc845709b4115423da47a072205cc23d01720d2c80f81c721a90d2e0da81b11ff50c7618e8ce321ed0c765a881b9037a4212148c31d07da0a4462243458db21b7c4a7431ba6360dea181c671094a0502115c96304550b9e8488ff7035a4262166d6af1b5d0af66ee8a6f036a266215bc47b25b10aae3ed8df88407080c8f38c7721f90a8623b8e1e81e303c45724247a4a21c9c949421d957e0872051c0a3155106466b581a7034a400a04bc09721c2369c8b84097812e369c0d3900a812f326c87b40218f4a008404b8191048e17cc2a281810236050404c854105e20f4c41782e7069e585468586bf0b625184c0b42478322025c2a08545087206ba109c477097d064601081912a9217cc17841918c0e17fc43681910f0a084c23d92d91c6a383a109c1910f8a084c01080970a8250543c28e2303aa17cc6cd8e04842717cc01080970302046c0a08e230a821e94109876d012e0604010811b0282388c2a087a517e61bcc6ee9817291a2cd2109d46107d6605c5f982bd1bb9064604b85370f4a151c3ad8d130be6025c29b854700421e941788d3903aa4b743e386b90d920644166830d081106461a18684812f025c2f98e3a812f00840c880990f4a025c2d68621249e0bc469c83d303aa5e1c299853f2a920d3c25486072662113c20e8213310e0adc12382eb2f4a538c9c7878910fe1b0c2d742138e62084c2044247863a0d62109c7a52ace0a843e2875a812f00840ea85f32c82084c04b8021032211cc2cd818705d5084e2f9802105e255240c8c02103c206420ccc2492982091a0c8c0210be6181c17881912c8220ac3e3874d0e9e1d04a7193312b164e6c2278d3903aa2b342ff849103be0664109853d0b0616dc7028b9f16ee0aac1f2831b07f60ad625385c2855738142db8b9f16ee0804bd283ed1492102c6288303056a2c54155861f13020fbc6b0431b9a7208341798b35081506669cd844f07a612440cc819d143657d4109853d07b2113cac58d39159a161cbd28a490b6e08045cf946318a208ac38c82ab0c3e379471b8e111206398a155d1db23ba2d4c0094213ab1624842cd81870b6e38141008b9f068a14a462841bb97be45420c8c5f3004207541a5933105561daca6c8d390636388c0ef86070bfe078422780c91502084c29e8ad3032206ec4dd8bad081e29f48b0912d0656058c563812306ba5e920ddc44f15022b343b594d91a720d44159840f094e2cd416881bb15e244b484790cf0d0e545c68d41bb894e06ec0dc901920de421c1fd83e715762ca411587db1122262a253ca6f037229a2207cacd0b862b0c5768ac923c644fc59a80910d0e0584168933286a32adc58c83e716ed0aae01081d506964cc42e48d391c46077c30385ff03c2113c5f985b71bc60aac2db8ddd26622d5c88f8ce507f62d2c10085291ba50aae8f3872123c1084e3b587b50d721f1c3a6821305550c6e2f9831a86974cc423d92d91c1d0d166438ac3038e2bb218dce23004217fc998958b0636061c2cd847311aa2fcc2e48ddd0556) (ReplayFast.packedGroup 6 0xad61f982b51271121e3f48a9a883b27bc4ec903d034a401a0d6d0ed207206b48b543b19cd631bc6ae8c1b1b460ec413f985c85f726642e181a714dd084e5d28e0d05f639aa022c5872af20114010944b0c0e17fc5114045808a5ac41fe957908da084c4df8240802303ac008433b840a149a06cd32b01b10bee6ae8e330ab631ba177c3dd174d0a2621b8a02808b5ac4022421fa31a445c0d6906c808b01140ed8185043e181c34585cb04834cec5d3421f8b0e0904010821e8483075417d4045ad62011210fc5ff148d01161ff81db043e29340ea81fb008a0bbc17d404587fe076c10f81fb05d2011452681d503b2061416d95790a7a34e43458aa30a8214cc25386090b56279420e82410e9e28cc953828884830ba402c94ed025612fc14782410d920cea10fca4d03f6087c2d88ba685830b6c55d82c086f738e40c58d62843f29341bd8609090e01141ff83c303aa07640c282db0a7a34e43458aa3137e5f7c2f083dd097e0d74be8821f0ee2138c7358e33174a31bc9668d5c89c729a40dd848b02450dee526821383aa084a144c4bf263a0dec14483ec897f1b64362848b94d219bc53744878a820116526804507fe076c17480592c0a075424586090f4e3824243448b87fe076c0c2868b094d01160228a4d03aa122c30487a7272612fc29b87410b661afc3da8ba68917011452681db0bfa2ecc5d381850f4612fc3458741137e1ed220dce330b7e368a1a5cd6d2552106a022ca4d03aa011417dc609042727945d3404583aa0d2c52683ff03b6076417d848b030a55e43458aa30426139c33386d300890bee1ff86c90e1a55fc2458045830a0b6cabc8d39154611cc10f82fb26ce261449986d90d8a277402281b114d10bbe355871528ba0bba245c74d0e82519a1a5ca4d03aa122c27181db0c122ecc08181852af21a2c23989bf0d9e0d2cbbd44e3949a0754245860903b6138c363950507d22e9a363d4650695122e08193932ec61e9c35f86c709165dea526c6070bfe00842c38a47a662288e5d28e0d1c66378472f877f086e280c2e085bf1cd24e6c6d1437b93960dea43ec87d080d0b3e001841f059d24163a287570eaa2412111c26f0445287604480810a31269e30e89a68f9b1f3461c87d7186d1f363e887cd1869286e10388fe941f025441843ad8c1e0eb2504d28723fe49bc83b89b124f927ae23a89c2934f18648b849a58f4e16ac2fe80a10da91fee1b087fa9317187c8ce49818a4e51c401c41f5a76607d24b8c8eb0b511f761fa87dc92df30845f083f117d1258e81d81b522d924fe1ca9803029124ce6988da90a3a33a2490c7771c250ab6ad6980b018908ae156822a8f771eecbb143cd96ba2efc1e68b08923b50545d34903afae2d72477d7d717d60f4464943c9a9022cdc5df83c916b923860839548919f0214c374671818e19c2448c24306ed223e499984513d60e7a446c399072e02321ebc3d717a121b60638e6a904b2094691482b84ba25ba412c6130c2e183c8ef45698ad2358240bc1a10fa22f02406cc8107e635d2401cc85275235e23c4c78903411ea667291408f132d7450e8b4c817702ec50d473d98fe428a392d123233206b483d471f9cba356428e8d0c8e1f171c2dd8e4a8de7607c3e485688adb358c6628d171cca15b463a45698ad239c2378cda90b7e38e2371cda9015e308236cce6b1aba147468846c597562d2428e8b588d1b16ec2e28d968ce336ec2768df68a0f141c16982d71fdd141e2838ff28b5f000c24c84931d710c8636286c90d8e0c8419dc0a90675084e23982128b1b000c23084551fb915b61c383ae8ad3147468a4553872e102a1a2c6e30b1d0ad695c88e0829f35c41f98c7c816b2a5c57187cd15b50026001841f2d563d347f18ebf1e66053c78c4005800a1d2c36187c70b19001630186050ade15a42d787a3000a00243b584bf0ab21dac2cb85950ada15bc2b885690f460fec1f383dd0f6a4e6c5a1914f0d72272c19083770cce20b4b0c40098b5e0fa42d785df000a1e8c2ca85690f621ecc29e914f0baa37cc2cb856f1a264c641ff8571016a0f0c2ae83fb07ce0f7456e867103c2154c5e997b306ba272c37a8009105a0d1415a80c70d1a1b64057894f182a2fc45e7863704fe108a36ccaf12032421c834811311dd1a366df86858fb636a2004ca49137600245978bcb219d19c60f2983301fe055c4168377172d18c638797b285871bdc67a40c78d1a0b0c2798d88816b001423b95872736001423b8b072c1100163188005016a1cc406385df056a144430080da8c6300143a586c30f8e28e22c6c2b501b502d67368005818e02d4002853f0ce211ec1fe8523030a07440fd89c306ee16bc2ea86970f16154a002c0b508f619c40c281fb138618141fe80c70a8207642fc860303b60ddc00282e90c6217842d883e907ce0f74aef858d0d0a10e43ed89848d1b13dc1614687a582346a342d05d0e4e19de8cb9077035a448211fc23f06ed19c605a95710815160e2088455087915de3938096884318e463942bb916610f205ac0b50c6215da15ac7cf0fa62472141c7db048f1f4c5e240b58ae2031c2a085970b2a14fc3188a690376297c05a82472a0a0fa42fc85e0848f031c14180992e7215bc2fc82bb0b9102d6063854114d20584089855d0ffa208440a8137065620942cb859514be))) (q (ReplayFast.packedGroup 6 0x1f45bd8b8b174a16845d182a7086e0b6cb1c939b121a2da4466818e854f01f47028ba480fb011417b88d500f90a1e9cd84310f3101f602286070b420bdc022807d1c1a351470586390dee17fc6ff876b29b24e6c60189731b1501f62d082f70b1e0d4c03e8d5b1a76121469d8d5d05b60a9c9cd899a80fb011417b85a100fa163c1a982db050e378472f876b273618e438094d91b4625cc60d428787520ec437b86390316147c96e874129b20a1c5fd939b12e635fa1d8cddf0ed64e6c37d94d91b4230642df83cb13ad0ea60c5851f07520ec4143c485050d0ec6679982918a90ea66368d0f0ed64e6c1f7831529b23684ba58c1886a7353c7198e311b9e18e437b82db0892241c3b587a129b24e6c60698091b2609f4bfd407d8b420bdc02285ff00fa38346a28dff1c1618e437b83532982316a1a9c76b04fe538c9cd86b91b161edc36e83c3084501f602282f70b42530403e42878b524f24b1c407d8bfe0e9ca7182db0d721ddc1d883531aba356c69d867b090a10dc9cd807d050d0d4e28f82db0eee0ea42d9944306a516ce16d8c6d18aa25dc9cd867b090a2704143435383161dac9cd94d90f6a60242da835311da23c461f97f50e760c4c3e58ca68753062c6f08cbf090a0f1c3b1831307510ec66a78e331c62373c63187a10c7210dc13f939b123e364a17bc0450bfe0b6c17b8e0d1cd238cc9988e5f076217042d5c51f0eee10dc99b8345940623b4485879112850bde16d8045068a17fc2d085b71cc616ac18c9461183e1b7c30386f70c7238dc3cf8e111bca1214b1c890711d24aacbe182f68b570b6c31c80450bfe38dc3cf8e110a3e1ddc66187630b5634541888931120e58e4c0e45ab808a17fc70886071bca58e448388e905ee0624a7045a1a66201121a2c0450b1e0d146b082db1c6e062c7348e110c0e379417b88ed121658e49988e62868b163c2db8344875f0ebc648458f8bfe01160228555974a17445d543a9842616a204dc76707aa1ebc34a89470d625ec2022c09b008a111c04d858e86f7121499f987885ef384471b82f71bc90d4e28f987911a635fa0a1c1432a15026e022809b263e2e9a04dcba7008a17443b594e9183632fc1ee95f52b5a026ca7582292bce368a150c68329a108462d081ab0b5101160228d6329860b6a096c3130ec6084a022c12d05b60a845d3876b008a384c1bd8e390a3e155466283e72b5a36a4bc188ed11e2217461f82111a2e24a463a983118420f2cc56421187ce0c5c1ca8353042253641d48c208aab1e841e383130ec6084cc298da92b5a0fa4610827d076622541e08e5c84271e84359404585b614dc0228ba707ce04b416d876b04260f2c3e794df1835084e5d383e7072a0c5c1a982db0f9e537ca5f94c504264c5435c86c12d69011609682db174e1dac2aa934b17aa01143e7939b0f6a106c10994eb0d721b04160869712fa4822224cdff1c6258e46e74045974e1dac0228449025a0b6c3e782128ab7062c17b44498f1a4a94ab98a9502aa11bc99a84488aab04b416d85b507e62f543e7855b1c190fce9638ba6833f147cc29412d974e1dac02285d528aa107c32b83f318420f2c0968d17062a067c66283e71239067e68b8c2105b60e1c4808e5c825b195c61083cb0bfa1754022876b0a4a15540969455289a0b6c3d185ab198a0c4c0cf8e650d2639720cfce6b154e515420f80030a4a1554952878d09661d6c0cf91692636144443686e313ea41821f9c3f305b614de3e786d887e72e9c32b85d50ed617f416d85ab0a6e0fcc2d9983d13ca25240f082c12c0a0bd416d87cf0b32306c0c98cbe8b670114a2a944d254a60f229bcba70b564e6c29b45ab8cae17541f387bb03be24fa29bcba70baa195c292809d008a1daca2a85fd289a14dc4f281d505821a5c946907d0382475a29bc6570ed61754a2a841f000614942aa87a3254a1e343ad9321263650bc0fc89f50815067e3d385252716174ca38819f0eb5139e3a58904875f322461e83af197912fe3d38525140106b62308426832306440d64045949a01121d8c6071bc10d166ae8e33031638347348d5d1c660f3c2e0851f0b461fa44a888111cad07ce0f991e6855b137c0f242a18ee624820e4d4851c71011616d80453029038615683e9069d011607083450ed634e402283dd25964c7c203831f2f4903861a2876b01c20f0c3dc834501c20f0c0e495ad0ed60bc402285410466537c06241c9868a03841e195ad05421dac1788d39008a55240e485d50f6e0784273860883931e8c16d81c929a657c429b8cb30582280436c86830e3d03861a2876b05e234e416d804527360a841d889e529b2031425f80b90eda534cb4080e104260c3417d44bf8ed653644f2939b0b6a1504119809707ce12fc7358e0d1aba156e60d8cbf1c66138e13e831313e112fe3e787191ac60dec71c8da918421b8c750897287630b6c1a2939b05421dac1788d39008a0624aa484e30f6a1bbca69876d2be20c7410184bf05821b64a7595730761138e022834503c24e6c150876b0b5a182427187b709cf101c2e581870d15138e1a2876b05b64e6c02285ad29b218242da83d307ce138c36c8d5d0426306c65f8e5702aa0b0451244e38f9e602425f8e131c7236a4371987c897f1f3c39387211ac6308466281931cb90d161a282da894f47848cf81a72109) (q (ReplayFast.packedGroup 6 0x1f5461943c9980237ec1d4c75f11b10d1624285c10f3e1ba446c84870e5e23b499b42a7863217043cf81fd28b61294a3194a704f2062415383c9068a1214b0688ed0fd225444ae984b0f920ea462e42a78b821e7c28f877b0f9224d447687e912a2257415384850e0a612c1d48bcd0dd22364396895287530fd424b8be2854f315c3ee8cf8829f0bdc1d58961054e053c71342a78b821e7c28f82a7312a1fa44a884e30752335a271c9512936510436d8c330a92518c693830f0f0625443b394410d46249224bc6e9090f236439692d685ef011417b85e7092d10c62d2830c85ef01144b082f687931df421843b199ba0f4461c43ab890e00c21a9c27d2212216447392d312a9067e241897307960ec204fc6eb0b8500c602285f3033e00c402285db03fa2314b8c934b2736248c1e186b90d82179c1d588b91a7a35cc6998d511a8e28d45188beb1aca1c143ce835308fe16fc28f80af1ad20854b98987909d2312c47688eb0c6a25f4403885d0d7a161c8d688c1054615940b1809e8757176c9a5939b0bce0eac1e483a309c61f3c6a644e38bb64d2c9cd85e70792147c3e78d3713e62fc21d1cd491a6a0e8c5f643c99aae1f3c6a943ab9a7e1f3c6a1419f808a17cc0cf43a38a3e27ca19bc3c70b65067e0228031074623140cf8e271bee335c1e381a10eee0f242f38e4c833f23140d087732736248cb8c86ef0786179c0fe819f0e0a0cdc1d58c051b1a26dc70a43ab890a156c1e487e919922a645eb4337981e32dc71e83ab06261d8c512821510f20cda1d5cd97181e38f431b979c833f37546e38cab1b06062c28f812d033d0e8e02280310746176c0fe88c52e324d2c9cd83c30bce0eac27186fb0b1e168470d8c0b0ace32d22d0c55b0eee168447683c90b7e230c9a98bdc89c732c46fd8c010ace37b21d5ce511c8632ec2b38c14874700c402285e70df2176c9a5939b07461f3c7018d8f1c2e26dc60343a389c6176c0fe939b12465c641e1934b118a1be43d0877b0f9e0ef42e9818b074636646088e3f075611fc512872303e1174e189866f04fa174c1d98723113228943f4855b1c7d19be1898c11129e147c2ad87690425174e189827d0766225c44c885d0fd2501c884855b1b290a0660882811855138e2ed81fd26965c6446284e31b922fe465285671b85138e1e1939b0f9e36146568bff1bae16fc27143a39c06375c60883a31971170e0c584830b7e0ec4b8f45b38eee0f222d3cd83193e0f246cb43b18e5a0ec22d0c7771b1236741e48ca28b1f36fc61b8e81136e39422b3c6831449158e159872127d913d65cf979289e3321463e87cf190113461e383cb17b512fe67f95bf0e9a155a24bce53290e393a243c5f1008911260bc95be88631dcc68043538ee61dec6a441558f1a0552018c0450be200c20aaca9502a9050e952814329cd0846242851f0ef65c7428b895711d216a41088189036206d4878835320790fc616c94b087631ce4399873b0426169a1bdc2c907d90d163e48dc8806301142f98030831f19d49404031806210c42248031806201141d8818f1d1e37f45778d791d2a0fc4140c4370e021dfc31c851f090a156c47688eb1196242c35e84d1099e13d44a185630ace1c74278867f28121f2c24b880b050203320c7c3b1006201140c78df71d121dfc21b81a10b1e39342e083453129063e36d8c6b0f360a9c2f384870c721dfc21b818f0b820dea243c7d51d190deec4a837b0d6a23b21d8c031008a1dec4b083b11ae237d474384370342179c725851f0ab623b4475890b0d7a250c3c88562876325841d8803112c231ac2c782b5097e10dc3e784871c9d163e2f38044897f1f3c7454487890a156c47688cb121657aa018c031086211264b0809b81363892218ce271c5a053e3ea8e2a81371f3c7144031808a00c404d8431029e37f46bc8e950df6179c729818b090a156c47688f1187e24a434e8c8530ca30e2218c96115d6258415382f7079e0c543c1851f0316625410987650ebe3a0204dc0310f06026c0a78dfd1af2337474b8e7707920fc62f38e528793147c0c5812d0ab5053e1e4851d062a0fc435785e71c9d026e4b08aeb006225843c183cf054e026c3ea8cd70bce053a04dc1a119b61b6c04d82f78bce063a04dc7830a3e17040c5809a829f393428f818b025a6252018c2f70062053c6968dfd1af23a543c697ff0486321413f8431097e394a218c6fb0f4212142ad88ed045b167c741414f87921dec0fe84310f9e34943c697ff072a08b4121840b029e31f417a98ae886334a43c697ff072a5314116824308160f94640880d05ea1a644ad4423b16634a215acdf50f9e37e2018c2f7006237f46bc8cdd1d2e179c73b876306261ddc15a8e52806300c41e4cd7107631f3c6ba40318ef600c43e78cd5079237d42f387630626392c15ac51f0316084c2ad40318ef607f46948cd90bce0f1c15a803119010bde17b896115d60a9c0fe83b11a4e179ca628e4d07ca62542438c3287630f3c15381fd0faa1bec69585e7298a063c1f285c10316625424292df186e1a7447642f792c22bac4b085e705ed0ea666086db28810d4eb40896485ef0f3c994818f0b820a9cc4a87e912a251044088cc119910a9e6fb87d51bf5063e72687d51ca100c6b9695732b6e5cdc44880310192233c1f6968125d208ca022c0450c0e) (ReplayFast.packedGroup 6 0x35ec27b8dc681c313cca7b40c7833603840a180c703421bec279809d197212141d488ed1196133c3e9843719b64cc4667419b8086066c998814301c2031c9cd809d0fb61a3465b85ab1999066e0a180e10fa21f0a070c0430286031c070819b266206842ff86fb11aa4e6c3b594d9054e1e8413c84850752062c47989c505010a9e1d18d5284f3391c6cc8aa51821066e0a180e1025a010c06393310bfe1ddc46a939b0ed653643ed868d11de066c3d083370b4e303c722847f0dd609f4bde419b9aa216ac6ad40e18086050c063876b013a4e6ca6c80e103421f4c223827881c31f4422382a7066e143a04ec5250086175432b812d0286182c070809d0a221dac4f2819b03aa277c412859b1a7257c4a698187063a080c0db8793145103862ea85250ed64e2c0cd89df01c20204178814126d903869c586ed0baa146407097d88423183c30b9043038e43e2063c143025a031c65687db1955031e02180c70ed653642ff939b266223540a1812d05561ddc3b182ed061e1d8c5f387db07a20842176c12d0fb63752155cdd71a7e36145ff8313078e1a9a063c12d0286182c063859d0c11031e0218143025a031c2e2939b0555031e021939b00861dac0a1812d076653643058043025a0f042ea8525013a1f442888d891bee300406382ec8783376c3e78dd48767182c6eb8d850cae1754292851114522ffc04e82ed815e4212155cd890fa236120a1c0450286010e096804305560f04c5e8e2885570ecc096804305560f0499883cf090a0ea447688eb11961af417687db0df613cc1e443d58c1617842888824879f0f3c2ff8e4a879f010c3ed85ff1c9d0bb674382ed03410f2626784371d150aae096804307820aac6fa43c1825a158402142119a7a37541088dee876704b452a804287631c041c242118efe08421d4c5bb30f10e162429879140623b430c95da825b181c096430f878e084215acd75186a06846408d29070a3a2a109ce251a96340c7148c5f27563882096c2b5025a053c45e8212839b0f2c0e64213829e084c1d884471932606c2fe8cbb039a4e6c65141cd84fa02bc37581cc84272f643e88bdc825b0ad41d8814f025a17f445e8213088e4e6c1d44213980e1f44605412d829e22f415a83b1029e17f409683d1088e084c3bb87db0ec60bdc72682118b760842109ce510b76084a096c5fd0762053c45e8447061e305461b8bf10b7604b21d8ca55029d0ea61e88d911a9a381c189827d0c990d166088e3f0722366219cc3cf07ad084e7288d77042630da18fc5c50b763672108c51f0626062c10842799b7e336c7288d77186e09e4187d81b10f50bde3058ba7088e0a9a15ac14f0c160fca096c51f03161ddc09685a2854f35cc3ed8d76854709ec2688c9684f70f441e383d517dd09e618986a684270c4c13e818b0766226cb2b42118426595a0c4d18b031207040d59024831306248b541b7836e444c8e181b920d506dec4181bd0382400a0c4c1b52071053e022809b02874de41d540cb815e120c34d409b808a17c4021c0450be60eac02282f7029e010c04d948d1d2a38b46fe8cdd0a3e1e7c1a28e970eee032c696814311d61134741414399ba0e1c18887630762121428f879f30f216a40d8833910ea3a0c31b865281971ddc242851f2a0e06242d488ed11d6242c35e963902863a3a04dc3ab008652340a7809b029e0bdc1d58043008a0a9c1a2877b0a3e1e7c15a8485042209e442d88eb0b5206240da81b1036e53b418784030c6e09ec66a8c31034234943b4873f019509ee3e78cd9186a08543e08723054509e643b827919aa51f4618827b034109e63bd851f0f3e1f3c13c8cd8842312143bd851f0f3e541c0c485a911da23ac40386bd0422050c66a8c3103423a1cbfc8e7a854f0bdc0a783ab008601141a282b530f223ac35e887711da121428f877b0f3e084466a947d186206842d58e87028609ee69280cb0805084635e877b0f9e336461a86df04223a2c0a182799a5211342014143863e050a116cdb90f9e36f2108c43712d9010e0a782f70756011410880431bfa08b42da85bf054e3702116ce2d090a1e7cc3c88ed1d2a3214384945b04f208b2021c27b0b7e16742da82a71b721f3c02142a7863207f4a2d83d928c61304218840884f7316413d8dcb18be389418c81fd28c6529c6048d030dbe0fd4153427b8a3e1dec15a851709e20fd40fe94a7084508460a782f70756084474a8dfd190a1c242428cdd0f3e0ea41d88c3904f60be40f88e82875338b46fe84850a3e4b3c1d4818912e10ea6716851f19ba1e7ca318549061e34b43c183c11d0508460a7821101350a9e13d84850f3e0a9c39a8739255a612a153c4850f3e4cdc28b88ed0e664b5a108c2f7029e0eac02283a9056a1214108851f18b21e7c27882a7186209ec1e485a9090e23b21e4d47d186233540da8e7b0c6e1b9410a84b4854f1f3c66c8c3507a209ec17c81f10805084615a81fd054e08421d4c2f7029e1e7c1d483c9090a61e447684f1092e121c61844978f9e30d4243d8b108050f260a782b487531dec17b851f029e0eac15a8517054f152427883f50845053e1d582a7291a053a1a2c1fd29490a9e17b83ab008a053c15383190b821294a318189075237346308c0b090a4cb41a243a98b82147c2d187e912a20f242438bcf0752320a243c345186e))))) (q (q (q (ReplayFast.packedGroup 6 0xba413b84390f22108a0a6c0310c06008cb40942f005a08fc295814d308a256211fc023285e00b401380350062148c0bf968102b6180c2f6813b0f464e6c3b5823f07f64e8c1478885099a0c04b2888fd273200244b48f90851f056c10a80310bda17e43028023079e0bec24b423f8ed61e8c99d86bb110a0e7c139840882b708540ad823f2a090926121898482b704ec10a8031004609240ad984527360312124c2152b7a0792094c1292f71090e21c87d10fae200a11fd39b0275085601892c7026507e613b86a101120e7a09dc031026717b45de40f18f160cda058c0b101bf1f3c51740b183421f44a758cbf183624dc6d1409f81e20b6c1de87d3068a0bdc4a081cd1b7d008e04f81d50062180c2fc802307fe037c0fe82f50c0a4cec9cd86c10dde14449af940126b602c406380f1077a309c19840f18fb61f3c6b18e39184236a4c0d8352818f0684477848729d643fa058c023013e0ffc06f933b0dde4d6c9cd940103aa1b049af80310c0607f4288876b282a07642fc81330f4607ec0fc86052852100c2a580c70f1e15f434b849708fa31ac58b80b10ba20e4206fc0f1013d02d625480b4813f00c401182f50c0a17e42f68ba7080e4e6c3b594d907860f7404f80050342121c6ae8e3318360d4c6d1409f806218142f68ba70ed6536401180df0bf2101c1ee988d2ac20324301939b0a220f0c3d182eb013e148ca3980a70f321ecc1878497132a1e2c635828708ea02c42b182db05860c74160896f0e3e08548fc409f81be4bfc0408087011257c408d96810062148c01186050bf217b430181e1174e146420387a327361dac1e183dd07d203240d1830d013e0ca41ed84970af2289c96c8c6b01620b0416d831d058624cc38f89c724d219e44d940df8062008c06f86050bda180c5d3939b0ed61444a6c94010322025c61387950f260dfc21185950b2e33f42e740dfad0200c401186050bf217b43018ba727461e8c9cd876b08065364a00840707860f740f280ff02ae10cc06f8141005a134c071813b28520b7c3c587b303122094161413b9cda594450640df8062008c20386050bda2e9c3b594d92d0207940ab843330660f741e1939b2802100c30193a30bf2022409d89f501be209c11f8189289220948a78151288e0b0a11fc2e5092e055c1e18ba70f461ecc16f848f006e0cd463580b105b60c7416082c30f9e1c7c4e38679184102c63e987db0b1e0bda04fc3770f1e100c18d8301011227d4121844a8047101420581fb096a16c43b5939b0062148c1f483dd078602c40fe86050bf2180c0ea81db0046232400281a1025a0b9c29e849713960c8c190828f090e368c7358e331aba31bc04f8c1a837711347264023896a4e6c20581fd0062180c28881d903b607542fc840503f616c43b5852307d20f741e180b103f218143cc823f00460ba44f5848b092d008e01886030bf2125c0dd87db0f9e1b8c01141bb8a2210e46138676823b1f6c21540f1874600c2058c031081612d43d1876b018e07e40a0811d2596536401681fb273602fcc4289e510d20444019968103fa18142ae86030806076c9d182bd05d258141ed92e5049239e43da8579049e152c4c482a3092e29bc0dd80f101620e6421087230e4e49a21ccc165073102c6a0780b0857b102c2029885096a27949cd81f9028200c430184d303fa4e8c3d1876b018e047496594d9005a07ec05f88690066181414a849709821a5c15e44c18f461ecc26040c78c7e1e2c06344c18e2e1a5c39886d4896b00c420583a383fa2ef21bfc3a306fd12ce9cd849783421b64243c7d1186639346b9844d839a36ea011c2db0db21f3c9cd9809096631d46b18d1700463082218c61f0c3a420c0d3898a88071e8c2a3854106aa100a215c7cf0ad9108e6c08ca0878f456c861925f2442004492442038f26080a173c2e7078d10862109230816349149239183216a02c49214421a45e45fc85880b1245907264c282db063a15a44e386f30392607a20dc66124310c7e18f86f0880715bc64743f3971a14a48ab43d7838206f47f542e78e4a461c173825f141e20c4048902e87a3029c2ab87432e490f3e0bf88648793056c0f24339867240d21e3d779078e06d40d89002878f40940e390da878341dc0e091d0876713e467d8dc512c50b0e16d831d0db2271c1c382c317c234146798ce11a1e1b7c242818b08410ea637786ed2e710e661b0842a85470a8c1cc929d08c24a421d1c3a3201a069c87143a383720694816433986723ffc0d390d6867306e40d290208547118c1d1427b854609ec19c4279a39209e48c7439182862e3c68e8cf1191a0e445f243a388ba119494a439988be119c94943378c7e18c218ec2db198a322428e8c90853b282414e896a861f077c301878f0a560ddc18097b30cc6196a176d5fd05d10aae1cb839908d20c02153d6c51e7d08fe291878f06020c6c11f8556850301d4039839e84f3069c838423f8cb608fc234419b836641020a1c67110d904b6346841a818f05f4a14409d9b2e13b46ea4043913661da018c043025a027403e937900610276021939b0086050c0d080c7013a380c3b58d8f03362354a6c8d49039a301a0a1c0430ed64e6c04e80c7008604b40a188d5266253643ed8d8d1c02371c6a38e1d180a18e4380897283371f4c71541438fa21f6c71340e181c2) (q (ReplayFast.packedGroup 6 0xd7c19c4127883a4cc4971823c81e34cc4302807d0c0e17fc0f081df311a049c389830501e1049e99880c908a22a04524800709fe62341958a2d13ea267cb04859b25b22b344e988ff173a090c4bd8127025e4e1cb84888b06c20d7c1c987932299049e5c78200810b13fc04281e3091902e647f8356814700e400383d907ce02e40f081df223e056c10a85ff0c0a13fcc46807d01460fecbb589ff0ac20b5c58a95648147001c27f911f07ce06dc2059331040206741b082110f51021618b86ad14ca272c19d83568073001c042834700721b2436886c1153e102a042c2030072517436486d10d825f4cade8a9f000e0f9c3b780a3096e049c0f28085280602043b7840b072a12fa11fc76f0e9e0c5cadf4127800e0f643b785ad2f72559ca94931905e1028e101803928ba1b2400383e7174e18143e382f12b0100e6368800707b20f9c101876f047e028c1fd812704820d0429c875b049200e4050c58119fd00e636486c103ca269405085e1055a00e2124c6c929c62e9a121c26304aa096c8f442418d9210740c88ba729c60b7411ec33906be080653582011a4a1f5c68841278d921b0400385ad024e08f450d83568147001c11180a2847b1b2436886c10b5a28f2051c23f000e0f641f382030146087c302807d2662029634b8d5f0845028e36486d10d82001c3b785ad0b9202940f097b3024e623411e829505d2090430498990f16028c97283568483102c1ce83952bfa19944e685050a12208a11fc6c90da21b0400383d90406087c2ff86050c0e08fc1fd80a129c61f1c3a7824119fe28f40f2424181722aac1ab988d044908fe10f800707b2080c11e8223017108f62ff86c90da21b043b780a503c2077c4de988d09fe1e1414a82ed08150216101945d010201c404286c90d821b44b9286d3000e1dbc2cd973d0d160a4498c4223868e102a10fc007042b0f9c5d3420387ca001a0fdc2f11049071608684dd0d121442093c753024e605a0d3c1c506c20d7c80a9131034e44da0e2c1c506c641548d981a722f5072606f8446838b44ec80b81a7226506d6b4b8ea51e7e071477241a98d861d2c3e38ba6833b008415b82030341066e1e092848307115c21d94590a01056e39e83d70a5d034639180d082a7004c7d640c7818e471c21889a70c32066a0a6d39b1be1050e044808b073d04ee22a845f1fb104be23284631511047612f825923e5043e04180872cd102ee05d85e081e3066417940d7800a0082063c27914a206fc0d4902c816334e4bd2409f9e923cbc0d38eba812f025c3ca860f05b5025e04b902d038245ca04bc1ab036a410a01cc54b2fbd00d62a6931b0cfa0e02019c02d285e0f42018c293033a00e2011cdb912c236ea003c007006600c429581d5004617b430280352f4a09cc1778408806b00c4011800725f600cc0ef813b0a461dac9cd8799259605443a78584806700c42f685f90c06181401a88c90ade008c0c38215000e623411181e103aa4bec2ca8033012e0e5c4bc80b105ea0fec11e853f174e4ffc3db88cf0d72027c5bb86670342121c16040b18812043c9d183ec812f00c401a8595000e075401182150bda17e43028281308a2184204800509660fb201ac031004617b43018215000e07540f0803325f600d41f683fb012e031c9cd89d08147623417480f12bf9025e10a803507da1e8c01183fb078600c42fc8007311a078497d85ed0c0a148c053939b0ed6223c4ca878b0afa57f41748097092e047421c40978062181430182150046001c97d81d503c217e4c4682230bda00cc01a83fb01460f0c0ef83830aba25ec15982db075e2884499909f211a13ac0dc812f07c24f2c80b40358062008c30285ed000e075497d840904e62e9c01a85230f324e6c0a88300806b00c42fc80070192008c97d839f0112148c1434033a47a5ce4204939b07d9001e018800702660f744b3933a800f008c019815b042a00c430185ed0bf2181401a840107fa07ec003813b2bde36dcab880b0800f00c401181fb285e001c0138595111900d60118033030e056c10a80310bda00d411980b91a4200141f687b107f61e8c2e7841d26320a3406b835d0aa60da444f8339012e094c16982ff10de21ac428889d2a3a0fe432794770342108c3e8967881af085401885ed0bf21814259403582b6085401884030a820fb41d94033806217b4302802301ae0ff401983bb26be1d2436087b7174d00ce01980d70062008c0fd80350276031e29182ab0f3100d6019802301ae00c42f683fd0802076c0c1815b042a180c2fc8605073e09dc134826f05d200d4abb80b1a736122c063403584f60724121821e8067035c01885ed004607ec1fe840103b6060c0ad8605285e148c18180350066009c0168007111a0c0426684412eea58141204007842a008ca178033044600d401885ed07fa10040ed818303ce180c2fc8605079e0e7c045826905d2001c99d941527365aec44780b1092e050c14e809e800f09ec0e480070492610c3e640d782b600c42f68605029a08cc177815b029a348405c823306fe0854018860500460fb43d187b13066054c11f878f0a46155c180875b0556105406b887e847f0534018860502b60854119802307f60a3405c83ed0f6217b42fc98450a46155c9cd8a070aee125a0a9c41d0466008c1fd803103ca0f240a995a7073e) (ReplayFast.packedGroup 6 0x1cc4b298ba4814b00240d4403380121aec3a28033014a1edc3a586c3005a1f1c06d94d70d7618fc32186972c8a0ff4a5f82292c8e2cdc3e78b38814b00cc35d87450f6e00cc00480a7005a535c4ba800300821aec31f86430d2e59142c68efd1f223d347ee801700a652fc1148f6504b23092019c0d7014e03c44ba80090eaa1d5c31f86430d2e03740198ccb03b2075409580a5017500ce3ab8643006608a2078c0d70811037636687570d760d6416380072c8a3e447de8f652a1a0a6457b40d7801200b470294788013188c00440a992c213d204fc2cf00063f8c75f8495012f258411640098c420022019c19b262100760018041002e4ee2004c5db03fa002401980a703be0072004c033059e00243058003014e025c04f92c301ae39b4b2280a91fc63afc7b2829f092a2bf206bc0972586049406b8e6d000604bc05481bf1d723afc753825d09a902a61678003083e18fc95181af1f7a0b346d6409f824a00540c4800300821d2c36687570d7618fc3218a612d3e4c34078809f1cda59840d39645272a3f9a04fc0f1024a00540c480030082035c7369661034e4e5204bc125002a062400180410d9a1aec31f82cb036e1a5cb4f8731025e0b140ce8969012e26849dc40978c7e1a5c06b81bf01a23afa01ac9610f9e2f0a019c009014e190c0199681033200d4a878096806b5a041ca81b68067029cb0a80090c16190c00a8125006a543c04f8009014e585400a81890006010431f8643006639b405496451e9a3c6406e83952bfa14c2054c6cd0eae0efc05e40358d9a1d5c1df86bb0c7e06dc34b969f0e620b1c05e9645079a3ef2004c60b006a029c09483fb024e002410b8acd03be253404fd64926a203c40c48003008218fc34b966127b206849ca8fdf0e423f9a004c035014e04a41fd801d129a182c31f86972cc2002200ec6cb0d9a00740f180a8801318fc34b81270312000c02080152c924d4407893d9272a002404f964482531b343ab86bb036e5a7c1a39727025100d605385d9006906de31f86970e62399a01ac74b0d861d543a8863f1be65d3434b8731034259841a3817f12364d0c0878035308906ce36686bb0592416c4a741af80063d5c3238fbc834f069c13182571ed1069e7d182551ef5068e32182bf069a08a20c8c1911112311a097ca61025e000a0cec0031d623d5c4d68fbc8337190ca99413b8276000a0ccc5ed19fd00ceb4f8003083e1b0c3aa86cd0d764d0c08280330bb20b1c0614125995e0492093c127185a3d220c8c053009a3b5a0c4c00308ba117c7ef415b900a31e20abc003083e046c2a08b312c2504fe2e38a58825f3cd479f8ea513623d3206bc0d71e9104a69b3837a824f05cc0b88f3a824b3d240b38f0081e301440278f0481af3aec0df8fb481935b141538ea503663c6a05ec60b0bda0eaa05cc3cb06a5028e03b80710a3502861d487bc812f0e540a4408585b62a3c33a8a92805b00b400383e7035100b60168605043d00b601681db005a087c99883fd07fe001c1ec83e704060f0c0ec807d0bfe181c27f8097010a02843899827014608046af861918a1028e1008d5f251649ac1b091628143021499880a0810b4cc4abb82af0496028c3078084814703c41e340a1814216d4042c56104260ad43ed8589010902862b080f1056a0eb43ed870f2511025e99883c30b0e34e406b82af03421c3c3eb808583421de41098df51c960a247434039986e36fc6bb81cd1ca100b6016800707ce02e2016c0a3010a001c016834d06820d1c01c83e704061dbc20580970a7215043ad9833174e181435687c500fa028425d813d03ca055c10784890daa12c44e981a70401025e003802d068e102c051808507ce080c10f93310c0a181c03e80972b7a04140f28cff29825fbc5324097831206bc04b8d230ac2582c27a81f281731e945d340a3800e0f9c05185e1014b17fc5d340a3800e0f9c04280a31be62e9c30285ff0c0e01f41c7851107aa158425380d730d1028e003822300590216003802d06820d1c01c83d907ce080c1e181e1043e021408d85ff03460094302807d311a03240ef800709fe049c30387a50ede102c9988451014614e42a0875b027e152c3e28697302e12c423e882d01e225ea051d331035e209408681c52aee0664ab44085805a001c1ec821f0bfe1814c4680c903be080c01c81270c0e07841a6834707ce0cac2e4838f00fa4cc42888451159a20945408545030234e42cd89891546066422980a307e60212051c0a30c26185c2e285c7054a36c2051cb1b0146470cc4b914081470d4430f970924cd02160cd861f23a900b601c800707b20f9c10180852b7a087c3d285ff0c0a181c03e812703ca029409283fb017a4cc4017802d014604a425d871313ea08fc05c41298ac213ec412861f0c2605ec55184f523cd028e50e80a302b9049610f80850406001c1f385ff0c0a0f6401c8127014a56f40f286050f4a1dbc205839508921f1409240a58bc203149de80a4824f18142ff87a5000e1dbcb9c834f2ee204a43e284bb014b07ec03e40a3862e257c5324085800e0f641f382030786087c302807d010a0fec1cd839526620294998860500fa078415780a301e31584ab287db0569028e34b8d5f27d9021600383e70146087c2ff85e100720f64101840b266203c420e8191010a049c1828201041a))) (q (ReplayFast.packedGroup 6 0x6845e087c9177d00d601a8cd280975d3406180c505d200bc06c40238df21c145c040138112004a010c04d016500760748a40802f03b43fa401581ee5d5a009c08b1465002622c843e800b096c433400380120d54002801d0026000c08596b11b6e18045d340038012004c00280150006107c365875516620ac45f94015801239b47f4801306aa02da009c01d0c5200160048003083e18fc3218021000a01d402c805b2c6e004c7a593611e9a2a4c55681ff044a535c56885c71339004e002863f002600544cb89a90cea267200ac00500b258dc001841f001200843a884e707a6157400b80130c7e021401184c50a62124402b801500b6070c0f4802d02a5008e038805b00b20094001863f012e02fc2e284991d523adc328899c8027001402b80152c6e016c02c80090006107c78c8fdd02c6008c24884c50a62004a011c00500421d4400484e707a6157400b963700e2009400180bf1d7e035424c897e802f58dc02d858d00ae005402c804b0012000c0208f171ef23f6c7f4816304ae104432882bb0fc500160048003083e027c26280171cda3d340529615000a056cb224005802e39b47a696450006107c00b8e6d1e9a0294004809f098a068c0ff801d1662008441780052c2a4e4c05480230b7638f2054c0171cda3d3401088fc802f005c01080230c2e23f200bc0170c2e008a00bc0090006107c04f84c50042007459880a52c2a20bc73680090aba005c42f8f33278a15c478c40a58012033a04fc0090042008c04f80cf000602a405d80a51d4a126406b8870814b00240108023013e033c05480bb0c2e029206ac1c303820352052c02100060294b3f8499038603560168eb08153027c011801d004202a42d780a510e2035475280d7839600b479f40d58c2a070475c40a98012033c35d87452c2a4e4c5f994d70f7a03141788005025a591204fc02300420024067809f01523d34004885f000602ec75f84990c2e2da205dc0092c2a4ef49c994d717e502a600e8009019e008404f882f00462b84c1283550bea2fca04fc0230042027c7368f4c813f00240018e6d10be3f8c249861516d1008e00e80210012000c020841f1e96005c06781811cda3fa423080231662131423b882f020e58542ae808d1e62093c2b88f17009e058ca0f84ee8047002400e80cf030239b47f48f4b0042008c23b80bb0152027a05dc4772b0d027e0048023003a39b47f48021013e02ec0418df08177002406786bb0c8619041138225027a0d3442340a9802e0024001841f020e2384b12974d277a023479884c91dba0a5c127810f044254841958309043a3d8a04fc0090006107c18481b28047002400e80cf00123f847368fe91e960084001863f015225d401184ed092a3af40ab974d013e27f406a40238012008c7f440a9801223f47f440a585b618fc6cf86751b41027e004802d1009025e31f8a57149e19d4525402180120d5400e8627003a18fc32081971cda02940048003083e2cc40108f4d1e8e124c011c63f059a36b41858db28043005c73680a50012000c20f8b31003a1d5431f86410e8a035c2c9984d004600842d784931be63f8c0548fb08043000c20f96ab00122cc42c3860b0c7e025c06d85ef0042360c05d8d971b6622846c640238012000c20f8b310c7e17949c9802301b6055c04f85af0599035e73686c30006107cb5580a500122cc4305874b0c7e1cc405d8fe309ea258456a40bb800618fc24980bb1b5a36cc468830b1156563c7ee40238012000c20f8b310bca4e4c0ab85af004502963a586c3014a2b5205dc4930a0502a63d684f4814b18fc34b800901523fa200ec23900131b343ab8643001201dc03a8055004a016400e80bb0c5e1504abc81d5014a535c112977d0c0a214c9b3840f005a0d6400340c98c0a02d205dc0a500121aec06b94bf000d029605280090e961b0c3e380b4803b00240398071004a01dc052801d29ae03742cd85df25d20324301851301750376004801d014a1aec3a287b7005a035a00ec0a501ba0024012801d249e032206ec009135626a43eb899081930294004807300e201d403b86cd0eae00b406483b90065035e53c963700b6015c31f89871352265c4ce86750b9902ee02a805b13fa58dc31f89a9132e267405d8982806716b44bc401d814a0024b1b8033005a035c2a0801d0811035eb1b805b00ae18fc53c965114e202142e640a58bb6029205dc675127502960048621014a17cc55040a594f258dc02d80570c7e29d45588ac506161732004c0090d761d143db80a4814f043405340339c0a59145d296531e9900763ab8643000e06d4a878358801300741ff801d129a00240168e6d0006010420f863f00660fec05d8541031a049c0c8966105b62ec49a480170c3a3f9c7b08bad105502ee00e83fb129a00240168e6d000659147a68fe31eca3e8cb29816f04b602ea053c47710c100ce06b8033003a0024086814d014d00ce004802d1cda0074001964500663d347f18ebf2ca60b3c24a8b688067000c6739887129a59141fd8efd1e9a3f8c7998f651dbe3e8c285804d04b60df200ec0a50066002435d87451cda00743db40bb931e29ea00ec74b0d7600b4b22801d1e9a05f47e583fd297e3e8c2a096812cc23c6418d8361169d0076b228f9112d202ec2a0818d1fce04ec7ee81710c3a014c00e40bbac8a) (q (ReplayFast.packedGroup 6 0x96046801f803e070c03d807d00e6009405a80330e1617fc303802714ea285c0e28ac52942299c1d88a84804f01ec01281c3003e01f43ed87d915cd009601381d5038601c403d8097000e007c03e805700b60094014802b00aa01d403b876d2ba20f9cbf594bf017e0894b5d86a10b96263418680590fb629144cc8ab9147630ec1d28a0880b3070c03d8007297e26340ac805b0d72016403a80770d4219ac02b80550b9601cc04b801f142e28dc0e28ac5156206841f7818e80e7070c0f480068067009c0ea81c300f6007c03e85c70b7604fc9c58a8a804f025c0e1800700f601cc038807500ee009cc1980330eda02d2013c097004e00942ff89e8812f070c003807100ea5184051830d0252070c04b80068147070c003831900f6007c02c80d503d65f8c304409783aa129203dc1c3000e022498f80bc803f17b40e1802d177a070c01480750ed6537c112801f012e01ec003409780e6009c98f8140803f00940e180710ed64ffc05f80570f72007c05182330a82031c04b82da814701cc038807500ee00ca00fc057038601c402c8025005200ac02a807500ee001c30198990ede075430284a501920f9c99d87b927fe536435c898d017e0794b5d86a1044a189418681cb0b3205640f980af0a0e417c00f86472091015e02b80a300e201dc301851880af028c0fd807100b6015c03b86270bd216e4a0e8514814707ec0e1800702ae574405141fb83f602240e141fb80e201dc28c86070169071653a81c514cd07ce5298a5d0f9e295a0f4c395139507964e789b5137214744e4415993b6278c3ed89e681ab05644c680d48397016c02c8055148627b450f8ad714da0fbc855921d0996487a04bc0971455071621b8ac48387070c4d5805d135226bc3e789a28387268c3ea89a8837f5e1405441b7800e2ce20dac05d03660a0c40b40398fb61f4c01c41b380ba15520d7c1a9174a0b6c0d4805d302506a60168bf4834f0d0c06741a386c6067e0b19524833b0cac003419b88f2270a0ccc1c72a9e14320cbc4d72899064e08b836502890086048804d01de00ec01093b8803b0b5c00e41919cd216240d0418d800e01720c4c5b72905054e30280448267626400340978c0617e42f686050266054c6f38e391cd61bec0c483e72b5a2eac6d4831f012e5fac6104189800e2eaa0a9c6050bda0e840a98007313214da0a9c5ed2fc904bea6f894e815b36340568d910f9e363a056c5f31b1a363c3ed8d8a810b0e9c003405da66201745db8bb90fb617cc5d1405d80ba23540428153052e09f40c48775015a2d341d394e329822cdc48186b90dea1c44095876306262e043028b91025e25245cc412f886e18e43d0851f090a24c4b8695e3118e0fc435240ad8c0a062433d8153010a0174056812f074e538ca60871102562cb417c819316f904be3ed85f3169102b60a986df0dee062402e827d010a18e43d080ad168a58e448392ab08fe4e6c5a040ad8992062433d81530dbe1bdc31c805d29c6530435c812b05f24e6c491894913761ca4022892b025e6084056418980ba054c13e80850f4206845a794e30e222e0c3028b93121206220a9c153010a017496387a115f2538ca6087112b9e2bfc0c68b010bd617dc582812f16050636484939b15f90216042818d02564b743a094d916122c2c2f987db16090636042805d062a0fbc0c681a116165364bf5875d16722eb45d893f5293a5bac483832f27ad063611887030f02054c32a8907121e224c3f588830e6d054e9638b08810b1e0431c805d0f4209f4042812b0e0608c41f7939b031a1bac0c88153032e1adc241847f173217ec5c041978fd6220c61f873682a708c40a9419187de09f40d082f90d022ec20c6c23116de2dc40a9c65510c65f12042c0850be64e6c5b78b710fb62da2056d39b16cd0216a0b805d04fa1e8404280ad02a6285402e818d0bfe2e620c6c7a1282e02b40a98909031a17ec508418d8fb62e0a0a9cba517162e5448485fb16f502b6a0b85e50bde2e245cc890916f10216375941704fa0c543d08085015a06340a9851f0be62e2a0c6c6f70be62e920a9c4830c7212843fb815311da192c3b093810b6a1db459940ad83422e4c16d89090bde2e0a042c483282e18e43d0808503422e4c37b943e810b505c50985730fb6181c5c0405d91aa356c46a8b5d16be017459f94e30d72248c056405d91aa02aca6c8afb16ba2d7c33d805d16b25c642ed876d07862cac5ad83870109017646a805c825f4b1c09587db16161b7c0978189a7362dc2097c12f125e18145c9412f890609fc3cf87e9025e4cc45dc412b94162bd40958b24813b027427b84f31af904fe2e2813e82b7203c68d4157a6f2182c1d540b98b7e02e20a9c6392931053636e86eb161104ee64a97eb17d904be31c87030ff1022e2ed808a8173025c38d80b8825b1f3c5b7412b964e1f54591412987b21022001c0030c55049e001822a824b000cadf410f8006331a078c00305c50376001820881b7000c23540d980065542069c00301a5035e0018a3e81ab000c9b840cf800614ea062c0030af5030e00194dc8177000c98740b7800655b2059c0030da902a6001875a814b1f545c1409f9d1610dc71440978316067a00cc8f9003100c6afa8030811717cc01a80898c1617b404d4085862219e2025c0c52802020c0254035806a) (ReplayFast.packedGroup 6 0xc777803d00be18ec31b8063084e22a4458881d2b2e0fac792800b03ba1fbc0748ed080c7118422a8fbb1f560d2c3308378802b0184003800d1e7a000c777817b06ba18f431d86390c6e0db47d28f6b002a08dc4278851102a22a4405959707d6109c792800f00ce0774b908ed0802b017c31d8637049e01b412984271efe22a40388839002a3eba030c00d1e7a000c777835d00be3a6431e863b0c7218dc195876f29920db406c8f6b0a663edc0de81391026206442688ad046e01b4213400d80063bbc02f8e99001a1dbca64831701b65ac41b6837101b207447d78f6b016e14cc0eb8f2500a2018c7d38fb71da204540d8845d01da5b2a006c0031dde0d7402f8e990c7a18dc0638fbb001a3dfc06b88b100c23e9c2a1853500d203647aa811d1f260ccc10d98a325f9035e00180d71ddd031e06380031dde034c7d380611162035e40e80d703a23c9206bc05f022a001c09a40d386ba3a6431e86390a8614d406c8f9304c6032611b8f6b06e60dd405440c780063bbc02f884f102a22a40308fa70a7a3edc0e88f25022a4b6a035c63b0c7215742ba8fab08b610f2034c473001a5964aef8271006e081c02d828b2cd9018e12982571efe00347dd40618c7618dc2138429114a114c2488faf0c6647b2001c06300c23e4c0bd8e9904aa000a031d68102f60d7474c863d0c72018c426823700073dac1ba800280c701841958f9306ba017c97a40619d32018a02fce9900be3cf40b4817102de058c7778fb31f263c2c030806386d60dc4069406180be3cf40b18f0b02d23bbc08c81711f6601ac31d86390c6e33fc9be855d0a8a3eacbd18fa680bf01ac034863b0c6e017c0e88f0b02c205947778f93018e212c45880d680bf017c7c9816503b23c2a02fcf2500c2017c31e863b01923bbc0b68161022a3ecc7858063025224443ef80950187075c768406382c23c2c08a80c300c6018402f80690c7a18ec31b832b03ae3e9476880950fc21f9440488492dde5c8410d82d11ed656e47aa40c9818601ac74c863b0c72047c45a80c91e1633fcb40855d0ede0cfc21e80c51f550326030805f00d601a431e863b0c6e059c08b8fb302760324420884b0fbe22c404a80931da23abcba68491084a035209dc11f122604a6061806b00d218e431b96831f765e9434782732769047e03580690c7618dc42188a901925a0478580d782ce109c7d980d58a8a3e9a064c63d0c6e0322061c0690c7a18e431b835d01863ecc0b6816702e63bbc7858f9306da3dac11b884f10865a04064c32b06920322063c63d0c6e621448b80d48187030c78581651f260584777835d02be3a640638f6b06de000a063c0690c7a18e411b884f10a2202c06381db1da1031e42181651f26058477780690c7a18dc063809501223c94757988525e2035619580c984363d52063c0632e423e92061c35d00c601a431e863903a2075c7928fa51da202540618f6b046e203cb9040c382be3a641b683751f2605ac0018eee80632e942db8030816b00cc05a8bc52e32037a05ac0332e3202d2052c05d050500ce1e1803308fe1bec02e83dd07d20f9c05280b1143211fc37d86dd0f9e1e845878b3d176a09f431b97af054102c65af8b0b036e2ec43d0827d0626167c0f8887905ea4fdc1fb40a580ba06cc05a824680672e0c01980a500ba2e12019c7cf170d00c60d98ba88053071c08f401b80365b22009d3790026011422380330dcd004e009844701ae00a43e883dd2bea1a5c9bc844711aa0b04018824d006631bc9598d1107ea488a019d379039100c6b8d8007036500a6223937918e1004e1ee876b002602c4014827504ce030a014c0b10f461dac00985230f1602a4193832507ba00cc0188445018e2c442ca859729a600a4122866c818f4dcc15c935e8187618ca4f40b18f461dac00985230f1602a4193832d07ba00cc99d86b9080a1e2c291814303f250bca4f866704d21114bd2828680274c7c1ee93792b5a4cec36086b90ed600cc06380c3285a1d3c3ac80b1080a101c1828307310a03242ab80132af103260a8970b28a502c63ac874f016207e4502879902a2199a061c3dd0ed657d499d86b900660324061874f259503261ee95f526f256b499d86b90d82031c3b58033310a4b2c3a7875922f205442ab846d2af1031e1ee935e818745e443e866903f211bc8a7840c80674dac3c68033018502fe24880c7017e4cc46ad85ff0c0e17cc06487db02a503266ae899b1a7a24f46a840bf817e031c6ba80c91a7e17bc2fd82db1aa6147c5af8007065604ec4f081a0819313242f980d5017e35d45fa802d16bd02fe3d580bf0bca062205fc129017e35543ea8d50817f04a430385f3017e03243eb8d3a819316f406480c6817f02fc6b040c98b560322094c6070be6035669f8d53018e0b6c2b980c9b0ce356a063d4171a9217cc6a287db1a8d02fe3ed8d70817b313405e80bf189102f630580bd075604aa05ec0bd189e031c2f58c48818f313405fc7db189502f662687cf189502d63ed81b2814f1f6c5e240a396e601745ba409782f601c200fc01f0fd900c600f8030811b007c053407b803e130a03bc01f306d01d600f898080e7007c4a24071803e200202dc01f2b99003600f800c80b3007c5bf4057803e218202ac01f0cb100ce00f883e8057007c9c64029803e20b2013c01f0a4d)))) (q (q (ReplayFast.packedGroup 6 0x3e92010c24f01ea017c31e863708ce00047b5826904ca3e4c7aa8015122622dc421883b043606740f6400181ea017c03180510c7a18e416a8235109a21443f1880b0002033200dc0950fbd0066238887302160744792824f02ee00147bf863d0c72075c7d28ed101d60b5cb77880b10a222dc11a8f6b04d227ac7c980151f75001631e8639000a11c4086801b1f26006479e817710e6015458b824f1f763dac0108fb3002a2444426823706be3e92010c0212d610066002801b1f26000c00c8cff1dde00340248fb3012e2c74127826d1e4a3d54b79954500d101260028003003233fc777800d00be18740248491095e3abc07781308093001400d8f930032187402f863b0c721e540cb8fab08b2164447188db11ee22cc00a843b1f76132420b4019800a006c7c9847100423ecc30e8018804304340bd809700aa2c5c127826d1f763dac0108f54803709cc0674019800a11c400c855d0036018423380491f75018602f858a80930e0c7778049000a3a6431e863708b23eac03095471ea9018620a84d92cda128c093401b8b0e01242ae805f11c6236c46f88f7116620ec00a8fbb0036019c0fb401b8092079c002863b0c72006c21e80ef1f563abc20a8a8c80331574086805f02ea01dc02a8025162e3e4c7dd824f04da3dac7aa80211f661e5c233801900290126002810d08e20034777817500ee01547c985451f763ecc00a9537247d00360dc81a5037a3abc79292371f6d00167d781d91e7a03dc0068fb308c6186c002855d0057017c70c401b9f663cf402f858b11be20ec3f3400583b23cf47d7800d1f66186c07b800300be18f431d8cff1dde00f40f18ed1009a001408881211e4a069404a801a800b078c768804d000633fc777803d03b23cf47d7800d1f66186c23180f7000a3e4c02f802b107607bc00386e1075500ae02f8e99255e1fcc7dd825b04aa3d540788f6a80371f7c41b81ee801b076479e80051f263ebc001805f0c7a18ec0bd8473001a3eec13a8cfd00563b44082804d1d5e00ec0488571163a057467f81111dde08cc00d400d82f603dc001805f0c7a18ec131846500923d54136802513aa04147688eaf009a00ecad08091001a1f7c088815c8093098c001803f001a2c7467f8f251dde01a4aa2850a804300fc31c863700d600340ca88ba800b05e4139800500e601242348fbb08e63eac01084011e7900867d98faf0c3603dc31d863903c63b442658721030500167d7805f01ca042407f81051e7a3b447578091016e3ecc231800500c23bbc0dc8020816f02dc060c5451ddd02de01d8091009a017c31e863b0372077c79281150035018603681051d5e03fc768809102123cf4072827302f23ebc001861b000a3bbc1cf832b03be580479240058c36000c74c863b0c7233fc2ae80050ede0cfc0628fab087a56ecb784005800e27da001c05f00063ecc0028f6b00c205e47d280b71f4e031c77780c1049e095c1298fbb1efe00ac02a810901fe04147d78f3d1da23abc30d81b905b2110a060c0c71dde00f405b8fa700c200147b5805100063ecc1ae805f0c7a18e411b8855018209bc0648f7f019e3ebc23187f101ee03b40618f3c819f11c4086804881930184060826f06ba18f431c80051ed608dc4268837018e3bbc01e80b71f4e01440018fb300be552c7d7847110e6012479e810718f63aba060c35d0c7a18e40028f6b046e213c42180b71f4e01840bc80031f6618dc7aa83b7052e032423184671f5e3eec02a82771efe030414d8eae81930d7431e8639000a3dac11b863700c2031c42b891910aa3bbc01e80b71f4e05e402880031f66017c3f880e500e63eec3c88690818f02dc7d3806106e20dac74c80ce816f3e940028f6b00063ecc1ae863d0c7618e431b845f084e22bc42a823b05b2018e0f18ed080c300147b580031f660d7431e86391f26095411b884f1152018c0308fa680c70d747c980051ed6095431e8639046e213c0018fb310ae246400a8fbb00c63bbc4218069241a3d52034c63d0c6e0ccc10d406380063ecc7c9835d0c7a18e40028f6b04aa08dc42b8919002a3eec74c811902ea018c7d3814108ea05240d382712b25018e1ae863d0c7200147b58237109e22a40018fb300c318ec31b892c800b000c7d98e990c7618dc1b98375000a033c7d3845f084e22a441c80612f0a02a429c8fb703b2077c0f18f3d1e4a3b4407484e080c30db40028175023205240a0400586da3e4c0018fb306ba3bbca648005110e244c00a8fbb2f560e2c7aa40158c7218dc3cb826308ce1a42002ceef1f2618dc40a8843000a0d6c7aa400d8aea3eac029805f00d6116c290400b81ee03d47d78f7f04ce01c2001c0031dde0d7474c863d0c72003479e800b0a8614f429a80d91f6e3e4ca6481bd00c6298c1998f55002a08dc0698f6b2f563eea00ac84f102a565c0ef8f2480173e9c00a8fa7001601840068f3d00063bbc7c9806300d21d043a4853f1f6e06f41bc835d06b613f47aa40699f4e002c031800306ba3a6431e86390ab203240bd863b0c6e213c454838d114a109c7d58faf08c215d43168aa31f75018e74c825504b63dac7aa837306ea06fa005c061001a3cf40bd805f0c7618dc2998fb7000e00547c9800b049e01b412f84271efe22a40388839098e3eba005c56b002a018400385330e9a1d643a3800d1e7a) (q (ReplayFast.packedGroup 6 0x118c0018fa7009e18f431d87fd104220a43f088e5011e01843068fb72f223abc04880931da2078479240059f5e118c07b861b000a3bbc007855d00023c2c08996f92dee3edc045807c801f000478587fd1052017c472858a801b000c7d380011e1615742af96f51f5500167d780050c3603dc23180031f4e0004785802b0aba157c7d585f12899002e31d86390abe10f2002c61b00063e9c2a58fb70a9e18e401880450356001c0e085f91e4a04f475797b901420cb425e40038c7618dc0018005125a3eca002c0030c7618dc213800f1f5e11dc0068f3d030a042c012824f00163bbc2308455000a3eec7d5884f00f622044218f9300d23d52006c00f1f5e0004785800b1dde044c001863b0c6e0034305862d1f6e5be40338426801b002c777800f1f5e003423b80011e1600447c9818714bd00460058eef001e3ebc006800300023c2c31d8637084e0e340918a5b08c23eac1ae83630aba3eec97c8f6a801f000c31d86371149002e001863b0c6e002c0d68fba8017000c31d8637084e01b422e84551f5e3eac0058ed102021922005c18100aa3dfc23d80011e16002c02c89c31f2600447b5400b8c7a18e40838eaf00163dac16a815b0469002e0838eaf00023c2c02f84d70cc24e6422780370aba580c20d835d05a21a1c0a54003915e229c4548855276220e40018f3d0016114c036806708be117423084551f663ebc7dd8fab001e3dfc04b8eef003204040838ed11d5e346cbad82d105aa13247b59399006e106a00cc0011e1618f431c818100b2270c7c985d71ed5003e00584611f7611747d7845f1f66000c79e88b1103a0004785805f00aa060400e8eee8017000c79e88a7103e22bc42480011e16003c7d9801b1dde060400c80e501ea03dc00580211efe3ebc7b58f25011a068c7c9401980363bbc02088b1001e3ecc0008f0b009e017c74c806f00323dfc12f825304c209647c98f6b1f763d5440d9785069261141b7810e80330004785804f00be22c4020806f049e003c7d9801b1dde06040018f3d114e207c45480711f5e006476889d508f63eec7ca825d1ed63d540f082e12b723c941ae819e8033003c7d9801b1dde06040018f3d11561ffc45388b30082009c7d58019020a3abc04897690a8207047db40278c7618e4024401b808222c40078fb3114e207c45980011e16013c02f863d0c7618e408987df011e5b6c1ae802700de006c00a8ed11efe02447578105008e3e4c04680571f5e11b47d58049899610ea023c0011e16011c7d2402780063cf4458881d00023c2c02f80f71f5e0076006955e8037000478596db06ba013c02f806f002a3dfc7d280ff00023c2cb6d835d02261fec1b28f931ed60b8440d95b91f7609747aa40159d32097c129826104b23e4c7b58fbb1eaa5a0c10297850d520cf401380a8801f000c79e88b1103a0004785805f001e3bbc0898137033a0faa007c63900023c2c45388b300923eac02088b100063cf400d8f25103e4ec445788f71092013c02f801d010205fc7c980151f760084037825b04aa097c7aa8f6b1efe081420d82d105c23e9476887fb001e0332024c55f0b05008631e863700ca03d40778f7f1d5e0d3c322829704323d5200ec041114e22c40018f3d00363c9445488dd1072107c00e8eaf01320124927802101ee3eba024c0990b0e154432e8027288a5ca2010c0991e7a017c927808b1f5e186c010401d80063cf4454883900be00747db80030116017c79e80ef1152237441c861d0043162c0f7855d00f900760778611038207ba00dc81f00023c2c027805f0c7a18ec27781170aba157c0a287df1f560d74047809501263b4475784e501f6038c7d281931ed60b8497c8f7f1f7603d4130806e803322c445780011e16013c02f86390c6e11b4209824f00de03b407c8ed11efe33f458b805704da3eec7b58f93032a3d52002c0011e1618e422f845d08c211547d98faf1f763eac0c2810b033601ec4408f6b1f2609447aa40038082229c0008f0b009e18f431d81d503b63c947688117003500060ec80011f4e010431e863b1e7a000c77781e303be3b44792804d01d2025408a81a50fbe20dc543400380023e9c001863b0c7218dc67f855d0ae215fc7d98fab08be5e8a000c1df00323ecc0028f7f00023ebc07c805f1e4a07640f18f3d1da23e9430d81f50a5900660ef8f250182006404a80628033076479e8063034a00147bf805f003a3e92000c0051efe000c23880011f66006479e887303a2093c79281d71f4a3b4416b80eb012a033440588a3108a21440248f6b04d209941358f931eaa3eec034806b19fe3bba00cc0051efe03d40008fb302f6000c00c8cff14ee3bbc64e8f24803300042b88fb2800311c40108001007a00ec7778eaf02ea041c012400180023eec23380051efe098400c8f3d00a60142000c0191e7a00147bf80031d3201cc0008f6b00ee3eac043805304be09647c98f5502f2081434f86a901ba0492043ce990c7200f401f81cf010e3bbc7aa865f006e069cb2c405380a603d4001805f0c7618e49c387e3107a22cc21e855d19fe3bbc04bc00d150d021e01d8a8d1d5d01de20a84d9095a01da000c253000101deb0186610416106405940498c7a18e40244021800a3dfc00c8f3d0106021c12780211f76066c7b5800100e71164028cfab082a54e2024c23505a6) (ReplayFast.packedGroup 6 0xe1c09a8813113a0fe2006c00500162f02001c8c5000a002c0014005802e00340058e6b001a002c0d78e390ed6111c6b1800529b202e4610400d8016003401392c71865003600685d5088e002c14b80050922006a005c0050922111c000800b0be61dac02e94d9010a054c0c694bf0dae18143039331004a1f6c01484ed133603844c98cf6805302bc2df84831ad2127c28f88bf1a8e239c96983cb0551009600087db180a2ff461497db124d002e02e800d010a002c2f981530baa00043ed8d06801700ac3b594d9000a00342ed8025005202142488001000e00b4302832b008a002c017804b26621a5c0188683291d00c600087db30a202bc1e59074805f1f6c632400b80020fbc3ed849130a2181c04e800a805700342ed8029088e00046a787db1aa100a62ea800c804f1f6c0004025831a1db42ea80011c7a23143ed8e2e800b0014013805d000e0004ae88dad118a1f6c6cf4005888e00140128d3700520bdc6b140298dda248a012c0012736063469988c50fb634c2002c027273601743d080010ec218dc0c683a70eda16d446281a90c0a02b40228025062a1f6c6cb818b0a3e0012013c7ab2736028c00388c5273636ec3428000804b1f6c676402186260a8413e83c53001002e05783cb20da4ef493740058f0650e4b2b4001a7360004013802505b5000601381a90026001c01382db000a1daca6c94bf03421b5c000800b07962a74002876b29b2000401382db034252fc36b800b079630443df8020801713dc5f68d53015e61b445f88e70fa624bc6bb86051a9100060d083e7000a009c16d876b29b2000401c808500522fb46a980bf001602f2014c1a105b600e40148c110342037c01082da80530b6c0d084f7015e0734684807918ce181c025894a800b009c16d876b29b2366469a8bf7031616ec1e5827d000a0214677891511321fa4b2b9875015a18046c24027918a001cb8c83c3034223149bc876b29b201745b88033178a178c37c8b9b090602c2012c0a503410086305802d0fb61f642ce80070ede250461a86050c0e4cc40978c0717fe19cc615401b8036250200ec0df03421f4436c401b85ee00e40dd4019ae32005200bc5db0019004659b8011167a1f3c0db40158fa200c2008cb3700ba2cec3ea81b6801f23d443b94d10f260fda006c76d000d002e3cf80ca800700c40018816801361645e2400585b600e40d040038062037c0534001801200447d9800d00023c2c0058eef0226003c00280031f4e013c31e863b00fe20843f08015011e46dc757401580023c2c0058eef102a00a40458fb680130004785800b1dde044c0088fb3001a01fc41080031f4e00142388639002a13240048fab003658ec75740158c7618f40008f0b00163bbc089800f009e1f8440a80031f4e001423889f91d5e00a40488fb71da212ac8834011802e001400a801107c63b4200ac0050022137c76840118c7618f40008f0b00163bbc089800f009e006475780910fc2208440487df003a3eac002805f00221ff4b6d8d1b086a0d741688367049e08bc7b582452b7200bc7aa801504b63dfc0468f9280230004785800b1dde044c007804f00320044757401d80063e9c20a97350009006e0008f0b00163bbc089800f000a013c26484db1da200460738091002100660018fa7000a11c42578a73002f189c002400b80063e9c2a28fb3001a000c7d380011e16017c2a58fb7002e3abc00c8f3d0c2203bc0e0800b13ee07bc7d5846705fa10547dd84912cd9006600b8eaf0036003400780011e16013c31e863b022e024c3f0882100fd005e0018fa713f60012006c55d0019002e22c948b0015003600280031f4e00040068f0a801f00140018fa7007627ec757400d8abe065c7d54005801e3bbc002800d1f6d00160028fb3000614f47d3400d80023c2c089800d1e7a3ebc07b86152df1003e0028fb300060352006c0031f4e00147d984731f5e0004785804f00be18f431d8185001a3c9408b800f1d5e00ec04987df1026006476880fd004a005caa68eee8033000478581170039005e31d863d00023c2c0068f25022e003c757803b009e024c3f0884f1f5e03cc0018fa7000a3ecc239805f0106093c3f7801908ca3eea007c0051f66000c7d380c100063e9c0028fb30a7a3edc0068f25001e15740018fa708e6016c3148d38801f000478581b114b50036007800d1d5d003e0028fb300063e9c29e8fb700023c2c2a28eef02263ebc02f819903a63b42006c0051f66000c7d385451dde00f42398faf00023c2c027805f00b6074c1278ed101da12047d584570a42009a002c0051e7a3ebc0018fa7001e3bbc2a580051e7a0004785800d022e006a006cfaf1f6e183423180011e16005c768800d2795005e7d78fb70c1a001479e800f1dde118c0008f0b002e00749e580051e7a00ec7578103007e3d540be80031f4e0004785855f1f5611a4440826d1f7603447bf401d81da000c7d380011e16013c02f863d0c761f8400888210992132c0a38fab0aba513200bcfb70c1a003c77784630b0e000c7d380011e163a640478091012a3abc792811b2f12126c2a78075092210bc21684b92796005c142855d01763eaa007c0031f4e0004785804f007a044c007855d0abe00347d58ed1289a03b42648011012a006e0ea8f24802318f431d872a801f00047858113007a))) (q (ReplayFast.packedGroup 4 0x642010c00309e9007600195648037000c734401980062efa00bc0031c4900560018d248027000c6fa4011800631f2007c0031ae100360018e868013000c72540059d2a000e00480170009000600680010be616da000c0030002004c7458011001a005471485f30c0e0b6c6fc84f3013e17fc0078e4e802b18140064013a6620032008c00d0006000437b86fd1d16619c640400f8efe0e1430788a0801b000c0008035011228e2001c00d0bda1f5400787cf00061f6c04d8bc6801f17cc006c7db0f9e000c0a98a3880172e9c004c00b0012001c002400b8026000c3df801c80131e8c06d800d008900160008003002a000c000800507ce0062002c00b0002000c00285dd02590016005800500124ddc5aa4009893a02aca0e4005a69600040088003000a2ebc58497d70be2179c372802317022e64242800880171dac0058013036a536400187bf016a00040118b81175e2d740a68b0908fe5c641e180091069003600187d10001002e0008003002a000c0009379118a5c6449185e3002253641e186d70f9e1efc5d78b0917321e245ae848300121c1c37f812b02aa2eda004c27d062618dc3ce800f0fed001600087cf00071dac223800500162d8c00080030022003400494d9161d00265da800906260f1447d802110661f0433c81150712) (q (ReplayFast.packedGroup 2 0x1e5e08961000500162b080038032005c00280030c02004c3c3800d0036002c0048133000e505c00a801f0022003c00e827f0045005e00b800d8bda000a005c5f90007003430580030015005e45e801a801b053c00c4003a66200343038013002e17cc00185ff0012147c01088d68047010c1da40038006) (ReplayFast.packedGroup 1 0x80050006182c2f9814f000d00162f68003800a00240014005800a0112004c60507bd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41595 : (runProg 6 (evenMask 217) (s41595,get4 s41595 0) p41595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h64 h78 h79 h95 h96 h106 h111 h114 h120 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41595 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,Z6736,(R u1 Z4 1)⟩,⟨Z811,Z4296,(R Z7537 u95 95),Z811⟩,⟨(R u96 Z1649 96),Z5147,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 Z2444 111),(R Z5792 u120 120),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u68 Z168 68),Z3578,Z6867,(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),Z4632,(R Z7780 u95 95),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),(R Z5310 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2675,(R (R Z5861 u114 114) u124 124),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z367 68),Z3780,Z7089,(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R Z4759 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2055,(R Z5478 u124 124),Z2055,Z2055⟩,⟨(R u53 Z2818 53),Z6174,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4005 u78 78),Z7333,(R u68 Z587 68)⟩,⟨(R Z1393 u95 95),(R (R Z4855 u78 78) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u111 Z2234 111),(R Z5657 u114 114),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3014 57),Z6454,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3424,Z6766,(R u65 Z22 65)⟩,⟨Z901,Z4374,(R Z7600 u95 95),Z901⟩,⟨Z1724,Z5177,Z1724,Z1724⟩,⟨(R u111 Z2481 111),Z5809,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3613,Z6940,(R u65 Z213 65)⟩,⟨Z1095,Z4666,Z1095,Z1095⟩,⟨Z1949,(R Z5360 u124 124),Z1949,Z1949⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z5965,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3805,(R Z7139 u95 95),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z4779 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),Z5502,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z2876 64),Z6246,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4035 u78 78) u120 120),Z7386,(R u79 Z641 79)⟩,⟨Z1447,(R (R Z4883 u78 78) u114 114),Z1447,Z1447⟩,⟨(R Z2316 u47 47),Z5688,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6518,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3488,Z6787,(R u4 (R u1 Z39 1) 4)⟩,⟨Z954,Z4418,Z7650,Z954⟩,⟨Z1799,Z5207,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5826 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z277,Z3674,(R Z7003 u95 95),Z277⟩,⟨Z1121,(R Z4693 u120 120),Z1121,Z1121⟩,⟨Z1973,(R Z5400 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2741 117),Z6030,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3861,Z7198,(R Z487 u78 78)⟩,⟨Z1320,(R Z4801 u78 78),Z1320,Z1320⟩,⟨(R u106 Z2175 106),Z5540,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2930 121),(R Z6314 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z667,Z4169,Z7439,Z667⟩,⟨(R Z1499 u95 95),(R (R Z4900 u78 78) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2358,Z5707,Z2358,Z2358⟩,⟨(R u64 Z3220 64),(R Z6574 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3534,Z6823,(R u4 Z149 4)⟩,⟨(R u4 Z989 4),(R Z4530 u114 114),(R Z7703 u95 95),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z5284,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2649,(R Z5844 u124 124),Z2649,Z2649⟩⟩,⟨⟨(R u79 Z327 79),Z3729,Z7062,(R u79 Z327 79)⟩,⟨Z1161,(R Z4719 u120 120),Z1161,Z1161⟩,⟨Z2013,Z5424,Z2013,Z2013⟩,⟨(R u53 Z2758 53),Z6102,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3891,Z7281,(R u4 Z548 4)⟩,⟨Z1347,(R Z4824 u78 78),Z1347,Z1347⟩,⟨Z2204,Z5570,Z2204,Z2204⟩,⟨(R u57 Z2948 57),Z6382,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4238 u120 120),Z7475,(R u111 (R u79 Z746 79) 111)⟩,⟨Z1533,Z5095,Z1533,Z1533⟩,⟨(R Z2398 u78 78),(R Z5734 u120 120),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3319,Z6658,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3384,Z6740,(R u1 Z8 1)⟩,⟨(R u65 Z845 65),Z4310,Z7562,(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5163,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u111 Z2448 111),(R Z5796 u114 114),(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3583,Z6879,(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),Z4642,(R Z7787 u95 95),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),Z5320,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2681,(R Z5865 u120 120),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z377 68),Z3787,(R Z7109 u95 95),(R u68 Z377 68)⟩,⟨(R u96 Z1219 96),(R (R Z4764 u78 78) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2060,(R Z5485 u124 124),Z2060,Z2060⟩,⟨(R u53 Z2822 53),Z6190,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z599,(R Z4018 u78 78),Z7341,Z599⟩,⟨Z1410,(R Z4868 u78 78),Z1410,Z1410⟩,⟨Z2248,Z5662,Z2248,Z2248⟩,⟨(R u121 Z3038 121),Z6466,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3430,(R Z6770 u95 95),(R u65 Z26 65)⟩,⟨(R Z915 u114 114),Z4390,Z7621,(R Z915 u114 114)⟩,⟨(R Z1737 u42 42),(R Z5183 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u111 Z2487 111),(R Z5814 u124 124),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z225,Z3633,Z6961,Z225⟩,⟨Z1101,(R Z4673 u114 114),Z1101,Z1101⟩,⟨Z1959,Z5368,Z1959,Z1959⟩,⟨(R u53 Z2725 53),Z5978,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,Z7156,(R u65 Z431 65)⟩,⟨Z1282,(R Z4784 u78 78),Z1282,Z1282⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5506 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2882,Z6262,Z2882,Z2882⟩⟩,⟨⟨Z655,(R (R Z4040 u78 78) u124 124),Z7403,Z655⟩,⟨Z1459,(R Z4887 u78 78),Z1459,Z1459⟩,⟨(R Z2321 u47 47),Z5692,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6538,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3495,Z6794,(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,(R Z4490 u114 114),(R Z7655 u95 95),Z967⟩,⟨Z1813,Z5228,Z1813,Z1813⟩,⟨Z2581,(R (R Z5832 u120 120) u124 124),Z2581,Z2581⟩⟩,⟨⟨Z291,Z3683,Z7025,Z291⟩,⟨Z1125,(R Z4698 u124 124),Z1125,Z1125⟩,⟨Z1977,(R (R Z5404 u114 114) u120 120),Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z6046,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z517,Z3874,Z7221,Z517⟩,⟨Z1328,(R Z4806 u78 78),Z1328,Z1328⟩,⟨(R u106 Z2179 106),(R Z5556 u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2934 121),Z6330,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,(R Z4180 u124 124),Z7448,Z671⟩,⟨Z1507,Z5058,Z1507,Z1507⟩,⟨Z2368,(R Z5722 u124 124),Z2368,Z2368⟩,⟨(R u64 Z3265 64),(R Z6593 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3543,Z6833,(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),(R Z4542 u124 124),Z7721,(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z5290,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,(R Z5848 u120 120),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z339 4),Z3735,Z7069,(R u4 Z339 4)⟩,⟨(R Z1176 u95 95),(R Z4726 u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2030,Z5447,Z2030,Z2030⟩,⟨(R u53 Z2762 53),Z6118,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3958 u120 120),Z7295,(R u4 Z557 4)⟩,⟨Z1369,(R Z4842 u78 78),Z1369,Z1369⟩,⟨(R u111 Z2216 111),(R Z5577 u120 120),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2955 57),Z6406,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z771,Z4246,Z7499,Z771⟩,⟨(R u96 Z1541 96),Z5108,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u111 Z2432 111),(R Z5738 u114 114),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3337,Z6694,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3390,Z6746,(R u1 Z13 1)⟩,⟨Z864,Z4350,Z7576,Z864⟩,⟨(R u1 Z1663 1),(R Z5169 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2467,Z5800,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z176 1),Z3589,Z6897,(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z4653,Z7803,(R u117 Z1067 117)⟩,⟨Z1924,Z5333,Z1924,Z1924⟩,⟨Z2690,(R (R Z5869 u120 120) u124 124),Z2690,Z2690⟩⟩,⟨⟨Z387,Z3793,Z7122,Z387⟩,⟨(R u57 Z1239 57),(R Z4768 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),(R Z5490 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2846 117),Z6206,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4024 u78 78),Z7358,(R Z621 u15 15)⟩,⟨(R Z1419 u32 32),(R (R Z4872 u78 78) u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2268 u42 42),Z5679,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u64 Z3069 64),Z6486,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,Z6777,(R u65 Z30 65)⟩,⟨Z935,(R Z4405 u120 120),Z7637,Z935⟩,⟨(R Z1761 u114 114),(R Z5188 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2495,Z5818,Z2495,Z2495⟩⟩,⟨⟨Z249,Z3641,Z6971,Z249⟩,⟨Z1108,(R (R Z4680 u114 114) u120 120),Z1108,Z1108⟩,⟨Z1964,Z5372,Z1964,Z1964⟩,⟨(R u53 Z2731 53),Z5990,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z452,Z3835,Z7175,Z452⟩,⟨Z1300,(R Z4792 u78 78),Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z5525,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z6278,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z659,Z4122,Z7412,Z659⟩,⟨Z1471,(R (R (R Z4891 u78 78) u114 114) u124 124),Z1471,Z1471⟩,⟨(R u111 Z2336 111),(R Z5696 u114 114),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3203,Z6546,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3501,Z6801,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R Z4498 u120 120),Z7665,(R u4 Z973 4)⟩,⟨Z1817,Z5247,Z1817,Z1817⟩,⟨Z2623,(R Z5836 u124 124),Z2623,Z2623⟩⟩,⟨⟨Z304,Z3691,Z7049,Z304⟩,⟨Z1129,Z4704,Z1129,Z1129⟩,⟨(R Z2003 u47 47),Z5411,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2750 117),Z6061,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z525 79),Z3878,Z7232,(R u79 Z525 79)⟩,⟨Z1335,(R Z4811 u78 78),Z1335,Z1335⟩,⟨(R u106 Z2183 106),(R Z5562 u120 120),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2939 121),Z6354,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4190,(R Z7455 u95 95),(R u79 Z732 79)⟩,⟨Z1517,Z5074,Z1517,Z1517⟩,⟨Z2377,(R Z5726 u114 114),Z2377,Z2377⟩,⟨(R u64 Z3270 64),Z6610,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3548,Z6843,(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),Z4596,(R Z7737 u95 95),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R Z5295 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,Z5852,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z346 4),Z3741,(R Z7073 u95 95),(R u4 Z346 4)⟩,⟨(R Z1180 u95 95),Z4730,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2036,Z5453,Z2036,Z2036⟩,⟨(R u117 Z2789 117),Z6130,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3986 u78 78),Z7301,(R u4 Z564 4)⟩,⟨Z1377,(R (R Z4846 u78 78) u124 124),Z1377,Z1377⟩,⟨(R u111 Z2222 111),(R Z5582 u120 120),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z2999,Z6418,Z2999,Z2999⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4258,Z7510,(R (R Z781 u15 15) u32 32)⟩,⟨Z1566,Z5114,Z1566,Z1566⟩,⟨(R u111 (R u79 Z2436 79) 111),Z5746,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3352,Z6719,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,Z6758,(R u1 Z17 1)⟩,⟨Z887,(R Z4358 u124 124),(R Z7588 u95 95),Z887⟩,⟨(R u65 Z1698 65),Z5173,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2471 64),(R Z5805 u114 114),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3595,Z6928,(R u65 Z206 65)⟩,⟨Z1087,(R Z4661 u124 124),Z7825,Z1087⟩,⟨Z1942,Z5339,Z1942,Z1942⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z5914,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3799,Z7131,(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z4773 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u120 120),(R Z5494 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 Z2867 64),Z6226,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4029 u78 78),(R Z7366 u95 95),(R u79 Z637 79)⟩,⟨(R u96 Z1426 96),(R (R Z4879 u78 78) u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2279 106),(R Z5684 u124 124),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3076,Z6502,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,Z6782,(R u65 Z34 65)⟩,⟨Z942,(R Z4410 u124 124),Z7645,Z942⟩,⟨Z1787,Z5192,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5822,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z254,Z3647,Z6980,Z254⟩,⟨Z1115,(R (R Z4684 u114 114) u124 124),Z1115,Z1115⟩,⟨Z1969,(R Z5394 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2737 117),Z6006,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3841,Z7191,(R Z466 u42 42)⟩,⟨Z1311,(R (R Z4796 u78 78) u124 124),Z1311,Z1311⟩,⟨(R u106 Z2169 106),Z5533,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2926 57),Z6302,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z663,Z4136,Z7428,Z663⟩,⟨(R Z1495 u95 95),(R (R Z4895 u78 78) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2351,(R Z5703 u120 120),Z2351,Z2351⟩,⟨(R Z3207 u128 128),Z6554,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3527,Z6816,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),Z4508,Z7691,(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z5266,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,(R (R Z5840 u114 114) u124 124),Z2645,Z2645⟩⟩,⟨⟨Z310,Z3722,Z7056,Z310⟩,⟨Z1146,(R Z4714 u120 120),Z1146,Z1146⟩,⟨Z2009,(R Z5415 u124 124),Z2009,Z2009⟩,⟨(R u53 Z2754 53),Z6078,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z535,Z3883,(R Z7259 u95 95),Z535⟩,⟨Z1339,(R Z4819 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2187 106),(R Z5566 u114 114),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2944 121),(R Z6366 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4224,Z7462,(R u111 (R u79 Z738 79) 111)⟩,⟨(R u96 Z1527 96),(R Z5085 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2385 106),Z5730,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u64 Z3278 64),Z6634,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3568,(R Z6851 u95 95),(R u68 Z164 68)⟩,⟨Z1023,Z4624,Z7757,Z1023⟩,⟨(R u68 Z1863 68),Z5306,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2670,(R (R (R Z5857 u114 114) u120 120) u124 124),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z353 4),Z3763,Z7077,(R u4 Z353 4)⟩,⟨Z1186,(R Z4753 u78 78),Z1186,Z1186⟩,⟨Z2046,(R Z5461 u124 124),Z2046,Z2046⟩,⟨(R u53 Z2808 53),Z6150,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3994 u78 78),Z7310,(R u68 Z580 68)⟩,⟨(R Z1389 u95 95),(R Z4851 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u111 Z2226 111),Z5586,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3003 57),Z6434,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4286,Z7520,(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5139,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z5750 u124 124),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3359,Z6732,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z6737,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4298 u120 120),Z7542,(R u1 Z814 1)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5158,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z5793 u124 124),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨(R u68 Z169 68),Z3579,Z6869,(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R Z4634 u120 120),(R Z7782 u95 95),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R Z5311 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2677,(R Z5862 u114 114),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z371 68),Z3782,Z7093,(R u68 Z371 68)⟩,⟨(R u96 Z1210 96),(R Z4760 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2056,Z5479,Z2056,Z2056⟩,⟨(R u53 Z2819 53),Z6178,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4008 u78 78),(R Z7334 u95 95),(R u68 Z589 68)⟩,⟨Z1394,(R (R Z4856 u78 78) u124 124),Z1394,Z1394⟩,⟨Z2235,(R Z5659 u120 120),Z2235,Z2235⟩,⟨(R u57 Z3015 57),Z6456,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3425,Z6767,(R u65 Z23 65)⟩,⟨Z911,Z4378,(R Z7603 u95 95),Z911⟩,⟨(R Z1734 u42 42),(R (R Z5179 u114 114) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u111 Z2482 111),(R (R Z5811 u120 120) u124 124),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3620,Z6942,(R u65 Z214 65)⟩,⟨Z1097,Z4668,Z1097,Z1097⟩,⟨Z1951,Z5362,Z1951,Z1951⟩,⟨(R u53 Z2722 53),Z5966,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R Z7141 u95 95),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R Z4780 u78 78) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5503 u120 120) u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u64 Z2877 64),Z6250,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4036 u78 78) u120 120),Z7393,(R Z650 u78 78)⟩,⟨Z1448,(R Z4884 u78 78),Z1448,Z1448⟩,⟨(R Z2318 u47 47),(R Z5689 u120 120),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6526,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3489,Z6788,(R u68 (R u65 Z62 65) 68)⟩,⟨Z961,Z4420,(R Z7652 u95 95),Z961⟩,⟨Z1803,Z5215,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5827 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3675,(R Z7004 u95 95),(R Z279 u78 78)⟩,⟨Z1122,(R Z4694 u120 120),Z1122,Z1122⟩,⟨Z1974,Z5401,Z1974,Z1974⟩,⟨(R u117 Z2742 117),Z6034,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z493,Z3866,Z7200,Z493⟩,⟨Z1322,(R Z4802 u78 78),Z1322,Z1322⟩,⟨(R u106 Z2176 106),Z5541,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2931 121),Z6318,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,(R Z4174 u120 120),Z7440,Z668⟩,⟨Z1500,(R (R Z4901 u78 78) u124 124),Z1500,Z1500⟩,⟨Z2362,(R Z5719 u114 114),Z2362,Z2362⟩,⟨(R Z3237 u47 47),(R Z6578 u95 95),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3539,Z6824,(R u4 Z152 4)⟩,⟨(R u4 Z990 4),Z4534,Z7708,(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z5285,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2658,Z5845,Z2658,Z2658⟩⟩,⟨⟨Z330,Z3730,Z7063,Z330⟩,⟨Z1162,(R Z4720 u120 120),Z1162,Z1162⟩,⟨(R u111 Z2020 111),(R Z5428 u124 124),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2759 53),Z6106,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3930,Z7285,(R u4 Z551 4)⟩,⟨Z1349,(R Z4825 u78 78),Z1349,Z1349⟩,⟨(R Z2210 u47 47),Z5571,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2950 57),Z6386,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4240 u120 120),Z7477,(R u111 (R u79 Z749 79) 111)⟩,⟨Z1535,(R Z5099 u124 124),Z1535,Z1535⟩,⟨(R u111 Z2429 111),(R Z5735 u124 124),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3323,Z6666,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3385,Z6742,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z4314,Z7567,(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5164,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2454,Z5797,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z173 68),Z3585,Z6886,(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),Z4644,(R Z7789 u95 95),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),(R Z5324 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2683,(R Z5866 u124 124),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z378 68),Z3789,Z7112,(R u68 Z378 68)⟩,⟨(R u96 Z1222 96),(R (R Z4765 u78 78) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2061,Z5487,Z2061,Z2061⟩,⟨(R u117 Z2843 117),Z6193,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z609,(R Z4020 u78 78),Z7349,Z609⟩,⟨(R Z1415 u32 32),(R Z4869 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2264 u42 42),Z5673,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3039 121),Z6470,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,Z6773,(R u65 Z27 65)⟩,⟨(R Z916 u114 114),Z4396,Z7633,(R Z916 u114 114)⟩,⟨(R Z1738 u42 42),(R Z5184 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u111 Z2489 111),(R Z5815 u124 124),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z228,Z3635,(R Z6962 u95 95),Z228⟩,⟨Z1102,(R Z4674 u114 114),Z1102,Z1102⟩,⟨Z1961,(R Z5369 u120 120),Z1961,Z1961⟩,⟨(R u53 Z2726 53),Z5982,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z436,Z3826,Z7159,Z436⟩,⟨Z1288,(R Z4785 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R Z5507 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z6266,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z656,(R Z4044 u78 78),Z7405,Z656⟩,⟨Z1461,(R Z4888 u78 78),Z1461,Z1461⟩,⟨(R u111 Z2323 111),(R Z5693 u114 114),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3158,Z6541,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z6796,Z88⟩,⟨Z968,(R Z4492 u114 114),(R Z7658 u95 95),Z968⟩,⟨Z1814,(R Z5231 u120 120),Z1814,Z1814⟩,⟨Z2582,(R Z5833 u120 120),Z2582,Z2582⟩⟩,⟨⟨Z297,Z3684,Z7038,Z297⟩,⟨Z1126,(R Z4699 u124 124),Z1126,Z1126⟩,⟨Z1984,(R (R Z5405 u114 114) u124 124),Z1984,Z1984⟩,⟨(R u117 Z2747 117),Z6050,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3875,Z7223,(R Z518 u15 15)⟩,⟨Z1329,(R Z4808 u78 78),Z1329,Z1329⟩,⟨(R u106 Z2180 106),Z5557,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2936 121),Z6334,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z672,Z4182,Z7449,Z672⟩,⟨Z1508,Z5059,Z1508,Z1508⟩,⟨(R Z2370 u42 42),Z5723,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u64 Z3266 64),(R Z6594 u95 95),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3545,Z6835,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z4546,Z7725,(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z5291,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2662,(R Z5849 u120 120),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z340 4),Z3737,Z7070,(R u4 Z340 4)⟩,⟨(R Z1177 u95 95),(R Z4727 u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2031,Z5449,Z2031,Z2031⟩,⟨(R u53 Z2763 53),Z6122,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3978 u78 78),Z7296,(R u4 Z560 4)⟩,⟨Z1370,(R (R Z4843 u78 78) u114 114),Z1370,Z1370⟩,⟨Z2219,(R Z5578 u124 124),Z2219,Z2219⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6409,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z773,Z4250,Z7501,Z773⟩,⟨Z1544,(R Z5111 u120 120),Z1544,Z1544⟩,⟨(R u111 Z2433 111),(R (R Z5740 u114 114) u124 124),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3339,Z6713,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3412,Z6749,(R u1 Z14 1)⟩,⟨Z879,Z4352,Z7582,Z879⟩,⟨Z1680,Z5170,Z1680,Z1680⟩,⟨(R u64 Z2468 64),Z5801,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3591,Z6899,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z4656,Z7806,(R u117 Z1069 117)⟩,⟨Z1935,(R Z5336 u120 120),Z1935,Z1935⟩,⟨Z2691,(R (R Z5870 u120 120) u124 124),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z389 1),Z3794,Z7124,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z4769 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,(R Z5491 u124 124),Z2078,Z2078⟩,⟨(R u117 Z2847 117),Z6210,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z622 u15 15),(R (R Z4026 u78 78) u114 114),Z7360,(R Z622 u15 15)⟩,⟨(R Z1420 u32 32),(R (R Z4873 u78 78) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2269 106),Z5680,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u64 Z3070 64),Z6493,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,Z6779,(R u65 Z31 65)⟩,⟨Z938,(R Z4406 u120 120),Z7641,Z938⟩,⟨Z1765,(R Z5189 u120 120),Z1765,Z1765⟩,⟨Z2498,(R Z5819 u120 120),Z2498,Z2498⟩⟩,⟨⟨Z250,Z3642,Z6972,Z250⟩,⟨Z1110,(R (R Z4681 u114 114) u124 124),Z1110,Z1110⟩,⟨Z1965,(R Z5387 u124 124),Z1965,Z1965⟩,⟨(R u53 Z2732 53),(R Z5994 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z461,Z3837,(R Z7179 u95 95),Z461⟩,⟨Z1302,(R (R Z4793 u78 78) u114 114),Z1302,Z1302⟩,⟨(R u106 Z2163 106),(R Z5528 u120 120),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2920 57),Z6286,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z660,Z4126,(R Z7414 u95 95),Z660⟩,⟨Z1472,(R (R Z4892 u78 78) u114 114),Z1472,Z1472⟩,⟨Z2346,(R Z5698 u120 120),Z2346,Z2346⟩,⟨Z3204,Z6549,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3503,Z6802,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R Z4500 u120 120),Z7674,(R u4 Z976 4)⟩,⟨Z1818,Z5251,Z1818,Z1818⟩,⟨Z2634,Z5837,Z2634,Z2634⟩⟩,⟨⟨(R Z306 u15 15),Z3696,Z7051,(R Z306 u15 15)⟩,⟨Z1134,Z4705,Z1134,Z1134⟩,⟨Z2004,(R (R Z5412 u120 120) u124 124),Z2004,Z2004⟩,⟨(R u117 Z2751 117),Z6062,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3880,Z7236,(R u79 Z526 79)⟩,⟨Z1336,(R Z4812 u78 78),Z1336,Z1336⟩,⟨(R u106 Z2184 106),(R Z5563 u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2941 121),Z6358,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4198,(R Z7456 u95 95),(R u79 Z733 79)⟩,⟨Z1518,Z5077,Z1518,Z1518⟩,⟨(R u106 Z2379 106),Z5727,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3272 64),Z6614,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3550,Z6844,(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z4606 u120 120),Z7742,(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z5296,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,(R (R Z5854 u114 114) u124 124),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z347 4),Z3746,Z7074,(R u4 Z347 4)⟩,⟨(R Z1181 u95 95),Z4732,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2038,Z5457,Z2038,Z2038⟩,⟨(R (R Z2805 u114 114) u120 120),Z6138,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3987 u78 78),Z7302,(R u4 Z566 4)⟩,⟨Z1381,(R Z4847 u78 78),Z1381,Z1381⟩,⟨Z2223,(R Z5583 u120 120),Z2223,Z2223⟩,⟨(R u57 Z3000 57),Z6422,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4266,Z7512,(R (R Z782 u15 15) u32 32)⟩,⟨Z1568,Z5131,Z1568,Z1568⟩,⟨(R u111 (R u79 Z2437 79) 111),(R (R Z5747 u120 120) u124 124),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3353,(R Z6722 u95 95),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z6759,(R u1 Z18 1)⟩,⟨Z888,Z4362,Z7595,Z888⟩,⟨(R u65 Z1700 65),(R Z5174 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R Z5806 u114 114),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z207 65),Z3596,Z6930,(R u65 Z207 65)⟩,⟨Z1088,(R Z4662 u124 124),Z7833,Z1088⟩,⟨Z1945,Z5352,Z1945,Z1945⟩,⟨(R (R Z2715 u114 114) u120 120),Z5954,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3800,Z7133,(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z4776 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),(R (R Z5496 u114 114) u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 Z2868 64),Z6234,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4031 u78 78),(R Z7368 u95 95),(R u79 Z638 79)⟩,⟨(R u96 Z1431 96),(R (R Z4880 u78 78) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2293 u124 124),Z5685,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6506,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3471,Z6783,(R u4 (R u1 Z36 1) 4)⟩,⟨Z943,(R Z4412 u124 124),Z7646,Z943⟩,⟨Z1788,Z5193,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5823 u114 114),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z264,Z3649,Z6986,Z264⟩,⟨Z1116,(R Z4686 u114 114),Z1116,Z1116⟩,⟨Z1970,Z5396,Z1970,Z1970⟩,⟨(R u117 Z2738 117),Z6010,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3854,(R Z7193 u95 95),(R u106 Z470 106)⟩,⟨Z1313,(R Z4797 u78 78),Z1313,Z1313⟩,⟨(R u106 Z2171 106),Z5535,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2927 57),Z6306,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z664,Z4142,Z7430,Z664⟩,⟨(R Z1496 u95 95),(R Z4896 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2352,(R Z5704 u120 120),Z2352,Z2352⟩,⟨(R Z3208 u128 128),Z6561,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3530,Z6819,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),Z4510,Z7695,(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z5278,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,(R Z5841 u114 114),Z2646,Z2646⟩⟩,⟨⟨(R u79 Z315 79),Z3725,Z7057,(R u79 Z315 79)⟩,⟨Z1151,(R Z4716 u120 120),Z1151,Z1151⟩,⟨Z2010,(R Z5416 u124 124),Z2010,Z2010⟩,⟨(R u53 Z2755 53),Z6082,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z538 79),Z3884,(R Z7260 u95 95),(R u79 Z538 79)⟩,⟨Z1340,(R (R Z4820 u78 78) u114 114),Z1340,Z1340⟩,⟨(R u106 Z2188 106),Z5567,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2945 121),Z6370,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4228,Z7466,(R u111 (R u79 Z740 79) 111)⟩,⟨(R u96 Z1528 96),Z5086,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u106 Z2386 106),Z5731,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u64 Z3281 64),Z6638,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3570,(R Z6852 u95 95),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z4626 u114 114),Z7764,(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R (R Z5307 u120 120) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,(R (R Z5858 u114 114) u120 120),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z361 68),Z3775,Z7078,(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z4754 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2050,Z5462,Z2050,Z2050⟩,⟨(R u53 Z2809 53),Z6154,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3996 u78 78),(R Z7323 u95 95),(R u68 Z581 68)⟩,⟨(R Z1390 u95 95),(R Z4852 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2230,Z5654,Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z6442,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4290 u114 114),(R Z7522 u95 95),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1643 96),Z5141,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 Z2441 111),(R Z5751 u124 124),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3372,Z6733,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,Z6738,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4302 u124 124),Z7550,(R u65 Z840 65)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5161 u120 120),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z5794,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨(R u68 Z170 68),Z3581,Z6870,(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R Z4636 u120 120),(R Z7783 u95 95),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5312,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2678,(R (R Z5863 u120 120) u124 124),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z372 68),Z3783,Z7105,(R u68 Z372 68)⟩,⟨(R u96 Z1213 96),(R Z4761 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2057,Z5481,Z2057,Z2057⟩,⟨(R u53 Z2820 53),Z6182,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4014 u78 78),Z7337,(R u68 Z590 68)⟩,⟨Z1397,(R Z4857 u78 78),Z1397,Z1397⟩,⟨Z2239,(R Z5660 u124 124),Z2239,Z2239⟩,⟨(R u121 Z3036 121),(R Z6458 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3427,Z6768,(R u65 Z24 65)⟩,⟨(R Z913 u114 114),Z4386,Z7608,(R Z913 u114 114)⟩,⟨Z1735,(R (R Z5180 u114 114) u124 124),Z1735,Z1735⟩,⟨(R u111 Z2484 111),(R Z5812 u120 120),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3625,Z6944,(R u65 Z218 65)⟩,⟨Z1098,Z4670,Z1098,Z1098⟩,⟨Z1954,Z5364,Z1954,Z1954⟩,⟨(R u53 Z2723 53),Z5970,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3808,(R Z7143 u95 95),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z4781 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5504 u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2878,Z6253,Z2878,Z2878⟩⟩,⟨⟨Z653,(R (R Z4038 u78 78) u124 124),Z7400,Z653⟩,⟨Z1450,(R (R Z4885 u78 78) u120 120),Z1450,Z1450⟩,⟨(R Z2319 u47 47),(R Z5690 u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6533 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3491,Z6789,(R u68 (R u65 Z63 65) 68)⟩,⟨Z964,Z4472,(R Z7653 u95 95),Z964⟩,⟨Z1805,(R Z5219 u124 124),Z1805,Z1805⟩,⟨Z2572,(R Z5828 u120 120),Z2572,Z2572⟩⟩,⟨⟨(R Z280 u78 78),Z3677,(R Z7007 u95 95),(R Z280 u78 78)⟩,⟨Z1123,(R Z4696 u120 120),Z1123,Z1123⟩,⟨Z1975,Z5402,Z1975,Z1975⟩,⟨(R u117 Z2743 117),Z6038,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3868,Z7209,(R Z514 u15 15)⟩,⟨Z1325,(R Z4804 u78 78),Z1325,Z1325⟩,⟨(R u106 Z2177 106),Z5552,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2932 121),Z6322,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,(R Z4177 u124 124),Z7442,Z669⟩,⟨Z1505,(R (R Z4902 u78 78) u124 124),Z1505,Z1505⟩,⟨Z2363,Z5720,Z2363,Z2363⟩,⟨(R u111 Z3254 111),(R Z6582 u95 95),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3540,Z6825,(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R Z4538 u120 120),Z7718,(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z5288 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2659,Z5846,Z2659,Z2659⟩⟩,⟨⟨Z334,Z3732,Z7064,Z334⟩,⟨Z1165,(R Z4722 u124 124),Z1165,Z1165⟩,⟨(R u111 Z2021 111),Z5429,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2760 53),Z6110,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3950 u114 114),Z7288,(R u4 Z554 4)⟩,⟨Z1358,(R Z4838 u78 78),Z1358,Z1358⟩,⟨(R Z2212 u47 47),(R (R Z5573 u114 114) u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2951 57),Z6394,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4242 u124 124),Z7479,(R (R u79 Z752 79) u95 95)⟩,⟨(R u96 Z1537 96),Z5101,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u111 Z2430 111),Z5736,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3325,Z6674,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3386,Z6743,(R u1 Z11 1)⟩,⟨(R u65 Z851 65),Z4336,Z7568,(R u65 Z851 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5165,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2465,(R Z5798 u120 120),Z2465,Z2465⟩⟩,⟨⟨(R u68 Z174 68),Z3586,(R Z6892 u95 95),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),Z4646,(R Z7792 u95 95),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),Z5326,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,(R Z5867 u124 124),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z379 68),Z3791,Z7114,(R u68 Z379 68)⟩,⟨(R Z1231 u120 120),(R Z4766 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2065,(R Z5488 u114 114),Z2065,Z2065⟩,⟨(R u117 Z2844 117),Z6194,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z619,(R Z4022 u78 78),(R Z7353 u95 95),Z619⟩,⟨(R Z1417 u32 32),(R (R Z4870 u78 78) u114 114),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2266 u42 42),(R Z5676 u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3040 121),Z6474,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,Z6774,(R u65 Z28 65)⟩,⟨Z917,(R Z4398 u114 114),Z7635,Z917⟩,⟨(R u106 Z1743 106),Z5186,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2491,Z5816,Z2491,Z2491⟩⟩,⟨⟨Z243,Z3637,Z6964,Z243⟩,⟨Z1103,(R Z4676 u114 114),Z1103,Z1103⟩,⟨Z1962,(R Z5370 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2728 53),Z5986,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z440,Z3830,Z7161,Z440⟩,⟨Z1296,(R Z4788 u78 78),Z1296,Z1296⟩,⟨(R u121 Z2125 121),Z5508,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),Z6270,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z657,(R Z4046 u78 78),Z7407,Z657⟩,⟨Z1469,(R (R Z4889 u78 78) u114 114),Z1469,Z1469⟩,⟨(R u111 Z2325 111),(R (R Z5694 u114 114) u120 120),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u64 Z3174 64),Z6542,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3498,Z6798,(R u4 (R u1 Z89 1) 4)⟩,⟨Z969,Z4493,Z7661,Z969⟩,⟨Z1815,(R Z5232 u124 124),Z1815,Z1815⟩,⟨Z2585,(R Z5834 u120 120),Z2585,Z2585⟩⟩,⟨⟨(R Z302 u15 15),Z3686,Z7042,(R Z302 u15 15)⟩,⟨Z1127,Z4701,Z1127,Z1127⟩,⟨Z1990,(R Z5408 u120 120),Z1990,Z1990⟩,⟨(R u117 Z2748 117),Z6054,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z519 u15 15),Z3876,Z7225,(R Z519 u15 15)⟩,⟨Z1331,(R (R Z4809 u78 78) u120 120),Z1331,Z1331⟩,⟨(R u106 Z2181 106),Z5558,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2937 121),Z6342,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z676,Z4186,Z7451,Z676⟩,⟨Z1509,(R Z5070 u124 124),Z1509,Z1509⟩,⟨(R Z2374 u42 42),Z5724,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u64 Z3267 64),Z6602,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3546,(R Z6839 u95 95),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z4552,Z7728,(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z5293,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,(R Z5850 u124 124),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z341 4),Z3738,Z7071,(R u4 Z341 4)⟩,⟨Z1178,(R Z4728 u124 124),Z1178,Z1178⟩,⟨Z2032,(R Z5450 u120 120),Z2032,Z2032⟩,⟨(R u117 Z2787 117),Z6126,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3982 u78 78),Z7297,(R u4 Z561 4)⟩,⟨Z1375,(R Z4844 u78 78),Z1375,Z1375⟩,⟨(R u111 Z2220 111),Z5580,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2979 121),Z6410,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4252,Z7502,(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1551 u78 78),(R Z5112 u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z5742 u114 114),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3341,Z6716,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,Z6751,(R u1 Z15 1)⟩,⟨Z882,(R Z4354 u120 120),Z7584,Z882⟩,⟨(R u65 Z1689 65),Z5171,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2469,(R (R Z5803 u114 114) u120 120),Z2469,Z2469⟩⟩,⟨⟨(R u1 Z186 1),Z3593,Z6910,(R u1 Z186 1)⟩,⟨Z1070,(R Z4658 u120 120),Z7810,Z1070⟩,⟨Z1937,(R Z5337 u124 124),Z1937,Z1937⟩,⟨Z2692,(R Z5871 u120 120),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z392 1),Z3795,Z7126,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z4770 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),Z5492,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2848 117),Z6214,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4027 u78 78) u114 114),(R Z7362 u95 95),(R Z623 u15 15)⟩,⟨(R u96 Z1421 96),(R Z4876 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u106 Z2270 106),(R Z5681 u114 114),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u64 Z3071 64),Z6494,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z6780,(R u65 Z32 65)⟩,⟨Z940,(R Z4407 u120 120),(R Z7643 u95 95),Z940⟩,⟨Z1770,(R Z5190 u124 124),Z1770,Z1770⟩,⟨(R Z2506 u128 128),(R Z5820 u124 124),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z251,Z3644,(R Z6973 u95 95),Z251⟩,⟨Z1113,(R (R Z4682 u114 114) u124 124),Z1113,Z1113⟩,⟨Z1966,Z5389,Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z5998,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3839,Z7186,(R Z462 u42 42)⟩,⟨Z1305,(R Z4794 u78 78),Z1305,Z1305⟩,⟨(R u106 Z2164 106),(R Z5529 u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),Z6294,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z661,Z4132,Z7421,Z661⟩,⟨Z1473,(R (R Z4893 u78 78) u114 114),Z1473,Z1473⟩,⟨Z2348,(R Z5699 u124 124),Z2348,Z2348⟩,⟨(R Z3205 u128 128),Z6550,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,(R Z6809 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R Z4502 u124 124),Z7676,(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5261,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,(R Z5838 u114 114),Z2635,Z2635⟩⟩,⟨⟨(R Z307 u15 15),Z3719,Z7053,(R Z307 u15 15)⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨Z2007,(R Z5413 u120 120),Z2007,Z2007⟩,⟨(R u117 Z2752 117),Z6070,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3881,Z7242,(R u79 Z531 79)⟩,⟨Z1337,(R Z4814 u78 78),Z1337,Z1337⟩,⟨(R u106 Z2185 106),Z5564,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2942 121),Z6361,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4206,(R Z7457 u95 95),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1519,Z5081,Z1519,Z1519⟩,⟨(R u106 Z2380 106),(R Z5728 u120 120),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 Z3275 64),Z6622,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3563,Z6846,(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z4608 u120 120),Z7754,(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z5297,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2668,(R Z5855 u114 114),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z351 4),Z3749,Z7075,(R u4 Z351 4)⟩,⟨Z1182,(R Z4751 u78 78),Z1182,Z1182⟩,⟨Z2040,Z5459,Z2040,Z2040⟩,⟨Z2806,Z6142,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z574 68),(R Z3988 u78 78),Z7303,(R u68 Z574 68)⟩,⟨Z1387,(R Z4848 u78 78),Z1387,Z1387⟩,⟨Z2224,(R Z5584 u124 124),Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z6426,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4272,Z7516,(R (R Z783 u15 15) u32 32)⟩,⟨Z1571,(R Z5134 u120 120),Z1571,Z1571⟩,⟨(R u111 Z2438 111),(R Z5748 u120 120),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3355,Z6725,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z6760,(R u65 Z20 65)⟩,⟨Z890,Z4366,(R Z7598 u95 95),Z890⟩,⟨Z1706,(R Z5175 u124 124),Z1706,Z1706⟩,⟨(R u64 Z2473 64),(R Z5807 u120 120),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3606,Z6934,(R u65 Z208 65)⟩,⟨Z1090,(R Z4663 u124 124),Z7835,Z1090⟩,⟨Z1947,Z5356,Z1947,Z1947⟩,⟨(R (R Z2716 u114 114) u124 124),Z5958,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3801,Z7135,(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z4777 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R Z5498 u114 114),Z2083,Z2083⟩,⟨Z2871,Z6238,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z639 79),(R Z4032 u78 78),Z7383,(R u79 Z639 79)⟩,⟨(R u96 Z1432 96),(R Z4881 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,Z5686,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6510,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3472,(R Z6784 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z948,Z4414,Z7647,Z948⟩,⟨Z1789,Z5201,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5824 u114 114) u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3651,Z6990,(R Z275 u78 78)⟩,⟨Z1117,(R Z4690 u114 114),Z1117,Z1117⟩,⟨Z1971,Z5398,Z1971,Z1971⟩,⟨(R u117 Z2739 117),Z6014,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u106 Z476 106),Z3859,Z7194,(R u106 Z476 106)⟩,⟨Z1316,(R Z4798 u78 78),Z1316,Z1316⟩,⟨(R u106 Z2173 106),(R Z5538 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2928 57),Z6309,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z665,Z4158,Z7432,Z665⟩,⟨(R Z1497 u95 95),(R (R (R Z4898 u78 78) u120 120) u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2356,(R Z5705 u124 124),Z2356,Z2356⟩,⟨Z3209,Z6562,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3531,(R Z6820 u95 95),(R u4 Z144 4)⟩,⟨(R u4 Z986 4),Z4512,(R Z7699 u95 95),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R Z5282 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2647,(R Z5842 u114 114),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z316 79),Z3726,Z7058,(R u79 Z316 79)⟩,⟨Z1156,(R Z4717 u120 120),Z1156,Z1156⟩,⟨(R u111 Z2011 111),Z5417,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2756 53),Z6086,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z543,Z3885,Z7268,Z543⟩,⟨Z1341,(R (R Z4822 u78 78) u120 120),Z1341,Z1341⟩,⟨Z2189,(R Z5568 u120 120),Z2189,Z2189⟩,⟨Z2946,Z6374,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z742 79),(R Z4230 u114 114),Z7472,(R u79 Z742 79)⟩,⟨(R u96 Z1530 96),Z5087,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2388,(R Z5732 u114 114),Z2388,Z2388⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6646,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3575,(R Z6854 u95 95),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z4628 u114 114),(R Z7770 u95 95),(R u53 Z1032 53)⟩,⟨Z1865,(R Z5308 u120 120),Z1865,Z1865⟩,⟨Z2672,(R (R Z5859 u114 114) u120 120),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z365 68),Z3776,Z7080,(R u68 Z365 68)⟩,⟨Z1205,(R Z4756 u78 78),Z1205,Z1205⟩,⟨Z2052,Z5473,Z2052,Z2052⟩,⟨(R u53 Z2810 53),Z6162,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4002 u78 78),Z7330,(R u68 Z583 68)⟩,⟨Z1391,(R (R Z4853 u78 78) u114 114),Z1391,Z1391⟩,⟨(R u111 Z2232 111),Z5655,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3012 57),Z6450,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4293,Z7525,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 Z1644 96),(R Z5144 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z5752,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3373,Z6734,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,(R Z6739 u95 95),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4306,Z7555,(R u65 Z843 65)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5162 u124 124),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z5795,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3582,Z6872,(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R Z4638 u124 124),(R Z7785 u95 95),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),Z5313,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2679,(R Z5864 u120 120),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z373 68),Z3786,Z7108,(R u68 Z373 68)⟩,⟨(R u96 Z1216 96),(R Z4763 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2058,(R Z5484 u120 120),Z2058,Z2058⟩,⟨(R u53 Z2821 53),Z6186,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4016 u78 78),Z7339,(R u68 Z592 68)⟩,⟨Z1398,(R Z4858 u78 78),Z1398,Z1398⟩,⟨Z2242,Z5661,Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z6462,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3428,Z6769,(R u65 Z25 65)⟩,⟨(R Z914 u114 114),Z4388,Z7616,(R Z914 u114 114)⟩,⟨(R Z1736 u42 42),(R Z5182 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u111 Z2485 111),(R Z5813 u120 120),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3632,Z6957,(R u65 Z219 65)⟩,⟨Z1100,Z4672,Z1100,Z1100⟩,⟨Z1957,Z5366,Z1957,Z1957⟩,⟨(R u53 Z2724 53),Z5974,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3809,Z7150,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z4782 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5505 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u64 Z2879 64),Z6254,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z654,(R (R Z4039 u78 78) u124 124),Z7401,Z654⟩,⟨Z1458,(R (R Z4886 u78 78) u124 124),Z1458,Z1458⟩,⟨Z2320,Z5691,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6537,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3493,Z6791,(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,Z4482,(R Z7654 u95 95),Z966⟩,⟨Z1808,Z5220,Z1808,Z1808⟩,⟨Z2576,(R Z5829 u124 124),Z2576,Z2576⟩⟩,⟨⟨Z281,Z3682,Z7020,Z281⟩,⟨Z1124,(R Z4697 u124 124),Z1124,Z1124⟩,⟨Z1976,(R Z5403 u114 114),Z1976,Z1976⟩,⟨(R u117 Z2744 117),Z6042,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3873,Z7220,(R Z515 u15 15)⟩,⟨Z1326,(R Z4805 u78 78),Z1326,Z1326⟩,⟨(R u106 Z2178 106),(R Z5555 u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2933 121),Z6326,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,(R Z4178 u124 124),Z7447,Z670⟩,⟨Z1506,(R Z4903 u78 78),Z1506,Z1506⟩,⟨Z2364,(R Z5721 u120 120),Z2364,Z2364⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6586 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3542,Z6827,(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),(R Z4540 u120 120),Z7719,(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R Z5289 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,(R (R Z5847 u120 120) u124 124),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z335 4),Z3733,Z7066,(R u4 Z335 4)⟩,⟨Z1174,(R Z4724 u124 124),Z1174,Z1174⟩,⟨Z2026,Z5430,Z2026,Z2026⟩,⟨(R u53 Z2761 53),Z6114,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3954,Z7294,(R u4 Z555 4)⟩,⟨Z1363,(R Z4841 u78 78),Z1363,Z1363⟩,⟨(R Z2215 u47 47),(R Z5576 u114 114),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2953 57),Z6402,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,(R Z4244 u124 124),Z7484,Z758⟩,⟨(R u96 Z1539 96),Z5104,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z5737,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3331,Z6682,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,Z6744,(R u1 Z12 1)⟩,⟨Z859,(R Z4346 u114 114),Z7572,Z859⟩,⟨Z1659,(R Z5168 u120 120),Z1659,Z1659⟩,⟨(R u64 Z2466 64),(R Z5799 u124 124),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z175,Z3587,Z6895,Z175⟩,⟨(R u117 Z1065 117),(R Z4652 u114 114),Z7801,(R u117 Z1065 117)⟩,⟨Z1919,Z5329,Z1919,Z1919⟩,⟨Z2689,Z5868,Z2689,Z2689⟩⟩,⟨⟨Z384,Z3792,Z7116,Z384⟩,⟨Z1235,(R Z4767 u78 78),Z1235,Z1235⟩,⟨Z2071,Z5489,Z2071,Z2071⟩,⟨(R u117 Z2845 117),Z6202,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4023 u78 78),Z7357,(R Z620 u15 15)⟩,⟨Z1418,(R Z4871 u78 78),Z1418,Z1418⟩,⟨Z2267,(R Z5677 u124 124),Z2267,Z2267⟩,⟨(R u121 Z3041 121),Z6478,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,Z6775,(R u65 Z29 65)⟩,⟨Z922,Z4402,Z7636,Z922⟩,⟨(R u106 Z1749 106),(R (R Z5187 u120 120) u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2493,(R Z5817 u114 114),Z2493,Z2493⟩⟩,⟨⟨Z248,Z3639,Z6969,Z248⟩,⟨Z1104,(R (R Z4678 u114 114) u120 120),Z1104,Z1104⟩,⟨Z1963,Z5371,Z1963,Z1963⟩,⟨(R u53 Z2729 53),Z5989,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z446,Z3833,Z7168,Z446⟩,⟨Z1299,(R Z4791 u78 78),Z1299,Z1299⟩,⟨(R u121 Z2126 121),Z5521,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z6274,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z658,(R Z4048 u78 78),Z7409,Z658⟩,⟨Z1470,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1470,Z1470⟩,⟨Z2328,(R (R Z5695 u114 114) u124 124),Z2328,Z2328⟩,⟨Z3183,Z6545,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3500,Z6800,(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,Z4496,Z7662,Z970⟩,⟨Z1816,Z5234,Z1816,Z1816⟩,⟨Z2613,(R Z5835 u124 124),Z2613,Z2613⟩⟩,⟨⟨(R Z303 u15 15),Z3689,Z7047,(R Z303 u15 15)⟩,⟨Z1128,Z4702,Z1128,Z1128⟩,⟨(R Z1998 u47 47),(R Z5409 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2749 117),Z6058,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z520 79),Z3877,Z7228,(R u79 Z520 79)⟩,⟨Z1334,(R (R Z4810 u78 78) u124 124),Z1334,Z1334⟩,⟨(R u106 Z2182 106),Z5559,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2938 121),Z6350,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z677,Z4188,(R Z7454 u95 95),Z677⟩,⟨Z1510,Z5072,Z1510,Z1510⟩,⟨(R u106 Z2375 106),Z5725,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u64 Z3269 64),Z6606,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3547,Z6842,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4592,(R Z7735 u95 95),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z5294 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,(R Z5851 u124 124),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z345 4),Z3739,Z7072,(R u4 Z345 4)⟩,⟨(R Z1179 u95 95),Z4729,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2033,(R Z5451 u124 124),Z2033,Z2033⟩,⟨(R u117 Z2788 117),Z6129,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3984 u78 78),(R Z7298 u95 95),(R u4 Z563 4)⟩,⟨Z1376,(R (R Z4845 u78 78) u120 120),Z1376,Z1376⟩,⟨(R u111 Z2221 111),(R (R Z5581 u120 120) u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6414 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4254,Z7506,(R Z780 u15 15)⟩,⟨Z1564,Z5113,Z1564,Z1564⟩,⟨(R u111 Z2435 111),(R Z5743 u120 120),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3351,Z6718,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,(R Z6755 u95 95),(R u1 Z16 1)⟩,⟨Z885,(R Z4356 u120 120),Z7586,Z885⟩,⟨(R u65 Z1692 65),(R Z5172 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2470 64),(R (R Z5804 u114 114) u124 124),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3594,Z6911,(R u65 Z202 65)⟩,⟨Z1076,(R Z4660 u120 120),Z7821,Z1076⟩,⟨Z1939,Z5338,Z1939,Z1939⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z5872 u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3797,(R Z7128 u95 95),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z4772 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2080 u120 120),Z5493,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2857 u120 120),Z6218,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4028 u78 78) u114 114),(R Z7364 u95 95),(R Z625 u15 15)⟩,⟨(R u96 Z1425 96),(R (R Z4877 u78 78) u114 114),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u106 Z2272 106),(R Z5683 u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3072,(R Z6498 u95 95),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,Z6781,(R u65 Z33 65)⟩,⟨Z941,(R Z4408 u120 120),Z7644,Z941⟩,⟨Z1782,(R Z5191 u124 124),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5821,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z253,Z3645,Z6976,Z253⟩,⟨Z1114,(R (R Z4683 u114 114) u124 124),Z1114,Z1114⟩,⟨Z1968,(R Z5393 u120 120),Z1968,Z1968⟩,⟨(R u53 Z2736 53),Z6002,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3840,Z7189,(R Z464 u42 42)⟩,⟨Z1310,(R (R Z4795 u78 78) u120 120),Z1310,Z1310⟩,⟨(R u106 Z2166 106),Z5531,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),Z6298,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z662,Z4134,Z7424,Z662⟩,⟨Z1479,(R (R Z4894 u78 78) u120 120),Z1479,Z1479⟩,⟨Z2350,(R (R Z5702 u120 120) u124 124),Z2350,Z2350⟩,⟨(R Z3206 u128 128),Z6553,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3506,Z6813,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R Z4504 u124 124),Z7683,(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z5265 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,(R (R Z5839 u114 114) u120 120),Z2639,Z2639⟩⟩,⟨⟨(R u79 Z309 79),Z3721,Z7055,(R u79 Z309 79)⟩,⟨Z1137,Z4708,Z1137,Z1137⟩,⟨(R u111 Z2008 111),(R Z5414 u120 120),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2753,Z6074,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z532 79),Z3882,Z7244,(R u79 Z532 79)⟩,⟨Z1338,(R Z4818 u78 78),Z1338,Z1338⟩,⟨(R u106 Z2186 106),Z5565,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2943 121),Z6362,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4222,(R Z7459 u95 95),(R u79 Z736 79)⟩,⟨Z1520,(R Z5084 u120 120),Z1520,Z1520⟩,⟨Z2382,(R Z5729 u124 124),Z2382,Z2382⟩,⟨(R u64 Z3276 64),Z6630,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3566,(R Z6850 u95 95),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),Z4614,Z7755,(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R Z5302 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2669,(R Z5856 u114 114),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z352 4),Z3756,Z7076,(R u4 Z352 4)⟩,⟨Z1185,(R Z4752 u78 78),Z1185,Z1185⟩,⟨Z2044,(R Z5460 u120 120),Z2044,Z2044⟩,⟨(R u53 Z2807 53),Z6146,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3992 u78 78),Z7305,(R u68 Z577 68)⟩,⟨(R Z1388 u95 95),(R Z4850 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2225,(R Z5585 u124 124),Z2225,Z2225⟩,⟨(R u57 Z3002 57),Z6430,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4282,Z7518,(R Z784 u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5135 u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u111 Z2439 111),(R Z5749 u120 120),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3357,Z6727,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z6764,(R u65 Z21 65)⟩,⟨Z895,Z4368,(R Z7599 u95 95),Z895⟩,⟨Z1712,Z5176,Z1712,Z1712⟩,⟨(R u64 Z2474 64),(R Z5808 u124 124),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3611,(R Z6937 u95 95),(R u65 Z212 65)⟩,⟨Z1093,(R Z4664 u124 124),Z7838,Z1093⟩,⟨Z1948,(R Z5359 u120 120),Z1948,Z1948⟩,⟨(R (R Z2717 u120 120) u124 124),Z5962,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3803,(R Z7138 u95 95),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R (R Z4778 u78 78) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R Z5500 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2873 64),Z6242,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4034 u78 78) u120 120),Z7384,(R u79 Z640 79)⟩,⟨(R Z1444 u124 124),(R Z4882 u78 78),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2304,(R Z5687 u114 114),Z2304,Z2304⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6514,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3475,Z6785,(R u4 (R u1 Z38 1) 4)⟩,⟨Z952,Z4416,Z7648,Z952⟩,⟨Z1790,(R Z5205 u124 124),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5825 u114 114) u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3671,Z6999,(R Z276 u78 78)⟩,⟨Z1119,(R Z4692 u114 114),Z1119,Z1119⟩,⟨Z1972,(R Z5399 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2740 117),Z6022,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u106 Z482 106),Z3860,Z7196,(R u106 Z482 106)⟩,⟨Z1317,(R Z4799 u78 78),Z1317,Z1317⟩,⟨(R u106 Z2174 106),(R Z5539 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2929 57),Z6310,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z666,(R Z4166 u114 114),Z7438,Z666⟩,⟨Z1498,(R (R Z4899 u78 78) u120 120),Z1498,Z1498⟩,⟨Z2357,(R Z5706 u124 124),Z2357,Z2357⟩,⟨Z3211,(R Z6570 u95 95),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3533,Z6821,(R u4 Z145 4)⟩,⟨(R u4 Z987 4),Z4520,(R Z7700 u95 95),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z5283,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2648,(R Z5843 u120 120),Z2648,Z2648⟩⟩,⟨⟨(R u79 Z321 79),Z3727,(R Z7059 u95 95),(R u79 Z321 79)⟩,⟨Z1158,(R Z4718 u120 120),Z1158,Z1158⟩,⟨(R u111 Z2012 111),Z5422,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2757 53),Z6094,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z546,Z3886,Z7279,Z546⟩,⟨Z1346,(R (R Z4823 u78 78) u124 124),Z1346,Z1346⟩,⟨Z2198,(R Z5569 u124 124),Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6378,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4236,Z7474,(R u111 (R u79 Z744 79) 111)⟩,⟨Z1531,Z5088,Z1531,Z1531⟩,⟨(R u106 Z2391 106),Z5733,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3317,Z6654,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3577,Z6863,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z4629,(R Z7772 u95 95),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R Z5309 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2673,(R (R Z5860 u114 114) u124 124),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z366 68),Z3778,Z7085,(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R Z4757 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2053,Z5476,Z2053,Z2053⟩,⟨(R u53 Z2817 53),Z6170,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4004 u78 78),Z7332,(R u68 Z586 68)⟩,⟨(R Z1392 u95 95),(R Z4854 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u111 Z2233 111),Z5656,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3013 57),Z6453,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4294,(R Z7533 u95 95),(R u96 Z804 96)⟩,⟨(R u96 Z1646 96),(R Z5145 u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z5789,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3375,Z6735,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41595 ok41595)
