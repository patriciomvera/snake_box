import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s32714 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506557) (lf 5903624713299868942348) (lf 155653)) (node (lf 8412526037914533249156) (lf 136354475212807) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 123709085573321) (lf 981897974504865838) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 1008926177660452950) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812062219) (lf 94567060160556) (lf 6051252710184853962766) (lf 1812062219)) (node (lf 26941189316623) (lf 126450682675228) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 8855401024664405458996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1117018060370149476) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1135006070465789957) (lf 8191327227616722354196) (lf 1220629)) (node (lf 16711622837) (lf 1135024762163740700) (lf 16711622837) (lf 16711622837)) (node (lf 14967070935) (lf 1117019159478976566) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 1022408384944848918) (lf 3211543) (lf 3211543))) (node (node (lf 33537050976269) (lf 136348368306252) (lf 7674737335355692335136) (lf 33537050976269)) (node (lf 5973286981) (lf 8412643133699505373228) (lf 5973286981) (lf 5973286981)) (node (lf 1117024664285675688) (lf 981897974504865868) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3375437) (lf 1022425978204897318) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335431) (lf 136348502523909) (lf 6936669403027247153164) (lf 1335431)) (node (lf 2751782949) (lf 1135032459483644004) (lf 2751782949) (lf 2751782949)) (node (lf 5839151123) (lf 119855223881774) (lf 5839151123) (lf 5839151123)) (node (lf 2023669) (lf 8855473100950141190230) (lf 2023669) (lf 2023669))) (node (node (lf 95117487743115) (lf 1135001673158066220) (lf 8191201123528620867598) (lf 95117487743115)) (node (lf 1080961228892078224) (lf 1135006070465789980) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272265) (lf 8855464075059188760628) (lf 15101272265) (lf 15101272265)) (node (lf 2056411) (lf 1022405085738827788) (lf 2056411) (lf 2056411))) (node (node (lf 14429659287) (lf 126450682740741) (lf 8191345243114743496726) (lf 14429659287)) (node (lf 68723570860077) (lf 1080989262411497500) (lf 68723570860077) (lf 68723570860077)) (node (lf 1013431976714698912) (lf 136347495530554) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293473) (lf 846761398985261082) (lf 3293473) (lf 3293473))) (node (node (lf 10403111055) (lf 1117005966212005966) (lf 7674692301558441803812) (lf 10403111055)) (node (lf 13893198019) (lf 1026943871886327852) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 1135026961187029068) (lf 1941675) (lf 1941675)) (node (lf 3342681) (lf 1022439173015715888) (lf 3342681) (lf 3342681)))) (node (node (node (lf 122887) (lf 5100503045) (lf 8191093036038052151308) (lf 122887)) (node (lf 1400875) (lf 1135039056553410672) (lf 1400875) (lf 1400875)) (node (lf 16443482329) (lf 131949851967534) (lf 16443482329) (lf 16443482329)) (node (lf 2007157) (lf 8855464095949909688410) (lf 2007157) (lf 2007157))) (node (node (lf 3288473615) (lf 126450682675205) (lf 6051252713483388846100) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 117653516009500) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825607806998102042) (lf 125351036928054) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523849841) (lf 1130524462145044492) (lf 8523849841) (lf 8523849841))) (node (node (lf 14563877015) (lf 119852807700485) (lf 7969822186842263846938) (lf 14563877015)) (node (lf 1450145) (lf 1026915279751725100) (lf 1450145) (lf 1450145)) (node (lf 15906676933) (lf 1080981565829988410) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 1022420480244023328) (lf 3457327) (lf 3457327))) (node (node (lf 158331889188880) (lf 1117010364258517078) (lf 8117414170323392626744) (lf 158331889188880)) (node (lf 100344827885064449117683724) (lf 1135001672554086444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 1135043453861691468) (lf 8389501029) (lf 8389501029)) (node (lf 3539301) (lf 1022435875286089788) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1384583) (lf 131948911755271) (lf 8117504218126684389388) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 981879282806915100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232641470487) (lf 1035926877187293236) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007221) (lf 1135032465456332900) (lf 2007221) (lf 2007221))) (node (node (lf 14027202705) (lf 98961147199493) (lf 6936723450620822208532) (lf 14027202705)) (node (lf 31339772698647) (lf 136347495530524) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 1035945568885194806) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 1022438071222370318) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 138547525812282) (lf 7305658338692754096160) (lf 18143888236565)) (node (lf 1630279) (lf 94563100737580) (lf 1630279) (lf 1630279)) (node (lf 16175128777) (lf 15033417786) (lf 16175128777) (lf 16175128777)) (node (lf 3522871) (lf 1130511269615927332) (lf 3522871) (lf 3522871))) (node (node (lf 12013887651) (lf 1117012562409111557) (lf 8191345279398627213400) (lf 12013887651)) (node (lf 122609573945487) (lf 113254932627502) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 1026943874168029262) (lf 7584211023) (lf 7584211023)) (node (lf 3539313) (lf 1130525565549002822) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548871) (lf 3408255) (lf 6936642381429482881036) (lf 548871)) (node (lf 30239724216359) (lf 138553498591356) (lf 30239724216359) (lf 30239724216359)) (node (lf 132505178595473) (lf 113258154016814) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919390896) (lf 9298140915524447191126) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476770955) (lf 981879282806915077) (lf 7305631307199385174030) (lf 11476770955)) (node (lf 1450033) (lf 8456093724) (lf 1450033) (lf 1450033)) (node (lf 1549304248486510616) (lf 1008926175378751540) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16712130777) (lf 9298276032309361573990) (lf 16712130777) (lf 16712130777))) (node (node (lf 10182836929063844724740) (lf 98964973010996) (lf 8117261029244364079126) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 1035947767908483100) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212121) (lf 1135039055815114806) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 1022420479572934678) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663781805736280076) (lf 8456339461) (lf 7969930276531855818784) (lf 85837127663781805736280076)) (node (lf 14564270279) (lf 1008923975818592300) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 1135020364117164108) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 1022438072832983078) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 94566925828124) (lf 8191048000041778364428) (lf 1335443)) (node (lf 3825541157) (lf 1080990361923141637) (lf 3825541157) (lf 3825541157)) (node (lf 1794259) (lf 136354475212846) (lf 1794259) (lf 1794259)) (node (lf 2007219) (lf 9298239994716249522262) (lf 2007219) (lf 2007219))) (node (node (lf 94567664820356) (lf 9060139054) (lf 6789077440436839301140) (lf 94567664820356)) (node (lf 3959873587) (lf 113254932594716) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 9298194940028278063156) (lf 16711884953) (lf 16711884953)) (node (lf 8389369917) (lf 1022408384273760268) (lf 8389369917) (lf 8389369917))) (node (node (lf 2214797335) (lf 138546787041285) (lf 6936696432321592819738) (lf 2214797335)) (node (lf 68723570810909) (lf 1080990361923141660) (lf 68723570810909) (lf 68723570810909)) (node (lf 827491) (lf 981897974504865850) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 1022435873004388378) (lf 3260709) (lf 3260709))) (node (node (lf 14966546575) (lf 1135020364855738446) (lf 6936804525309719674918) (lf 14966546575)) (node (lf 14698504331) (lf 123156846067756) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 131956428636236) (lf 1958059) (lf 1958059)) (node (lf 3473755) (lf 1022424879901212728) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1171591) (lf 117653515763717) (lf 6936768482219049484300) (lf 1171591)) (node (lf 3959775267) (lf 1135043454465704056) (lf 3959775267) (lf 3959775267)) (node (lf 14832672917) (lf 98959939256372) (lf 14832672917) (lf 14832672917)) (node (lf 8389566565) (lf 8855473103149164445786) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957261) (lf 136348368306222) (lf 6936696429023057936404) (lf 5435957261)) (node (lf 103916265447589) (lf 126450682773532) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 113254932774966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1729451534465302640) (lf 1022405085873045518) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 12416458905) (lf 15033491514) (lf 8191201130125690634266) (lf 12416458905)) (node (lf 12416589985) (lf 810742494819418156) (lf 12416589985) (lf 12416589985)) (node (lf 1892455) (lf 123159932780602) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 1022435873407041568) (lf 3260721) (lf 3260721))) (node (node (lf 1319057) (lf 1135024762902249558) (lf 8191345261806441168952) (lf 1319057)) (node (lf 1695823) (lf 123157382332462) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 1008923978100293710) (lf 8389500973) (lf 8389500973)) (node (lf 3457383) (lf 1130524465366270012) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384581) (lf 136348502523932) (lf 5903624714399380570126) (lf 1384581)) (node (lf 103915728511141) (lf 1116987273641295900) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610110882003) (lf 98964502691892) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 126458870612070) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 981883680853491717) (lf 7674638249566820237332) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 981897974504865820) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 123159932780598) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 1022405086275698708) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 117656670355532) (lf 7674638256163890004000) (lf 15944730714125)) (node (lf 127007486173379) (lf 123156845510700) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712081637) (lf 125352782102586) (lf 16712081637) (lf 16712081637)) (node (lf 3277113) (lf 1130522264732368932) (lf 3277113) (lf 3277113))) (node (node (lf 55528357437477) (lf 1135026961925505114) (lf 55528357437477) (lf 55528357437477)) (node (lf 8191291231262545068174) (lf 125351036928046) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 1135030265225117774) (lf 7449927727) (lf 7449927727)) (node (lf 3473779) (lf 1022439175700070488) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286739) (lf 3539327) (lf 5903633720499123699724) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1035953267547095140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1008921229322158224) (lf 1117010363385823278) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 1080987070233444438) (lf 974947) (lf 974947))) (node (node (lf 13624270987) (lf 1026915279751708677) (lf 7969732108252646506510) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 927840484519739420) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272279) (lf 9298140896832749518900) (lf 15101272279) (lf 15101272279)) (node (lf 16711884985) (lf 1117024657439916144) (lf 16711884985) (lf 16711884985))) (node (node (lf 12147957909) (lf 113254932594693) (lf 6789122477532624715798) (lf 12147957909)) (node (lf 11585104750433446215706) (lf 119855223881756) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123710025179297) (lf 138546921832502) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375389) (lf 1130512368188047382) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 963883579015348302) (lf 6936723459416915230756) (lf 1319067)) (node (lf 1646789) (lf 9298122878036193493036) (lf 1646789) (lf 1646789)) (node (lf 811083) (lf 1080981565829988428) (lf 811083) (lf 811083)) (node (lf 3490127) (lf 1022420481317765168) (lf 3490127) (lf 3490127)))) (node (node (node (lf 106501) (lf 98964972404764) (lf 6936696424625011425292) (lf 106501)) (node (lf 12416524455) (lf 1135033558256893957) (lf 12416524455) (lf 12416524455)) (node (lf 14430134467) (lf 1117018059967332398) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1135024762298269782) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723237347941498886) (lf 113258757996590) (lf 5903651739295679725588) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 125351036895260) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1080962875072053300) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703836) (lf 1022418279878557708) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825410069) (lf 8926511158) (lf 8191075029336124031002) (lf 3825410069)) (node (lf 16980091053) (lf 1117024657037197340) (lf 16980091053) (lf 16980091053)) (node (lf 1892579) (lf 1080977167783411770) (lf 1892579) (lf 1892579)) (node (lf 3260711) (lf 1022407286104293408) (lf 3260711) (lf 3260711))) (node (node (lf 1826967) (lf 981902372551442437) (lf 8191345251910836518950) (lf 1826967)) (node (lf 42336231399437) (lf 1026915281496997932) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056363) (lf 1080989262411497548) (lf 2056363) (lf 2056363)) (node (lf 3277151) (lf 1022438074040942648) (lf 3277151) (lf 3277151)))) (node (node (node (lf 204817) (lf 119855827861532) (lf 6936804511016068513804) (lf 204817)) (node (lf 94569476931722) (lf 138546921832453) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098997070428668052) (lf 1135006070465806388) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712114405) (lf 9298239996915272777818) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956877) (lf 138547525812270) (lf 8117288049742616723476) (lf 9731956877)) (node (lf 134702322458773) (lf 8456192028) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 8456339510) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 1022413881966198798) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 126452763508794) (lf 8191345245313766752282) (lf 1269787)) (node (lf 13624713411) (lf 9150395803058917769260) (lf 13624713411) (lf 13624713411)) (node (lf 16040911047) (lf 1117012562409111610) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 1130525562998865952) (lf 3424565) (lf 3424565))) (node (node (lf 15100813457) (lf 123159932780549) (lf 8191291220809935880252) (lf 15100813457)) (node (lf 43435743043599) (lf 98964502642734) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177901) (lf 9298122896727891165262) (lf 16175177901) (lf 16175177901)) (node (lf 3391851) (lf 1022438074846249028) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1646737) (lf 9060728860) (lf 7969660050658608447502) (lf 1646737)) (node (lf 130304812884109) (lf 3624255516) (lf 130304812884109) (lf 130304812884109)) (node (lf 122610110881943) (lf 1135006070465986612) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 1135043460572610680) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1026919677798285317) (lf 7969822183543728963604) (lf 12013707411)) (node (lf 66524279136309) (lf 1117005965339246620) (lf 66524279136309) (lf 66524279136309)) (node (lf 1576329145188302926) (lf 119855223881782) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3244303) (lf 1022418280415428628) (lf 3244303) (lf 3244303))) (node (node (lf 51129237069837) (lf 15033491532) (lf 7969822190140798730272) (lf 51129237069837)) (node (lf 8486466154191170060422) (lf 1116987273641410604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711983273) (lf 126452293746746) (lf 16711983273) (lf 16711983273)) (node (lf 3440955) (lf 1130525563267301412) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 125359359041636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092016033906830) (lf 8456192046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 9150621001731984375886) (lf 16175194343) (lf 16175194343)) (node (lf 3449251) (lf 5903597691702104670220) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3309953) (lf 5903651734897633214476) (lf 1335429)) (node (lf 1035920284480454790) (lf 1117018059967332357) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1080987069898621072) (lf 1026940568519524398) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811091) (lf 8855464093750886432854) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 1080958477495304236) (lf 7674638246268285353998) (lf 1155085)) (node (lf 16174686381) (lf 1026919677798285340) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509769) (lf 1080987067951743028) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 1022395190134030348) (lf 1040507) (lf 1040507))) (node (node (lf 10256632912558071889926) (lf 15033491510) (lf 6789149499130388987926) (lf 10256632912558071889926)) (node (lf 33539064504365) (lf 136354475212828) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622460577) (lf 15033008186) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 1022439171270885398) (lf 3178785) (lf 3178785))) (node (node (lf 14966595735) (lf 1026933971449659397) (lf 8117360116132747804708) (lf 14966595735)) (node (lf 1663051) (lf 8855419034664868462636) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 123159932780620) (lf 1958125) (lf 1958125)) (node (lf 3178841) (lf 1022431476434206768) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1155205) (lf 9060139036) (lf 8191075021639542636556) (lf 1155205)) (node (lf 1384613) (lf 126452763705446) (lf 1384613) (lf 1384613)) (node (lf 14832836819) (lf 1135033558256893998) (lf 14832836819) (lf 14832836819)) (node (lf 1859795) (lf 1117015867520909402) (lf 1859795) (lf 1859795))) (node (node (lf 927820697673220230) (lf 15033475118) (lf 6936669407425293664276) (lf 927820697673220230)) (node (lf 33538661720085) (lf 138546787041308) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961290) (lf 5100748854) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9335178535360133824700) (lf 1022424876948422668) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5973155865) (lf 113254932627461) (lf 6936768489915630878746) (lf 5973155865)) (node (lf 1548465) (lf 136347898544156) (lf 1548465) (lf 1548465)) (node (lf 13134604257418382426180) (lf 981902372551442490) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506477) (lf 1022413883174158368) (lf 3506477) (lf 3506477))) (node (node (lf 1297054836503805968) (lf 1026938371710943318) (lf 8117459201921619902512) (lf 1297054836503805968)) (node (lf 51132727140365) (lf 9298239971626505338924) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194661) (lf 126452293746764) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 1022424880169648188) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605869320014184452) (lf 126450682527749) (lf 7969840193544191967244) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 810742494416699420) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106587159) (lf 963869282075623476) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072821) (lf 1135026961321525338) (lf 2072821) (lf 2072821))) (node (node (lf 11879456909) (lf 98964972421172) (lf 7231862348601457147924) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 15033008156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718491165) (lf 1117005965339246646) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 1022425976594284558) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426299748362) (lf 136347495383045) (lf 7305649331493499338784) (lf 10404369013426299748362)) (node (lf 1613893) (lf 123156845477932) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 126458870415418) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359031) (lf 1022418281489170468) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 1026940570868416602) (lf 8191291226307494019142) (lf 11476967587)) (node (lf 114912858300559) (lf 15032827950) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399366828) (lf 8855419053356566134862) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3285391) (lf 1022435875957178438) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7379454317793767374980) (lf 810742499986800684) (lf 8117243010447808053262) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 117653515911196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191327264458147414166) (lf 9150512901047276126260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 1035953267077333092) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1035926879268028468) (lf 8191201126827155750932) (lf 14161207443)) (node (lf 11511308765289750265880) (lf 123159664312348) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025162959) (lf 138553498501174) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195157) (lf 1022431474555158548) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521685) (lf 126452763508812) (lf 7969840204539308245024) (lf 51129505521685)) (node (lf 4899528773) (lf 1080958476085723180) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664420122792) (lf 1135043453861691450) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3350935) (lf 1130504672680280102) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 126458870685798) (lf 99517413531813) (lf 99517413531813)) (node (lf 12396576851988690042896) (lf 136347495530542) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1974385) (lf 1080977168723214414) (lf 1974385) (lf 1974385)) (node (lf 3391869) (lf 7674485122781442850828) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 6124985642184786214924) (lf 286725)) (node (lf 8412526040113556504708) (lf 138553498501125) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132505178595529) (lf 123159127375918) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194321) (lf 8412697199984778100822) (lf 16175194321) (lf 16175194321))) (node (node (lf 5033287691) (lf 94563100622853) (lf 6125039686479826386958) (lf 5033287691)) (node (lf 61026184060943) (lf 131948911902748) (lf 61026184060943) (lf 61026184060943)) (node (lf 1777753) (lf 9150548929844295155764) (lf 1777753) (lf 1777753)) (node (lf 8121131065) (lf 1135032458879664228) (lf 8121131065) (lf 8121131065))) (node (node (lf 29139004497941) (lf 1135006071070359604) (lf 8191345242015231868948) (lf 29139004497941)) (node (lf 136901614280873) (lf 117656200593436) (lf 136901614280873) (lf 136901614280873)) (node (lf 14967070927) (lf 1135033558256894006) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 1130494776001740822) (lf 3227927) (lf 3227927))) (node (node (lf 51129237020685) (lf 138546787221509) (lf 7969885240535582031904) (lf 51129237020685)) (node (lf 5973352521) (lf 9150512896649229615148) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 123159127375948) (lf 893027) (lf 893027)) (node (lf 3391821) (lf 1130512369261789222) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204363) (lf 138547525812229) (lf 7674539165976971395084) (lf 1204363)) (node (lf 3288670247) (lf 125352782102533) (lf 3288670247) (lf 3288670247)) (node (lf 6107586627) (lf 125359358771246) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 9150621006130030886998) (lf 2056437) (lf 2056437))) (node (node (lf 774698310208405636) (lf 94566926499884) (lf 8191291195521168441358) (lf 774698310208405636)) (node (lf 1466419) (lf 98964502642716) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 9150611980239078457396) (lf 16711950553) (lf 16711950553)) (node (lf 2072701) (lf 1130491476795719692) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 126452763508790) (lf 6125039693076896153626) (lf 14429642899)) (node (lf 68723570860061) (lf 1117018059967332380) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976446263456) (lf 138546787221562) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178789) (lf 1022420479841370138) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 1117005966346223694) (lf 8117414159328276348964) (lf 1269911)) (node (lf 14698537163) (lf 1080987067414872108) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 119855223881804) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 1130525564072607792) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 9060319260) (lf 6494001588452941152268) (lf 188423)) (node (lf 3154485291) (lf 131949851967493) (lf 3154485291) (lf 3154485291)) (node (lf 14832836757) (lf 1135043453861691438) (lf 14832836757) (lf 14832836757)) (node (lf 8389599349) (lf 9150612001129799385178) (lf 8389599349) (lf 8389599349))) (node (node (lf 5435957263) (lf 126452763508782) (lf 6125039689778361270292) (lf 5435957263)) (node (lf 101716973740181) (lf 119852807700508) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610379350171) (lf 131948912001078) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523817073) (lf 1022439170599796748) (lf 8523817073) (lf 8523817073))) (node (node (lf 10805780629) (lf 119855693643834) (lf 8117396139432208695322) (lf 10805780629)) (node (lf 12685090993) (lf 1116987273641312300) (lf 12685090993) (lf 12685090993)) (node (lf 16443547813) (lf 1117010363385823290) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 1130506871300915232) (lf 3178801) (lf 3178801))) (node (node (lf 1297054836503805968) (lf 1117010364392734806) (lf 8191201146618365050936) (lf 1297054836503805968)) (node (lf 100344827939109294114947084) (lf 98959670804526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 136347898544204) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 1130522266342981692) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646727) (lf 131950455947292) (lf 8191291194421656813580) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 123156845395996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834326425623) (lf 1080962874132086836) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 125359358984292) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 98964972601396) (lf 8117315071340380995604) (lf 1204243)) (node (lf 30239992635415) (lf 138546787221532) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553499295962) (lf 1080981565829988406) (lf 138553499295962) (lf 138553499295962)) (node (lf 3326217) (lf 1022439170734014478) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 8926511162) (lf 7969741125347505913888) (lf 18143888236557)) (node (lf 56630687899719) (lf 927836086473277484) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128745) (lf 1035953265466703930) (lf 16175128745) (lf 16175128745)) (node (lf 3178809) (lf 1022431475628900388) (lf 3178809) (lf 3178809))) (node (node (lf 8338730055520019054755) (lf 1117012563281772634) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131405666967695) (lf 117653516009518) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 1035951073422786638) (lf 7584210991) (lf 7584210991)) (node (lf 3359091) (lf 1022435876628267088) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3441023) (lf 7674512144379207122956) (lf 155659)) (node (lf 56628540153895) (lf 15033475198) (lf 56628540153895) (lf 56628540153895)) (node (lf 132506252353737) (lf 981902372551442478) (lf 132506252353737) (lf 132506252353737)) (node (lf 958563) (lf 981902374967394390) (lf 958563) (lf 958563))) (node (node (lf 13624254603) (lf 123156845395973) (lf 7674566188674247294990) (lf 13624254603)) (node (lf 62125695688749) (lf 98959670804508) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691900403601495359512) (lf 8412697181293080428596) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130745) (lf 1117019159881777254) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182836931263069331460) (lf 8925954102) (lf 6051252714582900473878) (lf 10182836931263069331460)) (node (lf 1116994424494424216) (lf 1080983764853276700) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025212113) (lf 131949851967542) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 1130506870629826582) (lf 3162395) (lf 3162395))) (node (node (lf 85837127663780156267462668) (lf 8926511180) (lf 8117504229121800667168) (lf 85837127663780156267462668)) (node (lf 1646791) (lf 8412679162496524402732) (lf 1646791) (lf 1646791)) (node (lf 909411) (lf 113258154016844) (lf 909411) (lf 909411)) (node (lf 3359055) (lf 1022439172344627238) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597587) (lf 8925855772) (lf 6125039685380314759180) (lf 1597587)) (node (lf 3825606697) (lf 1080990363332509798) (lf 3825606697) (lf 3825606697)) (node (lf 1728707) (lf 138553498501166) (lf 1728707) (lf 1728707)) (node (lf 2056439) (lf 1080981566769725526) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 8925954094) (lf 6936651393026784149524) (lf 1171471)) (node (lf 12148170915) (lf 117653515976732) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930377) (lf 1035926878798266420) (lf 136904298930377) (lf 136904298930377)) (node (lf 114852565098911132447113276) (lf 1130494775330652172) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410071) (lf 138547391594550) (lf 7674566195271317061658) (lf 3825410071)) (node (lf 68723570745373) (lf 1117019159478976540) (lf 68723570745373) (lf 68723570745373)) (node (lf 843875) (lf 123159127375930) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 1130524463084568602) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 113258154016773) (lf 8117414160427787976742) (lf 1826971)) (node (lf 981897982089117834) (lf 8855464070661142249516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859787) (lf 136354475212876) (lf 1859787) (lf 1859787)) (node (lf 3490139) (lf 1130512370469748792) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 117656804573212) (lf 7231916387398939181068) (lf 1237127)) (node (lf 3959775243) (lf 1135043454599921784) (lf 3959775243) (lf 3959775243)) (node (lf 1098999269854691524) (lf 981883680853508148) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566517) (lf 9298194960918998990938) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288604689) (lf 136348502523950) (lf 7305631310497920057364) (lf 3288604689)) (node (lf 103916265447573) (lf 131948912001052) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029609626) (lf 15033008182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 211114555015280) (lf 1130491476929937422) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 14563942553) (lf 125351036928005) (lf 8191246166121964421146) (lf 14563942553)) (node (lf 103366442483872) (lf 8043591158634331406380) (lf 103366442483872) (lf 103366442483872)) (node (lf 13208400242012121219142) (lf 1026940568519524410) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309873) (lf 1022438072430329888) (lf 3309873) (lf 3309873))) (node (node (lf 15100813457) (lf 117656200593413) (lf 8117459208518689669180) (lf 15100813457)) (node (lf 52232238784583) (lf 1080962874132037678) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315497005) (lf 8412679181188222074958) (lf 7315497005) (lf 7315497005)) (node (lf 3506535) (lf 1022425980218163268) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1646725) (lf 138547391594524) (lf 6493920524759159963662) (lf 1646725)) (node (lf 97318390243469) (lf 1135001672419213340) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748119) (lf 123157382529076) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 1117024664016584816) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 981883683739484212) (lf 8117360107336654782484) (lf 5570224147)) (node (lf 1515577) (lf 123159127375900) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 1080983764853276726) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326221) (lf 1130491477332590612) (lf 3326221) (lf 3326221))) (node (node (lf 33537051025429) (lf 119852807847941) (lf 7969786161343779700768) (lf 33537051025429)) (node (lf 127008023109831) (lf 1026915279751823404) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175112393) (lf 1080990361923141690) (lf 16175112393) (lf 16175112393)) (node (lf 3309881) (lf 1022438072698765348) (lf 3309881) (lf 3309881))) (node (node (lf 55528894341157) (lf 119855223881733) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781587041621250719886) (lf 131948912001070) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 123159127769166) (lf 8523735119) (lf 8523735119)) (node (lf 3539315) (lf 1022439175968505948) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178881) (lf 6493929530858903093260) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1035953267681312868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1080978823360086160) (lf 1135024762163740718) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974931) (lf 1117015867252473942) (lf 974931) (lf 974931))) (node (node (lf 11476885643) (lf 1026915281966759980) (lf 7305658328797149446158) (lf 11476885643)) (node (lf 11879686313) (lf 963869282075574300) (lf 11879686313) (lf 11879686313)) (node (lf 14564384969) (lf 981883683269722164) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521802424) (lf 1135039055949430896) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810731505810817156) (lf 113258757996598) (lf 7969714098252183502870) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 125359358771228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890961617) (lf 113254932774970) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440925) (lf 1022431474689376278) (lf 3440925) (lf 3440925))) (node (node (lf 14966595739) (lf 981897974504865797) (lf 7305658340891777351716) (lf 14966595739)) (node (lf 14564335817) (lf 963864886713696300) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 1117010363385823308) (lf 811051) (lf 811051)) (node (lf 3260753) (lf 1130506872374657072) (lf 3260753) (lf 3260753)))) (node (node (node (lf 172037) (lf 98959536390151) (lf 7674566187574735667212) (lf 172037)) (node (lf 1384615) (lf 1135033558861054054) (lf 1384615) (lf 1384615)) (node (lf 14430134419) (lf 125352782102574) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1026943874973335642) (lf 2056419) (lf 2056419))) (node (node (lf 9961593105863934074886) (lf 117656670355502) (lf 6125012668180596998164) (lf 9961593105863934074886)) (node (lf 33538930286629) (lf 126450682740764) (lf 33538930286629) (lf 33538930286629)) (node (lf 52233044189211) (lf 9298276004821570879540) (lf 52233044189211) (lf 52233044189211)) (node (lf 1139548161054703804) (lf 846753702403866636) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5972893717) (lf 9060728886) (lf 8191093043734633545754) (lf 5972893717)) (node (lf 139100905971885) (lf 1135039055815114780) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859779) (lf 1117005965339246650) (lf 1859779) (lf 1859779)) (node (lf 3375405) (lf 1130493677161185312) (lf 3375405) (lf 3375405))) (node (node (lf 1826959) (lf 981902375571374166) (lf 8117396151526836600880) (lf 1826959)) (node (lf 51132458688525) (lf 9298194935630231552044) (lf 51132458688525) (lf 51132458688525)) (node (lf 1663147) (lf 1135032458745249868) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 999900278990553144) (lf 3318163) (lf 3318163)))) (node (node (node (lf 335889) (lf 15032614917) (lf 8117396131735627300876) (lf 335889)) (node (lf 1417261) (lf 138547391611004) (lf 1417261) (lf 1417261)) (node (lf 1098999269451923604) (lf 98964502659124) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2040053) (lf 1080983765792981082) (lf 2040053) (lf 2040053))) (node (node (lf 11879456911) (lf 8456093701) (lf 8191075026037589147668) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 113254932774940) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725718605901) (lf 981897974504865846) (lf 68725718605901) (lf 68725718605901)) (node (lf 3482023) (lf 1022420479036063758) (lf 3482023) (lf 3482023))) (node (node (lf 50029725442067) (lf 126452897726522) (lf 6125057710773940551712) (lf 50029725442067)) (node (lf 13624729795) (lf 9297969755648862617644) (lf 13624729795) (lf 13624729795)) (node (lf 16577781927) (lf 1135026961187029050) (lf 16577781927) (lf 16577781927)) (node (lf 3473717) (lf 1022408385884373028) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 123159933149274) (lf 8117540273311982485564) (lf 1335331)) (node (lf 52232104501263) (lf 3892756526) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 963883578411368526) (lf 16980484325) (lf 16980484325)) (node (lf 3441003) (lf 1022439174357893188) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1384601) (lf 94566925844524) (lf 8117234003248553295886) (lf 1384601)) (node (lf 6936768500368374268044) (lf 3892690972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311441649815) (lf 98964502839348) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 136354475262072) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1026919680013271092) (lf 8117396136133673811988) (lf 14161191059)) (node (lf 66524279136281) (lf 1135020364117164060) (lf 66524279136281) (lf 66524279136281)) (node (lf 123710025195735) (lf 125359358771254) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 1022420479438716948) (lf 3260687) (lf 3260687))) (node (node (lf 51131384569883) (lf 125351037075461) (lf 8117396142730743578656) (lf 51131384569883)) (node (lf 8486466157489772093574) (lf 1135001672419328044) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712081609) (lf 1117024657037197370) (lf 16712081609) (lf 16712081609)) (node (lf 3473723) (lf 1022413883576811558) (lf 3473723) (lf 3473723))) (node (node (lf 99517413499043) (lf 125359359058020) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712209) (lf 113254932774958) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1035941172449427534) (lf 16175194319) (lf 16175194319)) (node (lf 3187075) (lf 6493893502061884063756) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 119855827861509) (lf 6125012663782550487052) (lf 1597573)) (node (lf 126455112851590) (lf 1117018060839911524) (lf 126455112851590) (lf 126455112851590)) (node (lf 1728595) (lf 1080983764853276718) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 9150611998930776129622) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 1116987273641295877) (lf 7969786151448175050766) (lf 42334217805837)) (node (lf 132503030833297) (lf 1035926877187244060) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930391) (lf 1117015864970772532) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007707) (lf 1022398488668962828) (lf 1007707) (lf 1007707))) (node (node (lf 10256777027746147745798) (lf 125351036895237) (lf 7969741119849947774998) (lf 10256777027746147745798)) (node (lf 33539064504349) (lf 138553498501148) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013431976714764496) (lf 125351037075514) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211553) (lf 1130525562327777302) (lf 3211553) (lf 3211553))) (node (node (lf 1319055) (lf 1080977167783411717) (lf 6936804524210208047140) (lf 1319055)) (node (lf 5302231115) (lf 9150566939844758159404) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 1026940568519524428) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 1130522265537675312) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1220741) (lf 3892543493) (lf 6125057699778824273932) (lf 1220741)) (node (lf 12416589993) (lf 126452897923174) (lf 12416589993) (lf 12416589993)) (node (lf 14564352197) (lf 126452293746734) (lf 14564352197) (lf 14564352197)) (node (lf 1859763) (lf 1135030266030424154) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 15033491502) (lf 7674539170375017906196) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 8456159260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608357357961242) (lf 117653516009526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523735135) (lf 1022431474018287628) (lf 8523735135) (lf 8523735135))) (node (node (lf 10268893333) (lf 113258623778874) (lf 7674638252865355120666) (lf 10268893333)) (node (lf 1548449) (lf 138546921832476) (lf 1548449) (lf 1548449)) (node (lf 13134604257418382426148) (lf 123159664312378) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522861) (lf 1130500274231050272) (lf 3522861) (lf 3522861))) (node (node (lf 1297054836503805968) (lf 1080981565829988357) (lf 8191291214212866113584) (lf 1297054836503805968)) (node (lf 51132458639373) (lf 1080958477025542188) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389533805) (lf 1117024657037197388) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 1130512370738184252) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1106053) (lf 126452897726492) (lf 8117414146134136815628) (lf 1106053)) (node (lf 33538124849165) (lf 94561624227868) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775721031) (lf 981883680853540916) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 1035953273654001764) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026940557) (lf 98959939239941) (lf 7674584206371291693076) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 125351037075484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305051) (lf 1135020364117164086) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 1130512367651176462) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 136348368306234) (lf 8117306070738196004896) (lf 14698111123)) (node (lf 55530505183301) (lf 1026915279751790636) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175128805) (lf 131956428636218) (lf 16175128805) (lf 16175128805)) (node (lf 3408183) (lf 1022420480512458788) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 1035947767908483077) (lf 8191345269503022563398) (lf 12013838499)) (node (lf 122609573945543) (lf 131948911968302) (lf 122609573945543) (lf 122609573945543)) (node (lf 1957999) (lf 9150566958536455831630) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 1022438074980466758) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 94566925910060) (lf 5903651735997144842254) (lf 1138699)) (node (lf 8707709974640019669132) (lf 119852807602204) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798002144061571222) (lf 9298086853637220974644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 9150666049822886068324) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1080962874132037637) (lf 8191246162823429537812) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 1026938369496236060) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321431) (lf 15033417782) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 1130524462681915412) (lf 3277077) (lf 3277077))) (node (node (lf 33537319477261) (lf 131948912148485) (lf 8117414157129253093408) (lf 33537319477261)) (node (lf 5436416071) (lf 1135001672419475500) (lf 5436416071) (lf 5436416071)) (node (lf 1080990369708572840) (lf 136347898544186) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3547567) (lf 1022420480646676518) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 131956428808304) (lf 125906229502117) (lf 125906229502117)) (node (lf 12396716465226540220432) (lf 138546787221550) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584211025) (lf 9298276019115222040654) (lf 7584211025) (lf 7584211025)) (node (lf 3416479) (lf 7969633027961332547596) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 6493920523659648335884) (lf 90119)) (node (lf 8412526040113757855876) (lf 138553498574972) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 132506252353743) (lf 1117005965339246638) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177937) (lf 8855419057754612645974) (lf 16175177937) (lf 16175177937))) (node (node (lf 9597722763) (lf 94566926090284) (lf 6493974567954688507918) (lf 9597722763)) (node (lf 11142328842871013457958) (lf 136347495284764) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1549304248486510664) (lf 9298122882434240004148) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8120901689) (lf 9298240003512342544486) (lf 8120901689) (lf 8120901689))) (node (node (lf 83417800140907063963435012) (lf 1135006071204577332) (lf 5903651740395191353366) (lf 83417800140907063963435012)) (node (lf 136901614280857) (lf 123159932780572) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967038159) (lf 126452293746742) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 1130500273559961622) (lf 3277079) (lf 3277079))) (node (node (lf 51131384569877) (lf 138547391594572) (lf 8117459193125526880288) (lf 51131384569877)) (node (lf 13490512069) (lf 9298086849239174463532) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 1080977167783411788) (lf 1007725) (lf 1007725)) (node (lf 3440973) (lf 1022431475763118118) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335435) (lf 9060728837) (lf 7969687071156861091852) (lf 1335435)) (node (lf 3825541159) (lf 125353252077668) (lf 3825541159) (lf 3825541159)) (node (lf 6107586579) (lf 126458870415406) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 9298194958719975735382) (lf 2007267) (lf 2007267))) (node (node (lf 79174300680324) (lf 98964972404782) (lf 5903633724897170210836) (lf 79174300680324)) (node (lf 3691421747) (lf 3892756508) (lf 3691421747) (lf 3691421747)) (node (lf 15101272217) (lf 9298185932829023305780) (lf 15101272217) (lf 15101272217)) (node (lf 8389566557) (lf 1022407284762116108) (lf 8389566557) (lf 8389566557))) (node (node (lf 963853893275631750) (lf 131948911968261) (lf 6493974574551758274586) (lf 963853893275631750)) (node (lf 33538661785629) (lf 1135032458745249820) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013430876934635680) (lf 8456339514) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195173) (lf 1130506870898262042) (lf 3195173) (lf 3195173))) (node (node (lf 14966546583) (lf 1135020364117164037) (lf 8191201135623248773156) (lf 14966546583)) (node (lf 13893197963) (lf 1117015864433901612) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 125359358771276) (lf 2056431) (lf 2056431)) (node (lf 3391835) (lf 1022420481854636088) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 113254932381701) (lf 6936723446222775697420) (lf 319495)) (node (lf 3959791659) (lf 131950321844336) (lf 3959791659) (lf 3959791659)) (node (lf 14564237461) (lf 136347898544174) (lf 14564237461) (lf 14564237461)) (node (lf 8121131109) (lf 9298185953719744233562) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214731789) (lf 131950321729582) (lf 6493974571253223391252) (lf 2214731789)) (node (lf 103915996995749) (lf 15032860700) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510733373595) (lf 138546787074102) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389599345) (lf 1130525561656688652) (lf 8389599345) (lf 8389599345))) (node (node (lf 12416393365) (lf 15032860677) (lf 8191183115727181119514) (lf 12416393365)) (node (lf 12685090977) (lf 1135001672419229740) (lf 12685090977) (lf 12685090977)) (node (lf 15369543845) (lf 1135024762163740730) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 1022424878290599968) (lf 3211569) (lf 3211569))) (node (node (lf 1319065) (lf 1135024762163740677) (lf 8117459206319666413624) (lf 1319065)) (node (lf 100344827939107644646129676) (lf 98959939239982) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 138546921832524) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 990895278759051324) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1187973) (lf 136347495137285) (lf 8191327223218675843084) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 1026915279751708700) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641372183) (lf 1116991671687921716) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 1080990369439416422) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 963869282075574277) (lf 6789194534027151147028) (lf 1543675923)) (node (lf 11437512781245968695334) (lf 8456339484) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1826911) (lf 1135024762163740726) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 1130525561790906382) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477275) (lf 9060728890) (lf 8117315077937450762272) (lf 33537319477275)) (node (lf 56630687948871) (lf 963864884029112364) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999689) (lf 1117018059967332410) (lf 16711999689) (lf 16711999689)) (node (lf 3211577) (lf 1130517866685792292) (lf 3211577) (lf 3211577))) (node (node (lf 1351717) (lf 1135026961187028997) (lf 1351717) (lf 1351717)) (node (lf 131405532684431) (lf 119852807700526) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 1080987069696573518) (lf 8523735143) (lf 8523735143)) (node (lf 3391859) (lf 1022438075651555408) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3473791) (lf 8117234002149041668108) (lf 286731)) (node (lf 56628540203047) (lf 15033491582) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353681) (lf 123159664312366) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 1026943874704900182) (lf 958547) (lf 958547))) (node (node (lf 10403045515) (lf 123156846125100) (lf 7969714093854136991758) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 98959939239964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900403601495359512) (lf 8855419039062914973748) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114393) (lf 1135033558391292006) (lf 16712114393) (lf 16712114393))) (node (node (lf 10268876947) (lf 5100716037) (lf 6125039690877872898070) (lf 10268876947)) (node (lf 11585104750433446281258) (lf 1117012562409111580) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123710025212065) (lf 1135043453861691446) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244315) (lf 1022424877619511318) (lf 3244315) (lf 3244315))) (node (node (lf 10805797015) (lf 9060728908) (lf 8191291205416773091360) (lf 10805797015)) (node (lf 14027399365) (lf 8855401020266358947884) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 981902372551442508) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 1130525563401519142) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597603) (lf 9060073500) (lf 6493974566855176880140) (lf 1597603)) (node (lf 11342766245) (lf 1117019159478976517) (lf 11342766245) (lf 11342766245)) (node (lf 1728659) (lf 15033417774) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 9298276023513268551766) (lf 2023651) (lf 2023651))) (node (node (lf 9961448974183116652550) (lf 5100650501) (lf 7969669061156398088212) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 119852807667740) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930329) (lf 9150666023434607001652) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104664395965) (lf 792710506875322380) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5972893719) (lf 138547525812278) (lf 7969714100451206758426) (lf 5972893719)) (node (lf 12685058221) (lf 1135033558256893980) (lf 12685058221) (lf 12685058221)) (node (lf 811075) (lf 1026933971449659450) (lf 811075) (lf 811075)) (node (lf 3162407) (lf 1022439171539320858) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 113258624172110) (lf 8191201136722760400934) (lf 1237135)) (node (lf 44535388921925) (lf 9150611975841031946284) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859755) (lf 138553498501196) (lf 1859755) (lf 1859755)) (node (lf 3539291) (lf 1022431476971077688) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1368199) (lf 119852807454725) (lf 7674638245168773726220) (lf 1368199)) (node (lf 11611234467) (lf 136347898544133) (lf 11611234467) (lf 11611234467)) (node (lf 990910679371776148) (lf 123157382348852) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7852564533) (lf 1035947769519194202) (lf 7852564533) (lf 7852564533))) (node (node (lf 5436088337) (lf 138546786975749) (lf 7674566191972782178324) (lf 5436088337)) (node (lf 101716973625493) (lf 136347495383068) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224362949183415074970) (lf 126450682921014) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 1022408384407977998) (lf 3195139) (lf 3195139))) (node (node (lf 14564139161) (lf 125353251864634) (lf 8117504225823265783834) (lf 14564139161)) (node (lf 4765294659) (lf 1008905284120641580) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 1035947767908483130) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375413) (lf 1130524463487221792) (lf 3375413) (lf 3375413))) (node (node (lf 1843361) (lf 117656670683222) (lf 7969930291925018607676) (lf 1843361)) (node (lf 44535523106831) (lf 1116991671687872558) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 8855401038958056620110) (lf 16175177957) (lf 16175177957)) (node (lf 3539303) (lf 1022431477776384068) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1253521) (lf 138547525812252) (lf 6789068429939049660430) (lf 1253521)) (node (lf 103915728511117) (lf 94566456066076) (lf 103915728511117) (lf 103915728511117)) (node (lf 122610110881991) (lf 1080962874132234292) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 1135039062526099568) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 123157382332421) (lf 6936804515414115024916) (lf 10134659219)) (node (lf 31339772813353) (lf 1035941170838618140) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364418639) (lf 1117012562409111606) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 1022407285298987028) (lf 3162383) (lf 3162383))) (node (node (lf 51129237069845) (lf 15033008133) (lf 8117360113933724549152) (lf 51129237069845)) (node (lf 7896134315035445444742) (lf 1035922479140782124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175112361) (lf 1117019159478976570) (lf 16175112361) (lf 16175112361)) (node (lf 3359035) (lf 999889283874275364) (lf 3359035) (lf 3359035))) (node (node (lf 88253503491431971867082756) (lf 119855693938778) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092566125297806) (lf 136347495383086) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735087) (lf 9298185947122674466894) (lf 8523735087) (lf 8523735087)) (node (lf 3252619) (lf 1130525567025397852) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3244417) (lf 6936651388628737638412) (lf 1138821)) (node (lf 92370185240710) (lf 1080989262411497477) (lf 92370185240710) (lf 92370185240710)) (node (lf 1080987069898670224) (lf 117656200593454) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 1135030265761988694) (lf 974899) (lf 974899))) (node (node (lf 13624369291) (lf 1035922479140667397) (lf 7674593210272011567118) (lf 13624369291)) (node (lf 132503030833321) (lf 981883680853491740) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711885015) (lf 1026943872423198772) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 1135043453995942008) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 119852807667717) (lf 8117288050842128351254) (lf 1237015)) (node (lf 11585104749883086422042) (lf 126458870415388) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890961569) (lf 117653516156986) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473693) (lf 1022435872735952918) (lf 3473693) (lf 3473693))) (node (node (lf 10805764239) (lf 123159127375877) (lf 7231916400593078714404) (lf 10805764239)) (node (lf 1712329) (lf 1008926174841880620) (lf 1712329) (lf 1712329)) (node (lf 614443) (lf 1135024762163740748) (lf 614443) (lf 614443)) (node (lf 3342673) (lf 1022424879364341808) (lf 3342673) (lf 3342673)))) (node (node (node (lf 303109) (lf 98965106622492) (lf 7969714092754625363980) (lf 303109)) (node (lf 11879653541) (lf 1135033558995271782) (lf 11879653541) (lf 11879653541)) (node (lf 14698569923) (lf 1080990361923141678) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1035951074228093018) (lf 2056403) (lf 2056403))) (node (node (lf 13892722831) (lf 117656804573230) (lf 6493947549655459119124) (lf 13892722831)) (node (lf 33538930286613) (lf 131948911968284) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398212635) (lf 1116991672091082804) (lf 51133398212635) (lf 51133398212635)) (node (lf 1139548161054572732) (lf 1022420478901846028) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3825475609) (lf 5100748805) (lf 6789149501329412243482) (lf 3825475609)) (node (lf 138551150149804) (lf 131949851967516) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859747) (lf 1135020364117164090) (lf 1859747) (lf 1859747)) (node (lf 3440941) (lf 1022408385615937568) (lf 3440941) (lf 3440941))) (node (node (lf 999887088542466190) (lf 123159664713814) (lf 8117414165925346115632) (lf 999887088542466190)) (node (lf 51132727140421) (lf 1035922480751755308) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023323630321834) (lf 125352782102604) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 1022439173552586808) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598033) (lf 15033491484) (lf 7305757406889440149516) (lf 598033)) (node (lf 33538393350181) (lf 138547525828732) (lf 33538393350181) (lf 33538393350181)) (node (lf 1098999269854576788) (lf 98961147248692) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712114357) (lf 9298276025712291807322) (lf 16712114357) (lf 16712114357))) (node (node (lf 14026940559) (lf 8926511150) (lf 6125057704176870785044) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 117653516156956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398229021) (lf 123159127375926) (lf 51133398229021) (lf 51133398229021)) (node (lf 3514795) (lf 1130506870092955662) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 131950321729594) (lf 6493992592248802672672) (lf 50031738724379)) (node (lf 14161600707) (lf 810742499382820908) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 119855223881786) (lf 15503777959) (lf 15503777959)) (node (lf 3506485) (lf 747687706351681572) (lf 3506485) (lf 3506485))) (node (node (lf 2617548835) (lf 1026940568519524357) (lf 8191327249606954909756) (lf 2617548835)) (node (lf 100949364644900102929465414) (lf 113254932594734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 1008926177123582030) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 936857580788645958) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1646745) (lf 810742494416699397) (lf 6124994650483552600078) (lf 1646745)) (node (lf 8707709976289488486564) (lf 5100650524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135804250415255) (lf 1008919578308886580) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 138553498517628) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1026919680147488820) (lf 7674692292762348781588) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 113258154016796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025195727) (lf 131956428636214) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 1130506870495608852) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 125353251864652) (lf 7305757417884556427296) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 94566456180780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081577) (lf 1135039055815114810) (lf 16712081577) (lf 16712081577)) (node (lf 3506491) (lf 1130500274633703462) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565667) (lf 126458870415365) (lf 125905692565667) (lf 125905692565667)) (node (lf 62127843434573) (lf 119852807847982) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 9150666037728258162766) (lf 16040911055) (lf 16040911055)) (node (lf 3219847) (lf 6789041407241773760524) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 125353386082309) (lf 6493947545257412608012) (lf 1138823)) (node (lf 126455045701766) (lf 1135032458745249797) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107619411) (lf 1117012562409111598) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 9298185951520720978006) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 1116987274514333740) (lf 7674674275065304383502) (lf 80999653353768227677749252)) (node (lf 16174686377) (lf 1080962874132037660) (lf 16174686377) (lf 16174686377)) (node (lf 123709622509721) (lf 1135030263480287284) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007675) (lf 693631315072991244) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546404981246148614) (lf 125353251864630) (lf 8117414151631694954518) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 15033417756) (lf 68723570860085) (lf 68723570860085)) (node (lf 8302034753247350751392) (lf 126450682921018) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244321) (lf 1022405086678351898) (lf 3244321) (lf 3244321))) (node (node (lf 14966595727) (lf 1080977169192976462) (lf 7674674287159932289060) (lf 14966595727)) (node (lf 6107537483) (lf 9298140892434703007788) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 1080983764853276748) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 1022438073504071728) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1351813) (lf 8925954076) (lf 6493992581253686394892) (lf 1351813)) (node (lf 1450153) (lf 1135039055815114757) (lf 1450153) (lf 1450153)) (node (lf 14564352149) (lf 1117024657037197358) (lf 14564352149) (lf 14564352149)) (node (lf 1728691) (lf 123159933075546) (lf 1728691) (lf 1728691))) (node (node (lf 1140973581) (lf 125353251864622) (lf 8117261028144852451348) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 5100748828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357895706) (lf 119852807700534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529118) (lf 1022435872064864268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780631) (lf 117653516009477) (lf 8117360110635189665818) (lf 10805780631)) (node (lf 1515697) (lf 94561892679724) (lf 1515697) (lf 1515697)) (node (lf 13134568224772871192612) (lf 1026938369496236090) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408175) (lf 1022418281220735008) (lf 3408175) (lf 3408175))) (node (node (lf 158331889221656) (lf 1080981567239487574) (lf 8191345257408394657840) (lf 158331889221656)) (node (lf 100344827939109294114947140) (lf 9298276000423524368428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 1135039055815114828) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 1022431477239513148) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1187975) (lf 131948911755269) (lf 8191201122429109239820) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 94561892663324) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232775720983) (lf 123157382381620) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 1080989269927788644) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 98964972453940) (lf 6494001592850987663380) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 126450682920988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 139103322218715) (lf 113258154016822) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227913) (lf 1022431474152505358) (lf 3227913) (lf 3227913))) (node (node (lf 14698111115) (lf 136348502523962) (lf 6494001599448057430048) (lf 14698111115)) (node (lf 11953832472922519257092) (lf 1135001672419295276) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16711999717) (lf 136354475212858) (lf 16711999717) (lf 16711999717)) (node (lf 3424567) (lf 1130506871569350692) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 1080983764853276677) (lf 8191327260602071187536) (lf 11476983971)) (node (lf 131405666967751) (lf 138546787041326) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 9298140911126400680014) (lf 7584211047) (lf 7584211047)) (node (lf 3457393) (lf 1130524466037358662) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1006739467) (lf 94561892663301) (lf 6493947546356924235790) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 15032762396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076770979996205891734) (lf 927840487741177908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 9298240002412830916708) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 1080962875541815348) (lf 8117504222524730900500) (lf 14161240211)) (node (lf 12416622761) (lf 1080981565829988380) (lf 12416622761) (lf 12416622761)) (node (lf 15101321423) (lf 1080989262411497526) (lf 15101321423) (lf 15101321423)) (node (lf 3293461) (lf 1022439171136667668) (lf 3293461) (lf 3293461))) (node (node (lf 51129505521677) (lf 131950321729612) (lf 8191201133424225517600) (lf 51129505521677)) (node (lf 5973286983) (lf 94566456328236) (lf 5973286983) (lf 5973286983)) (node (lf 1117019166727536808) (lf 138546921832506) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3227973) (lf 1130506871703568422) (lf 3227973) (lf 3227973))) (node (node (lf 6641602578041397330052) (lf 131956428824688) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12396716465226540187664) (lf 8456339502) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584210993) (lf 1117005965742243918) (lf 7584210993) (lf 7584210993)) (node (lf 3441021) (lf 8117206980551277395980) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 6789068428839538032652) (lf 155655)) (node (lf 1368103) (lf 138553498501127) (lf 1368103) (lf 1368103)) (node (lf 123709085573265) (lf 1135020364117164078) (lf 123709085573265) (lf 123709085573265)) (node (lf 16174948529) (lf 9150566962934502342742) (lf 16174948529) (lf 16174948529))) (node (node (lf 10403029131) (lf 963864887183458348) (lf 6789122473134578204686) (lf 10403029131)) (node (lf 11142328842320922066958) (lf 138546786975772) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1549287205854838808) (lf 963869284760207412) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 13872496543863466033208) (lf 1080990362862747750) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10182728842672787832836) (lf 98964502642693) (lf 6936669408524805292054) (lf 10182728842672787832836)) (node (lf 16711622825) (lf 1026940568519524380) (lf 16711622825) (lf 16711622825)) (node (lf 1008928926708973774) (lf 1117024657037197366) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293463) (lf 1022418280549646358) (lf 3293463) (lf 3293463))) (node (node (lf 51131384569869) (lf 138547525812300) (lf 8191246169420499304480) (lf 51131384569869)) (node (lf 14027399367) (lf 927836089694666796) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 1117005965339246668) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 1022435873809694758) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 94560953008133) (lf 8117261023746805940236) (lf 1597579)) (node (lf 3288670245) (lf 125353386295396) (lf 3288670245) (lf 3288670245)) (node (lf 1761491) (lf 131956428636206) (lf 1761491) (lf 1761491)) (node (lf 2007251) (lf 1035945570495938646) (lf 2007251) (lf 2007251))) (node (node (lf 94567463469188) (lf 8925921326) (lf 6493929535256949604372) (lf 94567463469188)) (node (lf 3959857203) (lf 5100716060) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 1026919679543509044) (lf 16711885001) (lf 16711885001)) (node (lf 8389566525) (lf 1130493675819008012) (lf 8389566525) (lf 8389566525))) (node (node (lf 1677910037) (lf 131950321729590) (lf 6789122479731647971354) (lf 1677910037)) (node (lf 68723570810925) (lf 125352782102556) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 963883575726948410) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 1022424877887946778) (lf 3227941) (lf 3227941))) (node (node (lf 1269903) (lf 1135020364721520718) (lf 8191291207615796346916) (lf 1269903)) (node (lf 14698504387) (lf 1135030262943416364) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 126458870415436) (lf 1958091) (lf 1958091)) (node (lf 3440987) (lf 1130506872911527992) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 113258757996572) (lf 8117315066942334484492) (lf 581639)) (node (lf 3959808043) (lf 1135043453861691397) (lf 3959808043) (lf 3959808043)) (node (lf 16443449493) (lf 138546921832494) (lf 16443449493) (lf 16443449493)) (node (lf 8121131061) (lf 1026940570264436826) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288473613) (lf 136347495284741) (lf 6789122476433113088020) (lf 3288473613)) (node (lf 103915996995733) (lf 125351036928028) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956933029675210) (lf 8456192054) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1729451534465302640) (lf 1130485979371716622) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 14563877013) (lf 15033475130) (lf 8117414153830718210074) (lf 14563877013)) (node (lf 12685025441) (lf 94566456082476) (lf 12685025441) (lf 12685025441)) (node (lf 9003074083391570215076) (lf 117656200593466) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 1022431475360464928) (lf 3244337) (lf 3244337))) (node (node (lf 15100813465) (lf 1135024762768031830) (lf 8191291218610912624696) (lf 15100813465)) (node (lf 100344827939109294114897932) (lf 981883680853491758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 8043744299713359953998) (lf 8389501005) (lf 8389501005)) (node (lf 3424615) (lf 990895280369664060) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1253509) (lf 136348368306204) (lf 8191345237617185357836) (lf 1253509)) (node (lf 103915460059277) (lf 1080958476085461020) (lf 103915460059277) (lf 103915460059277)) (node (lf 103367511432038389123694614) (lf 1135006070465839156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 1135033564967960678) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 963869285229969460) (lf 6936768486617095995412) (lf 1812111379)) (node (lf 11437512781245968695318) (lf 963883575726948380) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 52232909938767) (lf 117656200593462) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 1022401787740766228) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521691) (lf 113254932774917) (lf 6789194540624220913696) (lf 51129505521691)) (node (lf 118211393167559) (lf 981879282807029804) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711999657) (lf 1135032458745249850) (lf 16711999657) (lf 16711999657)) (node (lf 3227961) (lf 1022435873675477028) (lf 3227961) (lf 3227961))) (node (node (lf 29140078370853) (lf 1135026961791287386) (lf 29140078370853) (lf 29140078370853)) (node (lf 8781650092566125297862) (lf 15032860718) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 1117015866715603022) (lf 7449927759) (lf 7449927759)) (node (lf 3424627) (lf 1130524467245318232) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 3506559) (lf 8191020978444014092300) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1035953265466703877) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1080987069898670280) (lf 1080981565829988398) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 958515) (lf 1035951073959657558) (lf 958515) (lf 958515))) (node (node (lf 11476787339) (lf 123156845395975) (lf 8117288046444081840142) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 98961147199516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1549304248486395928) (lf 9150566944242804670516) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16712114361) (lf 9298276037806919712880) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147925139) (lf 8926101558) (lf 6493974572352735019030) (lf 12147925139)) (node (lf 11585104750433446281242) (lf 1135026961187029020) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025179345) (lf 136347898544182) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 1022425977131155478) (lf 3277083) (lf 3277083))) (node (node (lf 10805797007) (lf 963883575726948357) (lf 8191345248612301635616) (lf 10805797007)) (node (lf 14564270277) (lf 9150548925446248644652) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 123159664312396) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 1022418282294476848) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7158066364012550996100) (lf 98959536390149) (lf 6789122472035066576908) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1117019160351539302) (lf 11879653543) (lf 11879653543)) (node (lf 14698602707) (lf 1080989262411497518) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 1117010363788755030) (lf 2023635) (lf 2023635))) (node (node (lf 9961593089371192508422) (lf 8926101550) (lf 8117243013746342936596) (lf 9961593089371192508422)) (node (lf 98968060313746) (lf 15032827932) (lf 98968060313746) (lf 98968060313746)) (node (lf 9150593986187843141784) (lf 9298239976024551850036) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104127525053) (lf 1022413881831981068) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214797333) (lf 8456159237) (lf 8117288053041151606810) (lf 2214797333)) (node (lf 16980091061) (lf 126452293746716) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 1035941170838618170) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 1130525562596212762) (lf 3227943) (lf 3227943))) (node (node (lf 14966513807) (lf 113258758389838) (lf 8191291208715307974694) (lf 14966513807)) (node (lf 51132458688581) (lf 9298185928430976794668) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056395) (lf 15033417804) (lf 2056395) (lf 2056395)) (node (lf 3162463) (lf 1022435875017654328) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1630343) (lf 119855693643804) (lf 8117360102938608271372) (lf 1630343)) (node (lf 11611234443) (lf 136348368355448) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269854691476) (lf 1080962874132054068) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980582645) (lf 9150666044325327929434) (lf 16980582645) (lf 16980582645))) (node (node (lf 5436219409) (lf 138547391594542) (lf 7969714097152671875092) (lf 5436219409)) (node (lf 103915996881045) (lf 138546787074076) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956382669815962) (lf 138546787221558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 1130494775464869902) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161576596) (lf 125353386082362) (lf 8191327230915257237530) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 8855247897879028072492) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 1080983764853276730) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391797) (lf 1022439171941974048) (lf 3391797) (lf 3391797))) (node (node (lf 15100813465) (lf 117656804900950) (lf 8117504244514963456060) (lf 15100813465)) (node (lf 52232238784527) (lf 1135006070465789998) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980517101) (lf 9150548944137946316878) (lf 16980517101) (lf 16980517101)) (node (lf 3359083) (lf 1022435875822960708) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1384593) (lf 8926511132) (lf 6936642382528994508814) (lf 1384593)) (node (lf 103915460010125) (lf 98959536537628) (lf 103915460010125) (lf 103915460010125)) (node (lf 135804653084887) (lf 1116991671688069172) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 131956428750960) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 123157382996020) (lf 7674674278363839266836) (lf 10403094675)) (node (lf 31339772813337) (lf 1080977167783411740) (lf 31339772813337) (lf 31339772813337)) (node (lf 1576312102422495310) (lf 1135026961187029046) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3211535) (lf 1130500273425743892) (lf 3211535) (lf 3211535))) (node (node (lf 33537051025421) (lf 15033475148) (lf 6936804522011184791584) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 1080958476085575724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983305) (lf 1135033558256894010) (lf 16711983305) (lf 16711983305)) (node (lf 3391803) (lf 1022439172210409508) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 125359358771205) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125265038) (lf 138546787074094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 1026933973194670158) (lf 7449731119) (lf 7449731119)) (node (lf 3424633) (lf 5534662810227242549260) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 3277185) (lf 8117243009348296425484) (lf 1204357)) (node (lf 1035920284480454790) (lf 1080989263820882020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8855446076609906933904) (lf 123159932780590) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1007667) (lf 123159664640086) (lf 1007667) (lf 1007667))) (node (node (lf 7453250302387237781643) (lf 1035922481221517356) (lf 6789194530728616263694) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 123157382332444) (lf 11879686289) (lf 11879686289)) (node (lf 14564384921) (lf 1035951071677956148) (lf 14564384921) (lf 14564384921)) (node (lf 1024123) (lf 124807858315334) (lf 1024123) (lf 1024123))) (node (node (lf 47832446984211) (lf 15033475126) (lf 6125057705276382412822) (lf 47832446984211)) (node (lf 1548349) (lf 131956428636188) (lf 1548349) (lf 1548349)) (node (lf 123709890896033) (lf 119852807847994) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 1022438071759241238) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 123159127842894) (lf 7674638258362913259556) (lf 1319063)) (node (lf 1777865) (lf 8412697176895033917484) (lf 1777865) (lf 1777865)) (node (lf 109412288176133264657432618) (lf 117656200593484) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424599) (lf 1130512369932877872) (lf 3424599) (lf 3424599)))) (node (node (node (lf 565253) (lf 8925921308) (lf 8117288045344570212364) (lf 565253)) (node (lf 12416524453) (lf 126452293746693) (lf 12416524453) (lf 12416524453)) (node (lf 14698569875) (lf 1117019159478976558) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 1080987070501879898) (lf 2056371) (lf 2056371))) (node (node (lf 13892706443) (lf 119855693643822) (lf 6789095454835348815892) (lf 13892706443)) (node (lf 31339638464533) (lf 136347495350300) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909905995) (lf 1135006070600597556) (lf 52232909905995) (lf 52232909905995)) (node (lf 1139548160517701820) (lf 1130506869958737932) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5972959257) (lf 8926101562) (lf 6936723453919357091866) (lf 5972959257)) (node (lf 1548473) (lf 1135043453861691420) (lf 1548473) (lf 1548473)) (node (lf 1876069) (lf 113258154016826) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1130494776672829472) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 1026938369496236037) (lf 8191201142220318539824) (lf 1318945)) (node (lf 44535388872717) (lf 9150666019036560490540) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1135033558256894028) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 1130525564609478712) (lf 3375461) (lf 3375461)))) (node (node (node (lf 598041) (lf 125351036682245) (lf 7674692288364302270476) (lf 598041)) (node (lf 26941055082509) (lf 94561087356956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 927840484519788596) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1117012562812010586) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715085) (lf 9060728878) (lf 6493992585651732906004) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 119852807847964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718605853) (lf 1080977167783411766) (lf 68725718605853) (lf 68725718605853)) (node (lf 3383707) (lf 1022424877082640398) (lf 3383707) (lf 3383707))) (node (node (lf 10404368996933625331722) (lf 131950455947322) (lf 6789140497428692369440) (lf 10404368996933625331722)) (node (lf 8338874188302428700867) (lf 94561892745260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 125359358771258) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522869) (lf 1022413883442593828) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 1026940570734198874) (lf 8191345264005464424508) (lf 11208532131)) (node (lf 114912858300615) (lf 117653515976750) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484269) (lf 8412697195586731589710) (lf 16980484269) (lf 16980484269)) (node (lf 3539307) (lf 1022431477910601798) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1646761) (lf 810742499852582956) (lf 7674521152677973508110) (lf 1646761)) (node (lf 8707655931444491223180) (lf 113254932529180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061571270) (lf 8855364995867386429492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 9298194966416557129828) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1035926877187244037) (lf 8117414150532183326740) (lf 12013723795)) (node (lf 94300641405253634983526424) (lf 981902372551442460) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101321435) (lf 136354475212854) (lf 15101321435) (lf 15101321435)) (node (lf 3178773) (lf 1022424877485293588) (lf 3178773) (lf 3178773))) (node (node (lf 33537319477269) (lf 126450682920965) (lf 7674692299359418548256) (lf 33537319477269)) (node (lf 1646665) (lf 123156845658156) (lf 1646665) (lf 1646665)) (node (lf 1117024664420122824) (lf 131949851967546) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3522875) (lf 1022418281623388198) (lf 3522875) (lf 3522875))) (node (node (lf 125906229436579) (lf 126458870669414) (lf 125906229436579) (lf 125906229436579)) (node (lf 12396716465226540220488) (lf 15033008174) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 131957436235982) (lf 9298239990318203011150) (lf 131957436235982) (lf 131957436235982)) (node (lf 3375485) (lf 6936615359831718608908) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 131950455947269) (lf 6789095450437302304780) (lf 1204359)) (node (lf 1384489) (lf 1135032459349426276) (lf 1384489) (lf 1384489)) (node (lf 5839151171) (lf 1135026961187029038) (lf 5839151171) (lf 5839151171)) (node (lf 111830139851395718072385586) (lf 1026938371241181270) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000833945388945089052676) (lf 1135001673023848492) (lf 8117414147233648443406) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 1116991671687872540) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043033) (lf 123157382938676) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072827) (lf 1022401787203895308) (lf 2072827) (lf 2072827))) (node (node (lf 10256777044238889312262) (lf 125353386082358) (lf 8191291199919214952470) (lf 10256777044238889312262)) (node (lf 33539064438813) (lf 1035953265466703900) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714764448) (lf 131948912148538) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277089) (lf 1130500273828397082) (lf 3277089) (lf 3277089))) (node (node (lf 1826977) (lf 1117005965339246597) (lf 8117396144929766834212) (lf 1826977)) (node (lf 6107553867) (lf 981879285223211052) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 1117012562409111628) (lf 1941707) (lf 1941707)) (node (lf 3293529) (lf 1130524464560963632) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1613957) (lf 9060171804) (lf 7674584201973245181964) (lf 1613957)) (node (lf 1515689) (lf 1135039056419192944) (lf 1515689) (lf 1515689)) (node (lf 14832836805) (lf 1135039055815114798) (lf 14832836805) (lf 14832836805)) (node (lf 9224480056518695862450) (lf 8486529214475047567450) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731791) (lf 125353386082350) (lf 8191048004439824875540) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 113254932627484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584816600607743361050) (lf 15032860726) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523849849) (lf 1022438071088152588) (lf 8523849849) (lf 8523849849))) (node (node (lf 12416393367) (lf 117656804573242) (lf 6936804518712649908250) (lf 12416393367)) (node (lf 1515681) (lf 123156845412396) (lf 1515681) (lf 1515681)) (node (lf 107598678076771388835266596) (lf 1035945568885194810) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440943) (lf 1130504672277626912) (lf 3440943) (lf 3440943))) (node (node (lf 158331889221648) (lf 1117010363385823237) (lf 7674692312553558081592) (lf 158331889221648)) (node (lf 100344237589254090412032012) (lf 1116987274044571692) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194605) (lf 131949851967564) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 1130517868296405052) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1253511) (lf 131950321729564) (lf 8191246158425383026700) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 94563100622876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 1026919677798334516) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 1117018066946818148) (lf 16443547829) (lf 16443547829))) (node (node (lf 14027071633) (lf 98965106671668) (lf 6789149498030877360148) (lf 14027071633)) (node (lf 31339772796951) (lf 131948912148508) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353243) (lf 123159664312374) (lf 16980353243) (lf 16980353243)) (node (lf 3260681) (lf 1130522263255973902) (lf 3260681) (lf 3260681))) (node (node (lf 119857170497674) (lf 138547391594554) (lf 6789149504627947126816) (lf 119857170497674)) (node (lf 1026930679425286276) (lf 94566456148012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712081639) (lf 138553498501178) (lf 16712081639) (lf 16712081639)) (node (lf 3473719) (lf 1022424878559035428) (lf 3473719) (lf 3473719))) (node (node (lf 12013854883) (lf 1080983766262743130) (lf 8191345275000580702288) (lf 12013854883)) (node (lf 114912858267791) (lf 8456159278) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 981897976920883278) (lf 8523751535) (lf 8523751535)) (node (lf 3482023) (lf 1022439174492110918) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1812045835) (lf 94566925942828) (lf 6936669404126758780942) (lf 1812045835)) (node (lf 26941189349391) (lf 125351036829724) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061472918) (lf 1008923976355463220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136356019618006) (lf 1080989263351119972) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 7748434236364146507923) (lf 1116991672560844852) (lf 8191291198819703324692) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 1117010363385823260) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099727) (lf 125352782102582) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162391) (lf 1022405086409916438) (lf 3162391) (lf 3162391))) (node (node (lf 51131384602653) (lf 136347495530501) (lf 7969876233336327274528) (lf 51131384602653)) (node (lf 5436416069) (lf 1008919577772015660) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664419893416) (lf 963883575726948428) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3342661) (lf 1022424878693253158) (lf 3342661) (lf 3342661))) (node (node (lf 8412490009117514285188) (lf 136354475212805) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12396716465226405969936) (lf 963883575726948398) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7583965233) (lf 1135020364251758670) (lf 7583965233) (lf 7583965233)) (node (lf 3473789) (lf 5682263784414951669772) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p32714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188c349860702960d2a6e5c6230c56157c2b985750d26372c4f9c40d13e6398a7a8c4950a0d372e350925b13ae4a9424d85190a1e3d442028dca9c3b188c31583370abe15cc2ba86930ad2387418b869524f635a473c92270952496c2048def1b6a179c2e38c3319fe091c1548675041a0f4418652278b4a489a93dc6230c56157c2b985750d26169495386090952128c4f949d793b2275c03c4dcb89d213ac6e549f38d421a546ab8e5b13e227cc71985e50cda01e42048de11b4a13ac1cf85c709a61af440487fb24f6091c61152a789520a7c25192a593e227cc03c4ecb8182032c76552a3a3ee1d6a948c48f0dbf016436f879c8e4f1fb4393525b944a289c03c4fed81aa01e2797c80d24be4a6270ecd670d42391474183170d2a2c940aa8fed09a23cbc3d58e1c9e5f496c797522786721822797c6a11c8a359c59281551e5e13ec7304f2f8d4239147418f2f09d639846f69227093610140cb8522a4b73fb426886a11c8a359c59281551d060c5c34a86350c5606ac0d187ab1c3a496624a847a8f5719bc274841d09761eac3da8775101e0c442c786bca44f18d43159226a4af17b43379204a44f126c23d4fed9cc21a847228d67164a05547418db309aa3cac0c881ab0a42147c7f68405093613a4904c4eb1ba1478e14f829d00f111561888ca309811136226862708a9328e3bb877b0f5931e6350925898df1a7c92b47978fe21e5a3d1c7a318c92d4621491e28f231ed43c847a3996a31bc3d1839d18f2323a3d1c7a31966173c65685df0bae2d4412285d3194614a4637869d0b6e165c3ea87df0ee61ea463c8c8f24120c7c54f5209953e320e34e815509aa489a63cc7a31966326c63c859f0b3a13749044c798f4632cc2eb8b51048a174c651852918de173c656869d0b6e139492d8c8f196a177c64d84f309ea320c63c866f073647b435e525b98de4a4492d528f8ef61dda92dc7a3196631bc1ce84e50bae2d4412285d3194614a42e78cad0d3a16dc65a85df0b2e326c3ea87df0f5212e420e928e8f471e8c5a885d124b632b23afc75f24bf1f7c3e447a3996a1e8c40387f7048a0c8434e85b70b3e16743608cad193617346378ca30a52192435584d109a6323c21491fd099a31e40a885eb07360c443e7c59724be1dca3d1c7a3191e1f3c27b8c9a8f9f1db434e824506420c440a887a3191e167c2ce8429099d1e8e65a87cf0f461db412283210d3a16dc186861d0c3631bc1ce84d30b2e1aec25c52a1a41e1fda94fc2a9253b1a74186478b900e1e2a931c52b24c54a6e2d5863909994a661b2854aa52f173c359527b8f4a1f4493d470b8fe61c2a94ac71f25271b7c02c47678fda1d9a948c4d5153d4a3e27d8c82a51b0e5c03c528b8f3e1dae3d9876aa50b124494252898922147a36bc6d70e654a1e3ea85968ff317441d1927e8da31b443fc5285884e11ea941c8070f454a062f6922088ff10ac216802e88f311fc3178478a4930584924527f8be616d21d2c3a5074200ba2a7c52b0a9d49f62988535042d49ee25c86190b2d49e636b87cf0b2d49de27d8522a4eb1aac2cb87f7100e1f3a939c7890f6a1ce236ac6d50f5549c63fd87a4882b10543d2526fa4ca202a936c5330a6a00ba935c42f0a02133a934c7ff0f0f1f7c3c352518b7e0fd41cd880581360f0a39ed25110091b4e29585970fa21b4439e87c510120a1c2a783d30d790f46295876f0ee61b44369873d0f8a1f54143854f07a2165a933c5c50b2d49963f887c6a3d747ac2cb526386ca153a926c6bd249a0a12930c5970f52497e3ef87d4a40b1a6c1238155240a1af292ec24705520c5292dc6c11969496632c84df0d61495e27086590d6149563d188070f01494e3d19251900e1fda3a0c7df0e81493e34c8247050e1af4926c7410fbe203236fc7d90dbd492e1a7836e85bb00f411681d704010b4e169862905b9028e01c826d0145492609780e7020a06f437c92478fea1c6a8c4c42f099103ce06281b881e303cc078863ea3070e1c1ee8412a30346048c1837b231146061be83832301491601d814500f1155e29885570b69490e0eb81fea48308e42be523f8cc20b5a91ec1dd04a148ee026823100f148e60778112a46f03bc0a28112a46b013c1c58078a4670c2c2ae8200a46303bc1668112a45f00e405147258fea1c92915c04d245548b6116804d03ae0862915c219003201e2914c6970eda1dd436b86d50fee1eac25d84bd0c1a161c35552278626187425f52258d3e174c32b86b2a4470c1c1848078a4431a6433886bca43f0e5403c521d8b061aac3fb86d70eda1f8c18685930c3d160e2c185890c3e0c3490dc7e70fe21dc290cc4db242f128c28f51fd8852136c35084f523f9485639a878523ea16541e252138136418a906c4df241948460ad815d005d47be21786a123de133c1d3836ea41f201c3b6520d8a06482e35092098852131a20ac6d11011103e20780710829481e1cd83c2a3eb172c8fa5205a3f20c428f8c5290c9a17148f852038d3e175c32c83310d65480618082d6a3ff1a8421784ff23fb0e8c26351fb8d4210bc27f83a3099d47e640491f78ff61dba8fac09b04c547ce153830ca3e307ac29f51ef874610bc26751ed8b2e20248f5c7fb0fa147a61548312a3cf201c40251e586a60dd28f1c4df098d15e61238245168515de2bb80770af1) (ReplayFast.packedGroup 6 0x3b547be8fbb1e160b841e689128783008431b8623053207fc16a879a85bf22fc04185750a6e15cc31585b10c46181c16f869307821be4010830104020cdc13a86e50f371e6c440832711bd1e6e18e832110f11b9631a804b0c56013c23e804d00923f0c76a8f7d1f263eec3728f0a8df318ac31192230d251b96140845f116912de3fa86f8878315cc45f808305be181c1f9855f0aea017405d80db01be103406a84090d0218ac311869305d619242e085370a5218d42d884b709a21aa4227844b02020d641af924b0a7200b43dd87bd0fe21f7c3c2875307823cec7518f4305960804799827711510f0608086a905d61a041e08d1906021e6c63543c18d42134c26c8dd50dca0e6c1e0475b89a636ba372c6e51f3604dc3ad8ef503851b9608082eb0b621b9409b8fc30596080413b8f691153095c5a68b690f370a9c15e46e58062070c38d871d0fea1fb4372879b0eb63b7c7e1807d0596027410082571ed11d6e3508489091e115c1be875a896f19242e085290d2a18d431188a91fce112c7a68ec1026e0d6492585391fba1eec1be87f1091e1ff43cd86ab0fda05ec25b48a98d42138a3adc5070eb63f8240ccb55063a2dd240bc381091d1bb665286da896f1c740e142df8c0e157c2ba85f90d220b7c06d840d01aa102424a80bb00ba1a8428383730eb63b147db8fa31fc23b9403e822b008e1bb425b46f58e961ecc37a46ed8502086c7c644b7851e1d2c3d986f501590b7e34886070abe15d416f84ad0a1e101424d86ed246a012c02484b7102e3c1478d8ec71e220a041e988b0902f012440b8edb10323b9240bc4b7115220647db88171f452066232881891533e5c40b8faa90331a844c889cf09d626ca25bc04d0092012c7678f031f063e3423283d313210b7e32485c10a521a5424a84a900f2012c024804d103222ec48c89f90bd219d4106854d1d9e3de47ba8f030f8a1f1c13f82df0ff61fc43e887e51016165c30f841d096e1af44e748198d42274a40bc2e1050222a2409c0e502351d6e3ad876f8ede37ac2738e168edf13a42758dc88eb71a84079ce3d1baa13b470040838abe15d445f85730b4a253c304875b0c56188c349876f01e6020c06a84a900f11b2673a8e3b09d23852141d2470dc903ce3768c2a810718ac31186930d421dbc10d86ed010603cc254807908120a0c1408f511f450a0e3508f511dc903ce31586230d261a842d785a509ca125470e840907e201e41b8814b0282009c015815f0369020e31586230d261dbc2fc86811ef23dd4767822b050609fc06080830d92205c40c87d90f661d243908291095201e406d80df1d563cdc6e28135013603ca041c6ed0d4238ec37686950bf21a040418e668ddb12b4365c40d00f1020e06080410a5219b42a687c50f8e1fec3f887d110161af427586cb1026205c3f987d90dda1d2405782910106499a3b7c4a314111d6e34885a5129e18242af8575117e14dc2b985b106020c243ad876f24460084100833704e91dbe2d286090b62036c19b82788eb714dc102875b12c222843b789048eb714dc10285290d2a18d4315807901b610342048f5d06e63dc43ad811517664ab465b8dcb19512ece5d98dcb17813dc63508f71255a2e745e084eb17094ab63b78d5e9ee31a8465b8c9109d631ea7aec6350c563dc408a875b09ca11dc70e475b85d61a549568d5f0ede32dc654866d0eb51dbe18c81eb066e3d723add2af048a1a5467c82e70eb61d843fd877b0ede20441868319196e179435e52af854e0aa462852ad96e62ecc5ae8bc10ce20aa42f286bd05ce202c3aec7f10eb93dc635086350c564ab423e85071ee23e8c7628257174d4ab631a862b09ca11ec70e52ab8c9a4a9e3f8924d8fce187a3a7c80905761fec3a7522b8fda1e6a904c7191e5f1fcc3764ef58f361fb438e4e1d8d42288472c8dff09ce38c2510ca2124123822510c4e909da37724a7c94f1441372e33685e508fa11ec27283610d7a49bc2a54a218c56188c19e869293e7497c3b9494f929e39d42b9894f14aa12b48f1494f8c0e157c2ba88bf0a5215cc35085af0b4a253c256849b13e628848f1866f0d2a16bc2d28049009e28d41f585e50d7a3cbc4d44ca58fea1b92510c9c923c527ce27289f309d213ac4e48dd100f2284e06983ec93e713944f48e0900f213b406983ed1bb9253e3508e3b0abe15cc733894f093e3854274866d0bca357c144869505322e9c6158245249a083467c494f9412478a48fc14b01ba01e247ac321063a21da45fc5690ae615d46e5833d1b963bd470e85b10b4a18242af8691144222fc47a80db04f20c0448f92ab18bd247e18e8ca491eb0c0447a9223129a0c7447948f5929e0c7447a48bf93e648ac7be92a71426247c10688bea54f18d43119223248a00fc2284a21943e288403c840d1cc1489e06f80789b97188c31585750ae61a4c9538e1d1dea15d42b985a50c12489c6e581b70695489e50f8a21244e01e2954c31d1649489e06f834a994b32941918a989deb15a470e85a5244e182495483090c56188c34984ad028e0a6431b862305ae32540338073040a3bd418e92ab864e2daa77ac6370c460b5c7d38ef51eba0adc64a52a98b4a3874913860900ce01cc31b862b0c46359c1848693028e0b5c6528299175e081418c8f5d1f4e0adc77a527b8c0e0d2a913c3090c56)) (q (ReplayFast.packedGroup 6 0x132e35084ca89931a8426444cf8d42133a263c6a1098d133635084cc96a31a845a846b58d3e1ad2053c039014d029601c80a483c714d40f143578a660d5a089c03b022502e602480b88ab314c42ac412580960492054c039015107f601e81fc840b00f41024201807a0802101c03d04050d7e01f835e8a8f14bc2a346b98d3e1ae235bc69f0d6d1ace34f86b28d631a7c3584f058d2e3c127a8c6a125353cde026927c9e370dc429983550c7d3c4680890a502d24412219c63f01fe3c2a218c431086600ba785c5ad0b56025c93647eb8bca15323acc3d706a60dba35ec2a50d3219340f582bb0eae1d343bd880710221fac3ac86bd0c3e1184173425f8b8a07ac12f4f058d361a6472c4897912e3bd602784789cef14a42958e769dcb0a6c1864c398cda19bc71249f7833606cc291493b9bd213b470a48f98cf611ec313869291bf19ec32984950d25230e2f685e51871225e33d847908f60d541b74881884e114237cc653110112ae25586f88fcf05840ba90268fab194c214863e8f931f240bc817d201d1f26881817520cd1db629281930a351b4e83d8ff102d241a2186c5f30812182210bc30105a5016e10b8569007600f402d8655060218d416982a30c7a0c5c196855f0d2e00ec01f878d0b921b4c122830d0eda1dcc40387df0fee1f243f387d511791f9e3f3891d14221f4629587d08fcf1a5c01d803f0fab192435584d108a51f462f486751e151b4e2e48697129a22ac48589510a521924121820d0bd219d42a687c30f8a201c3fd87b70fee1f4436985388f1b225c43d887310fe14ac2f48675041a091c46f46d38d56165c1d7893680b7085c78286970ad21f542af805b114a23cc46e88f90a52091c154878d0619016e10b8f050faa157c34b85691276085c78287d50da61724152864b0abe1a5c01d803f0a52016c45588c3048a0c3433a876d0ee2201c3f887f70fce3b9202dc2171e0a1f5436981eb00321724325805b00d2085434b89f71d4e3b6e3b688071da927de0f582530abe085c782803d12a2083419a91908da7157c34b85690da624ee45e894d14223a9c415c52b0f1b083433a85e90ee61f7c3e4854c8da70a943258697007200f42e086d310e622ac14c8277048220ac186876d100e1fdc35584d9115d1b4e2e0864b0abe1a5c01c803d0f1a3b6c14c8277048216a430489f7080a3bd42f6867112a224dc49d820d07361b4a4fbc5ed0ce214a434b89471d4e1dcc3ef89f70f923c2e106854c9deb3a9c3b688070fee3bd43554f05807200f418b88d911ea2374767c32710fd236614c827c8fab1f5446c85c90d2e15a4325890b123a229c753852903d61db44038ece9deb1344763c03b007e3b1a36bc6d70ed91f5677a88d90d2e15a401c803d0c963b6c14c82770482242c48e88a71d4e14a42e085ed0eda1dcc40387df0f6e1fdc3ea85390d56165c1d7890e9db7192c34b803f0ad200ec439887f11263a9c2e0876d100e1fdc76d4f038c4e11ac3494ef592121e362b48a250abe1e3451c4ee58d56187c268841b0ca6114a76dc6ab111a13447634ed58a523b3e3db853a8e6f1f7c39b4ec789461132762c1691e393b0689290c502d240b2755c5f3080a0fba753c24723e53a8e891902b02d2430a70ed13521be05848af4ca98be610143044bb3883a13a425d478f8fbe1e3a45fc7e5206205a489447e582c205d4810478d8b8214a4325869712c61e3446a8247054e0c343b688070f6e1fdc29c86ab075e262a3c6c96311aa091c153830d0bd21f3a10bc78d0abe28cc02d8019007a01a44678217125622fc1068f528c6b00ec01e86348f1b1e342af8a330ad2287c294803b00b6006401e80690106233c10b85e9117e24ac33a820d1eaa15343e287fb0fca2ecc180833b05a52ece2af8a33125619d401f8569143e14a401d80170032240c32682a50c3e106c32984510d1226ce157863e917f157c45f8a3293231a74123830c920b0aec3dec7bd0fbe1d4a3c6c55f146600ec01c805b003200f403488cf042e2414495820d21aa40ec3c69152929f1eec3f88734920b157c51988cf117f17a42b48a1f0a5200ec01e89051206195418082d305b224ac18b832d054619d4106889f12be1534121869d117d24162af8a330bd215a450f8529007200f40f5889f053209dc13e8241062e257c34e82a7125619d410688df8a9a22fe4f9830c8e831d043b948b58fe2106c92648a9a436187a3e3c1eb1eb51e360ba886a8ddb1bb402c45a58d321af21e0c7c70fe21e32041c083007200f445f85b10b4a181c13b83c08c6b0c0416c43c1807600fc31a862311520f044408a048d2b125423b43c18b8600ec01e803f0c6e18d4311845308a22204268869105b2223432485290d2a23bc19381eb0d560f0429d48b18fbe1ef2454c03b007e22044b745a5810600ec01e803f117e18dc31a85a50c46182414c845111021a4416c896f007200f401f88ef111a07ac7b28f61076e3a9a440c4a308a121e62f2854a87fb0ff40e087930fb21c7a36ec7ed0dba01621e0c7bb0fe21ff216fc13f00f1020e45f808305be0f042d286090ae618ac311829f23c6488c25486928f371e6437fc7f30dfd1be6256807887831694304833907811b962f3867525321f1417185af8ff61f9430f43c18b5e01242d2804f07d6013402585750a6e0cf41e08fbf1f4e) (ReplayFast.packedGroup 6 0xfc207bc0f701f24d8e34686890c7d4d86092935f81f203dc31f52dd8af64b742c04021847e0082946c6ff02310f962a883e506dd041e06280310086039436c84b7020d00860108019029a4a32083c175020d4d761c88540a6b7144c30443ef8cbe151a1f4c3e907dd4d6603984aea6af01b4257535582320044107535387160dca9a8c6210c5e113a20bc07700de105a9a7c6910afd4d362cf85b304e94d2e25786530cf218fa9a4c3df017103ee07d9347810e057a2a0c54106bd4d1607d863ea6870394083534183b60802168c239005203c416885438a86080299fc5450b014cf6082800b01391ec632e86050a8d1bce37987b0a677021c052533980fa02bc04f8ca50ddd4c6e082931b023502c603e80b0a66f022499ac0db01494cce1d18503099d4cc611a8200a65f08dc0ff532d89a6135c56c532b8e06046a994c42f08f54c9e2748f7ca64b13a47195323818202fc8b45321810202ba86cc0cd018642121fdc033006e00d486c43f787ee01541fd4431886211ea43cc38510f14c7e0ea81eca63b09ac0ff40d781ae02a298dc4b70e014c6606880a8a62f17b42d25315873a0f12245d29309154c4e2f68c26a6234a0c388530f993239740f58ba289171e74245530d8bae1aca985c1e506b2151a984c5d7260f0cc43595305872e1602981c1eb0c9a14ea980c59506294bfe30a85a4a5fb0c743f152fb8bae4be632c86b2a5ef199c95352f58cb60cbc35952f386460c7454e52f18b121aaa977c1eb05754bb62e085c917554bae191815525794ba635f8e6aa5cf126c96b52e58cfa18fa971c59109714b4632585c925a14b862e38da8a5bf021401752dd8cf2156261ac5ed18694b6e0aa8584a5b319e432a52d78cf6195291bc64b246d4b56213847ca5a7171c3554fc38b8e3f0a32ac65506021a4a3afc675041a1f443af82e4a5a30c9c35552cf8a5619d495352cd9cd61afc73748d98bde2362965c39f073a3612964c24506424a7a963c6e30fed4a5694a81b8a58b1b7437852c38bd21f4a900c65524014b062d98278a57f0aa418752bda4520c3a631cc63195e0c6c6ba4c6386520c8c63152bb889e113432e835ea573124495bc427089d4ad60368418a56707ec958c5d50a8d4ab61228310a5370d8423b529989aa12f294bcb510b3e31e2943c025055d49f636a84baa4eb10a4225526b83b607f2933c34f06d9494e213844aa49f0d7c225524d89c21ad2925c2330429491e0ef8214858703c41618112a48749c425c5239a4621f5a91bc3290d551de61ae877900b148ce2e986570d6148c636a880f0b4948769388fa2a437137c35a5205872e1a4a8f9c39b1f1947be2038522a3d3053425751e5866e1aca8c4c1d1244544d611f857aa24708fc2bf510589c2113a83dc14502253f9e0f588069fc303c40894fdd8db61d2c1474fc3a4a61aaa7dfc673101a497c3ee4fb7848e3eda7ddc5d318dd3ede19186ab25420c427d5c6590d693e9e8fb87e29f4710742698f9b873a12e27cbc3610a953e4e26d84c69f1b1a5c123832324e93e0e11e857a9e070e7c25c4293852e0a4c03c4ed58db61d2c1484ea789e610bc2634dcb8b821aaa641c24706292ece11e857e91b3090c3e943e98b4e0fa243cc34f06e1204e8f587c48d7b19bc35e48078c9a3b52372c52b0dc91fee34c8dca87a317bc1e844558d3a11523fac23724651fce34b921c8f570e7464145858d3a1eaa2c1c5850b051fc633992988fdf17b492747ed809e47ba3f5c52b0fd51fa63178f028fab1a843ea47e782f21f9a3f2c1770fc91f8e34e8ea68fbf010c40947dd8a5621e23ecc5d111b11f5e34c8bb28f87051491843118d3a0c4229cc5290a71041601981048a9714ac2a541ef806a07ba0f8c03503e107b601a81ec86bb00dc1ae409d8062027204fc031013d0476021811c8237010c08d411f8086047a08cc043023104260198108815b010405640b1808202c2057c041015d02ce02080b2842301141084213808a084a107c045041d042e019810a820f00cc08347b98d3a47a22a6c52b0a991e0e3fd87828f6b1fec3dc46e3900e1b8a3c9c8070f85004e3ec80128e631f6439847298fb21ca2374c7d90dd11d263ec87488de71f64379477d8fb21e4a3bdc7ed0ef91cbe3f6872e8e071fb438147618ef61d823abc77b0ead1cee3bd873a8f131ed43c447178f6a1c5a3e9c7df250d1eee3ef87dc8f671fc43f747518fe21d423bfc7f10f751de63bc877e8f431de43d047958ef21e523a5c7b30e951cae3d9872a8d9b1fd436647af8fe61eba396c7f30e59187e3f4861e8dc71f8c30f45978fae165a370c7d30b2d016637180588db71b8402c46d98db60162367c6d900b1004e36780128d9b1b340094f7d8bda48123bbc7770ef620442d247a590121fec3d284c0862b1a7418a430f8d3a0c3a189c69d06251aae34b86aa897b1a6c25e44c18d36130225cc69b097112ee34d84ba897f1a6c25f453b8a5214ea29ec5290a7914fe294853e8eb3013c3ac4ee58ba23b9231ac6550c69020e34f80829ef31a7c94b40a381b2028a7bac04f24953dc6350926a9ed31a848c44f65845a490a7b0c03b246d3d7601d9238842b013410a4219809a086210ec04d04390dc6027837086eb013c1ba436f809e0dba1b6c04f06d90dce02783729eab013c8f2421b809a086a0ffc03d03fd))) (q (q (ReplayFast.packedGroup 6 0x507e061941ea83304b4a0c5401844250029dbc039276d4ce605e9338a69f08fc9a741c789f6071a9c2c4fd27094ba636092e8891305042444541872a15025d9c3951765506e0a59432a67f08e499f414d847e0532a02c39128414fee28c942ca7db0e8ca0d531f84424c7a9bac59b28094c8e0b193fa87cb0e2c1f247f18bce1fc2058c0bd01614c7611a931ca5db030c99150d9819e4362959c5bb25d91fae33687ea8fbf049c3ef47dd8cda1f7292ec69d24b91f0e01d87c2845b08b49ba40d181a24fb232fc65f2565499e1c292668eb30e1c3ac40838b3a020a7bac3851ee93d9601e8f64855b0ab4a35548f82ea43b2a46c4eb0979522e91884bc8b0308f42c0448988ea0492242c48500ae1222a44c0db01511ec61ca91230f6250a2a43d1e30afd521622f80e90239520e021812d0db952060ea81eea8ff141423c477b893611e21aec1390db9002601b877b0dba00241ae547d81b251422d4c5a90b660fc2085c2b7021551ee06d933aa8f31a441a554778b3216a413a5475852251ce3a4871ea8e319ec240521f847a487a049c095012616d2a37c0df08312ece3038bb2a8270adca09546d8d7e2a8aa35c2ab005d51a62a885b4a8cf00b40ff52a381aa1042913c5c7073a134c1de413d827a489a174c2a905d24a8c94e54658b1e518e92f854aa8c30e6c1de52c7a46e0a94963545f8c4e18bc34947e988f219ec3f48476a8bb14cc29886390c5a11dca2dc38706dd4d5e0389356a75b174c9d654598d8639b2a2bc1f503c551561908ac4a8a70c6c1875451810e48baa27c6c1162d24ee49d8e74a89b13340c984c6a687049c9a1544b8c421142a23c51106954d1607e934485070a0c04f536b871201e2954c0812551168603f944684fb0adc17d427384e6168413e4543829a08042a1936a829b0534348830aa8930e2c1b844f181860f3c25980af0de613c2a23c0c9076e027aa22c23f00f1510e21484cca883046417c943f8ed61c1aa1ec0bd015d50ee1c4836ca873021406880a4a86f08e491a543588521322a19c3930a3212baa18c017003e01e2a17c1db055d005600a801d00f10fe61bd83cb07f14cf6652933ca85b0e4c06f841086a30d441af542b8b5e1f142a740f18226194c078434d808e0d343bc5429847e15f2a13c2cb20f5509607e842902bd508e1658f608113022404585b4a517123c94582faa84315141af541f879e02ba954c3cd015d2b1e56392a915314f362e893cca83b13847d543e3884e12021ecc3d907c616d2a0dc503098d506622f811aa82f039c15b810484cb01cc03a85550afd097612e858904c94cfe1c8933ea82b009c05c5413844207540f85411884e12543298450a783032c9e0521f81c2487aa07c08101591f963f28fff02ca4022983c5d70c4a4c1a9ffd3ff02f6059474f540d84ea09ec06c80a4a81716b42978535280a029403780d9040209d2a04c08d24d94ede9f793b6a80b16b4a024ef19dda3d647d282b91de1501e05f8edca80b09ec9988278a80718e4312835908a1500615c931ea7ff3c8c0b18eb4a7fb00f401c827aa7f703149fcc07f01394cc6297853526613bce06780c11db93bb69fc8ef305663bb29fcc2b5056e3d6a9fbc037006a3d7a9fad3f502ee059477353f59de6058479153f3818a033475d533d896e4cf29f8c033006e3bda9f7c01d00ba0292166c2cd27754fb604280b888db0e2423653eb9e8a058479353e98c0e44d29f3c5f922693fae3e9877306253cb67f581671e594f9608d879b090d4f8e09d93e285070a0c0dd53e381da044a9ddc52f0a6a4eea9f0d20f0e994f7e7d68fa9076e3ac29eec12902354f6e02380431e1d4f66052802302254f5e31686390a6214cc23e847b07b60dba9eac0b507d94f4e18993d18b2a12fa9e7c52f0a6a4e829e6c29b0c1111b6298853308da0dc2418c831106a01e29e5c38d06bd4ee601d93b8a79320249e3d1f7061d4f16297853100c601842bd53c381b610629e0c6dd27491f6e3ed8600a77f036c20853bd82ba056c93653bb846e08027f4cfdf1fd2117c78c53b981de4ede043926ca76b14bc29893b380ea01cc2bd53b18c4a1ac29d7c7ad251e0c3a9d6c6570d714eae2748d3a8dbf1b7c24353a983be0aba9d3c14108e604929d2c71d038108c61188218a747036491753a1847208029cfc14302254e769258558a73708e42a35399828e3d728d2d05d234a095c8db53978a46073c0e893958ae64e4e2ba8078a7231afc542538f892a4b5a9c6c1e50a753f0e7d184d31f851fc629587f0a717193c7bc53898f261fda926c42f08ed2a0e1b5867d08ed29d62798f6894af2a1c32c8a57150629be2e78c6e838f071c24e852294af493453a85bd26f60c5c63785d70ba6295c53f8a73048a0cbc53782a703d614ec3db920f25394e1e93c87328c3f1f4c30f5385839647ba9c1c23904094e06225844d0c5e10b483d8692a6f7190453e937b14fe19243268a8714de13849bfc32f0d6910ae215937d87220d7a9bdd37b150e174c6378a7ca6f7190c542937b0ad22a0a9bdc6c115114de6122929ca6ef091452b537583ae085214bc29701494dce1d3835ea6e318c416a536f8c5e19529b6c4f308ed4dae2a28450a6d307ec2ea82748f9b109c25747618fa208343e6876105d1491e2b392470ab14d9e2ba805b00f14d96207841901aa) (ReplayFast.packedGroup 6 0x12443b8844f0ea25412590c6c30d3a0914a16953d0eea39045908db10daa055426a839d25ef2de4a534b4f8d3a2a745a78c8d18de0554122942d18da16dc3ba84d5073a529c36a8b798d7612f22c1c6c30cd60aa45bc85831c6e2c5c0aa95b71b51160e154866b065e2de4adc85cf0cb21ac42688583172a298c5bb815529a1160e33583170552160c34e942d2a7a1dc43ba92a725ee1b542c895bd0ab638d4a7e8b14ab7b38cca7e8b12ab732a5c64481552b6e31aa5bcc66b062e0aa42c1832f0d8629bcadc84e1246656f45cc8a6716f20554adb54d1873a534425f55bd8d8650b4a9e87751c822c846d886d52b770554a5e55b9953a32340aa8c6d2b6f5344a5ec4d5297956ce19886c3062e0cbcad895b32b6b31e42cf84f716a156ce5d18c99285a3b6c26f92331cb956c62e78c78ab5f078c90854d782aa535aad6c36b090156ae27485a49db707ac2e28eda98ef17ac63b55a98d863942ad3c7710ea21dcc92f8c91173a0bc415d81eb1c8a156c72587d1183d569695f942d02aa2e72ad1c5eb09d61692ad0c1cd0a41567e3618e291bee56762f584ed0b49566e5c28d892b2f0914acb9564ab2317b4ac8559980de01b41855595848a2c04aca8d94ab2f1b5ca6555958b96026cab2831f2b271b5c13055918bd6301aac7c1cd0695563614c834aab17497c3e8449989f6071c291849923c5562606881b4ab0f19f423d558582760492ac1c32504860a2ca655581848e0c7c04d828b253a1b5ca55557faaca091404d85cb0ee61e1c39b94cb23ea0a240f286090a8e0fcc1ac83c6aafb091caba52e58a624b92abdc15524b955e690787e2aaef09e4a4f8395277d55d6ab9929ca5930c849649573a5421aaaab8ca0d0d7e2822ab7c5290c3d55b60a8925caad71d4415d555d80da0a82a2cd55d28b239d2ab4c5df0bd63792ab3c39528514b9621792e4aacb0c7ca1652e3841a1dc43ae82e4837f1ff43fb92a725064b8a0dec1bd00a206fa9c4d3890fa1556eaad8d5ea5e347dc36892f12539558e415925caac305447b8555f872a1042aaec6810d8a4b32a9dc2472a75556e35f8d60aab3162c2d255578d3a0914a62c39b29895556119821a8a9b08342a655538d86356aaa8c09302bd553e58b86c3163955362dc828b2606097e4a7825eaa970a9c160554983d64c0caa3c7bd05814f86153824503d60c4c9f082c0aa8b0c6c18f8b4caa871714a9e55419db60c4aa9fc5bf0b7a2ddaa9ed37903d63b6aa9dc5ef073649e2a78c39f29e154e62e88276a92f5254a4b84c6aa6f174413c5535848e0c4aa99c5b90fa552bea57950900f1524e2959492aa6336b46f483f51cd954bea978c6a8667196c2eb83330d654ff62d983a707524ff4017552f99320fd463a552d814e528404584ccaa575224a5b8608aa53173c358552783ca0aea7b4c5011ed15496162863eaa4747dca7c91eaaa43479c39942db807a00ec16d551f86d619f42fa939caa3b079416a55118d3a47dca8855198bda5462a8dc4151e0554662f58c02aa2f1ecc343445582aa1152a8ac7e31855544e31286b2aa2353e42d7550f8b8e3692a86c1812031542e2e98546aa1300fc01e8546aa0f075c13b550582020af297bc52b25ed540e00986faaa031d5c40154ff8b5618faa7ec155097d53ee156863ea9f3164c30d929ca653126c33d9328a9ef1944a5454f582d240daa79c39b0fa51c163a48704a3e7171c2f791f2a9e317bc3e954ef809a013c2ac54ed8b6609daa75c20f0e621c12333c077043115362ee86670a990a0e03f80c502c60a0aa6ac18b05821d4438944f58a565352265c3a309ea132a4d9c02b005a26caa74c3f528c1539e93287d0a9cb14ac2f387d2a9c713cc92647598cfa1d62a70c1510625537e25f859506211d563c48754a7a74a0c90793d2a9bb13dca4a5311a622062aa6dd283097d53660b09142a9af12fc2c892a6a9ab19cc95354d38efe1b82a68c69d0f4e1eb4953928f0b260c52a67c03d007209caa66c5bd0b7236caa65c09b0b960982a64c39b0789531e87b905b02ea45eaa62c5cb0fa5530e0c0818322f553061cf84c0a97f450c8b9816320a552f61ce84bea977022405254b982ee05ec80354b781b202a2a5ad4b5296e05e4a5b816d224952de85a8167218952d68b690eb02c244f2a59ce571bfa139c71754b19c9a389c2738df2a95f0e44a5454ad80e201bc2bf54ab8b7e0982a54c547273607f2790ceb329423c82a53c39d0b2e1f4c94787a90f55490e20e84e924862022a52c7370fa617f413054a38daa12f2a50c087014d527e14c949d8ba218229b8c62126e1526e05a83e8a9331704324853a886f13242658437292f0ea40175495886a0e9c2635493848e17a47f5c69d1fd552462e1852903d6090c19292790e6647d2a43c38b06d9521634c85ed048e1f4c3b987a9062a187425f53878516090c9c38260a8d70094126940c8d97102c3655379854e0c649bc4edb8c9a3b6a35ec5290d7950ce11e9486a85714aca154543847e150a945c13925154d9e2b99366a69714c49a547fb8a561fea1a6c3790699491e31892469e37013c78d47f5807a1fd2278c08109e14eae9d58d48a817166ca0541078252041a3b0c6750ec14bae26b92eaa49300cc924542d85524de2a10c12d2909042e098810a827b012c09e54178262505a954c0c32551)) (q (ReplayFast.packedGroup 6 0x45e21286bf0e021d646f4831703de0cb4a2c86810a0637a41d184290be62e9ca1687750e2e1dcc39b8787048a2c6c33084c7099e36b426881512942565c8fa809b0b9606240c58289044e040408b845106b20f1c1f9860907ce4d741b48878822f38545038a03025e032c15893c103820ddc38c871b095e3cbc25b81410212002c08b81a7015e3fba3acc3170d7e109438081ef065a2e9ca168773048a516434e85eb1b5a5314294852b1cc2156c733470183de1afc36184250cd61d6438091fd2b522cccabf81550ee6163492f8e29084e124427c8b7995062de4742475983de1afc212875923fa55fc0f78759080a47f435f84250cd60cb46d88b9d14d656e60aa95b78b1a55665c88db7892213e4ad2458da51e20443ba86d5083a13a42d2858d098136c60f7875909fa1dd436a84050d7e10946d88db7092256926dbd1fd161e556458084d1083a13a47cd8ae29b631dd436a877324be10148fe85f3062e56dc21384911506148c28d834709a232a42cf85cd07ce39dc1b087dd1c9636c46db55b78eea1b543b9925f080a0c5caac84d10b0602d4ad2c1cd0a4502d68fe84a5094202d22c1c1550b0a160c6ca40b5880a17cc4f389e923c632a42cf83e707da0d8405a87dd00f2158c7255559880a0cec29047598d7e109433587592ab255fe18b942d065a569453555598d7e4a3c40894d12afe1afc9478811065a56bc248959128fe1344aac55af973a568c5c2559195e6568c58755598d7e54141f9833b0a4554163b987872a0a37746c4839d0136172c1e15505a51e20443b987872b46368404d85cb240d534694788110d7e2884a824759862e136ca68928f10221afc212866b065a1d6497bc4db170a073427b959d0a3e12445c847598ee21d7435f866b05524bdc17382e5040e13dc08a866b084a136c94788112a22537421486610992131c04a85b30b565564248847908f61d6428d5559848a1dcc39b8425062e55644d389a91b120ab48fa81e52b5d55661228425062e154a97bc66b084a1afc26d928f1022544417592f6aa232bcc2f5959d0b4a2c04a81c4e528fd4bde27b832d09b6537421484c9098e02542cf85b30b4e16ac97b947f89224d0e0e6851ea5ef09143b9873708521a843308425062e1a042a989a71352566c6c482ad051247d431f860903ca19fc16c856302221b2a2a9d28f10221dcc39b86a10cd61a04ace89c71392365490882ad23ea18fc0f2867f0aa6078a0f7c6bf0d8610940f78e6d0d861afc212870123fa39446578647062e19ac154869d16660554187877324be1c1c714842709224bdc27c8a831d094bde21286bf0d862de63e88c3e8e0f4a3c4088771083a13a4aac92a68e03109435f86c3062e19ac1548b3308471afc3618df708461c0472844238d7e073421484db09ee132428f815109220c3c8fc959e83df1afc21283170cd60aa45bc8423193a0bc43238b1b03de36b43838e3b09c6055426a839d061e16143b887751c2a1d443ae87b30daa109c15e82e70d0e12f40808115090613949a8847a8e0f109418b82a908521c1c95f815126651c1e32382f10cd61dcc3b8928f24be1d743d9881105ce1a1c28184830d7e19ac61585ed0fa21694733845d150638520f7cde92a2a0aa42f5869d0ee61dc494787510eba204415e82bb05ce0b94ace822103aa1f7c3838dad0e560e6c0f785290b861f4c1238c2a8847109421185f3080a527c19a44238d7e109418b866b05524bdca3f9591101620243a8875d23ee4afc94f824b0492091cad982f10c8e0af41739511006603940218c1f02aa108ca819342ab6732440aa8aa0ab2351fc35f8425062e19ac63d82f10c8e162c3b892bf0fc6307cad1815515e5162e154869d0ea21d7415e82e7020204542c594fd2aff1394a82d5910b49162e51085a50b1617ac9538ddd083a3742a7ec427092211e423d86210cfa3dd42284c7b98f6568c648547f862e136ca3f94d1a57e0544590547f8d7e109418b866b05521dc4947875110224a2417886470576079427b84db0852174414c9435098e02542d985a704ee4f1ea4f840d01494a2626d8c7b2b3a32140e684f725114bde212833499431afcac847018e02568a5bcc42504a60cd2447c427111d2d3e2e78ca8964313dca1a488f89222a0a380c80902aa4f1a366c4d502aa160e1ce8db10c3212fa212c6c3062e0cc419784250c82182c32286470b06137c2708b4e8b0748cc35885cf1941109619886c3062e56cc2c18b210c32109471b8ba3162e50b43ba8da90daa13546d84425862e0cc419795b31642160c30c8b4f05e219ac154869d0b9e196435884d116f22e54531888f11162ddc2128423083a05541ce830f0ee21dd43a8875d0daa0af415d82e705ca12f40ea82210d761f7c38387010e561b340f7824b0b86529a5bcc4d105e2186433582a90d3a0914a1687730ee21dd49478edb24be1d443ae86d510220aec17381e5022a2de420e95a325ee0e742e58db10fa62c4c2f2855b16294bde6c78d831b4a151c2ad843f1b4e1f741b0947e9b630554122869d073a172c97b4b79a85a1dcc5828e331b3255fc2ed85f32aae37525a7c2a9152e2d346448155048a50b4635877509aa0e742e586d516f23faa590c5830c32106c19786c3062e0aa45378b4f05e2138432c8c6f246616dc5908b9914ce10740aa8b8d061e) (q (ReplayFast.packedGroup 6 0x1c0435f8b33055219ac8fe8423063e2ee463184db022e13dc3308429147e290426394350b3e16cc1d48151281a0c540f281f303f61624a4b8e7d01de191429f835908a50aee2d295032b3d02d635f8701016a0aec587866b15c60e742a98405039a13f4290852309a212442c192431601154e35f8701016a0aec57181170cd65644579880d1162497c2a98a6b0ba210940f28a870fa22cb42ad853b1649154e2f595570a5214ac592855b16590aee33587010d7e02d408b84db23fa544440491f708520aec1548245140e0c5205ac0b50e021afc335831f0aa6161420285f3293e2e740aa95b7173a55ec5a245858aa602d418d831f0e021afc08b866b05521614343880d101249c43a785d1084a1ecc0aa831524ba16544c384eb180d261e25e84d517f51ece34e8ddd192236842f581fb073636c4722474f970a2e745bd839f09d6055494c468798f656bc14c85d1084a533c0fc868702aa568c92e8c068d0f37744f485eb2b3a169470484e5039a12441a585230b170bfc36545858aa602d418d831f0e021afc08b866b0ee64a3c458881118f656bc2e8842503ca07ec2c295a31b1237b429dc6450b8614ea2c2c69d1bba368472285eb073614a42e18ca10b2d154e05a831f0e021afc08b866b130e20248fb82bb89ee136c2149435098e05443a7925d168902d638086bf022e19ac05a82bb0aa617cc202949f14d650b4947881109fa2c3c2c1c1cd0a462a1c24885ed2b562c022a9d591101247dc94f8247150d0aee26d842923fa544440491f7257e50b40a88a6b0e9e133205ac1170d7e1c042a98c71057619ac5e785f3080a527c05a8b9d16f6055426a85852ab102d633581170e020aec2a986bf18e22f3c20287750daa02d4268858b1b6e160a2c5c2450cd6045c38082bb0aa61afc6388bcf0be61014a4f87730e6e22c434e8da10b96532c04d91f505120794654859f0b9a391429486450a7213f42e583ed263246942c59056816b19ac08b87010576154c35f8c71179e10143ba86d5016a0554366858d1b2a124427c851a816b0914154866b022e1c0415d85530d7e31c45e786610ee21ecc3b9925f0e6e22c434e8da10b96532c1448ca90b9a39142948645254e14e420d83590896120c34380b505d6511a638d2bf253e05546504bcf8d7e1dcc94794d1102212445e784d118e256bc2e8842503f636cc0aa95a31b1237b41ce85290b8652146034db38d3a37746d08e450bd60e6c6d8c5290b861f4c650c247183d31c6a8283f309f656925e7c4fb28fd154e21484db0e021afc08b866b0aa6261c40491f7257e281e0a884f70991261e8fe842909b64bdc383874f8ba20a642d985a707524f1c13c45538852136c2a9859f0e0f13dc263455389ee50b4122866b09b610a4638873329ba47f415d86610e021afc08b84c7286a51fc2d985a70b560ea43a782890e0e154c17f82fd134e26a436586088e9f50b4947881104a6566cace95948e0f47f421484db0cc2131ca1a947f0b6616ac1d485531b12269c4d491f5055a54722c5c6bb075a1f4a15dc7010d7e045c33582a90b162a84178864705761c1c3a78a6a8e0f1afc380858b05762c3c550864705e221ac33582a90d3a50b476d8771251e1c1c592875d10222c042e682e72b22124427c8115080a32a42918479053a0a7c0e792348e9f0a642e88ca9084a56440f2874e85771c0435f858b1542191c17881170cd60aa426d842923fa544463888090e9a47dc15d942d03ca29ac3acc5d10849162e33586bf0e021d641788647140e36c465084d1130e162c2f98405293e56e45ce4987855219ac17886bf0e02191c6d887710eba0b9c08a8751057a04043ba86d50d02094c76d8bcf2b4e10143668583130e26146d9849109f215ac2e6855b0a4632a40e794329943045c35f87010cd61d641788a070c8e36c4650858b0be61014a4f8b9d16f605542c684d517224704248833f0a4936c695f87e302aa307a2c5c771251e20442c54ca18c8e0bc438086bf0cd60aa4129942d1db61dc43ba87510daa0af408095a702aa1b342c68db31b2a197495c4bcfa51e204465094d10b4a1394a7e4a0789b619ac08b86bf0e021d6432382f1055210a45038bcf18e21744212874d2a4d31c68f3920f257e4a7c0a8858f099213942d24bcfa3fa4bdc4048fa71689281e33581170d7e1c043ac91fd0c8e0bc41548253285a32843b8928f0ea2204415e85a502021394a1a94a1039a531c0bc818320611d6615487592b6632441878775251e1b544088c7b0be61014a4f8b530d9a31c23acc4db23fa4a2427b8809286a2f3c8fb956c8e03045c503865b1ef24c2438086c30eb22c5c18f8ba2940f1c0436181170eb2281c18d87af162d1c0636181170e0236c432d93091ef250745d18e37162e36a4a168ca30d9936c636181171b621d643d792031745109614c827328ee10926d8c117244a1b0ca168759140e3b6c3d78e5c940f32643d7c6591ef11d6608b941c8e03045c32c921a884b09d41b4d337293d07be7ba847c822f109418b86bf03de1c041968ba7163650b43ba86d5022e38ec3668dac822f109435f87010eb237a418b81ef065a2e9ca16928f10221dd438b87730e6e091458d86c30cd612c41d1811708ae47fcab084d11b5a565c8fa809b044e062c0c4812f0196070438c871f0f5e1d242779317051d) (ReplayFast.packedGroup 6 0x55de14c85d123f610bc26785b30b4e55da3a0cd5d19ee1dd43a0925ca90f1d046ae43538ab20d4ca43474182aa2c62142cdb3041a1d04142559b847e0c2aacbc23903fd565626c8daaa4c7179c9315591874e0d5aa46c39f2919563626c85c7246d55fe043802eaaf7135c58c5573848a4de494e8c9b062e0c843308f791ce155b61988faaaad718743098777190555862f3852b0dc2556693287f0aa77198401e803b05b154de3ff952791625262a8ec32114d94e762f8939caa370e2c1b755118d3a54eaa84c1d904a11c06597870114d936862fa836b1b4206841f85505870e148aa81ccd3016a34a2a78cd53298702d4677545389f611daa22c4d1269d4db669a80b519b54d0e68480b51ae90ff609b80cd07f92f862f585ed17c14bfe313862126d949461238f92a47346d484f82812355486e2729220a41b090c8f551f3848e53c22c5c5d105320cb42c5507989d63df27c9c6990bd60e6c3e98773101a4bfc94e4d718f0e1c526b7c323243522a634c82a911524a7a6b6c4d923e535ae07084129ac70c8c59c4d5989d248e26a6c5e10bc6302269fc4a31a5f194c3494d1d87ce31861c4837096db0d642254ac9853254da4a8c3952889063e6ac818f18de31846a68d1d12a2135456449519ac631846a6818f1a3a0e742eb8b6d0b9e35ac4a88d3f083a356425c87a90f0e35b427e8d2f24a22b226b6cd711ab2063c27085cf1ad61b0c6b684a32685358e6308d4d12a234fc2748d7098c33564ada818e92a70e8c906418f9ade063c6ac451d89ae4d3a264c4291f25063e6b88d1d28a631844a989511a7e194c2518d631a9a10a48fe84f7098e13242258d2f15923d549b984ed09b2476c1c691e123be147422f83cd031e063483c4d6398c2254469f866f083a134c3608d6b039a108c15d8d2e98c3254c6b1864912a234fc26d8d4d1a3a2b242748fc30d7e1b0418b8329065635b46b58c61039a0c04ac68b6c92a71b0435f8d6b0ad235b24a8cd7112a635bc4a8865328a71afc6b6495192a2254e6ac8a6f28a525466b78d710d7e254433d8d6c92a33564a618d6f1ae213ec4a889530d7e35b40e6849b0d26148c2ba83090d9553ce1988f78a5374a6c1ea54d1880a148aa66c14b00f20e241c983e8a8a713ec6b88d6b0d86514c6b654c39ae235ac3608d6ea4b3109c92c5497804a00a40af54538922109c270867b2466237c28d8477070e44d29aac7030e5e4d52a23c5cf2867193c35853fd84da51f29f6c39d0b96026c1e1837f26294f9626d94350a3a4f1e0a18f5ca6ff40bc0c190c6a42b026c2e592149027204c3e8537780464da60368112a6bb0c94482534f883a139c781533789b62c82994c42927d94c5626a9314a6370d6408084528ddb1bb4991530b89ce3f0a981c39d0fa54c060ba94c2911f13e444752f78cde5672972c6a125c94b8e2799328a58f16eca6652b98b8a4c0a950c397269d4a662e792f4a51348d403c804907d1490e32592c6920b171498181eb1209486eab992bea34b0c6c18f8b548f931f248c790d3030640e22a6cdb313e615327f7c2a925c636ca3e7c7cf1b65162e1a5860905fa162a7d3ce1f1726154c6434f218726104276dc24726ed3ace3d387ad254e4a3c2c983129cfb08341e8465b8cb64dfa1b4c5d32a1107ee14c832d03f64da4a3b83690fb11ee695087b89c8b1b5c8fa4ded80da10426dbd4a1014e0ea47b84db3855226426d8c0e52635368633e95ac99432d4435bc59f0d6d31ee126821498e30d3c1af4987a3ee49c44c34bfb88524cca5e7c5eb29892e162e385c115b52dee09693e496f319fc31f4b45a8720fb2535c15528a5290613a827903e600bc9fe80870999281e227845309420d7a4c3d30109811ece2e394f28e9f14a42e185828e0317c4a4f46cda66637a2343c35f08a516162e88ca88b071a742f682470fa5154e32282a905e207ac9bc83192ad61dc22a1c1f328d514ee98591f4897b1a7412285bf0fa5108e20284fd0a410e3e1c784528577568c275951a822f012c09086ca816b1c0435f80b516360aec71d81550a761c0435f80b516360aec71d8dad28b2045c3ba86d5097a2e9c18f86cc85771c0435f80b516362814ab89459022e0aecab28ba70532174421284230be63b942a1949e88471c0405a86bf1bd2045c38080b528b21afc58d82bb2aca2e9c2a985d1084a07946d6866b0a76558470a959d084620322a9c5d1053216cc2d383a904f24cd4a4f453ba4ba30aa15dc7010d7e02d42148a052ae2516408b866b0ee61dc439b875d057637a42f9853b05321744772949f084a150e201823900f20e8c21486a1266607149de834b0b6a1f0c17f81d90a8514ee6d68b1b05522e9c122831f29960a2458d8dad174e026c99994a1034e06447fb8c2b06960a0417582e485774a3c40887730e021afc05a8dad1636516408b866b0bd6567470a84bd174e0aec18f955701365584759859f0b4e54aa25ecdad0ba210940f287730847497c4588c2b0fa2399c2ad853b1cc10aee6d68b1b174e0c7caab809b1e4102d638086bf0d8602d459982bb1ca236f40aa87010d7e1b0c211925d187d108e26a839d02aa1b0c35f87010cd61dcc3ba928f0b1a497c36a88111c5212f425f95a309ca106c6fb849116f10aee36187010d7e02d433584db23fa37dc2f582bb101a202445891f70d86))))) (q (q (q (ReplayFast.packedGroup 6 0x20944998a2714760fac23e89af139e0d9474b8fd71f023b647ec8f0f0706082c061845929061b9440a86490d8d56dead285732b6e1a442988535047e08642d1859b0c1232a49f295bf0a62012c4998a3b11ae4f5c10689cf1f0e3c0422f8f80ab7f569429785330ae656dc2d1835f0b361824206823f0c72491437c55bdaa862ea29f4c52f0a620e549f455b98d664d9aadbd5a505d616b4297859b0c4a0c0419e8337279e1acc13a8e6319f6327c73a8ba9054a19341938904ab4b14c42978577047e3a442d1859b2b4956d6ad98bc114da0c8c5ba55b3ab6635f41958ad0ab670c8418f8b3aab5f1cec131522f802a48baad6c3972b513b167628ee782ea058c77355ab847e3a42ad4c23d2b294dae297853526d53a967b18ea5076e3d7aad3ceb907723f32ad2c33d0c11567e2d1859b06861822741c8191d0632da40cc819064e0c846344eb59d6a3ee41db8fbcab3b1d6c73a4ee99d423ce412b8f309d8b3b147744f37872e5652117c22f1e6d55ee038806f2b2955de7ad8f9104ae3ad2927c5a30c7214bc2cd85330c4a32a4304945d072a142c9274ebf9f3a3dac12b8ebeaae719247db4eb19f1e3d6412b8eb0aa9b08a41158f56aa6f18b43128692aa670cb41a5551b8456032c14855138a6214cc23983708f8f0c9c3e354ff8b36544a741ce8303d62f02a7dc6c51af5530601a822925291d6e3ad8e3ca95702dc1f6546b8bba17846f94b6d89a22db2a1bc2331e6d5026038806f0af54f9629885332a3509a6297853504d24dae11a81fea5ff07ac5dd46ed9e8a3ae479380c5025e1bb2974c5310a5e15dc316862506964b3634983971f054ab607a9408a40b18b429785310c4a15dc1199204a41b0e5c2bd5205a40a15ea882c52f0a6201bc204857a9fdb090caa64e91872a5652747c427092219648824e7b96721b1459d4e738d7e1b043534e71a8b2040a735c3931fd9397e435832512052576193832b1061255e4a489650946257435f896114de255a727c66f1c73107415d49578d86255a21bd495242210da3b2c5c9241907c601e9436821304c417d8765096e1c94084801103e1379e70884e91c6d36ae26485ab0b66167c24884db1bce10bc6d54df58baa07d4a354dbb8096013c2404dab9b76113c226865d1b55379e26d94349b77124435093e31eba4f9423c806d1a0d36ae2488a75085e0d4403a83851eba4bfc2274d73a62e47e46414d6f814a02a42e880889abb0ee41e793389a0f0e1c8c1841307ae16d2656c04f26d5326e1538a6a987b0c7c9564bb79eea11e2598c535043a3e2a590c5e905091a9e08186a716611636337858c8d4f3a443538e4f1ae605545908bb71b760e7426a8c9b1d1e0c8c2e38c3d0fe6521264dc6a71c9e0e746b98331244a39ec61e85290b865212590c6a71c9e35cc5908e8f1b76384c36a84d702aa0e74ad24b21964232b45d2c32f28392c866dd8245063e1a9c7278155054e0c4c3b9873709c247d491981eb1cf52c66122831f0d3656ec2e58619294d261e2e4832b0d551a9e26d84f7164235cc0a88b311b764a5c74785c709b2341c6b786a7130e183c3058e91259a47f426d8b211b7637d40a8839b0bd635cc7f582471879261e2e38dba8e8313a420e858d130e0c54404858f8b1e1692212c41d2981040e2128e710e8239ac2e7810318f238e23a0cdab084a39c40818e391bce2e943a08c9b09be196a3a0cb190136357418f8245084a39c43a0878926f21dcc39b94ab23ea17fc0f281eb1cbe195c2e9854724660d6426883be9bcf10947388103179e38e2614c38706e12f3e2eb8c78884b2c646ae83230d3a1d043c48e7325d230a41238425174a55cc3f994fb0c82183c324929d1cbe1dcc2e687371b56026c5e791f52996379c0f282890be6151c304835907e60efaa7dc425174a17247398c290bda35741238b190646040c71c87f30d563edc7c695750fee05441cc861523ce169427293ed8852133a212cd5d1ce630a412392e916320c8c2e88dab0b8e13649318c9b03f60cb472f84250c920794a9b86aaa4c70a9c32595749fdf19cc9314cf78cc21a842d583a929f5280635094ff099d27fe33685a48ceb19d47f741e7a3f24bda081ccf71ce255dc1988b19174a040ca998e6a8207357467b8e712aee0cc45d28245062e2c640aa832f19360a9c18987730e6e19643a087890e2e28044ff85cf0d6236ac26894cb013647d49f6818b0312079c08193c0aa6716fca998daaaaef33dc73886591ef236ac73585bd163254ce1ce8e731aba055426a959ca90f14a4a994cf79aba521cacf8c9b063a0a9c58c815519ee4a3c401957699ef357467b8312a90f2e94abd8d5d0e821b54a4395a5073a36aaad2c5c90642091425f860d0c3a55d23f9c6190c16184430d87f2ab3b1d0436a8d5d097e1864ace559f865a1a8c2588d5d16320c8c0aa84d71b56138c1ce85c71f8a39ccaced48518510f1e1238310877f0f1c2c383beab2b14c4297857caaef56346d55573ab2a2c6267bc24718511d0667b8e710e824ba47394cf796321dd46ae957306662e94ab28cf6aae72c64ab987751aba326c18d8991185155ce6ae82a919ed384e19085c9048a1dd440084d702aa1aac30783128e8339cc6ae8c2919ee1dd41549573174a49740a88db3062e203c2f686710b4a13943a08e392aee384c97b8bfb1bcd) (ReplayFast.packedGroup 6 0x3f341bd8fca9eef0bac79182f505c23c341a08f451eb63bdc7af82b702624fc4112804525261da47b9cea905f53d6e05f8f57835a3b5a7a9d5131f953c8e31d862504d20b5c99842f59dee04c41128f5f03aa0adc107872d0ec60bd2776c22526623d7c0ea820f0e5a1d8c7768f451da63c8c77b813105e93c8e9988f5f1dda3d14769822503aa083c396876327c63c340958f099d520bda776c1351ebe0754112820f0e5a1d8c75482f89da70ac49988f5f05663b361a38fb89d531a04ad483970d0a3f3a74bcfcd044a011417b87630ed21cb4107800303aa4a4c7af837b007a08d491a8fca9d070b8473fc1971e1924ce04293a28147021405142139dae02f404c80410a6214d40088933034606ac0c88f0d1fa63d1407281291dee1f0c378872f042608747bf47c380fa14c4299941f287a3f341e483d328b63f2a109c0310e4e084c3e18fa884271c0c316863b0c6614c4312822505c2084c36e811f06ee115c1b18e7b9e363f2a499c0e31e4e039c0748ef71e1a00ec0258f0a8f87508c7dc87c31ec23d7c158825b263d1f1e11282e1041d191605f80cb1da1149e1198e90850b14bc298806b050a15f2105c62d0c4a1a4c0a3939481d703ac293862d041634fc67d45278a4e14bc0758cff0416168c2d6863b0b36189432286b31a2239ec3048e91047209d416a8b5f0f8e314a322c0eb0c8a39ec4998d108c8b0c5c29780eb19fe343c32285270b4618e42cd85330c4a18241ca8e7f1266344467d8ca919a20d7c66e924f0896136c673930b19e139fe2d1859b0a4e182418b852f01d633fc32285ab0c7224cc6888cfb19524d6c2878cd119ba131c678930b0922339a499c52f01d633fc983832f16be314caa18cc68a4f03ac19c89311266082c316863b0a5e14d431285270d26358c11e857305320a7c03c81ff028e0b547788c528a4f18942cd86b31a2214bc105863b0a6a343c2938e7b05320a745af81ff064e0b546294e7b9a1e1b146854d638c5a14bc2988625259929aea9d8908947700ec29a8533011a03bc01742ef8b76170473f42858a5e166c298806900b615ea075c2ef050a03ac6238a3b065a2f445f88a89185a29ac94788032b1a2ff2535c2a5050a0c5c075862d0c7218ec3128a6b061e30840a884f7140132ae1229574947703ac54480eb168e0bbc623852f186617043248285062e2fc415482452aea13645fe42ef850a0cbc17742f3835a03fa177c0eb05de4c1c2978c3317e2550c5a342ef81d62f42142c0eb05e6082c7d282850c5a18e431d862514763c24177953b05ae03b40d18197035a06c49368f2314023d04769807b026a02fc0568bf118423cbc0aa871903710bbe1778bd09477082c7d285310a6a0b8451d42ef8a6214d41778a3b843a3dea177c20b1f4a0bbc158852f0a6a0b847848cab147601cc09d82011dd932ae158820b1f4a03b49e78eec9477068c0cb81ad1e463d0476980bf281e3cbc38c81b902264fd2142c04b009a0a124e7c819196e31a41918aa290332064194831b1af9206659d831d15a10bce07586250b360bcc40c8bf106460c7c3598bc090332b44179951d0c4a166c3598b3a85e74c1c6238bf106462a22075c0eb0a6214d410e820b0c76166c3128a3b05e60ce41a086b31ef635f4974829926d60b5440c42f38a6214d410e820b14763ddc0c7852f1ad2166c17989cf1af6191417887d118d21f1497a832d0da235f45688b75130e136469249cf841618b469f8d6085e7082cac78d60850b3c241708f7a81d70aa40758285062e26443b9925f0fa2082c31685311a7e39a2142c62d0c4a082c0758693072e14c429a821d0b361acc142958f0696052c0cd81c9033e0bcc1068e6885e7168c2d58e7b1d9a3e2c01e81f104723e041f8807907a626ba142c6250b361acc316820b01d61a4c1cb82470a6214d410e863b0a5e0a247c1829926d60b5417985e9041a0a147418f5285e714bc2988e79176a550c65540eb8416166c298862501d608344e782f306721acc2938e8d0a620c8c59745279f4a1a14ad483971f810bce29880eb041a082c179958f1cd10bce29880eb139e14bc1068e790c8a0aa42cd831713221dcc3b8928f11621d4440182f3176a550c65592f51d1a2cbc4c384d91b710bce18b85310a5e39e432286390c4a4c1c1968e8d1956170435582f1057a14e4268931a81d714c429a821d0416168c297859b1eee15dc6b1866b0d061a1417882f31f0e0e5cad495950c123dcc11c8f5301d64c1c94c8b5504ae522475440eb8a6214d410e8f531ee6082c7bb824705521a742938e7b062e0cec4c882e91e6a1dcc3b8925f254e1f44655832d01d6032c2d1859b0c1217e429881c10e321c7c37f87491cd24f74a8d850f08c2095ca958ec29cf73d4c10585ad0c7614bc2cd86251ef609d416a8e829ac714c42cd86251d161f443e291f71b660c5c3598d631d2928ee0c7820d17e1289ead98a6c939f3a2c687820d1889209673d8b34902b14c429a82308dcb14c4299837109fe0dba363c36f1f95082e19b833d2b4a0c049e7852f0a62082c89a83950b5a166c31286b304ea1b1c7c88fbd1eb617fc73f92ff19611b1e2978e8310323d8c7ab85ff1d25082ead286910d0214c429a823f0432166c31285f92b6e4fa41058309053e567cadc420b8c5a168c2d586390a5e14c40258049009e)) (q (ReplayFast.packedGroup 6 0xcc03f80531f5204c40038ed700821b64652810b0df6012c29785350a6600f49e782b1020a038c00580e7005e3c9c0438eb9013a094cacb400782161bec02580531f5204c40038f5f007a4ab479380e7020a0ac49e7400782161bec0d08f9500ae3f34107807f0096014c7d4813100660adca0b81051e4e001c00892ad0db200e43928eb904ae07b20d0c0531f5204047918f5f282e0684793420f819e03345098f948217015c7e68729021606a6067820f1f2a08bc7bf410b8066015c7e6807f00a63ea4098810b252504f6a1c8eb8821701147bf80531f5214bc08582dd1ebe0adc419410b820218ec2988625245a0b6203fc37707060dec7a98fce80af014c03f81010c76189416b813d00ae3c9c07380531f5201fc15881010c76189416c8131020a12dc38d8f23050901fe02b8f2701ce014c7d481310352041425b871b00fe3d1408582859f2a06e606581b88217014c02b8f2701ce3ea409881a9020a1bf43b5810b1ee501fe1a093cf1ebe015c79380e700a63ea409881a9020a1bec3748f95050a3ae412b807e850b52249e78f5f00ae3c9c07380531f5204c40d481050df61ca4129931f04b750dc7bf407f80fe031c04e41a980a606a47d4405780a63ea402b8237856206a615b93cf1ebd015e02981010c761894a3d8eb903523d7c16c80571f724dd412d8a5880af014c080863b0c4a06a416c947b00ae3d141a38f5f1d7216b42cd8f9504ee095c52c41a9a79e014c31d81010c4a0b5c02b813d86763d1202bc0531f5204c408080570196031405f8f951d723b5c791803927fa01240d492ad1de23f4c78680971b61042e2978531043e08ac7ca8607072a15ea02bc0531f5204c40dc80531f5204c408080330a5e14c438d871d096e1d9c02b8f5f1e463e5411593cf0562041417d80070d021b741bb924080af1c6c25b810a80ab14bc29a9597065a4f3a029c053194a015c02a8f95067e3d1409e80cb027e166c31291e50a6208fc7488395050a488c40a885b10723dfc106882c827f036c06a8eb91dae1d1403e809c80ab04fc02a813d827a015c0ba947b1d7104fe09e8053096e14bc29a813f1d7200e4043931d27fa3d7c7dc82b906923d14097810501c60394936804b1e1904fe0298ca5046e04fc76b807d013a094c9b582f31ebd04fe11b813f00a60b247af83491e8a04bc99e82f384b60bd211bc0c500a904fe15893bb1ebe0ae417a413d827e3d140298ca51e4e04f475c8169046e0d247ca4237818e1d149fc413f9e4e04f475c8053194a04bc99182370e8a24cc7dc413d9e4e039c376805700a612dc09e8f4527d604bc08282b127763d7c09f82f3044e4fa47ca413f80ae1cb406d80391f9e0bdc1be813f1f9608fc91a46ed808a1bb209ec3491f2a04f43b1823781ce014c25b816b020a0ac415c93bb1ebd04f60a4805701b600e402987250266049c7e78f0d072648ec09e8f7f046e3d7c1a28fb904aa5002179cf2701ce014c25b8f4527d604bc08282b127763d7c15c8fb905e624ce1a18f948ddb20547bf42f380663d1409780cb27d64a5202bc0530e4a040401986390c7614d429988151efe0114107833d1f2a088c19f8f45025e24cc1408ed7009239ec02b8039010a0bcc01740579cf60cfc40a8f7f067a3e54111804500ae00cc75c87450dd939ee19e8f95102a3dfc019804500a61c941078223067e3d1409789330502069c76b49339f9a17fc02b8fdc8ec70d147dc47458a5e14d41298257265e3d7a17ac3431f710b26024823b00a632942978535007a4eec0ff931d05920ac41298eb91f72060499e93f9024e3c9c9568f0c841f3f342978535019e030c0648f951dae3ae4051931d12663ee47af82532801015e1bb820e80a720547bf80571e1a049c0298033008a1d1436c833d05ea3e523a2c377041e0bdc396c23f0d223a4217bc3770c5a18ec31985310c4a3f3c1be93d71cf5083e2978531041e3f3202bc057067a3e5202bc05705eb032c17b40579efe088c17a80450e8a00cc02b872d0db1015e297853106ee015a396c12f05ef0cfc7a242f59efe0cf47ca82811ead083e1c18fcf0d2250a202bd3e7051d014e297853500a608841118f5f1f2a09a498e80571d71025e22b85310a6611742328fcf18c23f2a02bcfb903021c6c0e1805586923d12001cef7045e3dfc31d85310c4a0bac0018f23041a3d7c16c82b71535000e11280450a5e14d417a803b00aa025c7548e831dda3d1406e81431da63a5c02b82f71e1a1d8c3b486ff0e5a083c00181d525263d7c11a931d1d7202f476b8049147639ac03c8f271f9e0e1ca108fca9ddb025c7418ea900aa0894022852f0a6a0be43b187690e5a083c00181d525263d7c062931d1d713a5e17a813b0096025c7418ea90076037490f80569d0704d4509c3411e89025e02a82f50076089402285ab0b5a14bc29a82e11e1a012c076926d1d0606b40d180971e8a3b5c793931d026a3d6ca0793f72589015e7e682eb0c7614bc29a86251dda0ac474b80c901863ae476b931d01460b5202ac2eb05ea3ddc78682e11d52015c02a83770c5a168c2d5852f0a621894ad48f830d26181c0a38fcd1dda0dec1588fcb1d2e4f942368a129eef0ddc01d862d0c4a012c09d95a9243e3dec34942f585d618b429785310c4a3c8c17a82e11e1a3ddc1bb95a91f061a4c3038f7baa26) (ReplayFast.packedGroup 6 0x440018ef70c5a18942618f2701be110c1058f4502ca3ee4a1386928417110c3168655273d037e008807d09863c9c14281a900063bdc01d852f0a62007c01193351d72058c0b78f451f72037c1a2820b072a140c20b857a850b01f400880031dee14c42998fcd050a3d1417a84c31e4e0664281819d0a023c341ba8ed701d23f2c95486f100a71c0ca0c805285eb000c77b8fcd00fa00442d185ab0c7218947e884cd089603bc0d093b708da3b5c1f595a71f960f346c1428580fa000c77b85ab0c720a147e884cd05e705f407782c9a76e3ae2142cfcd00fa00440018ef709863c9c0b28fb900a606a40018ef70c5a189424183830d260b2c12d93e31e19096e09b80e90406121c3cd93dc840714c4299845708be51247e541a98206080c7a280eb00fa00440018ef70a020a147e7813b09863c9c26f94590d0a3ea4166821304b606a2142c03b0b5618e40a384af00c6110c9de84cc835305947dc40e5828e0e4c257407d8a5e14c407286810aee01f47e880e5035214bc29a93072b2e166c31286b304b71a040018ef70a62110c7e786851f521ec4acf41a980fa06a211bc0ed24d901f603e84d1031a0752109c6bf163504fe0be8ad881cb04fc10980e509c6040c0018ef7088618942cd86b30ae6237c16593e327ae567a072c213027e000c77b862d0a5e166c29a862509c64c1c359844301ca040c5898a630d26565c1658f5f03d62a5a072c6250b361acc983859b0b4654ac75c8fcf00063bdc31685310a66189408180e50ae61a4c1b882cb1f964f8c22f8f0c842701f42cd86251fa21ac40ead32d163613546d6413f820604fc00880031dee14c49da81d5254248147bf821301da11c409242139f523c341708aae83ab000c77b862d0c7214bc29886251f9e195434993e3226a3c341c58fcb08fa054e22f8af8827f01f400880031dee14bc29893c5027e3f3c1cb92a10af63e0c7d49205043e08e47ca8f7f1ebe07540a98ed70502084c78681a50332110c7938f4502ce3f42109c12b05c21f1c17c87310ed1054e0018ef714763c9c0a981af1e1a04ac1709440827f00440018ef70c5a14bc298862509061a4c89a8395071604fc76b81b30021083e0d7847c827f18b42d185ab0c7202ac1f585070caa4f8c23e407d827e01f40d4c4e31fa104fe2cd862503521acc983832f027d080e0cf801083534c1c5ca81a91d72026c6cc41a9a60e168c2cd9489296e54ac7e68f950bfe38da03ec07d160a38ec26c8d98831b166c9d8413f94c214bc5838535152a080c0f58f5e80fb166c26893b0802316ac31c8fd300223f44263807d1e4e12cc09f8eb902e22c1209fd4390022168c2d5818d07da0fc41c3813f0c721894a89844a831b3b5c0088fd30c72189409f844b031a0f3c1e98fcd1f960e4ca89418d9fa600447e8807d1e4e12cc2d58639098e375209fcfd300223f4403e8f27096616ac31c84c70b3618940da833b1f721ae40b986a9161d01f62d586390022131c0018ef701de01f49a38eb880fb000c77b81a1013201f42d580111dae3f447e985a31f9a0fb4ad383cf1b0501f60018ef703423b5c05e80111fa23f4c03e80df01c23d147ca817d0f861bbc7978ca50e3204fc0dd81351f5101f60018ef7031a0e4c2d5801103423b5c05e807d1fa2168c20883c907e2544c78680af1e5e1c640d481ed83223d120d4c17d025206ea0c6c011027718e4312844a80233f4c00880571f9e06540018ef70c5a18e431d8625027612c4500947b1d7206840c68ed68343012451d419588ae116c0858fca831b3f4c2988533031a51746e4837507a63f2a0c6cfd307921f0c37984ee8277015c0088fd300063bdc01d862d0c72063423d8dbb28ba11dc09d80ed06ce49b42718195220a00520cac0031dee4f8c0379299083106367e7810b1f96116c2718af9260e52240728eb8821714c42998c2881cb2e2404d8d8e80af000c2218ef68023000c77b80571e8a3f34316863900223c9c07784431f9e0e0c003818d1e1a11ec5bd89b501ce28ec1098eb88023000c77b8fcd1fa600ec0a884431f9e039400887991e5e1bfc08e8f0d009603b4085926d010a01eca0f8ed6823b03a404b811a821700ec02580ed032a3c2a072c12d1cfd015e0018ef700ae027609b805280af3f3406680031dee070438e922b0022014e2218fce80233f347e980031dee0e0c2438097000e03b478640079fa6000c77b803b0b4616ac298853308ae025c22d8f0d1f96012c1ba94ab24d9000e0088f9500ae3d1406580531f52001c00193eb0262068c0d581c11e1a3f4c38c80e5012e1bfc9ee4057800e000c0c88f2702d60cec7dc4011800e000c0088eb902ea06047668f4480230d0400380031e8a4fac0bb93fd1f71001e0298fa9020208ac1148f951e463d7a001c0571f9a014c7d4813100063c3407280111d72027408286fb000e1ca40d4409d80a63ea4297853505620adc15a8f5f1f7209bc101401180063c3407280571f9a014c7d481310192001c11b8104800f03940218fcd00a63ea409880330a6214cc37b86fb0dfe4a4c1bb837b1f960dc422b811d05c2096a001c0571f9a014c7d48131020200cc025807f02161da437d820f000e3b5c02086d90e4a02747af82b7282e041479380e3002207b40738eb904ae3e540018f0881cf14d429980392afd027602b8fcd041e))) (q (q (ReplayFast.packedGroup 6 0x42c1a480530276168c2d5819f07e24fea1a4c19b00a50d160828237a60e014409d947b0c761894316863909c628040cf805283db04ec029805100020d6431c85ad0b3618940f69307046e51ec28b834509c60d24999827527f60b34228423783da08dc02942f58a32112a11bc00106b218e42d6859b0c4a0d141a48275059a114a0f6c13b291201420dec237000104ee029834103363bcc76880c31f31014e0288003017604ec0f6800300a2014c76480c1037908de1ac862507f108661ed83cc83db008c05d80a500a104ee7a380c305ea3b22029c0390a6a14cc029405180a204ec06380bd1da2000c0cd8f388277047409d40a38c5a18e4051847c837b047479c413b80a202f406480031e8e066c76e410580020d6409d40a3870e4f5a042d403000101460018ea100a23a6406083411d5d0146001819b1d41000e10c8003023a4fca001c219019a11b40f680a3009208bc7de8f85000602140d68050810b14d4297931d1ec64ee477c940104a651f2028c46d043207b40248039010a49b405d86390c7603fc11e80390c5a18e42988533037a06cca249235028e11ea001c0cd08da14d410c852f263a3d8c0f6822f1f0a012401c808524da038c05180510e461ca437d80031e264a34170833d1f59000e7de8039000608dc9fa8ef905720412236c11d0431105e1ef83cc87f318e422943cf8ce20aa43a043cd8a6214cca2d411d872a04721aed4eb0231086606580cd0c8a08647cc80852669000600082f78a5e14cc9be42f5810a029211bc04b046d0bce13694b685931934aa4428583860a0ea39828c8433032c0628eae841704dc0948f148413011c0228f80840704d47d741ed819a501a0dec5a30b5603440d983e683772aac05a8ac0836f2b546ca84d71b1906be11f924483530b3c9e741a18d8233e20cac869016a20e20a9cef1106904762978531023904f61be835c823b181c7c140e786421aaa06fc6090aed025e04b8d8909ae360204bc4d509b2377203fc5a30a5e166c29885772b521822008cfe9000f001c22d845d1e1d001e7ec84651e29000e02580f501cd00062d185ab0c72166c0018ef7002200047e88007012e3b5c03f8f2701de037c7e984c7023a3d1428c849118de3f341f683cf276e03acad38a211b02135c569411d8b46037c0038011023a03ac03f8f2700023f440d485ab0c72131c7e980971dae12440858fcb07e20f4c57484e915cd047603f8f2700023f440d480971dae037c7e980031dee03bc7e68d5d0591037e0018ef700fe3c9c077800700023f4400885111e8a06a49db80de80ff025c76b800700023f44008811d0a22143c2368f451f9a3f2c0b3807f2551047600080971dae001c7e885310a663f4c08e8f4502ce04f41c9815307920f4c3634153817e4c8403fcf2f00fd04f6000811d0a42004208ec0011fa23f4c25986390b56054426680971dae001c00885a30b36189428c8fcd07da1ac425183cf09e2376c35f8ddc81bf3ae404b8ed7000e00047e880110a1e11b47e695a71f960f3499c4097800e00047e8801100063bdc0248a3b1e4e025c06f8f0d023a3f4c2888f45025250e475c95a70505047608e80010092000c77b8a3b1e4e3f440b8813c823b00047e8804900063bdc51d8f27096616ac04b8639099a50e4ad38ad681bf025c7e6804900063bdc51d8f27000e00047e8803b01da06bc9368fd300f6021475c95a702e2032404f86eb0f2a0fe47e5809d8712544a04bc097035a3c3204bc011000e14647a2804900063bdc51d8f270a1e3f4c0008fd102ce03a404b93dd0dfe01fe38c81bc800f04ec000c0011e8a065c0034057844a4a2a003c0071e4e00440008f450a2a3f3c28b850d1fa63c34096811d0e121e8402b833f1f51001e0f680018022000c77b862d0a5e14c429984431f9e00041bb838306fa3f347e5836f080a15dc89a8d3e8003000c77b80071e4e110c7e781a11dae027400880011f9a142ca3d8fd31d7206543e186f12456121a000c0031dee001c7938443013a0fcc0018ef703423b5c05f8fcf036e004429181a51e1a080c0018ef703423b5c06f879900fe1bfc000811a81bf121c7e7407f808214c429a87990f3a3cbc37f9293023e046c10f800b043202b41048f7e800f027400880031dee001c28585091f9a3f3c1c180cd02a6015c7d4814500fe3c34076848708ae049203fc1530406121a02bcfcf1f9a0e0c342848e800f02747e980571f9e037c00381951eb601fc0a9d22b274901fe2978531090a121c340868506ee50a47d440078096000c77b803b01da49b403d8fd31f9a001c03f80cd090e1e649158f2f0e3a507c0dd8ed702c604f206fcfd300ae02740db8f0d023a1c243d08fd31e1a025c7e780110a5e14c429182f7091a1a0434295671f510276001809d1ded01f631686390096013c23e405380924b7a008c01100063bdc298853300fa12c406f820b09863c9c0a98f45050a140c0ce819906ea3b5c7868fcb010203a40ab80530e190a16008850100f9054e008807d0a02000c77b81531e1a096e076958482a70a147e7801100fa037c280825b0dca054c7e5425b86ee0a147e7801100fa082c261825b1e4d0a1602b820b80063bdc03e86390b56133406f803b0a6a14cc42a921081bf01f42d5863901be3f4426681a9289a3d120d4c00305e63bda06fc1a900fa) (ReplayFast.packedGroup 6 0x3fb445143af8bae31ba1d6c69b294d016e2e78608802f0ebc00b8a05002e0ebc1d68a3f119e00ec01c803d007e016c22a89c728220fe42cb8a4909b6227c332886b13ce12343ec83171efa257a22ac3af002e016c4d38985075a28fc36e8a1f0b8611544678039007a13b435c889f0fb20c5c928895e8d730ebc00b805b134e26141d68a3f08aa233c2f686990486531432bc80d25ed016e1d7801700b6227c2cb89c70cde195a2cbc017075e26142cb83ad147e1b7450f88cf0bda1a6437d86eb292221aa32bc017075e0eb451f8455119e17b434c89850dba287c2e1859700b6227c12187d3101a47f44f3863d89d24c5a2cbc39b073a269c8fe89e680b7005c1d783ad147e174414c805b19521ba222ac5290a56287c2ad8a32875f0eb41d743b3848e11521d7c3b3075e480c44c43af875e29bc44644ef863e07ac722937887670da427783b3142e29bc4f844ef92fa29bc4b743b38b8a14a432b86590766090c2f6869900ce0194034806b09de217c42792991ef20e7441883170fa620f43b987e289df171429486570766090c2f6869909de165c1ce87d30f522c6446e929912a9165e4ef929911d513be32b82430bda1a640f59491064a47d41ce87332af2250a1d9c8c514de22e21d7c299075d0eb600b86c3075a233c464870311710eb61d980170bf20eb43618a490e0e00ec01f86f909460cf4a2f43ad802e261400b8597120616f43618a490bf21c1c2ef869910d60eb444f84ef299e287c18b852912be091c3f194a70ee6279c3e9839b23fa269a1d6c01710d6240c2de85df0d3200e401f828b1cbe560c04d873b1d5a412c9c387e1075a18022cbc0170d86292401d803d0c6a0c044af82a310d60b4c1969581113d0ece2cb83b30666198436186b9065e227416d895b13020a8cac088668b2f0da436185f900ca01a4150801b2ada286c08184d109ba14a42dc898110ce278c4ad839d02aa52121d9c6c307660ebc361889d0e0622321d9c3690bf2019401c803d007e01ac14583b313e223bc0f5903d232a10644b783b7232d0ece1b48703143623fc0f58981007a00e481e809b10cd0ebe19894ce85db13140af401b8c9e4c2200bc6c10d4600ec01f801700360bb447e864b0d7e39cc38389270ca61be476382a50dee217c20d84d113be1cc4ac642ed803639cc00d86a3007600fc17687068037005c00d86dd0cc21afc35183af0dd2286c39486fb0dee192437689c10dde278a1d7c6dd0b8e1a8c033806500d201ac02d85d1075e223448b92a5060219244a3855709a24b221d7c03f00760bb631e86f8848300ec01f88c91172128c9b786f880371afc00b803b007e0bb436e8241075e229443988c911720c9c32994110dee006a120c6bf0b8e1a8c2e8805b11fe090426c8866875f1afc0338065007600fc034806b075e21dc47f88ef0ca6504437b88e712ba1bbc47543af8d7e171c34c803b007e0ebc449889d111a14a4a088ec70df2221c2688829083619bc921887a875f17b435f869900ce019401d803f00d201ac121832706c6286c4f8865328221bdc4dc86ef13ad0d8e19385c70a5207ac1d991f1075e4b443ff873706c61f4a1d7c3af077656bc2cb43b3864e171c3db87c10efe49e439d87fd04c60ecc96843638762098a176c6490c961d8a083c4d92ae9006e45986ef116d005e00b86a30d7e25f43a2805b1301005e00b86bf130218d418086311a7e25ba00bc90f12fa01a400c821500ce00ec01c8017003600f401f806b0f36157c2b488af11c625d44bc94110bda0c9c0f5820d024a25a41b8903b222e43548c886bd23260cec1768363020e454a3cdc6bf13011d8e36e88f2848300e401e82990fb209dc18b895b0482498a10bc03b007a0c5c10b88f48e8b17444424731803219c434c87fd037e4b3c33384eb09d21d1439889a11382547c5174745803226744de951f14551cc62b4855f14211ca601c803d0d4e2274391c32d0fb11c36152866689df00f401f84ee8e1319247e14707940a1b044fd46b9807600f435c470389c23b1a37ec67111511bee01d803f084e124422846f7807600fc21484db08a51bce21484db0e0d1bbe2748fc28ddb0cac43346eb8cc2196448146e982061afc50246e580ce00ec01f806b089a1f3422946dd807a00fc32e86c78b9a151a32bc429007600fc32c86568d730cbc10b463d8c7a18d2333c5292555195e26f84528c8b433c81a81692259155e01d803f0cc254ec31e84528a2b1884317845289774ebc25d4511a1a253d489744f1864a05549f044ef8ca24ac2243c5cd090d12de80490c902c642e2259c13521e10f6e15183da891f1724655448d934e13ac4f3425fa5720c6412f44878d8a2912236c6c5149d0fe601d803f092211321b4c65706d10f6e1538a6a85070a0c0e04349870a31c2048c0b9004e009404780910aae199c1b7434581aa0e1c1ef941506dd0bd6140828c846f10f4223863e83db2cdc09dc0b51571042e3608aca80a707342e68405093232a2028c00106b218e431280530276014428b82f480a304ec028948903da04ec0298051007200041ac86390c7614bc29a8625046e0d141c9814b08a6042c98e826d05260b5400f81128217014c05d8345029604ec02880390b5a166c085941b069232b419d823904e90d2609d80530c5a18e4240850527f5042e1a2813b092a)) (q (ReplayFast.packedGroup 6 0x1834018803302aa062c9e987108e2b00c401b803310be062c38a8787262a25da435d5210b49217e0aa818e907b19bc15d4837906e20f45144837906e217a433c031006e532242fc86710be25dc26c885890cf171c4bb485f90be1fdc9078921118236cc0c7485f8d561e6c3218a0f0ad228b2427c035006e192429f483d8d8228da41bc8590646063a029c1d51c75005e00b8052906b005c7354833802e4e52418c01719ed20a600b8cac886f005c21b4815802e53322c5c0170b151fb600b92888fc3005c5204117802e045a24cc01709311f4e00b92108d97005c36542ad802e0ab23e6c017272d1f1e00b93928f87005c9de4431802e10c23d9c017231110ce00b84328f63005c7854293802e0a4a255c01709551e8600b91e288ff005c23f479d802e48d2017c017005d01e600b80788e5317b43944259841a1de212ac25904aa40fa3cdc6491b951e3624d867b25c649340d181972a0a1fb23bccfef0dcb49bc97b45af8a52193415285ae886b10d4217837487fb0e0c1fe46dd8bc61b9217ac0c105e913c632684f089df091427743b9854e1b7209ec047027904fe1dc813e8ecb0c7493147638d2e1d923a0c66f0e811d162798daa8e6314146d047298cde3562391c69b23e51c1e326935c85931714164436987ea0da212fc24504bd039e2e480e686a7169c1a947038a622cc237dc5ed2ad500fe1c4803e8def02fca0746e98bbe353216ac66105a9154621385508dcf16fca5246e58b7e4e1a354c697248506fe34d81be876f1a5c3d9434d8c9a241204fc037069900662de94e8801f005c1cb823d123d002611593c0800b0edc00486e7013e001400780188d2b1b0450446358d86040a2e6c427092a0fba2abc5990b3e0faa0cac195107d1546027804b092a19ec23e448d809e012c2179470874b005c027836d074a01a216cc66105b1121e00b922288e7005c4a8446d83aa510c582403d807a2cdc72a84d51b8100f601e84d909a62c32231c4270cf61a521e0c54b07820f521f7c653089d0f6e09a81c086d30e6c2f083d4844b089417082f9287e047a1b1ce7509b22c7216fc4630a9d0b6e013802b02bd0b5e06a9348848303040638ffc84030fd469541d98bae09cc13c81d90401085e843915f0502459a035c017243d01a61b683710aa20fb2032c01700960b7a01fc473274e00ac1b8403d95c2135c6cf403b8cc20cf416982d7046a076c0ff4039848a564c6d94019806e0edc1bf8778802f0d8c00b82a32a76198419b82da802f0da400c86490b82019400b8039114e091caba803900ca01a41b4832108da21ea01cc01700ca0da400c86490b8200e41908caa807300ec00b806506d2006432485c106c600e401e803f0d561fdc362920f1b6621cc39188c4807f01940348369064611b4414403b802e0194034806b06d2006432485c11192091caba832108da227200bc3690d52134403583630cc21b941b48017121e136441b401780d6005c52784d100760da41b186610dee22bc26988b680770194335836900321924294869706c6198401d803f1b661ba43b84069802e258c1b1803d00760b4c196831706d2006432485c1091a01a2035c06506c600f401d830105a60cb424683170c6a0a8c1b480190c921704034c5572ae9019e3e889f31b65019600b896280330d8c0328039003200f401f806900ce22ac4a683ef0cbe173410a890b126e21fc1508955051601ac4ad855d107a063c04d820d208501ae033803f06c6253401e83ef0b9a2554362836880cf0d8c00b806700ca00fc034806b042e197c92d421786c6005c0338065007a00fc034806b042e0fbc92d421786d2090444985cd1132085c362889c842f21ec15483690d2e085c2ae878c848309041b48017144a121c527424184820d8c00b830107b621bc51285cd13165604522424186d20d8c01e803f117a0fbc2e688c50d8a09022abc4d10aad0da61b4801714a51b5e121831f29961b5c6d946dd8c961b72376c4e725d51bae41592fc8dbb0c74abe446d807200f419b833d04e50d8e00b8a0b002e0d8c52286dd135a1bac3fb928306d2005c529803b007e1bb426884db13da4d3c4e6941108d91bb61b480170e06294a375c01706c629141b48a530dd61bb437d47039d8e11b237dc369002e294c2dd923710dd1bb636284d11d8e293a36ec0171416005c43788d512c6091c1b48a530dd60c744c586dd0fee4a0c90787ab23fa27b236ec369002e294cac6886e88ab107425f436386c6005c033806500d201ac36e925a86c711543758363002e258c1238369002e294c2e0831710de498c1b4801714a613644c546eb802e2422374c8b508a50d8e00b86e912120da401c803d0fb2005c1b18a53042e3b3a1b1c3690ad200e401e87d90abe1bac49588a710f6247448789230d2e090c2f483628dd700e401e87d9002e228c0348569002e019c032806b24b601a400c82150abe005c01e81eb232223541068a388dd3005c5278017121200e401e87d9002e228c1b4801714a60c9c46a806700ca006401e806900d60854498830b05e2466c8d481eb041a496c2ad8a388d7b05d40b0901c8d73091c59045978c9a4bba246c247048a21ca1b4c01706d2282a1fcc20d1fdd0da61b483f9002e01a4033806500d6496a1fcc3f908ab005c46a43f9802e29bc5228659283a2e9498483171212) (q (ReplayFast.packedGroup 6 0x71403c418b8d364c0a018c47f06ad006600b8019062e0b04196896d140600c401a80330b8e222c4a28853048a098c39987392506483c38b87890f56062c43389d102a22fec4ca42c1803225b450188ed128a214c325958d2a02132a00cc317006200d400d832f003250cc91985b70e2a251412282630e6a1dfc01b88ed23e227ba00cc31709be2514018803700660b0400c88e911c221d40aa85cb031635c498a42c1806200d401b884d1082209c1ce85cb048a098c93983c480330a9c018803500660b0400c8888858300c401a803700660b043899215031605544b542c1854e00d401987510582217c4e844dd86064912164c0db08250afe1c684128033055442f94d4802f162416482bf14a2005c25180170b120b2415f84f100322872200c1cd09fa4e142008522803300644e2892909f20734018803709fa147c29184d107e6260c26e83be89f3269412c88cc80331944411849b0cf615a4349856f147a121c3d98929006e13ec9c2851f134a13444c1801909bb1e149328836857f005c2788589006e137427c81cd1446194429e89cb093619ec97384fb0d26241c388851f1356134449782a513120afc3aa80188a7b0734251853d13560d943f887c50f9649c43c8854b09ca0da44c4454ba432147ca2289ea8a7b16ec497853d0f0a49943e888d28a7f13dc90c42bf806a00cc1758301120e192c15f453da3fa27ac29f898889f3288c2b48a4289bb13e400b858909e214f42a584dd0e9a15a436091fd13b91006200848689f3005c2c484f10a7a152c26e84e50e9a1c442b484e909f11c46328849b0cf61a4c2b7857106121d4c02787110f391d4e24d877b270a01923a6c4e50b12179433689670b8e1d344c984e90a7e263c3c2846324ca3e5a3a6c4e5039a486226ec58909e2005c29e854b09ba1b042b4899a89bb005c2c484f10a7a152c25184dc89f31b044dd44dd8ad247f426e856f0d8226ec40f84f911be121c388c7b323dd137626e86c113b9137626e85c71f46495429f44dd8ad213722a5c9990bca1c4448d9221101249c4405854b06c213f48fe89d508c626dc7d189728e23128c272881d23fa275427489b7039a4e1429184010dcb121c46f453d802e13c42c4853d0dca139427684eb136e1e344ea46e58dca179433685a528c620322a5c5e50cda49942a546e586c20d944db86e389f6118a29ec589002e14f4352c6e50fe1119e40592f685c7107427683650cda1a5c97b87790576202c3528797259e0b8c233453d8a7a1b042b489ba8a7b194424d867b25ce1a4c2b482eb0d82179433686970a5600d4019892511f6192c15282bf0ea61d3492f86e30a96106c1b09452802f13c42c482c9148e208450c8711137e29347398959002e267c4bf82c9148e171c295853d0f02544446347118b120b245238711133e47f44bf89e10b8e0e7420e84d30a7e1e0494184b909d22932388c97f0592291c29e95590f0914f62e3871089e31624278853d0b860b24523884f0f7e1e2429f89e123fa267c388c86709b2219229ec4f10b8614dc2c4853d0c92213c3df87c10f121d5c29f87930946194c38891fd09b649d41a487cd131e219c26c88488f9b19eca714711806a00cc4d8891525ce237c47482eb0e211e4e2e1884f0f6e1e4c2c487f10b86213c3df87890a7e1f3448a91fd12211f362e1884f0f7e16243c4853f0f6e479c01880370f9a264c4d585e510360e641e284d91089206e90d84c88f9b170c42787bf0f1214fc25191fd13d617943e684d910991f362e1884f0f7e1e2429f881b0f6e479c0188037077e0fcc36089dd24361f3229fc031006e0e7426983c48a7b0b2429e866d14a114f62e182c9006a00dc494853f0c9a240497389c514a2179429e87b723ce1e4c3f8882e8a7f170c01b80350a7e1edc3c988378fa22332417c5a5134a13a48fe89e489e3162416484f113051c4615282be89e3170442787b70f26162445687d112191376360897a899700d4019831d2a950b26164897f05923eec50c85c309e2278426e956d1136137432d8a6f283a0c5c3a284ca89e33eec50c85c30cb250745d29309062e2194388889a859320ec16484f11f762752278c2c909e2006c29584e114de31bca0e92330b6e0c5c4a58891142a215c12285dd075913c67dd89728593006c16485c30b8a220a164c83b003600c401b84f10592209c44493150f0a1dfc41b42c989e220ec019941d062e0cbc417871111d20b244a04711806a00dc26a92150efe1c4429f885f11b520be29b882e89e320ec00d884112d6220ca0e8033065e238427889349077006c327803309ba48cc32d94330d6a167c2db83171d4e1c54265893511c20b244b94715806a00cc43a889110fa193415395470e21132e019882f1076132c38a89070592288a41dc033127a26dc16488e4905f00cc41d882f10ae0b2615382c88997179434c852b006a1c5412291f50e6a1ccc3bf920f24f20e6c41b88f113320a9ca7084ca906f00d401b853c8e2b236c4a587110f6e1e4c8fe87f11271162641b8a310b12276c4fa84dd0e2a28b4a19859f0de51c5641b8a3113ea28dc3618a6f145116262c4885909aa25da2c4c58910b11c4601a80370c9a14fa2c4c589031e20dc518831f0636225419988f68b1300c401987150b12161c0c7815503161c44941920f097e1874189485f8c1e) (ReplayFast.packedGroup 6 0x210402b864f0d6616dca9e8ac286cf015c00d941d17290c66ac1867110d5015e02b8319108220ec912834d283a355c1ce8ac51ab6097604d832503d6193c35985b70d6a134495c87bf0f821e2439d83c30bfe097218cc8411076193c35985b70d6a1344912834d06324de43b987870e6e5074aa18245073a2c4c04d94cb078617fc72e40578c9e1ad4268884110760e7402b879306ce1c4c00d941d14c51c4e0aa831b29461c4a1b3c4e909ca006c912834d283a20745c4846306ce237a3c9c01b283a2da202bc01b16ea0d3400d8bbb0036489425d85291076015c32786b30b6e21143c98a6d075a091c5a348458036178c5a348419082015c00d941d1699210602b8841283a3222420c83b00ae48941a6941d1932327c2ef8c95152e208462e483b80ae507441bc35d18d520c69a2863f250e057a1b3c36b06ce44d20c0c18102f6434a417c4e91711163e3ab8c9e88bf32242748c7e86ef091c7f5419d89d213ac5734071972a38ccaa18d4880af193c359859b244a1ad400d830109be163c3189371247e043cacb802502be0c0432786b50d66166c2c78631247e110c33c9225069a4dc411c857b072a0ddc00d9597004a029c46f802d2892043cac28f6509be2e94158859f0b321a04038819d099603cc02b419d8a0e06742ab40578996015c8ee91d9223e46bc8e3812b08be089202bc201104620bc02b831f09762ddc5d18529104d015e8e18057235920be8a791d502de4192038c3010c9e1ad4359859b0b1e19e4912834d26e208e42bd801b00e20d2a413c3f51bc637546f58b7f0bca12f2411cb1715b20fd457548218a5212f23ded05d21f205d48be45978b2e1ef48f84793a34a29b2038c07100ee0a823b7c4df01e61d5633d92588403356c1008d18897b0c7c3c9435d80360d7440491f71a324de45bb42e58ce20b920edd2330ba6193c34f8693087210fc9b194f703b6151a1aecdaf0eaa0d3468c93790ee6483c92f8da90b7e177c3b78da70a5614f425e839909ca0d346d485df16a213943368d9909d20d746c7476f9fce15746d2475f82aa52323aac01b16ed0d3600d9299069a1d7c537875518d6550c5bb475594de1d7c1a694472716157c3aa876f104214a418b9299192e2a5c26f85e50f263222410d299193d1dbe00d876f0eab0d343af954314de006c531938b066e56c49c58317069a1d7caa18a6f288e134400d88df0eaa2e5496d8b888eab1d7c53787548edf4a645378b4c81e71dbc079481f805600b4157481d89d62dfa40dc6711ef91fee00a943102bd1f36098813922011f2e05c81b48f6709149bc929f18951e5e2f585a525ee14f43388ce08ebf15a43af85cf18de398a3afc01b09760d342af875f0f2e29bc3d995b11b351ece2af834d003612ec9c5875f0f2e091418b92990b9e56c44ec8e3f191614ac2f293790ee64a3c39b95571022532c6eb853d051215cc9928e0d061a1b923cbc79714de396a3cbd38b062e14ac2f2879314de36923c9c2450b960eb23afc24525322c7c54c852b0bca56c49bc8b0715b61dcc2e5818a869b15a41a64617866e237a2e2ccc7054a31a21a6c34d2532006c2e28b49054a2d5a2e2c34d0c2e157c0c7852b25321d7c1528bc518be17a43e882432b6217143e291eb18b60e7462a475f8abe063c94c8c49154a2f4cad885e9197a32e41ce8792869b4e2c2af818f062e4a6400d864f0f2e1ecc34982eb0f961f343af8c49069a33023e6cbc5069a2fa23e5cb570ebe2cf23d9c55f031e4a6400d867b14de56c46b093ab0a7a2034458925f0fd61ecc3e592b916ae1f4459e47cb978a083462447b399821f445f4479792ae15cc25487a112ae12a441984952b6229bc2af818f2532173c00d87b3275614f4186880d1162497c3cb87f119761f445f147b394de35823cbcb6318ae4ae469647938ad23304a488bd28f234ae44a791f489772dac5ad8ba1176202d45d68671097607345a08a65283a1e1418b84e509ee3df45cb44bb975e29945d88b5b016a12ec5d6478d838a072441941ff855607fa25dc4bb17411e1627092168eff07440e7883289772ec425d8b970ef7073429f44bb8976139427484eb17422e2c5c08b5b016a1b045d68bab039a126ca6844bb8646135c0aa922909764af418886d50c3a4f423bcc3a710610bde31f82f708951d5e7318755803656f46b046e19ac20c6415382450bba14ac2df86e1163a1dfc1d68e3d09be48cc95c8e628dc31a743b886e106260e641ce81511c7a10a426f84cc8a9f0604817446585d211942a7475380ea4ad23a6c239047e0b62333c2a70ccd0e3e1c7844e8e73125424881028e6b17942ef8c348cbb0934a2b42cb85964f8a10ac2d505560852328c35f0cba113a236c4d103aa366423684d900a50d767cb8462815b03a40ab400d8a5e194431f400b84464d5437880ad001600341ae44ff874613fca3d8b448e2b0e7426a84b885cf19c433d849511be109c17582e7022a1fea1efc38707be4a8a18ac2a902aa0c52389c15509751c46617928119f9163e912801b0c9e1a7c18086550872110c31f82d30556565a25dc80f0eea0c3c30e84ba8b131874187456f865e2a722a5c6711a0514f62f289fe897712ec18886150b1d14ee20493d489f31e8430444f18cb21142265c3e7072a4d9223fc39508310b0604d87870e6e14ec1df42638392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20dc06780c72065213e424836e909b08ac111915e909314cc4d944b3808612ca422c57f0aee08e4a8543a187d20e841b840cd806e0334422483b819620ea413c82710750a160658284908304bc4204827819e209a422c37f252912ce022804120e908ee1c8834925b9049e09984b281a704c409781272221030e02480d2817702ec061804900f108d611a823b05a520de41b80c5019a413241bd02d019245a205ec837210a02f481640c3908a212406480c31fe1212681980bd2115211606280cd017e3fe2420c135025242a241dd2ed21b2426241bc0c5017e3fca41ac397095d20be1bd85a48af70e441a783490aba0dba006c689072e1d349a5800d0af5209e060908a870b013c1c28078904b03040638ff086ab0d54229481f8bf239c222fc45f193d05060a084ae903b540c6ed481b867e1a4a3f2c0450082420a3e6c7cd2366089c8cf47cd845208ac8cc47c1904a39cc0f6c1ed159d1ece09a94c084fb08a413e4793896e05ec3f2479182d605bc80044b7917e12da005c2810015116e852910b2222504c8864225825608921e5c45b079637223c2c22304564462002c37f00091dbe05a8b348eaf2bb43e88a768e830c0469f473b8d862b4239ac12101ed1c4e3608ad08e23057cac8802e8dc3126c93b46518cc25492327c4270926114230bc049106904ce09981370272431a2a2c54528ce50120d7c04f071606ba070c0e10c0e08ce1ca8412842b08b411982148b1f01ccaae41e183c216d21f5c1550e8103e60aa831319461f5a038d4652ac1015e012873a8033015c197801900e203e21c7c4a9094e3d74343435d9e36207c1b8434d82ce05848814125854e0aa4629401b80ea044c1c740198c2e015c197834d00360fac092835d0032117c6f393ab06ce0c641a89581099720bc5ca435195f213a45824319981a13a460b4019824a0d7402b832f069a006c00c8be7158a317465f8d5b16d2178c18c4019824a0d7402b832f062e006c1a8801916b2298c5ca881b167d006602b8317048a4a749478811003229f49408aae8033015c18b8245253a4a3c40887730e6e0cbc1a6801b23ea079400c930f099656040f58bc88033193c2e980190a8d132e388958118450d7602b832f00360d747318c9f1ac22c742778ba887d74a5c0d583bf89be31e42cf9442877b517c228437b8ce219b43378ce086cf0a9c1b343518c2a0c5c15382a9152e2f0c6298f7d18950b0611393c081f3193c27084a3270101c602b832f069a193c34f801926fa10ac01580f900e213842518d3f089e19e49d9811281f31a2c3c9407180320e441a8842b00e2137c5a881ab099901c634f864f00ae0cbc00c842b0f260d3433c83910af601bc20c866300e20d441a486170036049407c850703660b041f540f980ae006c00c937d004e029c197834d0d3e193c21587930cf20e4403883490cc60d4430b80f906f61d5a07cc0f909960b062ed82c080e3015c00d8019065e185c2c7845f275601c415384e9103a550c706401980ae0cdc00c41db85161ae200cc3bf09ca48cc21f86170aba21e422484d10ba631e42b88fbb00320d64000839100ae0cbc18b834d0036193c0ed8663024a0d743b780f70bee0fcc1de45f7a9361fb21dfc057066e174c63c8fbb0aba006c02b832f06b2000430b834d03b6198c092835d06f71cd4160435d9f7604942ae8057065e0d3400d8c9f175239a43708e6e85830b0458e8ba91cd238f46b0852b09790b062d2880d0e6e0b045628c5d1ab62da4ac18be68583169440491f7062e0d741608a9686bb0a9c9bc881c824b015c197883681ef07140a740f5873a1c4a069c0d300f100660d8801b00ae0cbc1df83590002185c1a6864f0d3e4a5c07b87c1024a3eec0798057065e4a5c1a6855d0ba64f8c1ac80010d3e006407a85f72aa104969be842b00561e4c09286792765006630b9267252e015c197834d00361a0429b92330aba3eec268843f081e0064328878506f63db41ae91a686f71f34114810921f643fc880804706f64a4405d80c90152403a3c2c34d081e015c197801b238e3ecc1aec2012a5e208c0aa835d104e38da328d0bf228a44cc084c229056e04221dfc545270503e62078317152e327c07c8c550402484c5a440f981f20b0662682a90ce2169440491f72aca0c3c0aa8b4a81f3177c63b40f780ae0cbc327869f01ee19e42ae842b0f2503de30b834d10f203dc0e287850ea606b41f440f78c2e21e494b8057065e4f8c08a804b06b200041c88317069a006c327869f024a00ac01480f926be03dc1af86510cc6174c7dd857109a252bca4d83f3106e0ef41df82c116be342c55d8c530f222f7a160cc2d0552091c4c887610ee62ed41608b2e877f063c2e28cc70ec22fc21dec735077a2b149d585a5101a1e1c1df809b16d10ef63d982a9103a172c122942d0ee61e1c16083bd073a2c1240eca63172a05543a08b888f671cd45ac8245103a53e49bc87b3097a2a2a40ec77305822aba3e0c3090d164d823dfc495084e19ec9f180f124b211f428293e48f270d649be800113651e4615395808c2f185c02b47898a024a5a0f0c1e104a21cee01182ae86cf0a9465f425d809a08cc03c40578c9e1ad426f8056801304d40044057a44a015c12e941d1c6509761b3884103d6015c41d834d0e760c942778d4f04ba16543c8473b86ce) (ReplayFast.packedGroup 6 0x26c5d449078cfa4e72482ce6f1ab602d467a49038aa602d46658b59189a13bc679470798ba2da46ab8cbf06ce0bc438348fb91f6434c81c81692261240658e88ff955e02d4562405b8be6016a47ecc450bd23a2a47dc8fb217e058c80748fb82ea058481448f799aa13ac674421384262c721dac00107760ed475d483baa2a3272157c2af0c5220ea018c43b04ee093c01845539ac2327c5d48cfb0aa6398a1f8c5f307e123d647a916d018e40da47ac0cb018a413a479ce5529e2396233ac2f10ce923c605a8cf891df030c30b860891db157c35c89f88537012402783e8852b0a5414d807891d7353c60d8db319d523a61cd949091cf167c472c5a70c1123862d383a908764cd4304453ba5e22022186c53b0b3e0c32391c79b0b821c8c3ff4303860601e213ec76b04f9211602581b4906347e498b481f891e1944aba454ba55e264494788110a7a152c98b46518b8212ea246c5010919116e3ef845a851b0ce414645c59bd61b046f444478096048c0d687b0851b0a342e280ea851b0cec1cb828d092a10fc22085f9088e211440f4447851a109c22384950cfa207c22084df1061111e14684950ca2207c21384412872111c47048e395ea2bc455f80b51551238634f8331065e233e31f8057014d194624a828d0ca2207c2e283310515194622186bd0b8a2c7231bc6c1051518a6328942e8b8b1b0c39c42ed9ee2138a11bc0e927b9078631b81e0819304bc11b40058192001201dc339007504be31488ce824f04bc093427d826209f2092c1250b89025604a82ec8a7717cc29d44ff89fe47ea17ac22305e9023e047923c8a8b08e42a248dd844252021e0c5e7078122366f583f51b5d21ae71e86c11c7511d677d888d1e9906860d08cfa888f11bc23a81b4888b0cc405442b998561b04616428d892a207c1468445088e125424985f90d3e0634435867d10890a3624a8493084e17e440f9233051a1a7c32c92330cb60ae422948db94d2297405a8a5a8deb2fdc26a8c16851b19f42bb40b3818202cc37a828c91ab36b43608dae91a7006446648318d3e0cbc41840ad810202b2467c6370c7621aa145cba9051630b234ac6951419233658e86c11635132e2658ba8830b45f48c7818521a506560ca8870833b23340ce8ae909da2bda466cb031622139c57a48c99c1a4c9473148c7a966231c27584e91b9d231e6ed84ed1c0d22d629985310b56168c68e48a59b5e36642748d8e913b51cc0e0488d82f2058479545bf8b7e22340b3817d20512236898817120710d461a88b1c8fcf1f9c446913102fe4542446c16502e6463a3f3d17d2292059c8eb416b8fce05ac44690d102ca42f2446c8a502e642c20b5c7e7116a05dc0b547e78fce432445290f68fcf22d48bd8161228d0d363f3834d226205b4869434d869a05e485f47e7a2a2440c0b0918e8b7f419c8a88163231d061e44e888d030d1446a3e8840830714443f385bf2032060c85845bf82e205b480045b98b7216fc25d42059f3e3e7411b41ff83fe0812462c301069522e6106942a8a8f22e48c741f583ea151a460cd5f06363272257c393095d22fe015835e917b1d5c55448258b7616f457140bd904a02f245cd18507a6423a45bd02f1fe240443c9902a9117222c0b18161200d228e43785ff0d7921be43790bb114644aa437c86f1146058c805486f90de4332066c001252a03341bc8fd6916b0614452816d22511af635e8ec08867189431d863908651f9e3f3851102ce05f47ff48258196209241dc24d04ed209e41d8826916731ec1168276915f41dc84e82e1212922b69f78293296d22ae43f8883030f40cc0c391768f231e44455487f910621fc8bd41d580a607523a9c0530a2112be3a984ae9127192c7e147918f22224c86648a9872610623c8c8a9115514463c885109157453487e8161231522a60bc81672175229e2ff94b4914b05e40bf816721710b16162926a910b04ac3c948839106221482d8163228d227e0b981872031220e0b2817f110522360bf817d20ad217e42f889f02fa05e480246bd911a1af40b19004914705840ba902290cb2194839489fa09e05d487541ffa47e07fc169489da316473c0bd906091371de4a2141d583aa2c1244cc4c309c5014e02984d909ae366244ac24d086d05ae0b5912e912705b48954891855a48fa3c9c2e10015119610684648f231f9c85e8163201912de3c984b70f225434858488d8d7a42d2445d01f02ea42da444c31b0652331203bc07726b1027e09a809e910f3b147508ee71d36058474f488582fa059c810486b846e0b1c43540c3847a030a441c17b204d21fe81b816f225d21f680b8175215d21ee54b8b1b063a2b1243bcb37159a0c7454f4875a1d205ac89d485fa2da217c862427b8b3616b413d46878852525434348738b3e4b02420c875108221cc800818721a121d643a817b02ee05fc8064875a98e05e40be900890e706149809036908340c498090c881a72104069438987120dca437c169206521ae0a38fe090cf021ca12486582ea05e47fe485f830640b242cc5290a5639e242bc5df28d510ee2cf94ec857310ec424835e856b193429c95790f6d00c6018802e85670acc15c90f5056e4682159c2b9056a0acc86d42b9a33a43bc15c91be90a7011c0228041212520de41b885281a7034c852812b218d20de065883690a7)) (q (ReplayFast.packedGroup 6 0x327a347c15d02b610dc21f87108d17026c820464188521a84221889b01e115b626f86b68ad741448768169227d133671e81551ac111764e98a0d11763df44a444598d2a27f21aacc6110f20d52204c9f9136a2464506899704b222ea201c6a10b3e169ca5d42658716099412e42b7a2e6434415b915a83ff08e40ff43fd8ada15ac03c41b9837217cc1f6855f074109ce226838d2575075e13982dd03ae156c10e43cba36e428414091ac863316ec97042f78d1e1a2c31f42d1808e0104844413f819602fc83e40c5820a02067d58080811b385473a8de919f230ac12c8e668103020404680c5286a24943648351064605ac07e81d523a6451c0aa8e0108ba06b488e411985a22c72062c08d010203148eb943503a903f612d81b4818b023404087e715f22c743378ac5163621ec4b7831d018a45448c792492206240412d8aaf14fa040c89081b5060202ac8e482e10fdd03163f38b1d286a1d6c4a28962811b046409f80f3124a1b241a883c9064603f422f866103aa474c8bd8fc9026e02340af80ef26a24d12046c07b010e023484f80c5015e48240e040fd823204fc49283510d920c8c0a882a701fa132c1228313251e200cac688a481fb046409f8925054e0d44364832301e605440ea917b01fa10240c2824706264a3c40192370b7607ce6f38e6e830b0c6461640fd9f92474c1e482db1ce217e42e885f307fa55448e780fd01de100c95d413f8232020409f896f03e504fe08c808103e6046404081d5030a084c081813f12d106168c7818502f603bc9a3906683e707548eb41b987160fa209fd1e1231e04dc12985f9053246f42af81b92aaa088c8d84119823204fc0f94297a3ae45f40be905c827f19844b78081086e10a4905932924ea54b493382f712a224c409f829712d10bde040920b05561984350842905ee49d4a4a897926fa156c33f42d195f213b457541f3823225bc040842924164ca4a9681f312a224c409f8e71124225a49338297830e0f2c8ba91cb02fa415209fd1d722fa417409f91d083e702049058119085254b44b7949512f2040c0f984292a5a4ca44b782d11eba01d4497836d126225d414b42d1885254b44b541f3a3ae45f482e817d042504660ae8081086e093408c81f32416167ca0641198102046214bd1cf0796472a08cc43702b6525408c8e710852194c4938920850b08ac1424215848a0a9c0f5954082330b4490540ad883a1c52040cfab115606ac04081b312de45ec8e98137228e427c05f81c10e323cbc99083c90a0e06c4258914722f6427c05f813703821c64385911d015a256c43f4081836606c40d588ab0102141c1e48119228e474c8bd909f026e02fc0e09209264104660408507115621ec08c8159064634ec6b08cbf17ce352435f872902060594180911522e60b8410a916482b30f3c73a4119963a084c081840912c502060d588ab0962140c14b914723a645ec7e28fc7223a427c09b80bf038203a404087191e5e1bfc38586f7023250649ee81591b660aa48e5867708b21dc493392a70c8249d214bc87b130205ac43f810f085213343f083a9052d1f86266859f0b660e9c3f04981963a2be45758aaf120229f412c810325b22c524b7c96f11832304195832316d123065d3831f1abd21ee43d88c112ff21ec191832918b925f661686bf185525de2e0950e915722ac0ea475b8eb6040a1e7ce3b1c2a357c67c8155079d1d6e48088f10eb6135c6a480b519d122ae0d589772886256c5fd8975020625e44b4840f1156220c100897b06460c7c5d3497ba06205c4894497992420e9c2b4937c92ef06aca21859f0b660ea41d38975281a040ca02892085a30a6416844098be61024a4f41f58baa07d24bac90111e213644b9cd191b5e02d4665496f96365154531496d890e0d2a4b5c84107de084c08149699636513c58e49678cd2385a1b1c3631b5d258ea278b1a837306e4065947492bf252c8b5908d22e2444c4429162818b031405f8ffc92bb18bc22546b78d6e510a4adc4292a5925665658b330642299a0c2c18502ee440a4aac66f0ce22aaa4a8c3a3081d253e40c8c69064632da444c889189125366318a9d16660c7456543ef88520fba4a5c94b019602fc84d494ba2d6030484649478caa18c49004945853223124a1c81915450d5e1c6838706ad19462e486508813100c204848724f525069d4863e927b0cac5a4432786420c9c54649399a4624de6e080b5199d04ee567813b166d24d605a818e85a31a842d383a7269a21cc6b7806d280a49d422686210cc20b4408949338cde19c466f4931a3a641648bc813f2399199e34e866688ff502423f49218ca649d244ac6a10746140c44a8920860b1afc0814303860a0c0a26ec4dd20f524be03a8dec9257194c93a8569279524a6126802e924f006c6fa835e8ff31a843fc47a58f4a568a492d3ab1ac123c64788d5e9247035479049218ba249fa48fd319014e522404583ec8edf1dbc353491d8f9251441a6491b96ce026c68b49179c7a39d426b8ba91ac238f473a8c2d0b9205543218fb690fb21f488a4793a14646ec8e391af0f26447a48ac8fb088616fa3b7cacb0ede2ad2432c865211d244682390e302ea4592487d51b0196227209dc13b16752436aad86bf11e119d66b08c9f19f639a433a8c2c91e323c473a490b9b5e135471e49099b5e) (ReplayFast.packedGroup 6 0x2542f9830d0aea20cc4778844812b03cc1a685bf04b65622046c4e30ad210e42e8808327da16ac47093630aea4d02034c151001a06e404a88c5065a0c5c0348b1d15f229f45628aaf0ce217b41e38edb0ee64a3c92f88110b4a157c2328b1480d30034254839701860604061800d072e01a42219329241610444734069801a0e5c2af81b9012a231418b832d00d24ca4204808c80d300341cb855f018612a40d384c500d1030e0dc800d012a231418b832d0602069c0d1815101060064037805d061a030c22182cf058e15a42af821b030e056407982790192198c0ea80fa830f10dc90585b303c5030e006830d00ba06e404a88c5062e0cb418081a703460e5c041801901860236180865302a2003400c84290f86157c1c4868f05560b643ea81f70cc61a1c268808d01f725dc07d81870fc230b20c3d5190b4a20248fb86d10d561e6c3078d571906308a07dc6970c0a03ec0c384ed0e2230b20c3cb89181a337c70782431cfa30f207dcc032ae6378204ac1b928f2006443d8151001a157c04a8b1d16362be453e8ac5152e2abc58a86990ce2091c92e83670c9614ac1068771254e0ba423086fa812b003400c833509520e5c07d8095030315d43fd4095801a157c25481a7072e02541d180698aea01a204ac01910f610241c4809502b903ee0068019066a157c19b939910f6069c0d1808303720174186838902ba0254061c0f304f2138c3e480fb10ce4d8a04ac00d0ba2006443d865302a2020c0ad84290f861a3c016824d0ad20e3c26880950b6a176c06c87f723ce030c30a812506ce169463a84ed18fd057673a8c2b1abe24ec2a540d992ee1e6c91b8c948187479c907830f1a76358497b8d2a80d301e441483f1081100ee0c0903902ee403a006c00d06720cf400c81b90952129c01d806912d2036406180fc81b312dc11a82d301b209ac917406990f601a437b818880d325a443d84b703120364201403b894e12a40068019007625bc22c82928077006400684a9094e05444b48069051200ec22180ef087a061c4fe8c2719ea356c2b386b90d420574a4a8e65055a4d2a0c3c1b900320ce425484a7034e1a54149947d00d608f40c388d507ea171499485f7292e0b6c1d2403b803225a419c833d05a6079401d89fd0526207a01dc0190d2a0a4c0ed855d007501a600c8969094e12a40068339051206e443d939900d227f46138cf51ab60a4c5d186d71b5101a600c869505720a4c28881db09a215742dc80691abe32745d3953d1cc101a63608068801b06e4348834b001a0c5c2b3801903120cb44b481590b7621ac0ed82b90d82135c2ae8d61099a1c420c4c56712d205642dd886b05721b0426b80699ac20ee464f400d801a12a40dc86890d1a00643508bfb27da50d42148a01081e169c2d583a708864d84a1d9589248e0e844518968801b06e4348834b062e1a2400c8969001a110c9cc82c7065a01a42b3815903aa18dc1024069a41616ac3ea400d803205444b481b90d220d2c18b8069065a00342b381590b7621ac0ed82b90d82135c2ae87e0801b06e4348834b00d20cb400c815112d212a418b86a108520034151863b055606244fe8e6f1cda309c6ad8da90d1e320c26c87e706c21dcc72e925f0aba1f74732418982ba094421486a10d12076c34a855d0d1e1de42ec946880d300640a8896903721a441a5831700d2159c0ac886b05721b2426b855d07a501a60dc86910696006419a81a301a625a40d383970d121a341bb932909a210fc18c932909a20e8c21486a1109205740ad8151062e1a5415c88d50f8600bc2f185bd0faa077c0fa862909660fec03483f307a639d46af883b193a39843b98775241e0ad43a7835b0f761c5c40383b10c020b040c443d38d8235843f38e6280d301a41f443778d1a1a2421486a11092056c0dc86910696006419a81a301a6069c0a88317072e103ca1d882708b21f0c34787d503be0a8c31483770d0e15741d086eb0d9254c43c94377881e134421f92b106ee0c667368c271932356c18c83b886ef1ba42e292c70572068446a839b07ea22bc3c983d30c0a3f541bb41db8572068440a8d5f1cce076c5d3481f984e356c5d18da9078e091c7224815857206843608d611cd20a2c35c47e7863255ca381ca7d162a096455746f7888650d2302cd3b0dee35822b3cb171c2239bc0f987e688074cec052808b27d90f2e31d87c3140106e619f81b8874338447378cf5184e379412c8e6484f33ed47718fa11e3221e438141b98682052c0dc88348403563464c41b98322067c0cd814b03920cec00c8201072e06e42ba85690c0a157c3c68829002a4a9450488551292246445d84090b520294324824706460aa45fd81d504f2207a0dcc19f033606e42af84090f190806100839328dd080600c833b039206440cf819b0296129c100829b17f6205427181d504ba159c11c83a107da51dc4b791d724720612100c3cb01e6138c0ea91d723be080441183232a610f2e253845900f2194c9f694350b3e16ac1d483a7080621cc2688443087e25bc448939b110a09742b386eb079522167368d5b184e326495983b887970f2c15c4879818222123f7c2b9184d1f9e6ad8e3724ae309a375c93b0d921baa3f0cd610e2355cc731470b89be328237bc4ed1a551bae7378e1109da3792364c2b90d8206846b08e690dd6))) (q (q (ReplayFast.packedGroup 6 0x57673a85bb0cee21acace841d0d5103ee2b2848681f319e469740958c96192464a403b91160252006c03b001a02364808102807700ec07c87af001a057408181f30372003401d808d01f303ec07c803b001a4d5c03b8103037207f434f86592a524a642228439087e110c44381890d8e156c1628b7883fb03ec0ae800d020607ce486891682bb03e401d800d26ae06e40f9815d053215b405484b7088621fc44188c112f5057600681f3037203e401d935717f63c840ae84b7007600349ab80a9037202320f9c339001a00ec07c935717f63c840ae8317020606e407d95b10152060c26888f112e6190c35f955b1bd630b40efc7f31ad9057622188e7288504be332896681f304bc0a8803b001a040c07c86592a52173cad8929909a210fca4b94a902b90626481870682bb240c2a98be71a761ca46a4412f807600340dc808d01f70cc4006810309060cb4aad890d11e233ec64f8c2d0c8619ac17892fd2a2e1dc207cc00d020623c4321815112e6171c26c955b121a3edc61640c3a5d638f2046c299072e47a41a5403b801a040caa780c30cb2023418b86b5018600340468317007619649ab81b9088612dc98680a880770034061808d062e19649ab807703724cec07d84df08864c3407c81ab007503ee9d6930481f3249418f84ca811b0034061865926ae01dc08181b9095e023498480a901f248cc98240f98cb24c241df84d1088612dc437832f01f639bc7088d5b1746326471b8245054e03e207dc6c30bf635842668e3d1b5e2ea44848e9d097902360dc800d018606ac9ab933b02a2196494b94972612023432d9233273203ec48e408da52e0544257865900ee040c21f8443011a4894982408d8d5e4c2419794a903fa03ec046812f1b522e8c987868a825f1b0c2ff8d611752327c12f8e6281f707cc49284cb08be2324a9f8214818739c4006c01901862c6c4b480c3163a2be400684e501f62c1456c8fa30daa203c2af853d162903ee061800d0a062bac0618b1d15f2157c38140c38032030a064c67705524a9a061c0c31cea03ac70b8a0d0312003427281b901f603240ae8ba90656077c061815d175203ec70b800d09ca256c097415d819203ec0618e7501d6385c5068189001a13940dc8d61064605740efc1830ad2398c32481df1c7a3f0c6d741df8952077a0aec4a7019212a40618a0d052a03ec0c4800d02ba0364283415d8ba2129c2819443277e2392064c0fb0186385c0c4800d09ca06e40648ba9025e39bc281895b06c60812097ce751c7a567409740c9831203ec0dc800d0186385c0ae81831cde03ac1b1887f040a140c2668f2b0d120322102c88d081e462c8a6816320c1057604c8e751ac20c8c73784a7141a13941b18daf2786057408082051c7a13349888fa2840b12a407581df8d1219020aec16b0f2209b4453412f883a38f46b084cd24fa384a07dc443018639d40c4800d037235840978daf09c6140c6f5815d0ad203ea0aece6f09c6140c207888d10dd04be0618e751ac20c8c00680991b5e138c09785030ad237ac07dc0fb1cc5056636a88010f3504be0618e751cde16ec2688e17001a13946d784e30a0637ac446839b07861e043c3878b0ffe0da43cd83651cc6157473440d99dca17449f793668187006406c81d50372062427180c3025e057443f412f81b205640dc8189001a141c27180c30106230419a82050ea6129c254843d058e4d2c09780d9001a13940ef85ed0b4a202493891f7015a36cc7be8ce8840b020c32985f3291254ac98c859b0aae1a242af80c906a9030e00680d90a0e056427281b909520a640618ee5106624cc22e4201831e30940f18c96825f19bc3368e0e81b31a840ac8189037212a43298429077e03647a89443074e1a242b4937d26c6114c0978641141225c49f784d910fd03660c48159077e13442b480d91182003428184e5126654642d2880d101247dc36882011abe33e4a168ba6840325dc355879b0c16355c6f08da52aae12ea0aed4b728f103660ac8569001a13440c483bf0a0613940dc82990186157ca8c89330b4a202436880d9065a231206cc0d902b9078e41887e2815b34ec68c80ad1a91077e5f38c170dea4b6c60641a18bbe4c4a0b9c6c1040236a20acc019001a13940b9815903421b046ad41a18646077a0b9c019001a1394281956903c61fbc0d08181040a05ca0d0c5a50cde19c40d08e1082e72034404878723ee26440b78173064639b46f48dad2a6216f490341e3801a140c00c84e503c61fbc10289331ae50816307861b055233546658d6d19f1078e00c81818302356a0efc56703c619bc0ef818083ef1fcc1db41f58daa384a034c06925ed078e3608e1483bf21ac7be82b883b7380426b8e14831306ac00641818d82357a07ec297088600ea07dc5290c9235b461640f38c7218b41e54095a18e40bc0b49126811b418c87f8175231900ee01d87bc80d347e41e3400d80320034034829912de0a2425484a70f42246445d88ed129101a60dc80c300d2023458e8a7d158a2abc04a86710bda1ddc6d940c380320c5c462887a812b04645fd8350811b12a4034800d037251e4046832d018650d404a85f3061a247c0c180fd009220ca061c00d00d2023400c843909c6157c5fd93ed08121a243bc408d837251e400c8335095201a40068397003206e42e8808d286a) (ReplayFast.packedGroup 6 0x16cc250939928f6104c6b5884100de0cd4459827706a64cfc28a42b586460734329853f0946157417781250836183420e82c119263084723879b16da0ad2160c2a90cee0c8c3fb82c1241e0b4e6d98c20855b2f7c68582ad18a61b1412f8d0e855b342c2dd82470eca1b1426b826b1a1d08ee11d82d3055a35d417286c304be35e2172cd3525ee20243378699039a319c3618d790a7e354c20e855d0b5e359a156c2ad016a0aa41f5866f04be37ec6218e5509da4cdc0a88d72855b0aa41f580b50cde0734156853f05bf288464882ab183d0ab633782ad09da37ea169c1cd05a639cc3608d3125ee2024938851d0a7e353a169c32305520fac0e68e730d820b4c97b880923ee14fc47542d38a7e376211dc1cd047634246628cdb09da4bdc404927103fa33bc361853f1a1908ee169823a85274b642b288c5095a0a4a169c25f1ce508ee337823b198a336c5ee8c5109da0aaa11dc23b05a61b0466142d38d8219bc6278cd717b60b1627681e285831fdc94187fd0d2e107426b94d6857310740aa84e703b607f2156c2ad0d8632bc4a681e3187d0ab66598c4305570c6c0f142979bee1b0c6fd42959aea09e63618d7884db37e43628dfc840f394c3628e5680370e9c21484db0036281c9b9939924e906fe2948722824b049433b81bf18d235a41368d54837f19dc191827909ae05540df864b040e08142c38454837f31f465384e70c9206fa13ccc931c8e199c3fe958d1b4509b629485c109ae1aa2135c1cd0a7e33c43608cea84bf19e43a0415999e2337467f84d702b214720dfc1bf0f350946194832318b508ee1918888846b38d467487d1182d085629486dc84271624a6f41a1834234aa0c2c41d09ce3c0c08cc7a924be1fc2040c52d083e4a9a006c081001a031600c808c801b08540408ac5023225bc0628b1b001a084c0c28102823302040628b1b042a215458e832d053205cc18240c581022c7457c8b1b152e2b144bf866f018a0d4411a40c581022c7457c8b1b152e2b144bf80c50cde2fec08c823583c629f2062c08116362b640a88a970c962be442a8b1d001a2b144bf82a70dde2c143e1823514c60cd4122831304264a3c081880325a213441f793c7018908d60408b1b152e192c58e8af915b225fc3778b05158a0a9c2e382150426040c0408b1d15f219bc42a855f162a1794187928f1006204435585a509a2225408c4215810225a2103c64b06521aac35487f70b22536a097c4150a7903e61cf9261269d02b62768f92812b0d941e04081810202546b080f9124a352434c8659025e356ca9494f325323de42688b6918ba0c5c68c80ad0b96026c1ce87a90f0e1cdc1e28be706b217b4121949123ea355c0f286c6825f006431a40f9810202546b084df0cb20064a9495530205020604a80f9020604bc04082151c2e08d42668e3d083a4a641038c9e842b020404a929901f2040c0408215012908d604a95b10101085605a812f0cb253cca9495b12a8a13446748cdf189a055420e87d703b70a9c3238204810302040ed8e17099a38f420e8daf297a1eb49478cfb24ba30b2103c31b054e191c10295bb1b5d081634e8eb283fb055421241f3883a56ea040c0950cb2003426f927506b2000407c8bcf03b628345d4831f19f60aa40f98c9f065e1adc0408ca083e733ec5d484df02060bc42cb92331cc5076e07c819382060606361890481f3006404ac0f9012a064c1918a09030223c40814193aab625240c08102812b03e404a955b1abe040c6b0855f031e179469d866f17ce064c49285a5101249c40564193997e157c0c782591a564ca426885691aae4e243cd40818326020204ac095020623c404a81030d7e190c6168cfb1b664a3c401836325a636ba04ac0f9012a157c7338c2b00ce33e204ac0f9001a02540c2c55f0ad20c0432a945f0cc6194c0fe85c103721f1440481851cd230b43e88cfa830b08140ed81f30a7a061427487d119d107ce612863d1c69076e0f981da840b337c60687d11c1d076e3db87f703b507f66118cf300ce396a0edc5c10c9207f204ac0f90abe025470b8c9f1cd2192c67d8677024a1a746168247040e17a410687730ee20ba492f82df09e9025607c85691266157c34e809519be30347078c7f1c1a36cc123820d0b820f441dc8dc909a24ca40ed4095812a24cc2af8205184632546798e5b048e078c295820d0dfa11841744205812a00342af85c1040a08543fb81d50d5508568f3920f040e061429e8c24840f36cc3f18c4c840b170404a81f30f6e1fdc0fec6ab09a224841ac853883e7479c90792f703422fec0a883c7257e2f620d0cc031b6633520c0c317118221ec14c81738f1a23120aec2a9189903e600680f91ac239d473783231ce233ec6168db30ee6497c3e88e690aba057207cc181034239c400681731c2a33e41e78c2b01f207cc92e887b02a24b6432a8e670c5e096436640f9879e1a8467c82a9126639c43b98771251e497c3ae88110fa21694733893b0a624b6433c85f501f20bac184830705ca03c410386530852157411d845082e706844998e71001a1b041918e1119ea309c1238db30ee64a3c92f8803102205cc2d292d908ca39920f9cc2b1b6633e20dcc6490f6a1b4429c8b6d0d55057667d92d9193e19e40758e171cc614a4329856502ba1a4c350842906122124078835f08a1)) (q (ReplayFast.packedGroup 6 0x157c0c740978cde2f8469484e90b4a20249388fa31a2501a6010832300d2025c60a8dd31c16135c2f7824719ce36cc3b987f3076e365a04bc097064606dc26b815509ce07f491486d510021e6c0ef8db30ad230ca0efc56902b106de1918cf1184236cc3b9855f24be0fe472640979bbe302420e8155012e497466e40978eea1b54add8d8a80d30084191855f06f601a404b8569036e302c5eb84d702aa13ac15492bc836f0c8c83c8d8d036e380a04bc32317fe371c04b8d7f048e17b43f985c7075901a632984a30abe0c8c03481df04d61d042b4862f04762fd460c92f70b8e06e4404426b864608ec5e38bf525ee1cf4ac640698646025c03485c70ad209ac96d8c0084d70c8c12392db19a6375c15486492ae901a63378d81264e2fca010c02109ee07340348c471afa295468882a9266e136c0a885210a3e320c206840b094a1dcc12f925f0fa23a32034c02100d209aa103cbdd016a310a034c207039a13dc99b84db0de6054429085b328f609b40348ce5016a38b2034d2f7101247dc61e8069062e2b245de80b516b901a697b880923ee01a495f8bdc84db4db46fd4021804209ae37985b30b3e081c27b842909b64cdc0e6851f0a42255c25084a5081a51ec3d0825f0d9619fc11f82390ef249ec0fbc2770669061e32f8c6882ff1afc6a140218042081c0bf8c150d7e30420bfc17f1ba6365c1368e2e82ff13dc0e6933709b61bcc0a8851f0a420e6425084a5081a03f435f89c31b26097c0bf8e2281fb1afc6e740218042081c19184f709b603f46228c0917fa190c2e384d90d561ffc92f88d7039a147c29084a1094a103412f87f1187503f627b84db266e0c8c0e6851f0a421284252840d28f605ec27680fd0f921afc9cc82c7059e232c12e818682ff171c191852b02fe524a010c77b04d613dc0e6933709b61bcc2148151292a147c29084a1094a1034a3d81f70fa61e84365825f004208e433f834b08761de419a41f7848e0c8c1888773251e204497b898d03ee09b6321816484d74cdc3798151073209ac1368df31bfa362c29585e90c86171c26c8f8c84db0c8c1e386bf0ee6361c6f885c70a56160a135c4f7039a136c290840d0a3e1294250825f135e244c05a89a284bf158c03c420789ee4cdc26d84a30eda525449541df86464bdc40491f71b662644a7c860f1ada33341b28fbe836f19240b2417f8c1e35b20bdcc09180a02d45ea4165864613640ef4125a41e4afa08ccced0a3a336207cc00d024a03e408c8e2b1c62351c6e98e270b760c8c3628e2f02f6382c0aa839f19ce0aa4a498c14823303e4092800d0232374461c81651c123514ad18e09101249c43af84d5036d0596714817b0559046607c8125001a39cc08c877b0d8238146e68e2109ae13ac097875e82331b046a040f9824a00340b280f91d1a37fc6be852b0bce05fc72c87f10f8a1a7474986f3073237142de91eb048e311a07cc00d024a059407c81190d4e190c6bb8e870a5637e46df81cb9ada310208ccdf91d0e05ec72981190a3903e642b81cb1a6e063c07c8d5502f653ea07cc3650ce614ac2dd869701f1072e2dd88570d2e072c136826b04be14ac339836501f2081a135c1cb09ee073426d851f0a421284a56841284bf1b1474541cb8ef6072c135825e81f3135c07c426b86461fc43e2927123ee07f4169826a81f3147407c94650f51097e19194b11c9a135c0aa92291a0a36cc61d41cb9be60c8c66e8067181105ee27b84db09464864490851b03960afa0b2c12504be05946fb8e851a12096461f416584be0494006817b04f20034092825f02f6059414b82eb0d8605fc72a4165801a049412f817b052e0bac1b284ed039a1b0c0b282b51a190bae3618e8882f705ec69a818f198a09645f7417b8cde1dec51082130d4a05ea109cddd02aa301c66d82a91ae505fe08c81fc82f7392c0bbc1fd0daa203c97b416589ee084c8c3817f02ca05ec0bb91db2296417c87d947b0886148a15ac3650cde4bdc406880928ca47dc94f425f9ce619bc12f82b50d82353c69882e5883a135c15d42b58ef6003212fc125001a1dec360825f064608ec7248ceb04b2306a12fc3231bb208ee26b92da84270e241ba8f5506e610d41ab8522824b0034092823b04be38ac71882b50476097c6a38e0b1c620c8c26b82130fee1e6c2ae8e1e84270554941920f0425097e1728e091c5228841568dd10bd6351467286710b4a20248fb8c9b04be3212172c6c11c0a35046e684d702aa13ac1919229078e303a11dc23b1c5638c400d82b58d8a38ba11dc23b1a8a339405a801b1c590ab63618e2c84771b046a08ce3016a006c3534125824a003200dc67900361bcc21485a729de1de200dc653266e1bcc0ad855d0035049611d81251a2237fc6be8e93188e091c15682b51cb20c5465181fc856b34441548c4714aa13dc26d86f31b8a10dc2cf958117820cb42a142ad847604946be8c471bfe073465b88190fc61dd436a81fd1cb21dec17241fd89ce07f2092c23b055a35dc09286c504be35ea092ccc70d8a35ec0e6853f1aaa10742ae8124855b08ec15682a9056a097c13686ed040e0aa4191933702a24afc3b981f70c861b146208dbf048e041e2e3810683ef0c8c6228dc3048e17bc26c81f6856b08ec15682a9039a0ad413686ed040e0b9627b933709b61bcc28f85210b3e) (q (ReplayFast.packedGroup 6 0x17bc083403f8cca00fc6e68c0f20f2381201fc665007e03f40aa841d09d20e740f983b303b62f2a07ecdd918360b14646403f9b0a31b415c8d9c807b16dc374803d007e03f47d38ce681fb19a407e810718122f4415c8c20820f1a74123810702aa0e7426a83ad0233182c0ac41079bbe324c5cf88e91c8d03f63348d8b1b460ae4639403f9b862efc74088211cad00f6374803f0d86231c6e78d93182200f4703839b0c260eca01fc6e90cde1b0c01ec8c70f46078c5a18bf91862208460e4021807e00f400680211afa2fbc6a291fd1aa613a420e85ed0cde348c918871481f3311c61f86c3188500f60068021007e00f2055c31b063e2d4a01ed1fd015600f41038c46807b00f4123810701fa38c468880f9062903f608380b5126e135407e4107a986396207cc7750daa05542c681068157128c8fe84fd01f2073428f84d101fa0aa408c824701560c543b9877524be1b540b987d11c4905ce1f5810783e63712055c2471cb2392c08388c3041a02ac14394e70e7d04661548c4718260fac60f41078552073427e8e4b0fa21d843e2811523ee06d40a88c8281fb33946888bdd01fa33ba01ece2d1d2a310c01e8e5501fb0554394403f807e041c5f8803f020e003401080fd23fa355426b84fd080a0a6c2f98697039a527c2918b75094212942518d250b92090c3d08d7b073a0c343f683fd0c86158c4c3818f10b24b0c3ff4107807e008400680fd039a108c268840509fa148c2f9949f06460a6c8fe84a30942129422184410f420c3447386090fda0ff41f3859d0b6e158c11f823910b219fc1ae82d90546041c32186ab091e2e4c1608118820f370c72b857911fa0eb201fc021001a03f401f81cd0846134420284fd0a4617cc14d84a3094212943d0830d11ce01e41fe83e70ac608fc1b0818f06961f7418b87c50da21afc3cd8d64807f008407e800d039a108c268840509fa148c2f9949f06460a6c2fc83c923fa128c25084a50882110c48f87a1061a182441b88e70fda0ff42ce85b707ce087c2b1823f047219fc1b8803f06ba0b6416d80d305620a8c437803b0d7a1fcc35f82fb0af21da494e95750efa1d243b9864907ee0a3c2c1839d1c8503f6010800d01fa041c6bb8d0b1c560c8c8fe8e53083a05cc3ba86d52b7636fa0b9cdb31881041e07e800d0042041c5f8800d198e05fc18b832918d2178c0e685bb09fa1b146bd84a302e62314291926505120fcc3ed417f8bc6351c00691fd1aaa107426b8cc70cee25940e685bb09fa34941ce86c51af6194c25180f902e61004291945f031e1f141f9852b0f06489c0dc87630d520d646b4818716e905ce07c817282ef09143dc4107820e30548fe8e0b09ae0c8c2dd82470bc61fcc1d68d96823333c46688b5f083a07d4add4107820e0c8c362811902ee055420e92bf194656ea0bbd1fd1842395c6d980f90ee6562c72641198cee0aa48fe832317fa368c6e182470bc636cc97580f90ee636e492f8464820f16ec5ef82470bc647f467884d706461fcc1d68cd081fb008400686c101fa330c5f58d410cee17b46a091fd1a9e13a42d28809243a347a07ec0fd19c602d43538c0f064636cc3b9925f01f21f4471040fd864647f473984a301f213f40e6851f09a24b6c6758c1b1c9220ac47540f9894619e42fa8d3f29de100204bc6650cde350a034c2470552190c0834021801a03e40108069012e35f46a98d45083a19bc69a82bb09aa348a04bc069001a03e40108097188e38c46ff8e5902aa07f43d6928f24ba344204bc0f9001a288404b8155023203f46e88c131c5a0e7c37d86650f4903f651080fc8233055451080fd1ba22724609839f0df60ecc260831706360c7c36a8c851722203c0e682930f2d03f633781770425025e510800d1c12307c33782df012e530c72a4097812e0c5c18f8b9d039a251204bc66f262e20248fb8247253e33ba034c00d01f20084034809701fa2fc46aa8d471a6e25946bd84d7269e190c3d486d524be20044c38b7502320ca40e68c69198e162c2f881738fa2063a08cc6432616349207ec0fd02fe135c337841d0d7e0aec69940fd8d7e354204bc0210646025c07e84d702aa046460a8dd31c5e0e7c32181591ada365a0acc6190c22186c10284be823310740aa84d7064604649a784e70daa48a4709815902e619a4321820526160aa46684173988a2efca9a81fb054e32d20acc32309ae4d3c36a88010f3605542739229186649740ac4119883a055426b83231bfa19a432181190f36039c3558def170e161c0fd845503b631f208cc41d02aa1fdc94194bd1b1503f604b802101fa13646d140fd9cae190c19180fd0d56171c6d140fd9c16395c32182c119e1025e19180211e0a025c26b815501fa13ac3af86bf24521e9c36a83c71002384c608879b1686107461881fb0ab62f3461b864b054e13d207ec0fd064619bc27486bf1efa301204bc021012e046435f8e068233046435f8c1c823313b43378323262e202493891f71b661afc08c40978d7e376a034c00d01f2008403480971aaa351c69b84d70a3a1b5440081cd02e60c5c195832916ea251463441738f3615a46b4409780d200845f080971a72349c5f1839f09ae24fc65d86712b460aec40486190da21d8c5b282990ad234f468a879b2b1a0c5c0b98c58812f01a4010866f012e0b9465e8be504b2) (ReplayFast.packedGroup 6 0x156c9d0827683bb11e4213847b0cfa0d140d0c8e705d905d62af955481870d3c45985630439002e01e88df001600f427d850109ca030c02bc6592a51002e01e84fb11be002c234846f08860e5c26885050a0213941a5831706ae1a7c2e786ad06622124080803b110e18fc02b81750c060eac0f041758b9e18242f88103057219d4178897319d203d465f41018d3e522403f88ce805b00f427d850111be1394061400b807a141428083570d3e173c005943724965554016802503ba17c41d585b480170d5c0d98355017a06c401e850509f61404272834b02060ae408086bd01a600ec159835d0d0a0bc415d8175001642b2080c103007a0ae432383670b9e134418b8101061e18242ed85f10cea19942d2880d1016202492f875124e247dc11a82bd03421d7c1788cbe861f0cc43568449072a173c34f892f08220c3c089806f0cfa00a4a54857c86bb3c4443c86d28187040c15c88f106ce2434061955a86ab134401e850509f61404272834b062e02641aa83570b9e0cc4a4486090bb617c4081842709e219d44b983590cca169440688090f0e497c93891f7046a06843af93150b962da21abc03d09f61404271435586960d5419880a686ab00f427d834b066a0b94a4f85f1069600f427d831706a7040c1a8c90d0ce909e62138278869f0774a83434d8e0a0a42194c2f102050c966018c1709d630b218dc2cf256d0c6624b80f6840f311c1038bee862b4f8c3aa4313a382450c0b790528547445480b81632211094612888f283eb07d4a5c82a2858f199433882c6861f24bc0518fe0860f45c48a0816121e10bbe85590e120de21e487342a3854645ba175c2eb059e1142175c43f176d022604284510c460222172d33501160bb216fc1452b350b4e826913b02c645a20fdc1fb1e750ace1598ea2859f1884313847a858f19b4680420f841e11da102d08f040a459201ac87f1106227c4bd4033806600d486042c1884e512c942426584ca1554a56417582ea058481242b38566400c0b190b2856705d40b0901a84370e0c1bf917e8427387446e915683f73c7c0b08eee82673fd48368175210d049e0938133058d02e610e821b004a01bc05c40ab815607ec109428fa50a19f4a7e836f00ea3d72143c2b92a8a0a1a12ac28f10ea0acc12a8b4c851f0a3ca9740a1869e0d249f785711bea0e14050802e810f021c16042c7a2e204c409a90ce85773fec15d908c858b1f7c8098175221d088e115878504461f7c86f42c1a92e10c4091815e857705d483842b98206327c62680b518b90ad67928f4302c63ada156d3ff1e810a8e2a790c68537018402f830a852f441c83f8879226d0a3e18d8287864a2da20bed09f02fa447213cd3e3088611ea135c4790716225a11dc1431fc10856873904902d244e2109c3231279081614080b2815707ec0558c6683f70c9418d832916e505f68da8879235505c674982ef1aee3a4c65883b91881029e05393770151059e0b881fb02fa059c80e41fba27a058c8274171a24a45b40b8902c82f352fc0bc817d02ce407a0bcc1fb224d05b60b6820502f2059c85b4205a9b243ca0b6d12722e605b486341fd83fa43cc8b9817520a507f69bf817902fa401a0fdc171205d07d6828948f22dd07ce6de86c31b8101c61b28070830f090c1cf869b030e184c30c91ed2b45061e1cf869b1e060aec3d4861111b105fe110929082e732d43258e94807b05fc01e8021001a07cc006802102fe061c5378d41003205ca0f9d1fd1aaa1a6c1d78b7514de3eeca0e8d771a4a35a418b809b073a14a436e8bf0830f0034010803d02fe29bc1d784fd039a00644a98ba51f76061c0f986c309d2353a0f9c6991a422dc43538c651aa235945f6839d0bbe52420bfc03d004205fc00641df848a532c3999283241e1eaa0edc39d097a0c7c08c417f94de05fa0dbc5cb007d05fe00c817f02aa06dc35381df1c5636fc32c8ba5083a19a40f99309196246940ed41df89fa07341d78ba51f76061c2748d9119022e342778e18836f13f40e681b7075e00642708ba518de3eec29085b707e6077c5c98c872a86387a0efd1a502aa10740ef866903ea07cc26a839d0f52076c3c3880516a907d65be8c732a8636d20efc69d1d022efc6e18529048a07cc1ce809b0dce1ea20dbc0190bbe1b0c1d781b709d2364c5c78fbb097a14a470d41b789fa07340c3c4e1174a148428f84072912129448a8f5d123905fe0bf91fd075e29bc5d28fbb17323904aa18c8c82ff254c7dd8c6f283a175c00c8ba5062e05fc6498b9f1c8e3fb4610417f8d86367c6478b9b09de390a0b9c6c31a85025e1cf839d1a2500f601e8021001a29bc00c8c6f0b3e1bcc0b98d311aee347c6a78d41012e135471c417398de167c379941d062e3eec270956d174a00640b9818702fe13ac2738d46830f35543618d5082ff05cc374817f030e2fc43618bec830f0e7c34d8187036e077c68a8b651a7a524462c41df873e1a6c20e934f0e2a13040b88b61042a346a0dbc7a90e6e1b0c6928c692b062dd20c3cd211aca3194a488b7082ff35545f28d171236352c5b38699073608520b9cd330d8634da0accd87016a3322083d3c925ed03f630c95ba807b008401e800c807f05541ce84d50232521201eca6f09c200645d2941d2ada3eec63783170b3e16dc379803d0d4e00fc6fc8c411b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x459c061810881a3049c35380d101aa032c44e829081ab049c047894b017e1a1484b408f83821c6438d8f2f0e4a02bc047816120f9034606180d112960304342908681a30a443a387430e4e3cbc10980af0d0a4232061d16b0d0a459a049c05b005a00f40da808b89224a1423c85230cfa0d1202dc00b007a237c7384053801639c201ac1c9038a1e72005c035001606440d5805b007a068c02980890079016e01a85cf00b60ce497c405b806a002c0c8834b066200f40d581a300a600642e795b10cb20c64a4b86b1011610fca54805a8117109c23c84f108f6013c1a4867d01160c341fe40538b9e1a7c7ae80ef2732109cad8807508f211ec16d815f0c5a19f404985f306dd00d601a800b034606ac0c8803d00a6022624894d129f9014e7ae80c3080a071a01ac035053202ac005947d0672064401e80530a2207d426888df01120ae408183672ab623c4341848e81130ae41948b5880a700d414c80ab00a6002a01ac00b034606ac0c8803d06960cd42e88089006a32a4a7e80c3a732147c23c84db05b60a3a05cc49b11f1023e86e88dd21ad02262e8808928f6030a026d0c5218e430c8348879214900d6005819106960c5c19a803500a617440d381a3035600f421388df01721a840ad804d0a6219f423d82af25ca110404789750205013601e88df009902e63ad84e3011f219443e81fd122221e442f408b884e0bac18d4053834606ac01e9399062a109c23d867d06a500d6005819106960cd40d181ab007a00d418680db279a17c4026849504d500d699d800b8016014c14c9319007a066c19c81b3035a00d425b8279062a110c310867d08f23de41a280ab13ee0d4a029c00b0682002c14e803d00a613ec0da804b022e1262029c00b053252dc19c803d006a12dc9f181b50a021ebc271400b8016014c19d87ae80a7023c01e800b039a072401785f908ae066c0cb833b0116014c18980b903ae08b405587cd236a451c88e91a320b6090409580e90236095c1a640b9811e022c005833b039a00f40e4802f00a60c4c0cb819b033e071405c817d01561f6443980d08117002c19d819b033e023c01e81cd039200bc0e280d70eb20294116808b017203460f883f081730cec0cb819b033e073401e87550eb621ec8eb9239064902deab88102811f002c0e6803d039200bc2714057842a0bbc14b8169202a3fdc43c9044809b040c018c87b06a100be7b891fb2abe239a005c02f00ae00f40178f6900160d2c19a82530062013405b80c301b6024409093e3296a05b4047839704be087401280a4811f08b42fc851f024e243c0ba80b880630d2c19a85d1007a00bc7b48031011e0344025812127c6060c06d860326ce12440c1875b037a11d4a5d40d1811e0d2c19a8253007a00bc7b4800b0bf2115c048818302f2051c08980e301a2124402940d182ce08ac47a82a3052204ac9958746812350e40da408f80620d2c19a8253007a00bc7b4800b0bf2147c047804b02424f8c0d694b502da049c0c1822b121e09bc06d8091070e1f1c05cc75b056e0ae2048c51f0fd21d6c2a38204811f06d423c8345084e561a018c34b066a00f4017800b062e17e4a4f85f30be200c424a852106a500c6129834b007a00c49f181ad296a05b409381830f22209c115890f04de1f940198ed523023dd410d403188f20b3c7ba9252805f002c1a5803d005e50dc01880d10d3e173c35683310112023c091846b09122502047c1b5011e03541ec87cb01720244012890681a30cd406880b7018612741724031805e002c1a58317007a00c409093e301a2173c1988089291200ec637801902060ae4ad8897305e233a465f8cfb17b206dc5ac408981121822068c04d066a02dc06182e5266a036c205802504be0872061c5d1018502dea4f80898be25552018c1b508f200c434f85cf03ba2d3c291840d012100c60688334805f00bc2e78c6f069600bc19886ad00321a7c0448397007a00c4091846b091210fc08084470c7e50bc07a4031869600bc19886ad0032173c34f80890886002c18b81b52632221c01d88fb0062248c05b83d92a1210fc07ac6c700b7062408140318032173c01e860911ce016c2f88f7102060ae433a82f111ed00be044803d09220d2c19a80890886002c01e88df0062012c09181ad005e138a018c43f092e109c2e88397036a01240d080d50c2e0b9412f8345090218c407f823904ee093401840898112173c63780f482f719143698685050230745f6817b09d6311207ac34b01120cc400c84d100160c5c01e81dd022a4f8c0d681e11b6e522407a41e18d7a00ec159810305721a1417882bb05022f6207ac0190b9e182402d8103057217c433a897303c2305c5f3832501e90786332836703c223dc3b0893483c30d9c10082ab0ec232fa0eec1b508f20f7c23c81b50b9e182402d85f107ca109c7ba8027005613c49b487ca811300f446f803d00160d2c19a80d127c6049c0d681210246012c12985f908ae00bc2718523081a045c10f8427011202f435e803b0522243c3a386452456074e34284848113174499a80270c060ff49be8088805f174412985f9007a3dc41d383a911c2239c017823904de50bc1ca81d30cba02f435e803b056615f411582910a921d1c3a5872f0e4208441ed82810da503462e881b508f207742918ca905ae0d140688025049e) (ReplayFast.packedGroup 6 0x960148017802a002c01e80170a46036ca3d93ef287206d40908472802f50e401294a1004a00f400b800b005636dc013801909c5009e013800a804b009400a800b007a005c01c803b83461d5201cc309036a0cdc09194110142118a012c03d0016005400b9599053600942019351010e00ae19b816a804b480c00a800b2b32100c2714017802a002c9f18f61012100560d5802b007a125401c802b002e005401e85050016006419a84b7033207240124039807a00ac33d8017002a002c9f1907b028a109c00f847d047e1efc1c5869f066a02ac13182b480670cdc25b402b833e00aa016c97d020500ae00b8029805212dc19b800a80530b7c0054017833e00a400c80168053002c00a8027ab3202a200bc027002a00f427d8501066a005a013c0a7002b06ac01e8505001600540cc81c90052009c012c55101f60092013c00b004e0052014c00b007a07240cc8427005219ec24a81af08f900a600580278292566a00ad20303620052012c67b084e504424a81ee802b00f427d850100160cf419b8015002e00f427d8025092a39c2012c00b20f600a4015803d084e051428280250cf611f43df838b06de16742d887f504e9009601e84fb1ce100560058337007a13ec280823f002a005e271816a802b051418580830f7d002e00583410029002e00a803d11be009424880270a46002c01680171ad6223c5d94025804e00b4012803d11be00540058033007a39c42498339244a1602019c8df1ce20ce40d19225006500b60128151007a237c213801500164f8c07793991eba01cc0368027059e11e423d862b0c5a19f40168e710e8a148c28f84d1230655442c785b70baa00e401d80e9007e05cc74a8c451f6e35ea01fce7303e603e46bc803f1ca900ee0b88e7303e603e46ba803f1ca100e64a78c6304a239cc36181f3073a03e473b94851af100b698482a0804f06ac012c03d002a002c0128039005a12442918735002e22b4013402d91be00b201cc8df09f600b67388659261252dc013c339096d009601e88df084e005400593e3004a06d419c808b1ce219647d5930908860a1c0134025802a0ce400a803d11be002c27d8e710cb24c2434f92f90b3600ec2c78fe10cfa040c1438024802f109c1c3838d08ee18843274015802e005419d9225033e065c0cd8191005a07240e281cd001600f432c92f9261216642cf80d70066124c45483ed03fe097412a80570ad500ce2138479069213c2016c03d0016005400b865911be1a7c016833b244a15da016c5310cfa08ea00bc03d002a237c0e68052802b005401e80171d1e00e40198017069600541988019001600f401d828d00b600b40d1804c805b00b435e405b807a002c00a801906960cc4019803b0072005c02d81a3034e115c146847900f600b6016810280b71af443785ff007500e600b834b002a00f4747800b062e0064198809902062414361953f051630b46b08cfb00722ea2026c479070e109c23d84190cfa52b2019c03d0a0a13ec005840f035600f428284fb0a020d2c00a83310032002c08189050d860a2c44684cd2275005e1a580150032002c01e93e3084e00cc0268f5d273201d4039801708f501369f1803d036a022c9f1803d084e0c5c013828d00772414353402788f619f40134033802a0d2c19880a70032002c01e84fb0a0a06ac2078103120a1b0c145888d05a500b6361828a804f040c48280258d8619d200ac34b062e002c01e8457066a094c016805b002a068c0d380b9004a034c01980bd004e00ec23c807b009a070438c871d0e3e1bfc915874904ca088c148803d08f2099405184570e8a4a14a7e82c105b618ac33e83dd0a8203a4aa8848501c60aec08d82f52235013601e84570016016c00a81a3034e00b405c8025006600ec23c807b06960cd41298317017a034c23c8265116e01344af8457250a53f4160867d07920d2499f8537011e03a4242879f0f321cac37f845a811f213405e86a705221a143a18133042e3cbc058407b817a034c03d81c10e321bfc16290a721ca047c170826521b901ee887916701860894132915c807700f4248805a80670054a3d8027807a00b402d84910a4500960d180b91eba4a1403a8073002f19f42bf4015807a237c04981ad27c600f4090811500b600b41a5833504a6002c22b87450922148c0938017002a02f435e803b11f608ac13282b3004a0704141871d050248ac0e982ba804b08ac369817b05020f240594015870e02140938253062e115c133826f04e24cd406d82c9004a01ec00a8d0707920dac10e821f03f63b2c2bb853701a203a401381c10e321c74797922b015e121476f40279dd63ccc0848f3e802f1244093842704a60c5c22b84770c42198c33e8451004e02f435e803b045600cc0748017267e023c0e082830e3a1d9c91582f905f6121415282bb0ec20a0413f82e9031d023e32282d1091612141be879f219609f48ac40338d4e243c3428644804f0e340938253062e09bc99a80db0592009c012807b002a0f241af821d043e14dc06880e90066023c06581c10e321c74797922b015e12148488307021241c2047c08f027e02fc0b0906a8067049c01980d501ea030483490810212421a07ac85301ea4234844837d091503d605780b305021bc410b9163027a4582074c6c50d86081c6be8d110a9a3a3206ad0c522aa)) (q (ReplayFast.packedGroup 6 0x10400385a30b3618240d48e910356008ca4483350366014a011c5ad0b360cb401582768017002c0088007260e02143168633072e00d403f9595291201bcaaf83e1035610ca005c023010a00441cb80070c7614bc298959528521d3411c8ef100162a5a011c007010a0e5caca82390c761d34008807700fe0cd400885a30b5a166c13b84e309fe4efa008c023023a008c28b8007008200ec1a580070046145c021804100a201f4289859b19520f3401985270412102caca8239043e01cc01d80ab0a1651742fc80eb00aa3d7415881a3007a02bc00881ba80ab028c03240518086008c02080070b46102caca8517081a00ac2c580a88087008c28980848047008c00395ad0046168c2cd935b0083001c298852f0aed008e01183410081008e0118523017e0212011c05500460214045804126d6001c31d807f00ea3d7419e82d48047023c028802300aa02cc003800106b214bc2988535010e0104049822f008615dc2fc808b2b2e016406093df04523a92045c0070a6214bc2bb85a3293d008e04280550c7614bc29a8041263a024c16a80070a5e14c403f857700ea022c08980232815024e19e80408117168c2cd952a80b3016405e81c30e3e1df41ff808a80b3000401b8059252a1e541ff8f46804f00040138fe3000a3af2032c6390c5a11ec0478051000200dc29885330352512405393db00221b3c36f86ff1e923c5411b8f2880ab0ce4020c0070b4614bc2cd853101bd00fe190848e800f00fc31686250d260cfc003403f892a128c006401f9f3a3e241408ee0800f00fc020852f0a6a015431d800705aa4c742d68d6315924daa003c00700be007c089804126620154003803f0126054a003c0070952010402a8007072e028202ac33d008300fca3c8006807f00fc08e85310a66001c24a8c610082015401f80c705e6051c0588269012614bc34883971f0608f405d8065076a210c3d040659e963dac3d98fb0808300041bc837f1fad00fe06381a9000e051c34880550b3650cc0328393019614c42d1852f08fe17e42ba88ef0a6214cc003849518c2010406580c303aa015406580c3017201f4053800701261a0400085ab0c7214bc29986251ea2131c1c781a515b22c4c158803f06b602ba063c0550379030e02a8f9d000e12547a580010a6214cc6308fdb06f2011c0018093006e1a447d8813504564a5205cd3ef0032030a032c06500aa032c2988533000e125463080930b4614bc2cd86912866182490693c5240a087c10481bd0172030c1da88d51b51030e2d593b91ea211b205cc001006e3d2c7d881350199015600384430186047402a8337003218ec16c80070186144c05c83930b5a166c25481f7291203649df40c3800e0cdc1cb80c30196358c06780068187168c2cd86090172001c19b85a30b36182490293c500ca034405380c7012614c4299849b0a12318445a820901861f0c0ce40d18b4614bc2cd85311e4608e4304920c818f0ce406340cf812612a442a87a08197128c00340c7866e168c2cd8609014e019405c8337240a001c04985ab0c7214c4299849b0a12318426788b504120674061c001006e3d3c7da8efd0262033205cc09311a62c5a003c0072a6d02c61178208814703b431686390096096c3d88417041d001e04280b90162028c04282cd0172001c049859b0c4a1acc08e827b14c625bcabb40a3800e021405c82cb0146003205cc0b901090226000835915b225bc75a407d80063ce40638ea080cb000c7a380cf1e71001e31686250d26022418483f3012614bc2cd8531072a047411f91351952103436583cd00ca216c03e884b108e210c339800706ca0e6c1e040b1828a02c2019c03300010226316862501121a4a060c001006e1b6494a8ca51e8e3c742d08ea0817f13ec12d40bd9e62088479a4089811202e60598301059a1a0400080370a6214d49f18051011e08c402180b91e923cc40bf8f348173024c3408001006e070c94a871d2456205c7b382211f0d029e053954d044e3d62047c20b011d02ae05582031e91010602380411db102ce000837f07023f8a057c001006e1b6c3b582fb1f1e3ac476a4093815e024c34888df001902c606d93ef08e502be31686550029024e2518093011218b429785310c4a1a4c1ca823f028a44d420694310caa044a049c093012102ae09c81371e79029eaa68f8e81431e846b140938c4a18b440d409180f6148a047cf49025a3bfa021c04500863c02045cf8504423d8a044c00106b218e437c4087a7fe0ab4750816f1e3901ee27d803c80db0c7c0ef4021802a198401c8f790041016e06d8d6e80af140401e4053821e1ec201dc5a30b3600ea026c06300c2565201fc03f1e7a04ac77f403f825204d4783403bab56182201cc015065e0086010810311e225cc282955b121a00b432181651bd500d62388397028100ce1bc83811fb100c695d8391089900ae037807327b1009e7a48f2902c63af2012c75508c60e2c0324017872e00d423c4015802a0cfc00540158016053401e8015004a009c00587550096100400b8f61005350442bd8462804f005c0d1800b002e3d8400a80250a4600f423c8387084e53f404483d70e62448a012c017007a005401d8017034600f400a800b002e3d8419b8479059e040c213888108f60d2433e92250061005e00b803d002a002c01283150065) (q (ReplayFast.packedGroup 6 0x17ac275948d00661ea433e878f253500ce1638033291501fe01e801525ce101444780851af2055403f40858d864d0a03fc39d1af21a9c74485bd0a565214103405b8076007c2688dc51afa005401e80511a22016c6ff807f1d26102c36587a105fa0d2c623832d0bde01cc5e0407f82aa16f42f08c47048e49743b9877503161b5407e405b807a05544478e8d2ac6311a000c00100b501f600087f880ef0004a5d4055800203c201dc01f09a2005401e92d700a200ec02a807708161b2c3d082fd06960c5c19686bf00fa05542bc8311245213ac0ac8b830d7601ca03ecd331a422dc45f08bed09d6171c0c34077802a4b5c7394055802a014496b83f300aa102c36587a105fa0d2c18b832d00ee190c03e808502aa01fa042c5c90b8e2df203fc6ab1f6e1fdc0928bde80fb349404b8b750b8e026c4c39269078501de6bd8dc31bfa31142bc87f30b8e17bc1d64055802a4b5c02a807702aa1b146bb4077802a4b5c02a86430d8a35dc6df8df925960c8c08c81ca80ab35ec6e18dfd0d4e343c19181550b8e0e742f082a902323fac1238c448077005496b850b09a21014739803a80a3048408882ff01ed00ee2138a83007635ec0aa80508077109c54186430d8a36fc74385c7073a00ea028cd7b1b863a2c68783230b8e0e7415494931889011e17e82ff0d95010e35f8b0c8067177c2f28e84803f49dc00f80910a46136c2688043006607b2021cb3b006701543e0401fa4ee007c22484db0122134403b803315c62c3c58084e9083a3e6c36a880f0a46136c587866f2b4613f457940338a46007c04884db089201dc26880330abe139402684fd008e2024368805115ae2b0c54a85c7063a15a4021405180a22b545538ad305c62b72028c39d008e202493884b91f46183430e8ac100a24bc2019c4db089201dc26886c1006501de29184e5009a008a03ac6650ce22ada039c15503b501962e58186809b195418089470c620cb42a282d8803f136c29184fb09a2007c048804d0276134400f8091009a015627284fd00aa1afc0088b0d00b32bfc71c8af080ab2ce45728b1116062bd456886431f860c840c2870080a717242e38a5e809b194c041804d084e19eca08802511bd01362af856909ca013459d8e7715c62c3c5928b01159e10741ce85c309721ea42c18a86809b139427e855f0ad2011418b804d00462b1c029949f0eb2176c41781e52a4e2032029c32714ba0c7452c405195820c74549404d918a251c14f8111106501162b48b850abe011402680430fee479c023404d8ca6157c2b486550c5e011c406880924be06e445e8afb160e2c7c1718ab0808f1e5c29e8aec808b2b945888b270e122c0a021c79b0d56192c54c40418222053a01dc52b188235dc2f48f8c803f024400f87c0806f00fc5364035aa06377a013c6c50d82395a00fc4db09a2007c01380339616148c3708ab5166a13f457e8671005738e4577401f804e1b8426d84d10a46139427e80090d822c3c580841d003d00264128f0516062aec59d8ae516222bd433b839d1f4610743d487a700e22cbc96c855d00122a8a013c6e100790096000814505860bda011cb3b15ca2c0c588894311262a8a00fc6c1161e2c0441e8af2802319943378afe80131c345934007804a237a002c1350509000e32983bc8003000c0008007000a16ac31c818d289a0752003c00500060044000814b000e008cad6839704ba06340008005000e00b40cd801e8007004400380010a32009a000c007002200140de80090056039400080232abe06348ff81d48003001400881bd028e00147a58003000e14bc29895ad0aee008c1cb80331f3a17e4a14825d043e08e47d88f89026a00d4002800106f20dfc7ed8fe5082e027477088791e2d00d60028f89008a3e7400080371daa3f741298ebf2632007a019c0071e6d0026003804d000a0634008802b0a1e03ac2d58639000a131c003852f0b3614c4ad68577195200247a784910069002601580070a4e14c429785770b360044ad68ca9079a08247488239043e1cb4004850f01d616ac31c8005098e000429986250922281c01983bb006a000c00280011fbe3dbc7da8ec306f21ecc9dc8f2c806703ac2d58639000a131c0038033006b288435f88c68067000c0008fdf013e3ed2004c011005601042028001000a0f347ed8379008e3d2c00380372b5a1cb47ce80091f6100ae0088007004f168c297859b0a6256b406f4011800a0412005c4c30ff5001600280070099001600293070022166c97a800a800b0014008862501e6138a011c0072af5002e00a852f1626298c54b95431589001600583410a6214bc00580070b36189400286b3023a15dc008802b053252dc0438088800b002c003811d0a5e00440008359007209a45898005260e0bcc5318ad91d4a07ac1978a96800b002c0088007068e56b401c811d0a5e0d0c055810316260c5c14484d1000200ac58d85c10f361ffc45887372932008c53181e90066098404c8005004e1a147d64033848629f2011c0070a6214bc14c85768017002c011801129fe4c1c29780070a6215dc2d1859b0c12110ca44833b01d601f400385310a5e15dc01d80ab0b46166c30482190066149c10493070a6a565c0538039000200dc46d92951dd1008e0cf80228057004444c40238046001c29785310aee00ec1a540238016) (ReplayFast.packedGroup 6 0xa7c02e4035894647f426d8921057e146a005c00b006901ee005807e803f002c00f40238016008a021c00b008500de00580368067002c019405980160162001c00b000501e6005826280eb002c12f406b80160a4a032c00b09b9018e005830280c3002c3bf405f80161e32007c00b001d0176005883280af002c3bc404f8016162a025c00b0d950126005806a8073002c2554021801601e200ec4870017026401e800b09f60272005c55100420264005803900ea0a344fe400b804239c400e809900ba1964052804f25f2167c35a80490096002c25b844308f20194081400b80be017403080630ff6002c5a84049833e012403a8099002a1984027804b065e0f8c318833f247e110c35a402180ae0734010405780fa1a8c024c0b7010a0262010c0210092017402f806100f5012602b8049013a00f404c4049809201f435f8103091a003202bc057013101260248a0c80f7018c3fd4049813201ec04e803c804302640258049036a01ec01080858aa200f203ec099014200642af8961146a01f4450892d013e2954ab2877324be1faa03ec0a100322584027855f013201740248299014605440aa89e9002a00ec0e6819f005e02142d4807c8147028400c88d10abe28d44b095631259028605180a114a9028e04c9299002902864968961016a292a04fc8d1146a0834496406580ca252204dc33b2839026604c886d0032065204cc87101321b04431409990aa073441c80490136012c0da8151009e3aac4238871107e06540288025013213b4425409d892201d204dc85509f613f427b884b108e2144438809d0136216a04ec83905c621c204dc55f0d7e21a2048c51b0a3e4f1c0484099855219c46b94097802a2a7a01ac50d0069025625a8310812718844ae4091884e09ca047c6070a49022e20693cc804b15a433d80831a7e00941a486e2804b109c329867b09360094440408984b20142043cab916762c0457982591659007e00f8524810b27244688a55135228d412c892c80ff000c28f407580963bd2039c36702ba3172036c4fb00ca040c39c867b0caa01b2032c5050a0213ec032807500e64a6403f40739bd638f473785e100fe2c746d7890b00e60ccc5d4407f802a2c7203ac4fb00ca01d400a9299030101d627d88fe80db005427d8b1c80cb140427d80651c7a39d42728cfb05524bac58e406589f6243202dc03d15a900062f88331244a000202cc6cb09f1000694c869f06620a64a4e856300020762028ca7d14ae016453c882d00a24e445444051839a13ec0284059951219bc539869d26f629c415480b5150a016427b84fd14f629dc20e95a310164a9c27a85291502157453f4059905a07345398a71016a2a14019921680a3126c019851e80770c0401d4047892200f4023400989aa0022023c4e10cb21ac42cf86f30bae16dc35a8fbb14de128c248832f008e29b45938ad12a862a8a023c32f00220c5c35180470d862c2c57e856f159613a40f18a56808f1a643538aff14d22b845918b0d159a2a7c2ef8529083a0e7412282a70c9a187a008c011160619a459c404589fa5682021c67b0caa127c4194037849e24a201ac509000500ce251800280471014206840b01c225b2001c4e10005002603985fd00d9000e0018023006600f40118003003e142c26d800911e500ce26d8b0e805719cc04a40238066007c0118003006a00ac285840d09b6001c021402b805600d600f8023081610140198003002a4b9c023803500764b9c26884db00a220743d085eb06960c5c35f86971b3e33b46a88c1d0b8e0e6c2bc87f30f9d00d601b84db006900ee14c9532806b190c01a8d55184205946d1403789b6395a019c4db0066000c01e8043162100ce26d801f00461014001855f006600f457b8ae9155a2c2412c8a7a806700f458840278d822a72011c0270046007c28580091ce5009e0118003003e142c26d8e530012009a015c00309b62c42011c03d0006136c58586c11621001e46f823f000d000e01980031676007c011840d081600ac37281ec8057101457984d11c9e2c02011c03300062cec00f850b09a2008c00487c080472ccc2ef8ae316021074274866f24623e6a001c033003e142c26880030012008c3e0840511c613ac2f5805b00561afc03a8ab710ee2a7c2d282a90c9614ea015c5eb09d6102c02886cb0f420bf41a5832d0d7e014c46d81871509008e0048ad115760aa459c86430f82102c01180510d961e8417e834b065a00da011cae50b8e2b4455183b91511002696b803a800712c4019801f09a2000c00484050d7e008c0088058804710140ce840b081a1344243927b062e0112004c7c112aa002420086c100562bf2004cd3f0cf2002427486c115f900263608adf15fa2ca40978fa2800712c41f98ae516062b44004840d081610140ce8af500463e8c3d486d50f0e2004913835900062ce4321818501ce2cbc53685f10b15000e3e384870222000a004cb350f822b941ce85c70d3612c4032819d0011019655d8ad1080234fc33c8b2f0bba2a2429582471025016e35f8acc8077237c18a8401005100ce01d801f0a160fcc268805b002a00f402892e7084e24e403f826d09d617ac019840b0d961e8417e834b040e0c5c196808502aa01945b940858bd613aca4687ad0daa4a3c40783c70b4a19946bc4033873a00cc0aa82948067)))) (q (q (ReplayFast.packedGroup 6 0x2644032c60f01cd00360e6800c8017002c5134063801601c202ec00b010d016e005813a80b3002c4e7405780161f02016c00b00590126005804880ab002c478404b8016015a023c00b2ab5010e00588768083002c567403580160cd2017c5950129006657a8b2f06ca2c0a005c01900161384023809b0a49002e039800a801f148428d88e70296003a004c0091675009e27d80348017010c005401980320054005401980124a6400c8192803f1394a3f819c801700dc0048027003229bc361876e8013002400585d318de00da005c65900122b44005801b003e4c24536401faa862c9a005cba5006e002600f801500160cbc3858e3d253239bc32c8d61005e4c240048ba88017002c6b0806d0079002e0058042805f2b9400a8ba51b5d009e00c8103174a0054a0e801914de1a9c7dd84e1174a19649848ae101322ce48fe85df161a0e740454017839a0d040e48017004e1e247388191005d009e0138017839a005c9c7805a802f0cec0e68041006e00541998e71033e005c0fc875880830cec0e6804b00822ea2025c19302061ebc48640418322073419d8037009639c402084cd1212358418f90208097073401b80150682072494c95b50095005e0cb801700f1012e08188f10c8639c4024955b121a00bc5d484cd0eb605dc4c34041a5f6035a015c4a300f500a60038d3e804f4e3c2808315004e47ec0144027885e140403e400780c2000c206840b003900060308001094613440418525081a102c2b480630ca601bc0a2805500ca22fc04940019a7e128c26893510aea00ac025814300f61394012825b0082009c331944706960c5c19a803d0002014400d81e3000e2a92015c4d1288e00aa013c4d1094634fc9a894470c0e016406e814300b9000e0018524803f1384021401b951e007c5508037004e2a4400d8a95154600c454e86bf012e00942af8a8b15260b8c54d401f806e007c013c067153a2a8c36086c3004d019e01b806714de2a82033c40515461a8c35f80970057018402c402780ce2a8200dc01b23fa00da00dc03700362a8400fca8f006229bc54e401b80362a4c013946d012e009401b401b806e2a440138a8f07362a8c27686a30d7e025c03084a30036007c54d83f30055009e0138aa280fb125433d81a308f501c657180311665019e00c80968087196c00a403980720c04010834b00c20724021800c80bf4e3c00640398abe15a49c7832d062e006402f8039004601340038aa515722acc12386510a562abc0198aa7084602b455440078abe017c02680230ad20064003818f04b200dc03f8abe800f36cc3b9928f24be200c40887d125ee2cb458f87570f36001c2688422809b2b4455d8067165d00e69c7803c804301c414f829d00420d0414f829d007201f433080190222013404e40778d3a032202bc05712b101ce289808480d70cb40354071802a0d0414f829d007200da010c4a70952008201cc0390006023a02dc015006d012667c830519f5003e00780490a35015e02b8323063e2ee202bcb6f065635d201bc0c512d2001e006808d0cf6125432a8aaf00e6001c58e800d0a0a2bac2f584e50ce21694405875d011a157c1738b14800f003448081030cf6020c32984270e721d5423180070abe4b5c090857300fa0c3442740318bf200dc01887c0806b124403d4031814200c425181cd000500c605085f90062128c28f851b03a208ca018c037006a028402d807709ca2cec2518653073617842de84f709f62c4458184d31f461ea43c3878f28c20f541ac8365089a112c597945f085a157483d8031164d00d6050803700b60e6c03b80350d82109c33d85f900e213942758b0f00ae1d12038c4a30bc24b5c0488ab9161e01c4910409f839a01ea038c67b09462034404878f24e20f541b0846325aa027c05f85cc806b00dc05086c11602016c01a866f0d320e6c2de80a3165a01c432b40a389462ae45808b0f083a19bc34c92d915421574592870d08cd00d627b85f90069028601b88cc813f1344005934f08c62c0204ec44d08a210a4271405780ae132201bc037283a031201bc6a3006e138404cc01900b60e6c2f08331065e48cc045873b073617842de86c30d3a29b45518b27048a14a4a6992b881172b34534809716461a7412294870ee64de202dc09915e6016c0454035894601ec0e8803481331b0457a407787ea2bd436083f515e601dc045c01915e101de1fa805b8d862bd201bc0c5163500c63248301083a17042698f9b1f861ea418b88b11a7e4e349b84023960600c457e803716021afc57f80230ad22bea011cac100622bf401b8b010a6e1afc57f8af900c200cc01194dd0ca6128c93a93cb003d008e01b8b010d7e2bfc57c807715ce016c0308af709a6128c00f8023062e06fc028407780c2101402cc4a3003d00de5378af8806300c400c86c1160100c63618afe80032c0c04c85d1053232a457a8b030002156c2f8805916762c9c0e7864915ca013c55180311622206498540318d422c0c2e8829919520ac421484db0132156c2f8856100b2022c252807729ba0db4018937d021a024c01b855905ba54e204cca6f16761a5c2e8829919522bd4597852b0bce1fc457287c50b8e0e6c8f58ad1048e0142048c4db09e629d4a4a8090810b145c001406f889e10ac22640598ac217c403a806f00b101fe019842280fb) (ReplayFast.packedGroup 4 0x2aec536800b039a0aa400485c9048a1a7494e803f0ee61dd426886d508462bd400f84f70de6148428f83990726103425294e500ea2cba00fc0091622007c0124039800e008455d82a914da09140058009006e4a743ba86d50946073403d84e509ee2c44012cfa315c9008601b8007004a010401080390d822bbc533804b048a00d455a40398042018a01ac1e7253d008603080210006102c206801d069600d401c805080830094337805711c617ac276805b0d7e014c57080410736001c53482450d3a5314a7285291656156c5914041901a4c5c028401380261c3c0ab4025804a0104202800300b5010602b802f89fa128c04f4025805e0142001c02500c21a24001402f8d821afc00391fd005e01140208a6900c201fa022c40509a20112020c5c9064217b435f83b90fe6006c01c8b0d00ce2b82017c5ed000e091c337869d14ce012c58585c909d24c5c40491f70da2548c4c8802f00c900a633c8025806e128c014400795a201bc0368abf000e2a9401280230cf202240c74007806e01bc0368abd00622b2c02084a3000d01060378d3f006d0096020803700de00943898aca80db00dc03784a3006e01bc0368ad10082000c030810a80db00dc568840500da2b2a037cacd00821afc568406d8d820102033c2450b92062c26987730ffe)) (q (ReplayFast.packedGroup 3 0x4c004800b04a6115c0038033003e0a640148585000215a4001803b00324d4c8c291b9170a102c206801b0772007400291c4803f004c59a802100622b92009c01f00ae00dc0178012804313f40154013803e19bc003869d0042006c15380630d824bcc3258ab510ba2184577803525ee164c1258249020e202c03b808108421074009402180a2002c00f8057006e115c0e6806b00ba1b0455a8aef04b22ca200fc00b000e0a6401b8585039a0144123801f00b6238c35f8ab7006a09640218b2b0be2013a00fc00b0532161422b8007005200042b4803b00ba006c5c283b88017008400480391672190c01b8057000e) (q (ReplayFast.packedGroup 2 0x601180030002015a001c0130012000459c864308ae00440058007053200dc2c28af500a2000c588841d073e2aec57a85ef048e002434e82a9000a156c5938b852add001657a85ef165e006445c400380a200dc0058013039a13dc26d84c9001e147c2d3840b081a1294027807500b20132000c037039a) (ReplayFast.packedGroup 1 0x10012001c001805f0009002600b800c800f009c01e4005805a01240818055008e25cc191806880070054000c0030002009c01b4003802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32714 : (runProg 6 (evenMask 217) (s32714,get4 s32714 0) p32714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6629 := (m.poolC false [34, 39] [48] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h79 h95 h96 h102 h106 h116
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32714 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,Z6733,(R u1 Z5 1)⟩,⟨Z914,(R Z4663 u48 48),Z914,Z914⟩,⟨Z2061,(R Z5260 u87 87),Z2061,Z2061⟩,⟨(R Z2882 u52 52),(R Z5789 u48 48),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4136 u93 93),Z6932,(R u1 Z186 1)⟩,⟨Z1135,(R (R Z4779 u78 78) u87 87),Z1135,Z1135⟩,⟨Z2241,Z5386,Z2241,Z2241⟩,⟨Z3052,(R Z5861 u127 127),Z3052,Z3052⟩⟩,⟨⟨Z440,Z4305,Z7164,Z440⟩,⟨(R u96 Z1433 96),(R Z4874 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u79 Z2440 79),(R Z5500 u91 91),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3424,Z6182,Z3424,Z3424⟩⟩,⟨⟨Z669,(R Z4502 u102 102),Z7468,Z669⟩,⟨(R u4 Z1833 4),Z5142,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2718 116),(R Z5655 u102 102),(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3671,Z6422,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3962,Z6769,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z4688,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2099 57),(R (R Z5291 u87 87) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2930 121),Z5807,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z257,Z4184,Z6998,Z257⟩,⟨(R Z1231 u87 87),(R Z4797 u78 78),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u106 Z2279 106),Z5404,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z5970,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4349 u91 91),Z7287,(R u79 Z526 79)⟩,⟨Z1509,(R Z4890 u78 78),Z1509,Z1509⟩,⟨(R Z2504 u128 128),(R (R Z5529 u93 93) u102 102),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3473,Z6253,Z3473,Z3473⟩⟩,⟨⟨(R u79 Z742 79),Z4542,Z7525,(R u79 Z742 79)⟩,⟨(R u117 Z1909 117),(R Z5172 u48 48),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R Z5685 u102 102),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3732,Z6482,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4001 u78 78) u102 102),Z6803,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4716,Z1023,Z1023⟩,⟨(R u106 Z2174 106),(R (R Z5309 u87 87) u127 127),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2946,Z5824,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z340 4),(R Z4233 u87 87),Z7068,(R u4 Z340 4)⟩,⟨Z1313,(R (R Z4817 u78 78) u93 93),Z1313,Z1313⟩,⟨Z2321,(R (R Z5425 u91 91) u93 93),Z2321,Z2321⟩,⟨(R u64 Z3266 64),Z6016,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4389 u93 93),Z7348,(R u68 Z581 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5067 u87 87),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u116 Z2598 116),(R Z5555 u93 93),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3540,Z6310,Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4610,Z7693,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1947,(R Z5192 u127 127),Z1947,Z1947⟩,⟨(R u53 Z2758 53),(R Z5705 u102 102),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3783,Z6550,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4035 u78 78),Z6870,(R u68 Z162 68)⟩,⟨Z1100,(R Z4760 u78 78),Z1100,Z1100⟩,⟨Z2202,(R Z5335 u93 93),Z2202,Z2202⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z5841 u48 48),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4265 u102 102),Z7097,(R u68 Z379 68)⟩,⟨Z1349,(R (R Z4846 u78 78) u102 102),Z1349,Z1349⟩,⟨(R u106 Z2386 106),(R Z5476 u91 91),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3357,Z6086,Z3357,Z3357⟩⟩,⟨⟨Z653,(R Z4416 u93 93),Z7416,Z653⟩,⟨Z1765,(R (R Z5103 u93 93) u102 102),Z1765,Z1765⟩,⟨(R u116 Z2698 116),(R (R (R Z5571 u48 48) u93 93) u127 127),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3579,Z6372,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z854 65),Z4637,Z7843,(R u65 Z854 65)⟩,⟨Z2012,(R (R Z5224 u87 87) u93 93),Z2012,Z2012⟩,⟨(R u53 Z2809 53),(R Z5732 u48 48),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3832,Z6644,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,Z6738,(R u1 Z11 1)⟩,⟨Z922,(R Z4668 u48 48),Z922,Z922⟩,⟨Z2066,(R (R Z5267 u87 87) u127 127),Z2066,Z2066⟩,⟨(R Z2909 u128 128),Z5794,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z4157,Z6939,(R u65 Z207 65)⟩,⟨Z1182,(R (R (R Z4783 u78 78) u87 87) u127 127),Z1182,Z1182⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z5390 u48 48),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u116 Z3086 116),Z5866,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4310 u127 127),Z7184,(R Z464 u42 42)⟩,⟨(R u96 Z1439 96),(R Z4878 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2481,(R Z5504 u91 91),Z2481,Z2481⟩,⟨Z3430,Z6194,Z3430,Z3430⟩⟩,⟨⟨Z676,(R (R Z4509 u102 102) u127 127),Z7474,Z676⟩,⟨(R u68 Z1853 68),(R Z5158 u48 48),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z5661 u102 102),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,Z6434,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3978 u78 78),Z6776,(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4693,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5295 u48 48) u87 87),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2934 121),Z5812,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4196 u87 87) u91 91),Z7042,(R (R Z280 u78 78) u102 102)⟩,⟨(R u57 Z1248 57),(R (R Z4802 u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2284 106),Z5410,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 Z3174 64),Z5978,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4361 u91 91),Z7297,(R u4 Z551 4)⟩,⟨Z1519,(R Z4894 u78 78),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5534 u93 93),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,Z6274,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z746 79),Z4548,Z7578,(R u79 Z746 79)⟩,⟨(R u117 Z1917 117),(R (R Z5177 u48 48) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),(R (R Z5689 u48 48) u102 102),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3738,Z6502,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4013 u78 78),Z6819,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),Z4722,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z2180 106),(R (R Z5313 u91 91) u93 93),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2951 57),Z5828,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4242 u87 87),Z7072,(R u4 Z347 4)⟩,⟨Z1325,(R (R Z4821 u78 78) u93 93),Z1325,Z1325⟩,⟨Z2344,(R (R Z5443 u91 91) u102 102),Z2344,Z2344⟩,⟨(R u64 (R Z3286 u32 32) 64),Z6042,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4396 u48 48) u93 93),Z7359,(R u68 Z589 68)⟩,⟨(R u96 Z1649 96),(R Z5074 u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2613,(R (R Z5559 u48 48) u93 93),Z2613,Z2613⟩,⟨Z3548,Z6330,Z3548,Z3548⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4616,Z7727,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1977,(R (R Z5201 u48 48) u87 87),Z1977,Z1977⟩,⟨(R u53 Z2762 53),(R Z5718 u48 48),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3789,Z6556,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4040 u78 78),Z6886,(R u68 Z166 68)⟩,⟨Z1113,(R Z4765 u78 78),Z1113,Z1113⟩,⟨Z2216,(R (R Z5339 u93 93) u127 127),Z2216,Z2216⟩,⟨(R u57 Z3002 57),(R (R Z5846 u48 48) u127 127),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4281,Z7112,(R u1 Z398 1)⟩,⟨(R Z1367 u31 31),(R Z4851 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2413,(R (R Z5481 u48 48) u91 91),Z2413,Z2413⟩,⟨Z3376,Z6110,Z3376,Z3376⟩⟩,⟨⟨Z657,(R Z4478 u102 102),Z7428,Z657⟩,⟨Z1803,(R (R Z5108 u48 48) u93 93),Z1803,Z1803⟩,⟨(R u116 Z2703 116),(R (R Z5576 u93 93) u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3585,Z6384,Z3585,Z3585⟩⟩,⟨⟨Z877,Z4644,Z877,Z877⟩,⟨Z2025,(R (R Z5229 u87 87) u93 93),Z2025,Z2025⟩,⟨(R u53 Z2819 53),(R Z5736 u48 48),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3839,Z6678,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,Z6749,(R u1 Z15 1)⟩,⟨Z940,Z4674,Z940,Z940⟩,⟨(R Z2078 u102 102),(R Z5282 u87 87),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2920 57),(R Z5798 u48 48),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4165,Z6954,(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R Z4788 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2269 106),Z5395,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u116 Z3098 116),(R Z5870 u127 127),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4325 u91 91),Z7191,(R u106 Z482 106)⟩,⟨(R Z1471 u31 31),(R (R Z4882 u78 78) u127 127),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2487,(R (R Z5508 u91 91) u127 127),Z2487,Z2487⟩,⟨Z3451,Z6208,Z3451,Z3451⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),Z4520,Z7491,(R u95 (R u79 Z734 79) 95)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5163,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2731 53),(R Z5676 u102 102),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3686,Z6454,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3986 u78 78),Z6783,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z4701,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2123 121),(R Z5300 u87 87),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R Z5816 u127 127),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z304,(R Z4212 u87 87),Z7053,Z304⟩,⟨Z1288,(R (R Z4807 u78 78) u91 91),Z1288,Z1288⟩,⟨Z2295,(R Z5414 u127 127),Z2295,Z2295⟩,⟨(R Z3205 u128 128),Z5986,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4366 u91 91) u127 127),Z7304,(R u4 Z560 4)⟩,⟨(R u96 Z1541 96),(R Z4898 u78 78),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5538 u93 93),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3503,Z6294,Z3503,Z3503⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),Z4589,Z7627,(R u95 (R u79 Z750 79) 95)⟩,⟨Z1931,(R Z5182 u127 127),Z1931,Z1931⟩,⟨(R u117 Z2750 117),(R Z5694 u102 102),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3754,Z6518,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4020 u78 78),Z6829,(R u4 Z152 4)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4729 u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u106 Z2186 106),(R Z5325 u91 91),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2974 121),Z5833,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4248 u87 87),Z7078,(R u68 Z361 68)⟩,⟨Z1334,(R (R (R Z4825 u78 78) u93 93) u127 127),Z1334,Z1334⟩,⟨Z2348,(R (R (R Z5453 u91 91) u102 102) u127 127),Z2348,Z2348⟩,⟨Z3331,Z6054,Z3331,Z3331⟩⟩,⟨⟨Z599,(R Z4402 u93 93),Z7392,Z599⟩,⟨(R u65 Z1692 65),Z5085,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2645 116),(R Z5563 u93 93),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3566,Z6340,Z3566,Z3566⟩⟩,⟨⟨(R u96 Z804 96),(R Z4621 u48 48),Z7756,(R u96 Z804 96)⟩,⟨Z1990,(R (R Z5207 u87 87) u127 127),Z1990,Z1990⟩,⟨(R u117 Z2783 117),Z5723,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3803,Z6614,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4048 u78 78) u127 127),Z6896,(R u68 Z170 68)⟩,⟨Z1122,(R (R (R Z4769 u78 78) u87 87) u91 91),Z1122,Z1122⟩,⟨Z2222,(R Z5361 u102 102),Z2222,Z2222⟩,⟨(R u57 Z3012 57),(R Z5850 u48 48),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4289,Z7123,(R u65 Z421 65)⟩,⟨Z1398,(R Z4856 u78 78),Z1398,Z1398⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z5487 u91 91) u127 127),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3385,Z6126,Z3385,Z3385⟩⟩,⟨⟨Z661,(R (R Z4488 u48 48) u102 102),Z7439,Z661⟩,⟨Z1815,(R Z5112 u93 93),Z1815,Z1815⟩,⟨(R u116 Z2707 116),(R (R Z5580 u93 93) u127 127),(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3593,Z6392,Z3593,Z3593⟩⟩,⟨⟨Z888,(R Z4650 u48 48),Z888,Z888⟩,⟨Z2029,(R (R (R Z5234 u87 87) u93 93) u127 127),Z2029,Z2029⟩,⟨(R u117 Z2833 117),Z5744,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3861,Z6716,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3891,Z6764,(R u65 Z22 65)⟩,⟨(R Z967 u91 91),Z4681,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2082 u102 102),(R Z5286 u87 87),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2926 57),Z5803,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z228,Z4174,Z6976,Z228⟩,⟨(R u96 Z1223 96),(R Z4793 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2273,(R Z5399 u48 48),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3116 53) 57),Z5954,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4344 u48 48) u91 91),Z7216,(R Z514 u15 15)⟩,⟨Z1505,(R (R Z4886 u48 48) u78 78),Z1505,Z1505⟩,⟨Z2498,(R (R (R Z5525 u48 48) u93 93) u102 102),Z2498,Z2498⟩,⟨Z3469,Z6222,Z3469,Z3469⟩⟩,⟨⟨(R u79 Z738 79),Z4529,Z7508,(R u79 Z738 79)⟩,⟨Z1871,Z5168,Z1871,Z1871⟩,⟨(R u117 Z2737 117),(R (R Z5680 u48 48) u102 102),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3725,Z6470,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3992 u78 78) u91 91),Z6790,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z4706 u127 127),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u106 Z2163 106),(R Z5305 u87 87),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2942 121),(R Z5820 u48 48),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4226 u48 48) u87 87),Z7058,(R Z330 u87 87)⟩,⟨Z1305,(R (R Z4811 u78 78) u91 91),Z1305,Z1305⟩,⟨Z2316,(R (R (R Z5419 u91 91) u93 93) u102 102),Z2316,Z2316⟩,⟨Z3209,Z5998,Z3209,Z3209⟩⟩,⟨⟨(R u4 Z566 4),(R Z4377 u93 93),Z7333,(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4902 u78 78) u127 127),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R Z2581 u52 52),(R Z5551 u93 93),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3533,Z6302,Z3533,Z3533⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4598,Z7669,(R (R Z779 u15 15) u32 32)⟩,⟨Z1939,Z5188,Z1939,Z1939⟩,⟨(R u53 Z2754 53),(R (R Z5701 u102 102) u127 127),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,Z6538,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4029 u78 78),Z6843,(R u4 Z158 4)⟩,⟨Z1090,(R Z4752 u78 78),Z1090,Z1090⟩,⟨Z2193,(R Z5331 u93 93),Z2193,Z2193⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z5837 u127 127),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4254 u91 91),Z7087,(R u68 Z372 68)⟩,⟨Z1338,(R (R (R Z4842 u48 48) u78 78) u102 102),Z1338,Z1338⟩,⟨Z2368,(R Z5461 u91 91),Z2368,Z2368⟩,⟨Z3351,Z6074,Z3351,Z3351⟩⟩,⟨⟨(R Z625 u15 15),(R Z4409 u93 93),Z7404,(R Z625 u15 15)⟩,⟨Z1712,(R (R Z5095 u48 48) u91 91),Z1712,Z1712⟩,⟨Z2665,(R (R Z5567 u48 48) u93 93),Z2665,Z2665⟩,⟨Z3572,Z6358,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),Z4628,Z7820,(R u65 Z843 65)⟩,⟨Z2007,(R (R (R Z5215 u48 48) u87 87) u91 91),Z2007,Z2007⟩,⟨(R Z2805 u102 102),Z5728,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3823,Z6634,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4128,Z6913,(R u68 Z174 68)⟩,⟨Z1126,(R (R Z4775 u78 78) u87 87),Z1126,Z1126⟩,⟨Z2237,Z5370,Z2237,Z2237⟩,⟨(R u121 Z3027 121),(R Z5856 u127 127),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4294,Z7134,(R u65 Z428 65)⟩,⟨(R Z1419 u32 32),(R (R Z4869 u48 48) u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2432,(R (R Z5492 u48 48) u91 91),Z2432,Z2432⟩,⟨Z3413,Z6146,Z3413,Z3413⟩⟩,⟨⟨Z665,(R Z4494 u102 102),Z7448,Z665⟩,⟨(R u4 Z1822 4),(R Z5134 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2714 116),(R Z5584 u93 93),(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3613,Z6408,Z3613,Z3613⟩⟩,⟨⟨Z901,(R Z4656 u48 48),Z901,Z901⟩,⟨(R Z2052 u48 48),(R (R Z5255 u87 87) u102 102),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2859,(R Z5749 u127 127),Z2859,Z2859⟩,⟨Z3874,Z6725,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,Z6735,(R u1 Z6 1)⟩,⟨Z915,(R Z4665 u48 48),Z915,Z915⟩,⟨Z2062,(R (R Z5261 u48 48) u87 87),Z2062,Z2062⟩,⟨(R u116 Z2891 116),Z5790,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4141 u102 102),Z6933,(R u1 Z188 1)⟩,⟨Z1139,(R (R Z4780 u78 78) u87 87),Z1139,Z1139⟩,⟨Z2242,Z5387,Z2242,Z2242⟩,⟨(R u64 Z3065 64),(R Z5862 u127 127),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z452,Z4306,Z7167,Z452⟩,⟨Z1435,(R (R Z4875 u78 78) u127 127),Z1435,Z1435⟩,⟨(R u79 Z2442 79),(R Z5501 u91 91),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3425,Z6184,Z3425,Z3425⟩⟩,⟨⟨Z670,(R Z4505 u102 102),Z7469,Z670⟩,⟨(R u4 Z1836 4),Z5145,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R (R Z5656 u48 48) u102 102),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3672,Z6424,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3966,Z6773,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4689 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2100 57),(R (R Z5292 u48 48) u87 87),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),Z5808,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4186 u127 127),Z7024,(R Z275 u78 78)⟩,⟨Z1235,(R (R Z4798 u78 78) u127 127),Z1235,Z1235⟩,⟨(R u106 Z2280 106),Z5405,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3158,Z5972,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z532 79),(R Z4350 u91 91),Z7294,(R u79 Z532 79)⟩,⟨Z1510,(R Z4891 u78 78),Z1510,Z1510⟩,⟨(R Z2505 u128 128),(R (R Z5530 u93 93) u102 102),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3488,Z6254,Z3488,Z3488⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),Z4544,Z7527,(R u95 (R u79 Z743 79) 95)⟩,⟨(R u117 Z1911 117),(R Z5174 u48 48),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),(R (R Z5686 u102 102) u127 127),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,Z6484,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4004 u78 78) u102 102),Z6806,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4717 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2175 106),(R Z5310 u87 87),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2947 57),Z5825,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4234 u87 87),Z7069,(R u4 Z341 4)⟩,⟨Z1317,(R (R Z4818 u78 78) u93 93),Z1317,Z1317⟩,⟨Z2325,(R (R Z5427 u91 91) u93 93),Z2325,Z2325⟩,⟨(R u64 Z3269 64),Z6018,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4390 u93 93),Z7349,(R u68 Z583 68)⟩,⟨(R u96 Z1643 96),(R Z5070 u87 87),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2601 116),(R Z5556 u93 93),(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3545,Z6312,Z3545,Z3545⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4612,Z7694,(R (R Z784 u32 32) u48 48)⟩,⟨Z1948,(R (R Z5193 u87 87) u91 91),Z1948,Z1948⟩,⟨(R u53 Z2759 53),(R (R Z5706 u102 102) u127 127),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3784,Z6552,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4036 u78 78),Z6871,(R u68 Z163 68)⟩,⟨Z1101,(R (R Z4761 u48 48) u78 78),Z1101,Z1101⟩,⟨Z2204,(R Z5336 u93 93),Z2204,Z2204⟩,⟨Z2999,(R (R Z5842 u48 48) u127 127),Z2999,Z2999⟩⟩,⟨⟨Z387,(R Z4266 u102 102),Z7103,Z387⟩,⟨Z1355,(R (R Z4847 u78 78) u102 102),Z1355,Z1355⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5477 u91 91),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3359,Z6090,Z3359,Z3359⟩⟩,⟨⟨Z654,(R (R Z4418 u93 93) u127 127),Z7418,Z654⟩,⟨Z1773,(R Z5104 u93 93),Z1773,Z1773⟩,⟨(R u116 Z2699 116),(R Z5572 u93 93),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3581,Z6378,Z3581,Z3581⟩⟩,⟨⟨Z859,Z4638,Z859,Z859⟩,⟨Z2013,(R (R Z5226 u87 87) u93 93),Z2013,Z2013⟩,⟨(R u53 Z2810 53),(R Z5733 u48 48),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3833,Z6654,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,Z6742,(R u1 Z12 1)⟩,⟨Z926,(R (R Z4670 u48 48) u127 127),Z926,Z926⟩,⟨Z2073,(R Z5277 u87 87),Z2073,Z2073⟩,⟨(R u57 Z2916 57),(R Z5795 u127 127),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4161 u48 48),Z6940,(R u65 Z208 65)⟩,⟨Z1186,(R (R Z4784 u78 78) u91 91),Z1186,Z1186⟩,⟨(R Z2266 u42 42),Z5391,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u116 Z3087 116),(R Z5867 u127 127),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4314 u91 91) u93 93),Z7188,(R Z466 u42 42)⟩,⟨(R Z1444 u91 91),(R Z4879 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2482,(R (R Z5505 u91 91) u127 127),Z2482,Z2482⟩,⟨Z3441,Z6196,Z3441,Z3441⟩⟩,⟨⟨Z677,(R (R Z4510 u102 102) u127 127),Z7475,Z677⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5159,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2726 53),(R (R Z5662 u102 102) u127 127),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3680,Z6438,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3982 u78 78) u87 87),Z6780,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z4694,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5296 u48 48) u87 87),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2935 121),(R Z5813 u127 127),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z281,(R (R Z4198 u87 87) u93 93),Z7043,Z281⟩,⟨(R u121 Z1270 121),(R (R Z4804 u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2285,(R Z5411 u127 127),Z2285,Z2285⟩,⟨Z3183,Z5980,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z554 4),(R Z4362 u91 91),Z7301,(R u4 Z554 4)⟩,⟨Z1520,(R Z4895 u78 78),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5535 u48 48) u93 93),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,Z6280,Z3495,Z3495⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R Z4549 u127 127),Z7593,(R u95 (R u79 Z747 79) 95)⟩,⟨(R Z1919 u102 102),Z5179,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2747 117),(R (R Z5690 u48 48) u102 102),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3739,Z6508,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4016 u78 78),Z6821,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),Z4724,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2183 106),(R Z5319 u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2953 57),Z5830,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4244 u87 87),Z7075,(R u4 Z351 4)⟩,⟨Z1326,(R (R Z4822 u78 78) u93 93),Z1326,Z1326⟩,⟨Z2345,(R (R (R Z5447 u48 48) u91 91) u102 102),Z2345,Z2345⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),Z6044,(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4397 u93 93),Z7380,(R u68 Z590 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5080,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2634 u52 52),(R Z5560 u93 93),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3550,Z6334,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z793 79),(R Z4617 u127 127),Z7750,(R u79 Z793 79)⟩,⟨Z1982,(R Z5204 u87 87),Z1982,Z1982⟩,⟨(R u53 Z2763 53),Z5719,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3791,Z6602,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4042 u78 78),Z6889,(R u68 Z167 68)⟩,⟨Z1114,(R Z4766 u78 78),Z1114,Z1114⟩,⟨Z2219,(R (R Z5356 u48 48) u102 102),Z2219,Z2219⟩,⟨(R u57 Z3003 57),(R Z5847 u48 48),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4282,Z7114,(R u1 Z402 1)⟩,⟨Z1394,(R (R Z4852 u48 48) u78 78),Z1394,Z1394⟩,⟨Z2415,(R Z5484 u91 91),Z2415,Z2415⟩,⟨Z3380,Z6112,Z3380,Z3380⟩⟩,⟨⟨Z658,(R Z4481 u102 102),Z7429,Z658⟩,⟨Z1808,(R Z5109 u93 93),Z1808,Z1808⟩,⟨(R u116 Z2704 116),(R Z5577 u93 93),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3586,Z6386,Z3586,Z3586⟩⟩,⟨⟨Z882,(R Z4645 u127 127),Z882,Z882⟩,⟨Z2026,(R (R Z5231 u87 87) u93 93),Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R (R Z5737 u48 48) u127 127),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3841,Z6690,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3887,Z6752,(R u1 Z18 1)⟩,⟨Z941,Z4676,Z941,Z941⟩,⟨(R Z2079 u102 102),(R Z5283 u87 87),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2921 57),(R Z5799 u48 48),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4166,Z6964,(R u65 Z218 65)⟩,⟨(R u96 Z1219 96),(R Z4790 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2270 106),(R Z5396 u127 127),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3101 u128 128),(R Z5871 u127 127),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4328 u91 91),Z7197,(R Z487 u78 78)⟩,⟨Z1472,(R (R Z4883 u48 48) u78 78),Z1472,Z1472⟩,⟨Z2491,(R (R Z5521 u93 93) u102 102),Z2491,Z2491⟩,⟨Z3454,Z6210,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z735 79),Z4521,Z7494,(R u79 Z735 79)⟩,⟨(R u68 Z1862 68),(R Z5164 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R Z5677 u102 102),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3692,Z6456,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3987 u78 78),Z6787,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4702,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u121 Z2125 121),(R (R Z5302 u87 87) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),(R Z5817 u48 48),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4218 u87 87),Z7055,(R Z306 u15 15)⟩,⟨Z1299,(R (R Z4808 u78 78) u91 91),Z1299,Z1299⟩,⟨Z2299,Z5415,Z2299,Z2299⟩,⟨(R Z3206 u128 128),Z5989,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4368 u91 91) u127 127),Z7317,(R u4 Z561 4)⟩,⟨Z1544,(R Z4899 u78 78),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5539 u93 93),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3527,Z6296,Z3527,Z3527⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),Z4592,Z7639,(R u95 (R u79 Z751 79) 95)⟩,⟨Z1933,Z5185,Z1933,Z1933⟩,⟨(R u117 Z2751 117),(R Z5696 u102 102),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,Z6521,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4021 u48 48) u78 78),Z6835,(R u4 Z153 4)⟩,⟨Z1076,(R Z4730 u127 127),Z1076,Z1076⟩,⟨(R u106 Z2187 106),(R (R Z5326 u91 91) u127 127),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z5834 u127 127),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4249 u87 87) u127 127),Z7079,(R u68 Z366 68)⟩,⟨Z1335,(R (R Z4838 u78 78) u102 102),Z1335,Z1335⟩,⟨Z2356,(R Z5456 u91 91),Z2356,Z2356⟩,⟨Z3335,Z6062,Z3335,Z3335⟩⟩,⟨⟨Z606,(R Z4404 u93 93),Z7398,Z606⟩,⟨(R u65 Z1698 65),Z5086,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2648 116),(R Z5564 u93 93),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3568,Z6350,Z3568,Z3568⟩⟩,⟨⟨Z811,(R Z4624 u48 48),Z7759,Z811⟩,⟨Z1995,(R (R (R Z5208 u87 87) u91 91) u93 93),Z1995,Z1995⟩,⟨(R u117 Z2784 117),(R Z5724 u127 127),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3805,Z6618,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4122 u87 87),Z6897,(R u68 Z171 68)⟩,⟨Z1123,(R (R (R Z4770 u78 78) u87 87) u93 93),Z1123,Z1123⟩,⟨Z2224,(R (R Z5362 u102 102) u127 127),Z2224,Z2224⟩,⟨(R u57 Z3013 57),(R (R Z5851 u48 48) u127 127),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4290,Z7124,(R u65 Z422 65)⟩,⟨Z1404,(R Z4857 u78 78),Z1404,Z1404⟩,⟨Z2428,(R (R Z5488 u48 48) u91 91),Z2428,Z2428⟩,⟨Z3386,Z6130,Z3386,Z3386⟩⟩,⟨⟨Z662,(R Z4489 u102 102),Z7440,Z662⟩,⟨Z1816,(R Z5113 u93 93),Z1816,Z1816⟩,⟨(R u116 Z2709 116),(R Z5581 u93 93),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3594,Z6402,Z3594,Z3594⟩⟩,⟨⟨Z895,(R Z4652 u48 48),Z895,Z895⟩,⟨Z2030,(R (R Z5247 u87 87) u102 102),Z2030,Z2030⟩,⟨(R u117 Z2835 117),(R Z5746 u127 127),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3866,Z6719,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3942,Z6766,(R u65 Z23 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4682,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2083,(R Z5288 u87 87),Z2083,Z2083⟩,⟨(R u57 Z2927 57),Z5804,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z248,Z4177,Z6977,Z248⟩,⟨Z1224,(R Z4794 u78 78),Z1224,Z1224⟩,⟨Z2274,(R Z5400 u48 48),Z2274,Z2274⟩,⟨(R u57 (R u53 Z3122 53) 57),Z5958,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4345 u91 91),Z7222,(R Z515 u15 15)⟩,⟨Z1506,(R (R Z4887 u48 48) u78 78),Z1506,Z1506⟩,⟨(R Z2501 u128 128),(R (R Z5526 u93 93) u102 102),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3470,Z6224,Z3470,Z3470⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z4537,Z7512,(R u95 (R u79 Z739 79) 95)⟩,⟨(R u53 Z1874 53),Z5169,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),(R Z5681 u102 102),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,Z6476,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3993 u78 78) u93 93),Z6793,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4708 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2164 106),(R (R Z5306 u87 87) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2943 121),(R Z5821 u48 48),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,(R (R Z4228 u48 48) u87 87),Z7062,Z334⟩,⟨Z1310,(R (R (R Z4812 u78 78) u91 91) u127 127),Z1310,Z1310⟩,⟨Z2318,(R (R Z5422 u91 91) u93 93),Z2318,Z2318⟩,⟨(R u64 Z3219 64),Z6006,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4378 u93 93),Z7337,(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4903 u78 78) u127 127),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R Z2582 u52 52),(R (R Z5552 u48 48) u93 93),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3534,Z6304,Z3534,Z3534⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4605,Z7675,(R (R Z780 u15 15) u48 48)⟩,⟨Z1942,(R Z5189 u127 127),Z1942,Z1942⟩,⟨(R u53 Z2755 53),(R Z5702 u102 102),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,Z6544,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4032 u78 78),Z6844,(R u68 Z159 68)⟩,⟨Z1093,(R (R Z4753 u78 78) u91 91),Z1093,Z1093⟩,⟨Z2194,(R Z5332 u93 93),Z2194,Z2194⟩,⟨(R u121 Z2979 121),(R Z5838 u48 48),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4257 u93 93),Z7089,(R u68 Z373 68)⟩,⟨Z1339,(R (R Z4843 u78 78) u102 102),Z1339,Z1339⟩,⟨(R u106 Z2375 106),(R Z5462 u91 91),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3352,Z6076,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z638 79),(R Z4410 u93 93),Z7407,(R u79 Z638 79)⟩,⟨Z1724,(R Z5096 u91 91),Z1724,Z1724⟩,⟨(R u116 Z2693 116),(R (R Z5568 u48 48) u93 93),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3574,Z6362,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),Z4629,Z7827,(R u65 Z845 65)⟩,⟨Z2008,(R (R Z5218 u87 87) u91 91),Z2008,Z2008⟩,⟨Z2806,Z5729,Z2806,Z2806⟩,⟨Z3828,Z6638,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z175,(R Z4130 u91 91),Z6917,Z175⟩,⟨Z1127,(R (R Z4776 u78 78) u87 87),Z1127,Z1127⟩,⟨Z2238,Z5371,Z2238,Z2238⟩,⟨(R u121 Z3028 121),Z5857,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4297,Z7155,(R u65 Z430 65)⟩,⟨(R Z1420 u32 32),(R Z4870 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u79 Z2434 79),(R (R (R Z5493 u48 48) u91 91) u127 127),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3417,Z6156,Z3417,Z3417⟩⟩,⟨⟨Z666,(R Z4497 u102 102),Z7449,Z666⟩,⟨(R u4 Z1825 4),(R Z5136 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2715 116),(R (R Z5585 u93 93) u127 127),(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3620,Z6410,Z3620,Z3620⟩⟩,⟨⟨Z908,(R Z4658 u48 48),Z908,Z908⟩,⟨(R Z2054 u48 48),(R (R Z5256 u87 87) u102 102),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 Z2867 64),Z5750,(R u64 Z2867 64),(R u64 Z2867 64)⟩,⟨Z3875,Z6726,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,Z6736,(R u1 Z8 1)⟩,⟨Z916,(R Z4666 u48 48),Z916,Z916⟩,⟨Z2064,(R Z5265 u87 87),Z2064,Z2064⟩,⟨(R u116 Z2897 116),Z5792,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4142 u102 102),Z6934,(R u65 Z202 65)⟩,⟨(R Z1151 u31 31),(R (R Z4781 u78 78) u87 87),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R Z2263 u42 42) u48 48),Z5388,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u64 Z3071 64),Z5864,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z461,Z4308,Z7173,Z461⟩,⟨Z1436,(R (R Z4876 u48 48) u78 78),Z1436,Z1436⟩,⟨(R u79 Z2445 79),(R (R Z5502 u91 91) u127 127),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3427,Z6188,Z3427,Z3427⟩⟩,⟨⟨Z671,(R Z4506 u102 102),Z7470,Z671⟩,⟨(R u68 Z1848 68),Z5146,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),(R Z5659 u102 102),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3674,Z6426,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3970 u127 127),Z6774,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4690 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2102 57),(R (R Z5293 u48 48) u87 87),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),Z5809,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4190 u87 87),Z7038,(R (R Z276 u78 78) u102 102)⟩,⟨(R u57 Z1239 57),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2281 106),Z5406,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u64 Z3170 64),Z5974,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4353 u91 91),Z7295,(R Z543 u91 91)⟩,⟨Z1517,(R Z4892 u78 78),Z1517,Z1517⟩,⟨(R Z2506 u128 128),(R (R (R Z5531 u93 93) u102 102) u127 127),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3489,Z6256,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),Z4545,Z7528,(R u79 Z744 79)⟩,⟨(R u117 Z1913 117),(R Z5175 u48 48),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R (R Z5687 u48 48) u102 102),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3735,Z6494,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4005 u78 78),Z6808,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4718 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2177 106),(R (R Z5311 u87 87) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2948 57),Z5826,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4238 u87 87),Z7070,(R u4 Z345 4)⟩,⟨Z1319,(R (R (R Z4819 u48 48) u78 78) u93 93),Z1319,Z1319⟩,⟨Z2330,(R (R Z5429 u91 91) u93 93),Z2330,Z2330⟩,⟨(R u64 Z3275 64),Z6020,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4393 u48 48) u93 93),Z7350,(R u68 Z586 68)⟩,⟨(R u96 Z1644 96),(R Z5071 u87 87),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2602 116),(R Z5557 u93 93),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3546,Z6318,Z3546,Z3546⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4613,Z7714,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1949,(R (R Z5194 u87 87) u93 93),Z1949,Z1949⟩,⟨(R u53 Z2760 53),(R (R Z5707 u102 102) u127 127),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3786,Z6553,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4037 u78 78),Z6875,(R u68 Z164 68)⟩,⟨Z1102,(R Z4762 u78 78),Z1102,Z1102⟩,⟨Z2207,(R Z5337 u93 93),Z2207,Z2207⟩,⟨(R u57 Z3000 57),(R Z5843 u48 48),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4277,Z7107,(R u1 Z389 1)⟩,⟨(R Z1363 u31 31),(R (R (R Z4848 u78 78) u102 102) u127 127),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2401,(R Z5479 u91 91),Z2401,Z2401⟩,⟨Z3373,Z6092,Z3373,Z3373⟩⟩,⟨⟨Z655,(R (R Z4420 u93 93) u127 127),Z7419,Z655⟩,⟨Z1782,(R Z5106 u93 93),Z1782,Z1782⟩,⟨(R u116 Z2700 116),(R Z5574 u93 93),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3582,Z6380,Z3582,Z3582⟩⟩,⟨⟨Z864,Z4641,Z864,Z864⟩,⟨Z2022,(R (R Z5227 u87 87) u93 93),Z2022,Z2022⟩,⟨(R u53 Z2817 53),(R Z5734 u48 48),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3835,Z6658,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,Z6744,(R u1 Z13 1)⟩,⟨Z935,(R (R Z4672 u48 48) u127 127),Z935,Z935⟩,⟨Z2076,(R (R Z5278 u48 48) u87 87),Z2076,Z2076⟩,⟨(R u57 Z2917 57),(R Z5796 u48 48),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4162 u48 48),Z6941,(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R (R Z4785 u78 78) u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2267 u48 48),Z5393,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u116 Z3092 116),(R Z5868 u127 127),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4321 u91 91) u102 102),Z7189,(R u106 Z470 106)⟩,⟨(R Z1469 u31 31),(R Z4880 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2484,(R Z5506 u91 91),Z2484,Z2484⟩,⟨Z3445,Z6202,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4512 u102 102) u127 127),Z7476,(R u79 Z732 79)⟩,⟨(R u68 Z1857 68),Z5161,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z5672 u102 102),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,Z6440,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3984 u78 78) u87 87),Z6781,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4697,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5297 u48 48) u87 87) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2936 121),Z5814,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4205 u87 87) u102 102),Z7048,(R Z302 u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z4805 u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2287,Z5412,Z2287,Z2287⟩,⟨Z3203,Z5981,Z3203,Z3203⟩⟩,⟨⟨(R u4 Z555 4),(R Z4364 u91 91),Z7302,(R u4 Z555 4)⟩,⟨(R u96 Z1537 96),(R Z4896 u78 78),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5536 u93 93),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3498,Z6282,Z3498,Z3498⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R Z4550 u127 127),Z7594,(R u95 (R u79 Z748 79) 95)⟩,⟨Z1925,Z5180,Z1925,Z1925⟩,⟨(R u117 Z2748 117),(R (R Z5691 u48 48) u102 102),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3741,Z6510,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4017 u78 78),Z6823,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4725 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2184 106),(R (R Z5320 u48 48) u91 91),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2955 57),(R Z5831 u127 127),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4245 u87 87),Z7076,(R u4 Z352 4)⟩,⟨Z1328,(R (R Z4823 u78 78) u93 93),Z1328,Z1328⟩,⟨Z2346,(R (R Z5449 u91 91) u102 102),Z2346,Z2346⟩,⟨Z3319,Z6050,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z592 68),(R Z4398 u93 93),Z7384,(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),(R Z5081 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),(R Z5561 u93 93),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3563,Z6336,Z3563,Z3563⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4618 u127 127),Z7754,(R u96 (R u79 Z794 79) 96)⟩,⟨Z1984,(R Z5205 u87 87),Z1984,Z1984⟩,⟨(R u117 Z2780 117),Z5721,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3792,Z6606,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4044 u78 78),Z6890,(R u68 Z168 68)⟩,⟨Z1116,(R (R Z4767 u78 78) u127 127),Z1116,Z1116⟩,⟨Z2220,(R Z5359 u102 102),Z2220,Z2220⟩,⟨(R u57 Z3010 57),(R Z5848 u48 48),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4285 u48 48),Z7118,(R u65 Z415 65)⟩,⟨Z1396,(R Z4854 u78 78),Z1396,Z1396⟩,⟨Z2418,(R Z5485 u91 91),Z2418,Z2418⟩,⟨Z3382,Z6114,Z3382,Z3382⟩⟩,⟨⟨Z659,(R (R Z4485 u48 48) u102 102),Z7430,Z659⟩,⟨Z1813,(R Z5110 u93 93),Z1813,Z1813⟩,⟨(R u116 Z2705 116),(R Z5578 u93 93),(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3589,Z6389,Z3589,Z3589⟩⟩,⟨⟨Z885,(R Z4646 u127 127),Z885,Z885⟩,⟨Z2027,(R (R Z5232 u87 87) u93 93),Z2027,Z2027⟩,⟨(R u53 Z2821 53),Z5741,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3854,Z6692,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3889,Z6754,(R u65 Z20 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4677,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z2080 u102 102),(R (R Z5284 u87 87) u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2922 57),(R Z5800 u48 48),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4169,Z6965,(R u65 Z219 65)⟩,⟨Z1221,(R Z4791 u78 78),Z1221,Z1221⟩,⟨(R u106 Z2271 106),(R Z5397 u48 48),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3105,(R Z5872 u127 127),Z3105,Z3105⟩⟩,⟨⟨Z493,(R Z4337 u91 91),Z7198,Z493⟩,⟨(R Z1473 u31 31),(R (R Z4884 u48 48) u78 78),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2493,(R (R Z5523 u93 93) u102 102),Z2493,Z2493⟩,⟨Z3455,Z6214,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z736 79),(R Z4525 u48 48),Z7504,(R u79 Z736 79)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5165 u48 48),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2735 53),(R Z5678 u102 102),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3696,Z6462,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3988 u78 78),Z6788,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z4704,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2126 121),(R Z5303 u87 87),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),(R Z5818 u48 48),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4220 u87 87),Z7056,(R u79 Z316 79)⟩,⟨Z1300,(R (R Z4809 u78 78) u91 91),Z1300,Z1300⟩,⟨Z2304,(R Z5416 u127 127),Z2304,Z2304⟩,⟨(R Z3207 u128 128),Z5990,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4373 u93 93) u102 102),Z7321,(R u4 Z563 4)⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R Z4900 u78 78) u127 127),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5540 u93 93),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3530,Z6298,Z3530,Z3530⟩⟩,⟨⟨(R u79 Z753 79),(R Z4596 u48 48),Z7648,(R u79 Z753 79)⟩,⟨Z1935,(R Z5186 u127 127),Z1935,Z1935⟩,⟨(R u117 Z2752 117),(R (R Z5697 u102 102) u127 127),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,Z6522,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4024 u48 48) u78 78),Z6841,(R u4 Z154 4)⟩,⟨Z1087,(R Z4732 u127 127),Z1087,Z1087⟩,⟨(R u106 Z2188 106),(R (R Z5328 u93 93) u102 102),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2976 121),Z5835,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4250 u87 87) u127 127),Z7082,(R u68 Z367 68)⟩,⟨Z1336,(R (R Z4840 u78 78) u102 102),Z1336,Z1336⟩,⟨Z2357,(R (R Z5457 u48 48) u91 91),Z2357,Z2357⟩,⟨Z3337,Z6064,Z3337,Z3337⟩⟩,⟨⟨Z609,(R Z4406 u93 93),Z7399,Z609⟩,⟨(R u65 Z1700 65),(R Z5087 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),(R (R Z5565 u93 93) u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3569,Z6351,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z814 1),Z4625,Z7760,(R u1 Z814 1)⟩,⟨Z1998,(R (R Z5211 u87 87) u91 91),Z1998,Z1998⟩,⟨(R u117 Z2786 117),(R Z5725 u48 48),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3806,Z6629,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4125,Z6904,(R u68 Z172 68)⟩,⟨Z1124,(R (R (R Z4772 u78 78) u87 87) u102 102),Z1124,Z1124⟩,⟨Z2225,(R Z5366 u48 48),Z2225,Z2225⟩,⟨(R u57 Z3014 57),(R (R Z5852 u48 48) u127 127),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4292,Z7131,(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),(R (R Z4858 u78 78) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2429,(R (R Z5490 u48 48) u91 91),Z2429,Z2429⟩,⟨Z3388,Z6132,Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4490 u102 102),Z7446,Z663⟩,⟨Z1817,(R (R Z5114 u93 93) u127 127),Z1817,Z1817⟩,⟨(R u116 Z2710 116),(R Z5582 u93 93),(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3595,Z6404,Z3595,Z3595⟩⟩,⟨⟨Z897,(R Z4653 u48 48),Z897,Z897⟩,⟨Z2033,(R (R Z5250 u87 87) u102 102),Z2033,Z2033⟩,⟨(R u117 Z2844 117),Z5747,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3868,Z6720,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3950,Z6767,(R u65 Z24 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4685,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u57 Z2095 57),(R Z5289 u87 87),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z5805,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z249,Z4178,Z6986,Z249⟩,⟨(R u96 Z1226 96),(R Z4795 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2275,(R Z5401 u48 48),Z2275,Z2275⟩,⟨(R u57 (R u53 Z3123 53) 57),Z5965,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z517,(R Z4346 u91 91),Z7253,Z517⟩,⟨Z1507,(R (R (R Z4888 u48 48) u78 78) u127 127),Z1507,Z1507⟩,⟨Z2502,(R (R Z5527 u93 93) u102 102),Z2502,Z2502⟩,⟨Z3471,Z6234,Z3471,Z3471⟩⟩,⟨⟨(R u79 Z740 79),Z4538,Z7516,(R u79 Z740 79)⟩,⟨(R u53 Z1879 53),Z5170,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R Z5683 u102 102),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,Z6478,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3994 u78 78) u93 93),Z6794,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4713,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u106 Z2166 106),(R Z5307 u87 87),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2944 121),(R (R Z5822 u48 48) u127 127),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4230 u87 87),Z7064,(R u4 Z335 4)⟩,⟨Z1311,(R (R (R Z4814 u78 78) u93 93) u102 102),Z1311,Z1311⟩,⟨Z2319,(R (R Z5423 u91 91) u93 93),Z2319,Z2319⟩,⟨(R Z3237 u31 31),Z6010,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4385 u93 93),Z7339,(R u68 Z577 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z5059 u87 87) u93 93),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2583 u52 52),(R Z5553 u93 93),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3538,Z6306,Z3538,Z3538⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),Z4606,Z7682,(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨Z1945,Z5190,Z1945,Z1945⟩,⟨(R u53 Z2756 53),(R Z5703 u102 102),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,Z6546,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4033 u78 78),Z6845,(R u68 Z160 68)⟩,⟨Z1097,(R (R Z4754 u78 78) u93 93),Z1097,Z1097⟩,⟨Z2196,(R (R Z5333 u48 48) u93 93),Z2196,Z2196⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z5839 u48 48),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4258 u93 93),Z7095,(R u68 Z377 68)⟩,⟨Z1340,(R (R Z4844 u78 78) u102 102),Z1340,Z1340⟩,⟨Z2377,(R (R Z5463 u91 91) u127 127),Z2377,Z2377⟩,⟨Z3353,Z6078,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z640 79),(R Z4412 u93 93),Z7411,(R u79 Z640 79)⟩,⟨(R Z1734 u42 42),(R Z5100 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2694 116),(R (R Z5569 u48 48) u93 93),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3575,Z6364,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),Z4633,Z7834,(R u65 Z849 65)⟩,⟨Z2009,(R (R Z5220 u87 87) u91 91),Z2009,Z2009⟩,⟨(R u53 Z2807 53),Z5730,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3829,Z6640,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4133 u93 93),Z6920,(R u1 Z176 1)⟩,⟨Z1128,(R (R (R Z4777 u48 48) u78 78) u87 87),Z1128,Z1128⟩,⟨Z2239,(R Z5372 u127 127),Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z5858,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4298,Z7159,(R u65 Z431 65)⟩,⟨(R u96 Z1431 96),(R Z4872 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u79 Z2436 79),(R Z5495 u91 91),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3418,Z6158,Z3418,Z3418⟩⟩,⟨⟨Z667,(R Z4498 u102 102),Z7450,Z667⟩,⟨(R u4 Z1827 4),(R (R Z5137 u102 102) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2716 116),(R (R Z5586 u93 93) u127 127),(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3635,Z6412,Z3635,Z3635⟩⟩,⟨⟨Z911,(R Z4660 u48 48),Z911,Z911⟩,⟨(R Z2055 u48 48),(R (R (R Z5257 u87 87) u102 102) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 Z2868 64),(R Z5751 u127 127),(R u64 Z2868 64),(R u64 Z2868 64)⟩,⟨Z3876,Z6727,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,Z6737,(R u1 Z9 1)⟩,⟨Z917,(R Z4667 u48 48),Z917,Z917⟩,⟨Z2065,(R Z5266 u87 87),Z2065,Z2065⟩,⟨(R u116 Z2904 116),Z5793,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u65 Z206 65),Z4154,Z6935,(R u65 Z206 65)⟩,⟨(R Z1155 u31 31),(R (R Z4782 u78 78) u87 87),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5389 u127 127),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3076 u52 52),(R Z5865 u127 127),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4309 u127 127),Z7178,(R Z462 u42 42)⟩,⟨(R u96 Z1438 96),(R Z4877 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2448 u127 127),(R Z5503 u91 91),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3428,Z6190,Z3428,Z3428⟩⟩,⟨⟨Z672,(R Z4508 u102 102),Z7471,Z672⟩,⟨(R u68 Z1851 68),(R Z5147 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),(R Z5660 u102 102),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,Z6430,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3977 u78 78),Z6775,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z4692 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5294 u48 48) u87 87),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2933 121),(R Z5810 u127 127),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4194 u87 87) u91 91),Z7041,(R (R Z279 u78 78) u102 102)⟩,⟨(R u57 Z1242 57),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2282 106),(R Z5407 u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 Z3171 64),Z5976,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4354 u91 91),Z7296,(R u4 Z548 4)⟩,⟨Z1518,(R (R Z4893 u78 78) u127 127),Z1518,Z1518⟩,⟨Z2507,(R Z5533 u93 93),Z2507,Z2507⟩,⟨Z3491,Z6262,Z3491,Z3491⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z4546,Z7554,(R u95 (R u79 Z745 79) 95)⟩,⟨(R u117 Z1914 117),(R Z5176 u48 48),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R (R Z5688 u48 48) u102 102),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3737,Z6496,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4008 u78 78),Z6814,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4721,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2178 106),(R (R Z5312 u87 87) u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2950 57),(R Z5827 u127 127),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4241 u87 87),Z7071,(R u4 Z346 4)⟩,⟨Z1320,(R (R Z4820 u78 78) u93 93),Z1320,Z1320⟩,⟨Z2342,(R (R (R Z5430 u91 91) u93 93) u127 127),Z2342,Z2342⟩,⟨(R u64 (R Z3285 u48 48) 64),Z6036,(R u64 (R Z3285 u48 48) 64),(R u64 (R Z3285 u48 48) 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4394 u48 48) u93 93),Z7358,(R u68 Z587 68)⟩,⟨(R u96 Z1646 96),(R (R Z5072 u87 87) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2611,(R (R Z5558 u93 93) u127 127),Z2611,Z2611⟩,⟨Z3547,Z6326,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z791 79),Z4614,Z7720,(R u79 Z791 79)⟩,⟨Z1950,(R Z5200 u87 87),Z1950,Z1950⟩,⟨(R u53 Z2761 53),Z5717,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3787,Z6555,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4038 u78 78),Z6878,(R u68 Z165 68)⟩,⟨Z1110,(R Z4764 u78 78),Z1110,Z1110⟩,⟨Z2215,(R Z5338 u93 93),Z2215,Z2215⟩,⟨(R u57 Z3001 57),(R Z5845 u48 48),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,Z7108,(R u1 Z392 1)⟩,⟨(R Z1364 u31 31),(R Z4850 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2412,(R (R Z5480 u91 91) u127 127),Z2412,Z2412⟩,⟨Z3375,Z6106,Z3375,Z3375⟩⟩,⟨⟨Z656,(R Z4469 u102 102),Z7423,Z656⟩,⟨Z1796,(R Z5107 u93 93),Z1796,Z1796⟩,⟨(R u116 Z2701 116),(R Z5575 u93 93),(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3583,Z6382,Z3583,Z3583⟩⟩,⟨⟨Z875,Z4642,Z875,Z875⟩,⟨Z2024,(R (R (R Z5228 u48 48) u87 87) u93 93),Z2024,Z2024⟩,⟨(R u53 Z2818 53),(R Z5735 u48 48),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3837,Z6676,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,Z6745,(R u1 Z14 1)⟩,⟨Z938,Z4673,Z938,Z938⟩,⟨(R Z2077 u102 102),(R Z5281 u87 87),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2918 57),(R Z5797 u48 48),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4163 u48 48),Z6942,(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R (R Z4787 u78 78) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5394,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u116 Z3093 116),Z5869,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4322 u91 91) u102 102),Z7190,(R u106 Z476 106)⟩,⟨(R Z1470 u31 31),(R Z4881 u78 78),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2485,(R (R Z5507 u91 91) u127 127),Z2485,Z2485⟩,⟨Z3446,Z6206,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z733 79),Z4517,Z7483,(R u79 Z733 79)⟩,⟨(R u68 Z1859 68),Z5162,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R (R Z5673 u48 48) u102 102),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,Z6450,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3985 u78 78),Z6782,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z4698,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2121 121),(R Z5299 u87 87),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),(R Z5815 u127 127),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4206 u87 87) u102 102),Z7049,(R Z303 u15 15)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R (R Z4806 u48 48) u78 78) u91 91),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2293,Z5413,Z2293,Z2293⟩,⟨Z3204,Z5982,Z3204,Z3204⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4365 u91 91) u127 127),Z7303,(R u4 Z557 4)⟩,⟨(R u96 Z1539 96),(R (R Z4897 u78 78) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5537 u93 93),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,Z6284,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z749 79),(R Z4552 u127 127),Z7620,(R u79 Z749 79)⟩,⟨Z1929,Z5181,Z1929,Z1929⟩,⟨(R u117 Z2749 117),(R (R (R Z5692 u48 48) u102 102) u127 127),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3750,Z6514,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4018 u78 78),Z6825,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4726 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2185 106),(R Z5323 u91 91),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2973 121),Z5832,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4246 u87 87),Z7077,(R u4 Z353 4)⟩,⟨Z1331,(R (R Z4824 u78 78) u93 93),Z1331,Z1331⟩,⟨Z2347,(R (R Z5452 u91 91) u102 102),Z2347,Z2347⟩,⟨Z3323,Z6052,Z3323,Z3323⟩⟩,⟨⟨Z595,(R Z4400 u93 93),Z7389,Z595⟩,⟨(R u65 Z1689 65),Z5084,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R Z5562 u93 93),Z2639,Z2639⟩,⟨Z3564,Z6338,Z3564,Z3564⟩⟩,⟨⟨(R u96 Z803 96),(R Z4620 u127 127),Z7755,(R u96 Z803 96)⟩,⟨Z1986,(R Z5206 u87 87),Z1986,Z1986⟩,⟨(R u117 Z2781 117),Z5722,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3801,Z6610,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4046 u78 78) u127 127),Z6891,(R u68 Z169 68)⟩,⟨Z1119,(R (R Z4768 u78 78) u87 87),Z1119,Z1119⟩,⟨Z2221,(R Z5360 u102 102),Z2221,Z2221⟩,⟨(R u57 Z3011 57),(R (R Z5849 u48 48) u127 127),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4286 u48 48),Z7122,(R u65 Z418 65)⟩,⟨Z1397,(R Z4855 u78 78),Z1397,Z1397⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5486 u91 91),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3384,Z6124,Z3384,Z3384⟩⟩,⟨⟨Z660,(R (R Z4486 u48 48) u102 102),Z7434,Z660⟩,⟨Z1814,(R Z5111 u93 93),Z1814,Z1814⟩,⟨(R u116 Z2706 116),(R Z5579 u93 93),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3591,Z6390,Z3591,Z3591⟩⟩,⟨⟨Z887,(R Z4649 u48 48),Z887,Z887⟩,⟨Z2028,(R (R Z5233 u87 87) u93 93),Z2028,Z2028⟩,⟨(R u53 Z2822 53),(R Z5742 u127 127),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3860,Z6714,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3890,Z6760,(R u65 Z21 65)⟩,⟨(R Z966 u87 87),Z4678,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2081,(R (R Z5285 u48 48) u87 87),Z2081,Z2081⟩,⟨(R u57 Z2925 57),(R (R Z5801 u48 48) u127 127),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z225,Z4170,Z6971,Z225⟩,⟨(R u96 Z1222 96),(R (R Z4792 u48 48) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2272 106),(R Z5398 u48 48),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z5927,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z509,(R (R Z4342 u48 48) u91 91),Z7202,Z509⟩,⟨Z1500,(R (R Z4885 u48 48) u78 78),Z1500,Z1500⟩,⟨Z2495,(R (R Z5524 u93 93) u102 102),Z2495,Z2495⟩,⟨Z3456,Z6218,Z3456,Z3456⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z4528 u48 48),Z7506,(R u95 (R u79 Z737 79) 95)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5166,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2736 53),(R (R Z5679 u102 102) u127 127),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3719,Z6468,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3990 u78 78) u91 91),Z6789,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4705 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2128 121),(R Z5304 u87 87),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R Z5819 u48 48),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4222 u87 87),Z7057,(R u79 Z322 79)⟩,⟨Z1302,(R (R Z4810 u78 78) u91 91),Z1302,Z1302⟩,⟨Z2306,(R Z5417 u127 127),Z2306,Z2306⟩,⟨(R Z3208 u128 128),Z5992,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4374 u93 93) u102 102),Z7322,(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4901 u78 78),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2560,(R (R Z5541 u93 93) u127 127),Z2560,Z2560⟩,⟨Z3531,Z6300,Z3531,Z3531⟩⟩,⟨⟨Z758,Z4597,Z7649,Z758⟩,⟨Z1937,Z5187,Z1937,Z1937⟩,⟨Z2753,(R Z5700 u102 102),Z2753,Z2753⟩,⟨Z3775,Z6524,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4025 u78 78),Z6842,(R u4 Z156 4)⟩,⟨Z1088,(R (R Z4751 u78 78) u87 87),Z1088,Z1088⟩,⟨Z2189,(R Z5329 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2977 121),(R Z5836 u127 127),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4252 u87 87) u127 127),Z7083,(R u68 Z371 68)⟩,⟨Z1337,(R (R Z4841 u78 78) u102 102),Z1337,Z1337⟩,⟨Z2358,(R Z5460 u91 91),Z2358,Z2358⟩,⟨Z3341,Z6070,Z3341,Z3341⟩⟩,⟨⟨(R Z621 u15 15),(R Z4408 u93 93),Z7400,(R Z621 u15 15)⟩,⟨Z1706,(R (R Z5088 u91 91) u93 93),Z1706,Z1706⟩,⟨Z2658,(R (R Z5566 u48 48) u93 93),Z2658,Z2658⟩,⟨Z3570,Z6354,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),Z4626,Z7763,(R u65 Z840 65)⟩,⟨Z2004,(R (R Z5213 u87 87) u91 91),Z2004,Z2004⟩,⟨(R u117 Z2788 117),Z5726,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3809,Z6630,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4126,Z6911,(R u68 Z173 68)⟩,⟨Z1125,(R (R Z4773 u78 78) u87 87),Z1125,Z1125⟩,⟨Z2236,Z5369,Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z5855,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4293,Z7133,(R u65 Z427 65)⟩,⟨Z1418,(R Z4868 u78 78),Z1418,Z1418⟩,⟨(R u79 Z2431 79),(R (R Z5491 u48 48) u91 91),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3412,Z6138,Z3412,Z3412⟩⟩,⟨⟨Z664,(R Z4493 u102 102),Z7447,Z664⟩,⟨Z1818,(R (R Z5131 u48 48) u102 102),Z1818,Z1818⟩,⟨(R u116 Z2713 116),(R (R Z5583 u93 93) u127 127),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3596,Z6406,Z3596,Z3596⟩⟩,⟨⟨Z899,(R Z4654 u48 48),Z899,Z899⟩,⟨(R Z2051 u48 48),(R (R (R Z5251 u48 48) u87 87) u102 102),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R (R Z2857 u87 87) u127 127),Z5748,(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩,⟨Z3873,Z6721,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,Z6768,(R u65 Z25 65)⟩,⟨Z970,Z4686,Z970,Z970⟩,⟨(R u57 Z2097 57),(R Z5290 u87 87),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2929 57),(R Z5806 u127 127),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z250,Z4182,Z6997,Z250⟩,⟨(R u96 Z1228 96),(R Z4796 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2278,(R (R Z5402 u48 48) u127 127),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3136 117) 121),Z5966,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4348 u91 91),Z7280,(R Z518 u15 15)⟩,⟨Z1508,(R Z4889 u78 78),Z1508,Z1508⟩,⟨(R Z2503 u128 128),(R (R Z5528 u93 93) u102 102),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3472,Z6248,Z3472,Z3472⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),Z4541,Z7518,(R u95 (R u79 Z741 79) 95)⟩,⟨(R u53 Z1885 53),(R Z5171 u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R Z5684 u102 102),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3730,Z6480,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3996 u78 78) u93 93),Z6800,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z4714,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u106 Z2173 106),(R Z5308 u87 87),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2945 121),Z5823,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4232 u87 87),Z7065,(R u4 Z339 4)⟩,⟨Z1312,(R (R Z4815 u78 78) u93 93),Z1312,Z1312⟩,⟨Z2320,(R (R (R Z5424 u48 48) u91 91) u93 93),Z2320,Z2320⟩,⟨(R u64 Z3265 64),Z6014,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4388 u93 93),Z7343,(R u68 Z580 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5066 u48 48) u87 87),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2585,(R Z5554 u93 93),Z2585,Z2585⟩,⟨Z3539,Z6308,Z3539,Z3539⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),Z4609,Z7691,(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨Z1946,(R Z5191 u127 127),Z1946,Z1946⟩,⟨(R u53 Z2757 53),(R (R Z5704 u102 102) u127 127),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3782,Z6548,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4034 u78 78),Z6866,(R u68 Z161 68)⟩,⟨Z1098,(R (R Z4756 u78 78) u102 102),Z1098,Z1098⟩,⟨Z2198,(R Z5334 u93 93),Z2198,Z2198⟩,⟨(R u121 Z2981 121),(R Z5840 u48 48),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4260 u93 93),Z7096,(R u68 Z378 68)⟩,⟨Z1344,(R (R Z4845 u78 78) u102 102),Z1344,Z1344⟩,⟨(R u106 Z2380 106),(R (R Z5474 u48 48) u91 91),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3355,Z6084,Z3355,Z3355⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4414 u93 93),Z7412,(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1761 u102 102),(R (R Z5101 u91 91) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2697 116),(R (R Z5570 u48 48) u93 93),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3577,Z6370,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z851 65),Z4634,Z7837,(R u65 Z851 65)⟩,⟨Z2010,(R (R (R Z5221 u87 87) u91 91) u127 127),Z2010,Z2010⟩,⟨(R u53 Z2808 53),(R Z5731 u127 127),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3830,Z6642,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4134 u93 93),Z6922,(R u1 Z180 1)⟩,⟨Z1132,(R (R Z4778 u78 78) u87 87),Z1132,Z1132⟩,⟨Z2240,(R Z5383 u48 48),Z2240,Z2240⟩,⟨(R (R Z3050 u91 91) u127 127),(R Z5859 u127 127),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨Z436,Z4302,Z7160,Z436⟩,⟨(R u96 Z1432 96),(R Z4873 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2438,(R (R Z5498 u91 91) u127 127),Z2438,Z2438⟩,⟨Z3422,Z6174,Z3422,Z3422⟩⟩,⟨⟨Z668,(R Z4501 u102 102),Z7463,Z668⟩,⟨(R u4 Z1831 4),(R Z5141 u48 48),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2717 116),(R Z5654 u102 102),(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3641,Z6418,Z3641,Z3641⟩⟩,⟨⟨Z913,(R Z4661 u48 48),Z913,Z913⟩,⟨(R Z2056 u48 48),(R Z5259 u87 87),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u64 Z2879 64),(R Z5752 u127 127),(R u64 Z2879 64),(R u64 Z2879 64)⟩,⟨Z3877,Z6732,Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32714 ok32714)
