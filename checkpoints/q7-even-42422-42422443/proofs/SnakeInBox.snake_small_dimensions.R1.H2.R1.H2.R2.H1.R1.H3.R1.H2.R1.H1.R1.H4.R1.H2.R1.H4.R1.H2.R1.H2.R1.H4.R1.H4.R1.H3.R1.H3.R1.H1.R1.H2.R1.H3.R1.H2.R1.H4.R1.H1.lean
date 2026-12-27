import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s28469 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 990888686185218086) (lf 90117)) (node (lf 2617548835) (lf 126450682724380) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 125351842578486) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241481) (lf 124809335308356) (lf 15638241481) (lf 15638241481))) (node (node (lf 1384601) (lf 8321728519) (lf 1384601) (lf 1384601)) (node (lf 12550774955) (lf 774706000816341022) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 8322416718) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7969822179145682452492) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 125353251864628) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 86869741010974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 1022425976460066828) (lf 134704738771093) (lf 134704738771093)) (node (lf 3416479) (lf 7674701296663068655630) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707979) (lf 117656670437462) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 1026916379263762478) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523620431) (lf 1022413883442593828) (lf 8523620431) (lf 8523620431)) (node (lf 3522869) (lf 7231817313704694988822) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3309943) (lf 7674701315354766327856) (lf 1138823)) (node (lf 8412490009117514285188) (lf 102261024309276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007083520195) (lf 8043744288718243676218) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941707) (lf 127558584336488) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 86867861291015) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 963857187447668766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898083468) (lf 981902374967394390) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 7969885229540465754124) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 8926265398) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 837764095133827116) (lf 3959857203) (lf 3959857203)) (node (lf 5839052823) (lf 1022435872199081998) (lf 5839052823) (lf 5839052823)) (node (lf 3162383) (lf 7010456383720266088468) (lf 3162383) (lf 3162383))) (node (node (lf 1946378253) (lf 8456503303) (lf 1946378253) (lf 1946378253)) (node (lf 1564735) (lf 102262903357492) (lf 1564735) (lf 1564735)) (node (lf 794705) (lf 1022425978204897318) (lf 794705) (lf 794705)) (node (lf 3162431) (lf 990893083158052886) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1155205) (lf 3539327) (lf 7674737350748855124028) (lf 1155205)) (node (lf 1035923583015338118) (lf 8456355868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 102263038115898) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 6936642381429482881036) (lf 7315693645) (lf 7315693645))) (node (node (lf 774698310208405636) (lf 94566926254124) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 837756400565698590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912656949392) (lf 1026940570264436826) (lf 114912656949392) (lf 114912656949392)) (node (lf 13798732086115580952630) (lf 6493929531958414721038) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 84023517546408279848181766) (lf 1026922976333217799) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593222676) (lf 94566322274348) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103971162662587912732344344) (lf 1022435872601735188) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326231) (lf 7010555462912068419604) (lf 3326231) (lf 3326231))) (node (node (lf 4228112399) (lf 86864908501020) (lf 4228112399) (lf 4228112399)) (node (lf 105015911243935) (lf 119853210615860) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108474179749) (lf 1022420481854636088) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457357) (lf 990883187821690906) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335889) (lf 102263641554972) (lf 7969930296323065118788) (lf 335889)) (node (lf 11879653541) (lf 119854284357660) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 116556688949326) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 7969687071156861091852) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 95663954444295) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 954849990877544478) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569923) (lf 126452293927014) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 7674539167076483022862) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 9060483150) (lf 5972893717) (lf 5972893717)) (node (lf 1515673) (lf 95665833558062) (lf 1515673) (lf 1515673)) (node (lf 1126020867820241050) (lf 1044959918186889238) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3211559) (lf 7674701299961603538964) (lf 3211559) (lf 3211559))) (node (node (lf 104464276209806) (lf 94565516541980) (lf 104464276209806) (lf 104464276209806)) (node (lf 13356277955) (lf 117653516173366) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1022435875286089788) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342681) (lf 990888686051000356) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286727) (lf 3342697) (lf 8560118003799113007142) (lf 286727)) (node (lf 12013854883) (lf 102258474139676) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 8456634422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027))) (node (node (lf 1138699) (lf 9060728860) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 774706005648179230) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 963886876946251860) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 7674692288364302270476) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 8926396468) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 8412499018511429255212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8117540287063797563540) (lf 1044959917515800588) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3383707) (lf 7969930266636251168782) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820755) (lf 117656670683222) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064504349) (lf 8486529190285791756334) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523571287) (lf 1022424878559035428) (lf 8523571287) (lf 8523571287)) (node (lf 3178809) (lf 990882088041611286) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 3375485) (lf 990910677089189936) (lf 1204363)) (node (lf 1368103) (lf 102263037575196) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 981886979791339578) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 6493893502061884063756) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 86870345105438) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 86869874737182) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465167) (lf 117656066457686) (lf 5436465167) (lf 5436465167)) (node (lf 7852564565) (lf 990910674673270796) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801187861) (lf 9060614198) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 918828890439909420) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415255) (lf 1022407285298987028) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 6493992585651732906004) (lf 3293455) (lf 3293455))) (node (node (lf 4093878293) (lf 125353251962980) (lf 4093878293) (lf 4093878293)) (node (lf 34638576082975) (lf 112157702848564) (lf 34638576082975) (lf 34638576082975)) (node (lf 811075) (lf 124809335062566) (lf 811075) (lf 811075)) (node (lf 3490115) (lf 7969840199041750106134) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1105927) (lf 9060614149) (lf 990906279847919676) (lf 1105927)) (node (lf 3825541159) (lf 1035944469373550620) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 954875279644983372) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 990873291277369356) (lf 7315497005) (lf 7315497005))) (node (node (lf 43433863667727) (lf 94566926385196) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 918821192918990878) (lf 1433647) (lf 1433647)) (node (lf 114912656949392) (lf 125352647884896) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023657) (lf 7231799294908138962958) (lf 2023657) (lf 2023657))) (node (node (lf 711652314142883974) (lf 112156629106695) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 1026915281496997932) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 1022407285433204758) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 6936804515414115024916) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 981871586225405980) (lf 2080595991) (lf 2080595991)) (node (lf 12819308721) (lf 126450683084852) (lf 12819308721) (lf 12819308721)) (node (lf 8707908163813707907236) (lf 1022431476971077688) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244369) (lf 7010609509406131847194) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014184452) (lf 117656804573212) (lf 990906280519008326) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 126450683084828) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 117656066375758) (lf 14698520779) (lf 14698520779)) (node (lf 62129856913489) (lf 6789149493632830849036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957263) (lf 95666438127662) (lf 5435957263) (lf 5435957263)) (node (lf 97318524477583) (lf 963857190132301854) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 1022395190134030348) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 7305658328797149446158) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 8926511182) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 837765196658720814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733455565) (lf 1022418280818081818) (lf 121510733455565) (lf 121510733455565)) (node (lf 3457325) (lf 7674728321559367811092) (lf 3457325) (lf 3457325))) (node (node (lf 2080612369) (lf 95662746484764) (lf 2080612369) (lf 2080612369)) (node (lf 8338874188302428700867) (lf 116555749425206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 1022424880303865918) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490139) (lf 990893084097576996) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 7674701309857208188966) (lf 548875)) (node (lf 55528894308389) (lf 119852807667740) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167501956) (lf 918836586081779770) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909355) (lf 1130522267685158992) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 86870344515614) (lf 5033271307) (lf 5033271307)) (node (lf 26941055131661) (lf 783713201815928862) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629957) (lf 116555749523540) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023603) (lf 7674701295563557027852) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 8926511156) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 1026915279751774252) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834291348) (lf 1022407284896333838) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 6789077440436839301140) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 119855693938778) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860061) (lf 95665968250926) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523571231) (lf 1022435873675477028) (lf 8523571231) (lf 8523571231)) (node (lf 3309881) (lf 7305658333195195957270) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3473789) (lf 7674701319752812838968) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 112156629106716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1035930175722487866) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 7969633027961332547596) (lf 1663147) (lf 1663147))) (node (node (lf 42334217805837) (lf 94566925893676) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 86867861487646) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 117656200806486) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007253) (lf 6493920524759159963662) (lf 2007253) (lf 2007253))) (node (node (lf 83572884127876) (lf 8926511158) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538661834773) (lf 954857687458938924) (lf 33538661834773) (lf 33538661834773)) (node (lf 972895731106496662) (lf 1022418280415428628) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277077) (lf 7231862348601457147924) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 125353386295396) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 7516831796) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 1022421580829409328) (lf 1859747) (lf 1859747)) (node (lf 3293509) (lf 990899680227917846) (lf 3293509) (lf 3293509)))) (node (node (node (lf 581639) (lf 95666437472284) (lf 990899682912272446) (lf 581639)) (node (lf 7046766629) (lf 117654187327516) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 112157703012428) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 6936651388628737638412) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590043142) (lf 95661135872005) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994343) (lf 981871586225799198) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 126452293746784) (lf 6107619411) (lf 6107619411)) (node (lf 2007257) (lf 990874390923231246) (lf 2007257) (lf 2007257))) (node (node (lf 963857191810515078) (lf 112159112544332) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 94566456721452) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 1022421579084578838) (lf 14564368537) (lf 14564368537)) (node (lf 3326241) (lf 8560117993903508357140) (lf 3326241) (lf 3326241))) (node (node (lf 4228112399) (lf 94561490010140) (lf 4228112399) (lf 4228112399)) (node (lf 1548473) (lf 1035953265466703924) (lf 1548473) (lf 1548473)) (node (lf 57731273252903) (lf 138003474743352) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 8560136011600552755226) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646727) (lf 9060483100) (lf 8560262142076933308496) (lf 1646727)) (node (lf 3154485291) (lf 125351842578460) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 119855223881806) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 990883186882166796) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 401425) (lf 102263507337268) (lf 401425) (lf 401425)) (node (lf 96218744414351) (lf 1026907583170740254) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308434414017740820) (lf 1022401787203895308) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436586065690684) (lf 6936768483318561112078) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14563877013) (lf 116554675683335) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 95663954706478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832795852) (lf 1022425977399590938) (lf 14832795852) (lf 14832795852)) (node (lf 3178801) (lf 990906277163565076) (lf 3178801) (lf 3178801))) (node (node (lf 6509797393) (lf 3624304668) (lf 6509797393) (lf 6509797393)) (node (lf 55530505183301) (lf 117656200593462) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243881) (lf 1022435875420307518) (lf 62129454243881) (lf 62129454243881)) (node (lf 3514795) (lf 7674701308757696561188) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 8560118009296671146032) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 8456159260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 102262098214970) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 1044959922079203408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 86866653331463) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 783713205037154334) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 116556689178708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 7674728317161321299980) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 8926117942) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 94564442882092) (lf 11879686289) (lf 11879686289)) (node (lf 7986683991) (lf 1022420479036063758) (lf 7986683991) (lf 7986683991)) (node (lf 3195149) (lf 7969669061156398088212) (lf 3195149) (lf 3195149))) (node (node (lf 981886983952621714) (lf 7516979207) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570745373) (lf 8321941556) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523472927) (lf 1022418281623388198) (lf 8523472927) (lf 8523472927)) (node (lf 3473723) (lf 8560036930209727168534) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106501) (lf 3383707) (lf 1044956072177893432) (lf 106501)) (node (lf 783718705347707014) (lf 119852807864348) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 1026922978078392378) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 6051198665889813790732) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017453136398098436) (lf 837764097616855084) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812884133) (lf 837756397344473118) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553310987325458780586000) (lf 119855089713242) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 990873291411587086) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 954865384510095418) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 8412697176895033917484) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 1022424877485293588) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211543) (lf 7010510426915794632724) (lf 3211543) (lf 3211543))) (node (node (lf 253979) (lf 9060712560) (lf 253979) (lf 253979)) (node (lf 11732696719070832541726) (lf 116555749425204) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 107598678076773038304280644) (lf 1130517867491098672) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 990906277297782806) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 9060122652) (lf 990910678028714046) (lf 1630343)) (node (lf 11342766245) (lf 117656066375708) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 112158642667596) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 990874390789013516) (lf 7584210991) (lf 7584210991))) (node (node (lf 711647915559436422) (lf 95666437734446) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61027123601455) (lf 86869874950174) (lf 61027123601455) (lf 61027123601455)) (node (lf 14295916691) (lf 1035953267077333092) (lf 14295916691) (lf 14295916691)) (node (lf 1777849) (lf 6789095451536813932558) (lf 1777849) (lf 1777849))) (node (node (lf 3825410071) (lf 117656670355534) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 95665967759406) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696388194831515674) (lf 1130517865746268182) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260709) (lf 7969840197942238478356) (lf 3260709) (lf 3260709))) (node (node (lf 105014031999119) (lf 963864884028997660) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 8456634420) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 1022424880169648188) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211609) (lf 990910675612794906) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646725) (lf 8926396444) (lf 1646725) (lf 1646725)) (node (lf 3959775267) (lf 126452293746716) (lf 3959775267) (lf 3959775267)) (node (lf 12248998395249496195084) (lf 8456503374) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 7674638245168773726220) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 117656670355508) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 86869875097630) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330785941) (lf 1022418279878557708) (lf 121510330785941) (lf 121510330785941)) (node (lf 3162371) (lf 7010609502809062080526) (lf 3162371) (lf 3162371))) (node (node (lf 32437673631771) (lf 116556688949253) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 963865984212058158) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510305311) (lf 124809334964250) (lf 6510305311) (lf 6510305311)) (node (lf 3309873) (lf 6493947550754970746902) (lf 3309873) (lf 3309873))) (node (node (lf 1297089471254331408) (lf 116553870114844) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 97926681079912863791333380) (lf 7516979254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960214593576) (lf 1022425980218163268) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457381) (lf 1044956070835716132) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3539303) (lf 8560081975002093977638) (lf 548869)) (node (lf 11208532131) (lf 7516618780) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 125352782102582) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241449) (lf 1044959921273897028) (lf 15638241449) (lf 15638241449))) (node (node (lf 1646745) (lf 9060712476) (lf 1646745) (lf 1646745)) (node (lf 11611234443) (lf 6862963501421172195358) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849541) (lf 8456634446) (lf 121509793849541) (lf 121509793849541)) (node (lf 111830139851395718072385586) (lf 990893082486964236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 936845489248256140) (lf 125353386082356) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1450033) (lf 86869875228702) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1022431474018287628) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 7969849201842958352398) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 117656804655190) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227823600260169882) (lf 95665028595758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510207007) (lf 1022418281489170468) (lf 6510207007) (lf 6510207007)) (node (lf 3359031) (lf 7674539171474529533974) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3449251) (lf 990896383437815856) (lf 1204359)) (node (lf 1026913085091496068) (lf 1026922976333217820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023060679) (lf 963872581281824826) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 138004280344680) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 86870479077406) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 86867861471262) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465223) (lf 1026938369496318038) (lf 5436465223) (lf 5436465223)) (node (lf 8389566565) (lf 990900779068473356) (lf 8389566565) (lf 8389566565))) (node (node (lf 29139004465171) (lf 125353251864630) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 8412553061706957799468) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 124809334865934) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 7231817312605183361044) (lf 3211535) (lf 3211535))) (node (node (lf 4093878299) (lf 9060728928) (lf 4093878299) (lf 4093878299)) (node (lf 34638576148527) (lf 102263037575220) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288977) (lf 1022431475763118118) (lf 6510288977) (lf 6510288977)) (node (lf 3277119) (lf 7010609507207108591638) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1220741) (lf 9060335621) (lf 7969885255928744820796) (lf 1220741)) (node (lf 1384489) (lf 963886874261880860) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1026932871938031692) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 7010429357724455305228) (lf 7315693613) (lf 7315693613))) (node (node (lf 918813498284261508) (lf 94564442800135) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 918821190637289502) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912656949392) (lf 119855089844314) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023655) (lf 6789077437138304417806) (lf 2023655) (lf 2023655))) (node (node (lf 118207768879251) (lf 102263507877946) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 94566456492076) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691760790363645214744) (lf 124809334915092) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162395) (lf 7231916391796985692180) (lf 3162395) (lf 3162395))) (node (node (lf 253967) (lf 86865042718748) (lf 253967) (lf 253967)) (node (lf 105015844126878) (lf 119854284357684) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307497435301) (lf 1022421581366280248) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490125) (lf 6936768489915630878746) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598033) (lf 112159112134684) (lf 990906280384790596) (lf 598033)) (node (lf 12416524453) (lf 119855089664028) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 981902372551442510) (lf 6107521091) (lf 6107521091)) (node (lf 8523735087) (lf 990876589812301836) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 1026916381478387758) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 8043744273325080887326) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 8456732784) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 990876589946519566) (lf 1007707) (lf 1007707))) (node (node (lf 466969) (lf 8926396494) (lf 466969) (lf 466969)) (node (lf 1531963) (lf 95665967775790) (lf 1531963) (lf 1531963)) (node (lf 1126020867820175514) (lf 1022407285701640218) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227943) (lf 7969849205141493235732) (lf 3227943) (lf 3227943))) (node (node (lf 104464276177038) (lf 94566321848348) (lf 104464276177038) (lf 104464276177038)) (node (lf 14161584323) (lf 6443089974) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 120958896332860) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 8560081973902582349860) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3359083) (lf 7010609516003201613862) (lf 548871)) (node (lf 12013887651) (lf 112155286749212) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 8456732726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 124809335324742) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 774706006252159006) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 774706005782396958) (lf 12550758539) (lf 12550758539)) (node (lf 130306960662733) (lf 981901274516242516) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007219) (lf 7969840193544191967244) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 9060614196) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 783720901618548780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406036) (lf 1022398488803180558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 990906276760911886) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776331) (lf 117656200593415) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860085) (lf 1026916381008625710) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107619359) (lf 1022425978070679588) (lf 6107619359) (lf 6107619359)) (node (lf 3211577) (lf 6494001593950499291158) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335435) (lf 3391869) (lf 7674692312553558081592) (lf 1335435)) (node (lf 30239321546787) (lf 112155421147164) (lf 30239321546787) (lf 30239321546787)) (node (lf 8486466154191170060422) (lf 981886980865081402) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 6936615359831718608908) (lf 1859787) (lf 1859787))) (node (node (lf 42333143932939) (lf 86869874556935) (lf 42333143932939) (lf 42333143932939)) (node (lf 95119232770189) (lf 837756396002263070) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302181903) (lf 117656200675414) (lf 5302181903) (lf 5302181903)) (node (lf 7852564533) (lf 1044956069225103372) (lf 7852564533) (lf 7852564533))) (node (node (lf 83417800140907063963435012) (lf 8321941509) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 94564443078700) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1022408384810631188) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 6789140490831622602772) (lf 3326223) (lf 3326223))) (node (node (lf 4093878285) (lf 125351842578439) (lf 4093878285) (lf 4093878285)) (node (lf 69823216705583) (lf 117653516173364) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 1044959919260631078) (lf 1876195) (lf 1876195)) (node (lf 3195205) (lf 990895282181341206) (lf 3195205) (lf 3195205)))) (node (node (node (lf 122887) (lf 86870344319004) (lf 8560226102284798001212) (lf 122887)) (node (lf 7046766631) (lf 116555749425180) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 963882476886474828) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 8559955859918876213260) (lf 15906676941) (lf 15906676941))) (node (node (lf 81604190059559036492267526) (lf 94566926483500) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189349415) (lf 918821193858514974) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 125352782102624) (lf 1728595) (lf 1728595)) (node (lf 2023641) (lf 7305586271203111387150) (lf 2023641) (lf 2023641))) (node (node (lf 7895918115861830975622) (lf 112159112429644) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 1035922480751755308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384969) (lf 1022408384944848918) (lf 14564384969) (lf 14564384969)) (node (lf 3211553) (lf 7674674278363839266836) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 86867861291036) (lf 4228112411) (lf 4228112411)) (node (lf 1564857) (lf 7516979252) (lf 1564857) (lf 1564857)) (node (lf 9003056068993060733092) (lf 1130517868027969592) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260753) (lf 7674692296060883664922) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187975) (lf 119855827861532) (lf 8560226107782356140102) (lf 1187975)) (node (lf 15637881001) (lf 7516979228) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 117656200593486) (lf 13758980235) (lf 13758980235)) (node (lf 62129454063665) (lf 6936723446222775697420) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 139277) (lf 95666572345390) (lf 139277) (lf 139277)) (node (lf 131403519221927) (lf 981871586628550686) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308436063486623812) (lf 666609717308719116) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065756268) (lf 7674593210272011567118) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393367) (lf 8456355847) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 918829986730311726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832845012) (lf 1022420479841370138) (lf 14832845012) (lf 14832845012)) (node (lf 3522861) (lf 990899680093700116) (lf 3522861) (lf 3522861))) (node (node (lf 6509813789) (lf 963865983540641820) (lf 6509813789) (lf 6509813789)) (node (lf 1613893) (lf 116556688949302) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 1022425979815510078) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 8560118002699601379364) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 990896382766727206) (lf 286739)) (node (lf 55528894341157) (lf 6442893340) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 963872580610670650) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 120960238510160) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 86865042718727) (lf 1812062219) (lf 1812062219)) (node (lf 24741897609229) (lf 7895990176750040891422) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 116556554829908) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 7969849200743446724620) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 8456142855) (lf 14161191059) (lf 14161191059)) (node (lf 11879702697) (lf 94565516607532) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 1022408384407977998) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 6936651393026784149524) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868939) (lf 125351037239303) (lf 120409073868939) (lf 120409073868939)) (node (lf 33538661785629) (lf 95665968349230) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523538511) (lf 124809335046180) (lf 8523538511) (lf 8523538511)) (node (lf 3359035) (lf 7674593214670058078230) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3506557) (lf 990896383974686776) (lf 1597603)) (node (lf 96218610196643) (lf 112157702848540) (lf 96218610196643) (lf 96218610196643)) (node (lf 4899528773) (lf 102262098362426) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 990869992742436876) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 80999653353768227677749252) (lf 94561490010119) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 86868935229470) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 117656200904790) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547861) (lf 7010429358823966933006) (lf 16443547861) (lf 16443547861))) (node (node (lf 954846693886673028) (lf 8456159239) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538930286629) (lf 963864884700430380) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068054) (lf 846758100450377748) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293461) (lf 7674584206371291693076) (lf 3293461) (lf 3293461))) (node (node (lf 2080595991) (lf 126452763705446) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672799) (lf 8456355892) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 1022424879364341808) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 7674737329858134196246) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 95666571690012) (lf 990900782423916606) (lf 1171591)) (node (lf 3825606697) (lf 1026938369496236060) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 112158508318796) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 7010438364923710062604) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938927759) (lf 95666437537838) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189316623) (lf 86867861684254) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 8322416736) (lf 14430150867) (lf 14430150867)) (node (lf 2007225) (lf 8559964868217642598414) (lf 2007225) (lf 2007225))) (node (node (lf 1253401) (lf 112158642372615) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 95661135921198) (lf 31339772813353) (lf 31339772813353)) (node (lf 977398781112287384) (lf 1022424877619511318) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178789) (lf 7010609506107596963860) (lf 3178789) (lf 3178789))) (node (node (lf 87421577519247) (lf 94561624227868) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 125352782102580) (lf 1548465) (lf 1548465)) (node (lf 108203214782563847118798918) (lf 1044959920468590648) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473749) (lf 990896381961420826) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1187973) (lf 125351036682245) (lf 1044956073788506192) (lf 1187973)) (node (lf 3020251171) (lf 125352647884828) (lf 3020251171) (lf 3020251171)) (node (lf 44535388921869) (lf 125351037239374) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 6936768482219049484300) (lf 974965) (lf 974965))) (node (node (lf 663569) (lf 112159112134708) (lf 663569) (lf 663569)) (node (lf 105015105872015) (lf 1035914782559698974) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486509076) (lf 1022407284762116108) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14020088513050675347516) (lf 7674638246268285353998) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139161) (lf 1026937272199315540) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 1035923578652573742) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305367) (lf 1022431474957811738) (lf 6510305367) (lf 6510305367)) (node (lf 3211569) (lf 990910675210141716) (lf 3211569) (lf 3211569))) (node (node (lf 1297053187236364304) (lf 102258474123292) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 55531042054213) (lf 119854284357686) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 124809335259198) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375461) (lf 990896382632509476) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 7010609521500759752752) (lf 1204357)) (node (lf 125905692565667) (lf 918836583665713180) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 102263037739066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 1130531063778312272) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 86870478929950) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 86865042898974) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 116556689277012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 990899679556829196) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 116557158711350) (lf 12013756563) (lf 12013756563)) (node (lf 797232803100295312) (lf 1026915279751790636) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5973401623) (lf 1022424877082640398) (lf 5973401623) (lf 5973401623)) (node (lf 3244301) (lf 990874391325884436) (lf 3244301) (lf 3244301))) (node (node (lf 981886983952621706) (lf 8926494816) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11658617006051033448476) (lf 8456159284) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12913288357932064948254) (lf 1022420480646676518) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3522875) (lf 990888685111476246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3408255) (lf 7969849227131725791292) (lf 172037)) (node (lf 8486285992611741450374) (lf 6443089948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1035930177333149754) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 6124985642184786214924) (lf 7584194637) (lf 7584194637))) (node (node (lf 95117487743115) (lf 918828890909671468) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884109) (lf 7896044219945569435678) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553901350691461298454544) (lf 119855223930970) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 8559955861018387841038) (lf 7986798679) (lf 7986798679))) (node (node (lf 84022336846697872777953286) (lf 102263507648570) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337380) (lf 981879284283686956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 1022425976996937748) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 990883187419037716) (lf 3227927) (lf 3227927))) (node (node (lf 2080563215) (lf 8926511216) (lf 2080563215) (lf 2080563215)) (node (lf 12819325103) (lf 981902372551442484) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 1022435874480783408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 1044956069896192022) (lf 3342663) (lf 3342663)))) (node (node (node (lf 139271) (lf 3624108037) (lf 1044956072580546622) (lf 139271)) (node (lf 11879653543) (lf 117656200593436) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 112158642765900) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 6493947545257412608012) (lf 8523735143) (lf 8523735143))) (node (node (lf 783705509597364358) (lf 954858787440328750) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34637770711055) (lf 7896161313535881281566) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 125352782200932) (lf 14698602707) (lf 14698602707)) (node (lf 15638143161) (lf 6936669404126758780942) (lf 15638143161) (lf 15638143161))) (node (node (lf 5972893719) (lf 117656804573262) (lf 5972893719) (lf 5972893719)) (node (lf 1405154423445192728) (lf 837765192095285294) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 121510733439131) (lf 1022435872735952918) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309861) (lf 990895282047123476) (lf 3309861) (lf 3309861))) (node (node (lf 855771350710796430) (lf 981879282806915100) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5033730115) (lf 8456732724) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 1022425979681292348) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227993) (lf 1044956070164627482) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253521) (lf 9060614172) (lf 1253521) (lf 1253521)) (node (lf 3959775243) (lf 8322416668) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386380) (lf 125352782102606) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974931) (lf 7969786150348663422988) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 6442876933) (lf 14026940559) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 8486529181489698734110) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237829) (lf 1022420478901846028) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 7674692289463813898254) (lf 3195139) (lf 3195139))) (node (node (lf 50029859676187) (lf 116557159055444) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150620029098) (lf 963865986225324078) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510272591) (lf 138003474497562) (lf 6510272591) (lf 6510272591)) (node (lf 3375413) (lf 6789095455934860443670) (lf 3375413) (lf 3375413))) (node (node (lf 1297089471254298640) (lf 117653515960348) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 97926681115943860034904068) (lf 8322285622) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257893) (lf 1022431477776384068) (lf 15638257893) (lf 15638257893)) (node (lf 3506533) (lf 6789194543922755797030) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 7674674288259443916838) (lf 90119)) (node (lf 11476967587) (lf 8321925148) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 126452293746742) (lf 125907840344261) (lf 125907840344261)) (node (lf 1049465172316979368) (lf 1022431477910601798) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1646761) (lf 8926511132) (lf 1646761) (lf 1646761)) (node (lf 11745452195) (lf 774706003769131038) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 8456732750) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 7010609501709550452748) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 126452897726516) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 86869875327006) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206549) (lf 1022435872064864268) (lf 134705007206549) (lf 134705007206549)) (node (lf 3514795) (lf 990896381156114446) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 117656670568534) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 95665833902126) (lf 1548349) (lf 1548349)) (node (lf 8523620383) (lf 1022420480512458788) (lf 8523620383) (lf 8523620383)) (node (lf 3424567) (lf 990876590483390486) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3187075) (lf 7969930285327948841008) (lf 1335431)) (node (lf 1026915284114751620) (lf 102262098051100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044291) (lf 963872582355566650) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 5534662810227242549260) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 86868935032837) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 1026907583170379806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 1035945568885276758) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566549) (lf 7969930265536739541004) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801122323) (lf 126452763508790) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 837764097012875308) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 1044959917650018318) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244303) (lf 7674539170375017906196) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025429) (lf 1035953267547095140) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576148511) (lf 112155421147188) (lf 34638576148511) (lf 34638576148511)) (node (lf 827491) (lf 1130517866820010022) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 7305757412386998288406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 8926265351) (lf 990900782289698876) (lf 1351813)) (node (lf 2751782949) (lf 116554675683356) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 112158508171340) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 7231790286609372577804) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891447050372) (lf 1026915281966759980) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 7896125284738862252062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027423888) (lf 119855224062042) (lf 14027423888) (lf 14027423888)) (node (lf 2023639) (lf 6936651389728249266190) (lf 2023639) (lf 2023639))) (node (node (lf 118208171548823) (lf 102263507894330) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930775) (lf 1026915280557473836) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438467608) (lf 1044959918052671508) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277083) (lf 7969786154746709934100) (lf 3277083) (lf 3277083))) (node (node (lf 516127) (lf 837756396002066460) (lf 516127) (lf 516127)) (node (lf 12819341489) (lf 119855223881780) (lf 12819341489) (lf 12819341489)) (node (lf 9003074085041039229124) (lf 1022424879901212728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457359) (lf 990888685379911706) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598041) (lf 116557158711324) (lf 8560226106682844512324) (lf 598041)) (node (lf 15637749925) (lf 119855223881756) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 117654187327566) (lf 6107521035) (lf 6107521035)) (node (lf 16040911023) (lf 8559982881516640485388) (lf 16040911023) (lf 16040911023))) (node (node (lf 139279) (lf 95666438012974) (lf 139279) (lf 139279)) (node (lf 97318524510351) (lf 963857188119035934) (lf 97318524510351) (lf 97318524510351)) (node (lf 1744981) (lf 124805710831654) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 7969732108252646506510) (lf 1007675) (lf 1007675))) (node (node (lf 729113) (lf 8926494798) (lf 729113) (lf 729113)) (node (lf 34638710399003) (lf 837765194645454894) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 1022408385213284378) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 990896381558767636) (lf 3260711) (lf 3260711))) (node (node (lf 855771350710796430) (lf 94566456066076) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624729795) (lf 7516831798) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 124809335242812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 6936804524210208047140) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 7674692302657953431590) (lf 155659)) (node (lf 8338730055520019054755) (lf 5234933788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 918836583800078394) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 892971) (lf 1044959921408114758) (lf 892971) (lf 892971))) (node (node (lf 1812045835) (lf 86870344499230) (lf 1812045835) (lf 1812045835)) (node (lf 1417261) (lf 783713200071098398) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1026937269984690260) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 990895281510252556) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 8926494772) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 837764092583641132) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9002984002601856041108) (lf 1022399588314824718) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 990910674807488526) (lf 3211529) (lf 3211529))) (node (node (lf 120407194820747) (lf 117656804900950) (lf 120407194820747) (lf 120407194820747)) (node (lf 33539064438813) (lf 1035923580263383086) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523571279) (lf 1022431475628900388) (lf 8523571279) (lf 8523571279)) (node (lf 3227961) (lf 6789149499130388987926) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597579) (lf 3416479) (lf 7969840217733447778360) (lf 1597579)) (node (lf 56628540203047) (lf 963882476215304220) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789254) (lf 981886981804605498) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859755) (lf 7010402336126691033100) (lf 1859755) (lf 1859755))) (node (node (lf 24740957921293) (lf 86870479323166) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059277) (lf 86866653528094) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364581849158054887438) (lf 1026938371241181270) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7852433461) (lf 5534689832924518449166) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980732527781374738436) (lf 8926494774) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 94566456344620) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 792714904921833492) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178773) (lf 6936714443421567451156) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 125353252061284) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705567) (lf 6443089972) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892579) (lf 1022418282294476848) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 7674701301061115166742) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 94566925828124) (lf 990910677894496316) (lf 188423)) (node (lf 3288670245) (lf 116556688949276) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 963882478899740748) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 5682272791614206427148) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370651179753903570950) (lf 94566926499884) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994347) (lf 954849988058923038) (lf 34637904994347) (lf 34637904994347)) (node (lf 5839167571) (lf 126451354222688) (lf 5839167571) (lf 5839167571)) (node (lf 2023609) (lf 7674521152677973508110) (lf 2023609) (lf 2023609))) (node (node (lf 963853893275631750) (lf 112159112527948) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 94566322405420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 1022418280549646358) (lf 14564384921) (lf 14564384921)) (node (lf 3244321) (lf 7969822183543728963604) (lf 3244321) (lf 3244321))) (node (node (lf 2080563215) (lf 86868935032860) (lf 2080563215) (lf 2080563215)) (node (lf 1564849) (lf 8322285620) (lf 1564849) (lf 1564849)) (node (lf 9003074083391570215076) (lf 1022435875017654328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 7969840201240773361690) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253511) (lf 8926265372) (lf 8560262136579375169606) (lf 1253511)) (node (lf 8560118009301034123428) (lf 8322285596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504387) (lf 119853210615886) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992464) (lf 7010510422517748121612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 8925921332) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155279) (lf 981871587702292510) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544182333624451366932) (lf 1022398488668962828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14020088513050675347516) (lf 7969741115451901263886) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877015) (lf 9060728910) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 918829987938271278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832845004) (lf 1022421579353014298) (lf 14832845004) (lf 14832845004)) (node (lf 3457327) (lf 990900779605344276) (lf 3457327) (lf 3457327))) (node (node (lf 6509813777) (lf 95663954444316) (lf 6509813777) (lf 6509813777)) (node (lf 55530505150531) (lf 117654187327542) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498665) (lf 1022431477373730878) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162463) (lf 7674692301558441803812) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 990906278371524646) (lf 548899)) (node (lf 88253503491431971867082756) (lf 7516635164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 102261024473146) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 124809335406672) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 837756401035460638) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 783713203023888414) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960629901) (lf 116556689047636) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056403) (lf 990896381021896716) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 102263507337270) (lf 10403111059) (lf 10403111059)) (node (lf 11879702673) (lf 94566321913900) (lf 11879702673) (lf 11879702673)) (node (lf 5973401683) (lf 1022413881966198798) (lf 5973401683) (lf 5973401683)) (node (lf 3326217) (lf 7010438369321756573716) (lf 3326217) (lf 3326217))) (node (node (lf 837756402512576650) (lf 126450683084807) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810925) (lf 6442893364) (lf 68723570810925) (lf 68723570810925)) (node (lf 5839118367) (lf 1044959919126413348) (lf 5839118367) (lf 5839118367)) (node (lf 3391803) (lf 7969741119849947774998) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7969930289725995352120) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 112158642372636) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 102262903668794) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 5534689831825006821388) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 94561624227845) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 86869740535838) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 1026940568519573594) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 7674512145478718750734) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558232961156) (lf 9060728886) (lf 116558232961156) (lf 116558232961156)) (node (lf 33538930286613) (lf 8412679162496524402732) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 1022420479438716948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326229) (lf 990882087907393556) (lf 3326229) (lf 3326229))) (node (node (lf 2080595983) (lf 126452897923174) (lf 2080595983) (lf 2080595983)) (node (lf 69823216607263) (lf 116554675683380) (lf 69823216607263) (lf 69823216607263)) (node (lf 59930430971941) (lf 1022425978875985968) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162439) (lf 990900779739562006) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 8925904924) (lf 7969930293024530235454) (lf 1237127)) (node (lf 7046832169) (lf 1035945568885194780) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 112158642536524) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 7674521151578461880332) (lf 8523751535) (lf 8523751535))) (node (node (lf 96217938911371) (lf 837765197128482862) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060967) (lf 86868935426078) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698586323) (lf 8456634464) (lf 14698586323) (lf 14698586323)) (node (lf 1908953) (lf 6125012664882062114830) (lf 1908953) (lf 1908953))) (node (node (lf 1677910037) (lf 112159246762060) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 837765192095268910) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 1022425977131155478) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 7231970434992514236436) (lf 3195173) (lf 3195173))) (node (node (lf 105014032031895) (lf 837764092583575580) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515697) (lf 126452293746740) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798886) (lf 1022421581634715708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 990900780007997466) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253509) (lf 125353251864604) (lf 1044956074325377112) (lf 1253509)) (node (lf 3959791659) (lf 125352782102556) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 7516979278) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 7010555458514021908492) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 9060335668) (lf 5436219409) (lf 5436219409)) (node (lf 131403384938639) (lf 86868935573534) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530437) (lf 1022408384273760268) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436585663037500) (lf 990888684574605326) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 972878684850667668) (lf 116557158940756) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399648923) (lf 95665833754670) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510305359) (lf 1130517866014703642) (lf 6510305359) (lf 6510305359)) (node (lf 3244337) (lf 1044956069761974292) (lf 3244337) (lf 3244337))) (node (node (lf 10625756948515482959888) (lf 112155286732828) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 55531042086981) (lf 125351037239350) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 138003474792510) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391845) (lf 990899681167441956) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 7674692308155511570480) (lf 1335429)) (node (lf 125905692598437) (lf 102259816349724) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848774) (lf 954865382027067450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941731) (lf 124809335472216) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 963857190736281630) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 837756396002246686) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 981902372954128470) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 8560172032700990390284) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 117656670355510) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 94566456148012) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1022425976594284558) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 6051225691885624573972) (lf 3260685) (lf 3260685))) (node (node (lf 981886983751221386) (lf 8322285575) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107373) (lf 102261024309300) (lf 12685107373) (lf 12685107373)) (node (lf 6510288977) (lf 1022421580158320678) (lf 6510288977) (lf 6510288977)) (node (lf 3195197) (lf 7674674279463350894614) (lf 3195197) (lf 3195197)))) (node (node (node (lf 303109) (lf 3441023) (lf 7674728343549600366652) (lf 303109)) (node (lf 1035920284480454790) (lf 7516831772) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 102262903799866) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 6493920523659648335884) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552835723) (lf 94566926106668) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 837756398552432670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461164236816) (lf 8486529214475047567450) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798647) (lf 5682272792713718054926) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517438318590189256710) (lf 102261024309255) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 1026915279752134700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 1022431474555158548) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 6789194534027151147028) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 9060728944) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 117654187327540) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076771388835266596) (lf 124809335144496) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375437) (lf 990882088310046746) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598023) (lf 8925921308) (lf 7674737355146901635140) (lf 598023)) (node (lf 12416524455) (lf 119853210615836) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 116554675683406) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 6936669403027247153164) (lf 7449927759) (lf 7449927759))) (node (node (lf 783713206245908614) (lf 95663954444293) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 91276186993368266130636814) (lf 954849988864278558) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134467) (lf 125352782299236) (lf 14430134467) (lf 14430134467)) (node (lf 1108019664322756792) (lf 7010456380421731205134) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 204821) (lf 119855693643854) (lf 204821) (lf 204821)) (node (lf 1405154423310975000) (lf 95663954509870) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 121510733373595) (lf 124809334931478) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326245) (lf 8560136008302017871892) (lf 3326245) (lf 3326245))) (node (node (lf 87421510402190) (lf 94564442800156) (lf 87421510402190) (lf 87421510402190)) (node (lf 5570601027) (lf 102261024309302) (lf 5570601027) (lf 5570601027)) (node (lf 131407143297191) (lf 1022431477239513148) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 6936723459416915230756) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384593) (lf 8321728517) (lf 1384593) (lf 1384593)) (node (lf 11745468587) (lf 8456634396) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 126451354222670) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974899) (lf 990888684440387596) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 8926265396) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 1026907584915603486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510599237781) (lf 1022421578413490188) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260675) (lf 7969840194643703595022) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 116556688949255) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 981880382721572910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523620439) (lf 1044959918455324698) (lf 8523620439) (lf 8523620439)) (node (lf 3424565) (lf 6936669408524805292054) (lf 3424565) (lf 3424565))) (node (node (lf 1297089471120080912) (lf 6442876956) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 117111478853827) (lf 8456503350) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638257865) (lf 1130517868833275972) (lf 15638257865) (lf 15638257865)) (node (lf 3408231) (lf 6936768496512700645414) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 990893084231794726) (lf 155655)) (node (lf 12013838499) (lf 8456142876) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 8322416694) (lf 125908377247941) (lf 125908377247941)) (node (lf 909421) (lf 1130517868967493702) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767374980) (lf 8455946247) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 8412490003615593103390) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 963886874932985940) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007267) (lf 7231970430594467725324) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 7516618757) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688721) (lf 6862972516317008347180) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002018649834406084) (lf 124809334849548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 990900779202691086) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776339) (lf 117656200593413) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 95665968119854) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107619407) (lf 1022421580024102948) (lf 6107619407) (lf 6107619407)) (node (lf 3522871) (lf 6936714444521079078934) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3219847) (lf 990906279042613296) (lf 1597575)) (node (lf 1026915284316102788) (lf 102262903357468) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 963880284776317062) (lf 963872583295090746) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958091) (lf 6124958620587021942796) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 86870345089054) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 86869740519454) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747535) (lf 117655261151318) (lf 7449747535) (lf 7449747535)) (node (lf 8389566517) (lf 990906276626694156) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004497941) (lf 8926396470) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840803) (lf 837764097147093036) (lf 3959840803) (lf 3959840803)) (node (lf 119311441649815) (lf 1022401787740766228) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 990876590349172756) (lf 3260687) (lf 3260687))) (node (node (lf 1946329101) (lf 1035953267681312868) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705591) (lf 112156629106740) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 1022435873809694758) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 7674692293861860409366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 126452897726469) (lf 7969930291925018607676) (lf 1613957)) (node (lf 3288670247) (lf 1026937269984591900) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 112158642389068) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 7674512144379207122956) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891648401540) (lf 1026915282100977708) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 918821191845249054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027391120) (lf 125351842578528) (lf 14027391120) (lf 14027391120)) (node (lf 16577781975) (lf 7010438366023221690382) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 954875280114745420) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 1026915281362780204) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210304249880) (lf 1022401787874983958) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3490077) (lf 990888684977258516) (lf 3490077) (lf 3490077))) (node (node (lf 17044242358287) (lf 86866653331484) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 125351037239348) (lf 1564861) (lf 1564861)) (node (lf 9003074085041039229092) (lf 1022425979412856888) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178833) (lf 990893083426488346) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598057) (lf 117656670355484) (lf 8560262135479863541828) (lf 598057)) (node (lf 12416589993) (lf 125351037239324) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1026938369496236110) (lf 13758980291) (lf 13758980291)) (node (lf 16040902830) (lf 990882087370522636) (lf 16040902830) (lf 16040902830))) (node (node (lf 3288473615) (lf 95666572230702) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155303) (lf 963857189998084126) (lf 105015240155303) (lf 105015240155303)) (node (lf 46734814781461) (lf 124807724097604) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 6936723447322287325198) (lf 2056411) (lf 2056411))) (node (node (lf 5973155865) (lf 8456355845) (lf 5973155865) (lf 5973155865)) (node (lf 34638576115739) (lf 837765196524503086) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020317460381850) (lf 1022413882771505178) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440941) (lf 8560145015501272629268) (lf 3440941) (lf 3440941))) (node (node (lf 2080612377) (lf 95661135872028) (lf 2080612377) (lf 2080612377)) (node (lf 14161600707) (lf 8456355894) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 1044959920737026108) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 7010591500505180471332) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 7969840207837843128358) (lf 286731)) (node (lf 1351717) (lf 117653515976732) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 918836585008037946) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909411) (lf 1022435876628267088) (lf 909411) (lf 909411))) (node (node (lf 2885787659) (lf 86865042718725) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131685) (lf 6862972508620426952734) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 1035944469373648980) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 8560136003903971360780) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 8456142853) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914660876304) (lf 94564442865708) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002017000365523092) (lf 1022401787338113038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 6051207677487115059220) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 119855693693018) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860077) (lf 95665834033198) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107553823) (lf 1130517866685792292) (lf 6107553823) (lf 6107553823)) (node (lf 3277113) (lf 6936723451720333836310) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3441021) (lf 990895284463042616) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 981896874993221660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 1026922976333529146) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056395) (lf 7674485122781442850828) (lf 2056395) (lf 2056395))) (node (node (lf 42333143965709) (lf 783720902088310828) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 963857187447685150) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1035945570495938646) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 6124985643284297842702) (lf 2007269) (lf 2007269))) (node (node (lf 83418980840616371656237060) (lf 8456159237) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 102266595197074) (lf 954857685445673004) (lf 102266595197074) (lf 102266595197074)) (node (lf 1108004270019068102) (lf 1022413882368851988) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195157) (lf 7010501419716539875348) (lf 3195157) (lf 3195157))) (node (node (lf 10478020865789331144716) (lf 125353252077668) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638307647519) (lf 126450682937396) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859779) (lf 1022420481317765168) (lf 1859779) (lf 1859779)) (node (lf 3260741) (lf 990896381692985366) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 94567060045852) (lf 1044956072446328892) (lf 319495)) (node (lf 3825541157) (lf 981902372551442460) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1026932871938179148) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 6124994649384040972300) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723237347941498886) (lf 95666437521454) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 963857187447881758) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107603027) (lf 126452159529056) (lf 6107603027) (lf 6107603027)) (node (lf 2007273) (lf 7969669057857863204878) (lf 2007273) (lf 2007273))) (node (node (lf 963857191877664902) (lf 112158642372613) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730988573316399126) (lf 94566456623148) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368585) (lf 1022420479572934678) (lf 14564368585) (lf 14564368585)) (node (lf 3277089) (lf 990893083023835156) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 86869874556956) (lf 4228112407) (lf 4228112407)) (node (lf 12685090993) (lf 8456503348) (lf 12685090993) (lf 12685090993)) (node (lf 1892455) (lf 124809335210040) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 990895282449776666) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384583) (lf 6442680327) (lf 990910679236673616) (lf 1384583)) (node (lf 1400875) (lf 8456503324) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 119854284357710) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992432) (lf 7969741114352389636108) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 9060139060) (lf 5435957261) (lf 5435957261)) (node (lf 131403519221903) (lf 981871588641816606) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063486623764) (lf 1022399588180606988) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756220) (lf 990883187016384526) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416393365) (lf 116557158809684) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 963865983540903982) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 121510666338508) (lf 1022424877887946778) (lf 121510666338508) (lf 121510666338508)) (node (lf 3522863) (lf 7969930269934786052116) (lf 3522863) (lf 3522863))) (node (node (lf 6509797401) (lf 95665967710236) (lf 6509797401) (lf 6509797401)) (node (lf 55531042021443) (lf 1035945568885194806) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243913) (lf 1130517868430622782) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 990895283120865316) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 990893084902883376) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8321941532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1035930175722340410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 138003474939984) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 86866653331461) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 783713204902936606) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 116556554960980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056371) (lf 8560145011103226118156) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 112159112134710) (lf 12013723795) (lf 12013723795)) (node (lf 11879686313) (lf 94566456131628) (lf 11879686313) (lf 11879686313)) (node (lf 5973401671) (lf 1022418280012775438) (lf 5973401671) (lf 5973401671)) (node (lf 3178765) (lf 7674521155976508391444) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 8926396512) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723570810909) (lf 7516635188) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523538463) (lf 1022413883576811558) (lf 8523538463) (lf 8523538463)) (node (lf 3440955) (lf 990883187553255446) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3359103) (lf 990906279579484216) (lf 1089541)) (node (lf 127005338427555) (lf 117653516173340) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 102263037886522) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 5682263784414951669772) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 94566925910060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 86869874753566) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 119854284406874) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 7969660050658608447502) (lf 8523800663) (lf 8523800663))) (node (node (lf 116558434312324) (lf 918836587491065914) (lf 116558434312324) (lf 116558434312324)) (node (lf 31339638464533) (lf 963864886713696300) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270018969750) (lf 1022421578950361108) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162391) (lf 6936723450620822208532) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 8926494832) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 1026937269984591924) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731139018789) (lf 1022431476434206768) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 7969930271034297679894) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3489890311) (lf 990906279982137406) (lf 1368199)) (node (lf 7046897705) (lf 117655261069340) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1026932873548824652) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 7969669056758351577100) (lf 7584211023) (lf 7584211023))) (node (node (lf 6420178585566483398790) (lf 918829990421299246) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 86869740732446) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916739) (lf 8456732768) (lf 14295916739) (lf 14295916739)) (node (lf 1908921) (lf 6493947546356924235790) (lf 1908921) (lf 1908921))) (node (node (lf 204823) (lf 116557158711374) (lf 204823) (lf 204823)) (node (lf 11511025036863824265240) (lf 1026916379263402030) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107521051) (lf 1022431474689376278) (lf 6107521051) (lf 6107521051)) (node (lf 3227941) (lf 7674692292762348781588) (lf 3227941) (lf 3227941))) (node (node (lf 105014032031887) (lf 94563234840604) (lf 105014032031887) (lf 105014032031887)) (node (lf 104466222612656) (lf 8322416692) (lf 104466222612656) (lf 104466222612656)) (node (lf 108203214782563297027211302) (lf 1130507972691607612) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178841) (lf 990906277566218266) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384581) (lf 125351036682247) (lf 1384581) (lf 1384581)) (node (lf 3959808043) (lf 126451354222620) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 8322285646) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958515) (lf 7231916387398939181068) (lf 958515) (lf 958515))) (node (node (lf 9731956877) (lf 116557158711348) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 86869740879902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307530389) (lf 1022413881831981068) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529086) (lf 7969822180245194080270) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 116557293158484) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 95665967972398) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523620443) (lf 1022435873004388378) (lf 8523620443) (lf 8523620443)) (node (lf 3260721) (lf 6125012669280108625942) (lf 3260721) (lf 3260721))) (node (node (lf 1297089471254331416) (lf 5234917404) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 97926090784102505085681668) (lf 126450683084854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282128667113555558440) (lf 1044959920871243838) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424613) (lf 7969930278730879074340) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 7969840213335401267248) (lf 1597573)) (node (lf 774711505958748292) (lf 963872580610506780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118210990497987) (lf 954865383100809274) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056429) (lf 1044959922616074328) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 86867861291013) (lf 11476787339) (lf 11476787339)) (node (lf 90671650296583557193433100) (lf 86866653511710) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854107422429315212) (lf 981902374027870294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 7674737324360576057356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 119855693643830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7527109346167288709164) (lf 3691421747) (lf 3691421747)) (node (lf 5839151175) (lf 1022431474152505358) (lf 5839151175) (lf 5839151175)) (node (lf 3293453) (lf 6936669407425293664276) (lf 3293453) (lf 3293453))) (node (node (lf 1946378261) (lf 8926511200) (lf 1946378261) (lf 1946378261)) (node (lf 12685099180) (lf 102262098051124) (lf 12685099180) (lf 12685099180)) (node (lf 794713) (lf 1022424878693253158) (lf 794713) (lf 794713)) (node (lf 3244349) (lf 7969822184643240591382) (lf 3244349) (lf 3244349)))) (node (node (node (lf 565253) (lf 3473791) (lf 990899682778054716) (lf 565253)) (node (lf 1035923583082487942) (lf 8322138140) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 102263038017594) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 6789068428839538032652) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552868493) (lf 954857687928700972) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 837756400431480862) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027423944) (lf 1026940569324912730) (lf 14027423944) (lf 14027423944)) (node (lf 7986667575) (lf 6124994650483552600078) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 1026922978548154426) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 94565516967980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332377) (lf 1130517865612050452) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 6936768486617095995412) (lf 3293463) (lf 3293463))) (node (node (lf 253975) (lf 8926511228) (lf 253975) (lf 253975)) (node (lf 12819226783) (lf 117656200593460) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132933) (lf 1044959919931719728) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440973) (lf 7010510430214329516058) (lf 3440973) (lf 3440973)))) (node (node (node (lf 204817) (lf 102263507337244) (lf 8560181070686570725444) (lf 204817)) (node (lf 15637749927) (lf 1026940568519524380) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 116555749425230) (lf 6107537483) (lf 6107537483)) (node (lf 7449927727) (lf 7010456379322219577356) (lf 7449927727) (lf 7449927727))) (node (node (lf 783713206178758790) (lf 95666437881902) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957880799342247591950) (lf 954849989938020382) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430134419) (lf 126452293828710) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 7231817309306648477710) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 8926265422) (lf 3825410069) (lf 3825410069)) (node (lf 1515689) (lf 95665028251694) (lf 1515689) (lf 1515689)) (node (lf 1126020867820241098) (lf 138003474464790) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162407) (lf 7231979442191768993812) (lf 3162407) (lf 3162407))) (node (node (lf 104464276209814) (lf 1026915279751708700) (lf 104464276209814) (lf 104464276209814)) (node (lf 97322144410151951708749891) (lf 102263037575222) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394310) (lf 1130517868296405052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293529) (lf 6789194542823244169252) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646737) (lf 8926494748) (lf 1646737) (lf 1646737)) (node (lf 11611234467) (lf 8456732700) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531337228) (lf 126452293746766) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811059) (lf 6936804511016068513804) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 6442876935) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 1035914784170360862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307415701) (lf 1022424876948422668) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326211) (lf 990895281644470286) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 117654187327493) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 981880384734838830) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510272543) (lf 1022408385884373028) (lf 6510272543) (lf 6510272543)) (node (lf 3473717) (lf 7010456384819777716246) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 125351036878876) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1035953265466703926) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257833) (lf 1022435875822960708) (lf 15638257833) (lf 15638257833)) (node (lf 3424615) (lf 7674638259462424887334) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p28469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c06b40d980a60362063c041018d04ce0218132829301540a44137808604da2e3c5ab0b8d172e2d585ca8bc716b42f145e18b5a17822efc5ad0bbd087e022821e844f01141134223808a088a112c0450449102e023840a8813011c204440f808e103a206c04708191046023841086f71ba41bd437d8dd20df21bfc6e906fd0e063748380a1131b7c84445c98b5617222e6c5ab0b9941ee373907aa2bf01148af423b80ae08ea83fc04720fd1be637c801687cf10ac2d783e70d3d45d6316828b05121a7c26ec4dd09be00d28b9c62d22e545060b0803f228145ce31580a721f145c61f28428a2df014c02b82faa2db190c10982a0a2d716c43168223058131a68b585810afa31a28b5cc770b2632a28b4ce95034e3d928b3c4df22c545960cf81a71cc5458e2a68534a2c31ac426a869ea2bf01bc01282228de71b7c379515d8b4e197c35e915ca2b709dc1d5915aa2bb08b42ea515b8cc63d9e36f8f669fcb1a8c31f86ed8dbe1bb27eec7931e3d3e1e7f28f87068e3f723b4c8170ed1435602180451a6a361419b8dc08ddf1b7c377508384ee420a7b3c6ed106f435441b47c5902e1f1274bcf67034e3a5a3c9c19f034e3972379c6f30f2545062749140a2b30cbc34f47f98dca09dc1d183688eff0cec3fc88170efd455e1098d84a2ab09146d5513fa27e01a28a9c2e505da0e0a8a8c069227e02e28a7c5490a5d453640b87f88e1f207c38780688ea31f340fa87a50ea1447688e8068a2971fdc411882ea293149c0f1512b83f644ac2a24737904a1cda8a3c1f5225344a439d5141a28204b43ec872f904e1cba8a2c38b1641450e58b838b164d450621e8546a27f1c64386513d8e9a07f2394c7790fde1ca289dc107027944e689c85730aea15dc6355139a27231e42c38caaa27316242c68c64a26f31b42c98c9c98e332842bd8c7098c715f42c08c62a26b05b40a4513399ae44c665c858919512e66190832517311e164118784a25f1aac40dc82310361a0a3edc81f0fb544b63a48721904a1c82895c7db2253207c3a64719904e1c62893c347219d44961c7838b1161319e2c4858d18cd448e3e784eea243151c388c0690e221f7288ed11d0e1d447e3ed911d903e1f224d8c05306011d5e40f87568a2326bc4d88086833703ec043417382e6021a0ccc19b00520662284c5090d1214423f5c32d065643f23cdc79b0f4e1faa88dc101010d44663d3879a9003205c40050df8dca0e9c86f51178dca0c941d28368906f20dc3c986f78dc21bdc33e8368a22b425441450e18b4e4382889c0f901b14446345832b0a0e0ffc01a510f8c9202c4849510188a6021a83dc46909aa15a42b250798dd241e41c0907b06560cb48804743904a1d0a886c74f21ff1c4403450798dd218c4144828b20f120363a6878d903e1e323c8c7ef0f211866406861890571ba434e832b065a43fc2b347018e0220aa885c4b30ce14426374828707760dfa883c2870c651f8e41c87e2a19b01a4866835ca20b04540a844d989ae136401a50f78dd243da29bc6e9031e43d2298c5370d1e14c2881c6630dc21ae41d886f68dd71b84375876f0dc21ad432d86f68baf169c2eb46f58c8a1a9437a480b84be09642e3423b8b5a16c411d47098e12202c30c47e98c3220a441c880a8e0b1c143f4510188de43fa052c0a5032243fe2368034a1fb11ac2338034a1f700c40cb50f98b5e16c401a50f7877a0e0a87ac4db0acd43ce41887c1902e1f02878c63d09661174058847aa1df19bc876c82b105a204a7f3c25704a23f9a875d07d102142de32790b6a1d31954873c6e10ded439614382fca1c716ac32690b68edf435441b47078e0e1dba3ffc8230ffd438620a85d6a1bf0c941b450dd8c72436e36f86eaa1b312bc33650d78fc6435641c88288edb205c3b650d38472199411e50d180ae08e433290a2a19f0d6c03490cd8f1e1c464078710a1970f8421450c9808a0964101822285cf015c12d82e70471030602082b30181431e0ae8109025607dc862c72f104e1d2a861c4db0ac1430607581f28227044c088869ea17f010c3588136a17b1a4434e852e8bbb16b42ee8632a177080c11050b9888e112424b50b78dd20a0431950b5821e04c2859c10f02de04c2858c27d0c9e11a431950af8892131a856c059089a021a855c2b7214942a685280c30c9e0afa853c3730329429602080c08eab209c3aa50a384b2015c101823ca1430b9c002c05704b608fa000c011000a000403484170e161ed641287b48de71c2441486f28e07084c1c98702a13f0d7c1b08086a13b115c04346098c121bcc41487090f2620641b486150d051826304860d0d060da440d88230f2d42160c787bf877a42423b3c10d02691c0e1fa86a9016216942de87f70e061d9c3df90850c2e11f284dc07b0aa542660c4818d0069425e26d86e70ace11b4214509590721e4a63ecc7d19bd131637083250d720dc484386f6897f12fc03f84c4a12712c422e847aa0ef41dc2b350918dd20a041ce837ea10b192484250818b4a1aac32190808b8b16ac2e2508f8dce11a42b2508d8726084c0948f2ca11716ac20385cca1131a9c32383950dd9421e41d8795905a1e52842c0b10549420e1908368a103084c2de4c7d8b0231f283fc3e1088e1abc358840ca0fb20e441b507b8aca1a741c050798aca41de27084e30069) (ReplayFast.packedGroup 6 0x494e2ed8604a4a3043c099524f812e030a391c7190e45493603d84c6a49704ac911813c819f022c067524989fa04ca37bc09501ee036233fd07d212a1bda33cc6790cfe491e8739087a10e0da2922c261044543be87790daa487098c1105101808e4402920c4db0a65411e2d09046a47f452c2dc523d807600fc01e8f30a477110470c45f98e1a1eac2fc5239a052168c813523789ba14ca8d6c6a7235948d6348869d0a6541de2239076a467080410a523185620882917c171026d48b6140837ea4571dbc3785229865a0e02913c53d0252489626684eea4471cbc39c5221812e065a90fc0f7018d48763be833ca43704a419e51e9863e47a290cc383065a054290bc25121fd48561cc92138d4a460a8fac64123e9484638e8730a41f117c23e520d825213c259fcbcb198e084c59f4c11983212c4608520b825206ba904c12914f9481e10986ab0b7548161c58806a4070e748e052018d4a1bba8ffc27d05f947f613e8632a3f705fc1b751f984260cea8fbc63f0c8e2d128fac3f50b792ea65d484b1176147ce1ba869ea3e31dd48f7c78d06b945d68ba838090171abc4054c518c8a31428f6c6c30bc9467e353919e973f0c945cf51eb82d205228f4c5a70d7a206a8f3c28b06fd47962488632a3c70e5c35386eea3c31c4c414510da21a07ca8efc70f0e492e7e18f8b9ea3bb18c416151db864a0daa8ecc16d029d475e8eb8bd7071230f28ebc39707222e7a8eac5e70b8d2d368ea839707262d328eacbd707322c4a8e9c07f081547461ff8506a39f01ec26451cd82f20daa8e4c3d305f12ace55991c917f1472e32685cca393160c5f251c78c9610328e2c32106dd470e1e886dc904f135483d85690326209a8e0c28106f546fe31f86a321b546f604f80dea3770264852480b8d86202a8dcc3bb23191e9e3d387c8a36f00ac197480b8bf6202a8d5c83b0e02436a405c5df0bc6186c332880b235608e28dac4d50a0d46ce3b786eca36319942ef51af840e087a8d6c129072e13c437687d5106546ae10185c6a3530f8421351a78dda44541b547d38f821f4a8d2c4d30a0d468e12f8238a343082411c519f872e1bb28cec6a522c1466e1fb87a500d1101632584050b89466604e80d6a32f05ac0a4519584d618128c9c281070146463bc870ca31f05bc098518d850e0dea8c5c09d01bd46260898130a30f1c343bc830ca12f190484b5185a1ae1bb28c1c6470dd9460626a8569080e141a8bfc7370dfd45f604e9112a2f7027406c4315862a0c4c04351798ad213542af516b8b72459e27591638faa1fea8b0c64521b5454e32586b3080e17128a8c27707221bb488a836ca277094c867511184d21812863c319062e021a854c11502910c3e3868779061d429e26d855ea12f0fd42dc508381f2037283bc3e1085520e60b190ce905b1be437f4827865a4442412c03922a1182636f8608904716ac8b54821833e431a40fc6e720ed207602090a89033016484b44c5874e131240bc14322cd20563739160901f1ba48a9480983521e4a403c6e521052016026913a8fef1b148b147f5812e429a1b6c6e506d916e62d285b8825700ec09545d38b4e174a10bc03d042d086601e8218842b00f410a43f9807e0fe21fbc03f07ed02de01c80b6816700e405940b5807202d205cc039017104fe026813e827b013409e4141809a050209dc04d0275032e02580ca819f012c06740cd80960332068c04b01a108c60278230845f013c117412f807604ba1fdc03f07f504b601d812c8833014420c441b80a2106a20bc051082d1076028841c8bab169c2ea47f1905a1fd2389c8390e251e0e41c87828dfb203c37e47af901e1eba3b2c80f0ec91d6640787588e3b203c38e4777901e1dda393c80f0e4d1f2e40787ca8f73203c3dc47b7903e20123d6c81f0f591d8e40f87628e77207c39d47a7903e1eda3c3c7a70f0d1e063d387808ed71e9c3b543df8fe20f7a3eac7f10fa91f0e3f887c28e8f1fc43a34619902e18623f7c81710291df6411877c8fa3208c3e847b390461fda3d2c7a50f651fb63d288088fc31e943f047cd8f4a1f323ddc7a50f751b063f786c08f571fbc40347798fde1de23adc7ef0eb51bee41386fa8f53209c3d5479d904e1e7237cc8250df11e8641287ec8ebf20943d04715904a1d7a360c8210d811a0e40e86828e27206434143df8f520f7a034c71500d11c3638980688e171c3403446ff8e1601a200bc6ff002d1bf637e80168df71bec00b43698dca0da21b8c6e506e10dae372836a86df1b941b746f18dbe1bc22acc6e30ab116ee2d285ba8b7b16942de47038c921c0a8b8c05922e144d602a9134a227014c88950d184b24342869c05721a5030607e80c0901716ac40550cb80b2432a882c055220943d637390f4a1871b9c86150bb84b242ea859c043216542d602190b4a2ef025c855423980ae08e211ec0570479090602b824088570164215442f80b210ba214c0590851109e02c8426885b0164216423f80ae08fa110c0450441158e37385628ac31b9c2b043838dd20e0a2b3c6e70acd157e373855e8acb1b9c2b240c580820312061c041018508362d8820c87d316bc1f44135808604d2098c0430261036e02980da81bf014c06f45e58b5a17923b3c0430ecd052e02a814a829b01540a6415180aa05420a7c055029d037602980dc81af)) (q (ReplayFast.packedGroup 6 0x4ea604f82e501b54e9e0fa90c5025946a622391a8a13b040484e4e378126032a404c8091c6e068c7205381a70206ac0d18cf0a6ff18b42d585b12726030c03e80fd26fd4e9628e8d608fe316ec3f887fca747340c2d18d049be337c42d18deca743167c70f539f813a43e2986d30d14cd4e766bb85a31ae54e6e6f381a31af94be69ae92f8a72718b49c951279bee33f46e18d9d1aa2095c01c80eb02c6449a9cccdc90b4637329cbd3771b06370419c8d30a72b039468f5393858a4de416153918d321a1c1f584e90a1a1e929c7c4fd0ecd02e623a80ef01712ebe2e88baea71b0cd40af812aa71705549c4c10702754db61a18356a6d34da4701843b1c3145569b691551b2948ce19c9232a70f05940ae8d40a70b43fc398812ca70703dc04a80d6a70335ac0d08cfaa6ff088c15f537d81d64dee04680b2a6f316ac2d89244a6ef4ddc69a83331a514dde19a83371b094dd66cd83351a554dce0408136a6e337742d18de0a6df1234061536d84a2092c6bf536b807e00f46c45369888610fc6fd5367a6ce06a40d18d26a6cf34d40cf8d6aa6c74d8c385536581d603cc68152598e5e49629b1c72f025d4d862818493081d4d7e24684bea6ab4d5467d81a71a694d560d49354a6bb008403580c2a6b738642d18e1ea6b3013c0258d12a6af025406d5355835633b242ac66b10a94d4e9a98dbf048e36aa9a9c2550496365a4cac04f132a36aa9a8c5a10b3e383a9a7cd410b4634f29a6c73d02794d2e0cf8d6ea693067c08491408f3318643cc836ea68f0b4c69253459c2a4d0e3358dbca683055c0ae8d5b25ce35023d3c5170f4d4cfe0878134a67b1f742a3533ba16a01b497d52e782d24b9a99cc72101954cde3a4873702754cd62d585b126014cce6e48dc508ea33e2998cd691ac60cdc693532f82ae04f2996c051009a3552995c0c3005204c2994c68d0d3216b42d784290a694c9e70a85a31c394c962d585b104ca088a991c265058145ae32083f522d54c862d585af09f6103242cc07300fa03fc080882290ab0b4c185485390aa2164043485190a2214c043531f890e113c20552fb80864bea524cd951a8a0cdc6e94a4782de04da3d2c5ab0b5a291c52543fb80d21e941fd4a47949217a4523531d8b5616b45018a010bd227fa92fc44f24bd4c6e41d879506d54c6619b8d4280df16ac2d6807100de181298bc06d21694c5668381a71a854c4e97b86dca623360c2db8dc4a61f341c0d381a11a864b3c6bc530d94d217a453549958b5616b44c989950bd22662938c0ff24e14b8e38792e2a3234644184530ba1920be2260c0ff09814c262c98ad2a60f06340c490f8a60b166463253038d1a1a6402a80590a72260c2c98960a603098c11152ff82ba092c93c52fd8d5616dc19d5137a27244da97dc10f25f3025c87c52f78b5616b497ac08301021812979c45725e3040426352ef8b1215dc6114c21984215f461447118e2215023d3c4410b3a128c20b87a709714bb6104832ea5d7432496e92e98c9a1712973c10d02614b961f0840c8a5b14ac296869ea5c71d340fd52e184ba08f296fc10d02d2053296ec203043d4b6e07e90a49ffb0b6c7fe52d98d4e1a8c5ab52d786560a241bd52d58b9a09942e252d3829214dc0a64b6b896e12d45b5401fa0f615a400f52d18c9e0b12413c19323cd007e00f869d0d16209c1ff850f259f05c485a52cd8d9a1b4c34f41e580aa014c0f252c9831e20ac96452cb85160e02964c18f05160e0a415c69d10550a2e31882890516207a956c3f525594b1e35c90e6a58b11a42af52c38a1a124c28552c1863e1afc38952bf805e08e24f4c9e913dd4af641887ef0cd920ae2b3846f105544f6387913ca577193416149e993d227b295cc537031e18c41c14841a232210487352b788d243d2845c6b321154ad6076830901664ace38c8772a563439c30883688d8f1b1c2ef52afa29a1f9a956c5b908ee4aae3e187faa55317ec36e52a787d611da952c27506d14a8e2f383030cdd27a62c089e8a5430afc162831901854a7e1ff83e8a53b18e4378529b8fe2204a301c64b092e127c2e280ff0c06180404352998d1e1b7294bc6a707161bb294ac18f20f54a4e31c86a721b5333635290da98fb31f46664787a2ba08b41a7c8030f0e0d3a8d0c5ff234217920a1c02f0052050c91b529185b608ba947c0e5036a07ca946c14d2517046408b869ea51308dc943c66505f147b630d8627093512868f68604893312843108498a50b125424286328ea303cc3a884b8a5070cac1448380a5031e44399473588660f64096873507ed0bd617a91fc84631744118527f81e61d340fa81b10ded49f639b8715027608bc0d882c901ad49ee2ec8428a4f303ac01c804d020e1c2c3979277834e04b293ac109033e04b2549c7bb0e810c2e386877906152a465488583152215ec549527382021322938c48d099149be07f84c696df04ec009822e95232dbc2bf8a90a2f311a48bc526d8c36189c24e51fd8c9e47f239ac7a50e6949ae042807d098d49a608a9134a4cf13f491750ef8c7243ba932c4390e1d123e240848f0c65498e127803d009a056487f52618236025c1ba819ca4bf03fc24484c0a4bb046c34f525b820e04b23adc20704451c7e12c823880cf01940318067042a1d6c399871f24b304ac00680b2a4af192c92ac6af0b8d) (ReplayFast.packedGroup 6 0x53960d08808a9c7025c0ce54e182fa52e2a6fc1a71ea9537623a8f70a9b703cc8a354d9823a0672a6bc4b30cd94a6e94d866c8c0f181ca5c54d58fc61562a69c19f1f8d53460be8aeea99f1aec40d440988a21022a66c70f24fd532e26784610ab1532602280410579531e01680310329315e31d863718ad19260588649054553167ad81a71d19530e3248618a98306fc0e18ec4a97f06fc0e18ec2a97b05bc928510b8cae442aa5dc28706fd0a2e145882b07014abe35483f5255e52e626794aea96f04a47ad54b58d8a14caa59cfc703423a0aa58c1a90356392aa57c45f0ab152b604c80c2a95706a40d58e3ea9534a6c33754a78e261fca957d2af0b79529632c866ea94717eca50c6c30bc13bfe77f81bb1f5543ee01690fa9f8739cc0d08fc2a93f1abc2fd880b0b8e172c22383e10c961022a4ecf47033e3f123f6c7ed0bed526e02c84250069526607f9428a92f17a46705495a2f60bdaa39d4730abd524e2678558a923015402981e2a41348245ec548f85f2444c180548da17a522e89a8538a8d30caca348382a9130a2c4158382a5ab173496a821ea90f0a1c1e08382a90b025c062548397d60e9457052a38cca0be495185e0a597063c9655481813e0e02a3fc10d029551f631f86a30b7551ee2b0856309c651e62378034a8ef1384236855ea8eb11a485b54738d3218ca88bc6ed222a445aa38c281057d51bea3492828f331b943cc546d84e245b2a35c44d084d491632792d1248a0b0aa34c02b005e065a9e4c02b04fe4a823f8c6370bd21fc49e45467872a09c4182908922da1dae3b58834a36746cc8735205a52e445490253c98bd24572952c321070e4a92096c15d02594e4629d93908c071abc30151758dd245d28d5c63923554ec631c9466a74f05749d3537f88664f22001c0510005468634891a087cf01641f348418d7221028a3c10b228d4bbe0ab93b098434bbc610528f8c3a4dfa0a1c075028549e60ab9278a3d7058c9474787821a47aa33cc6bd0f0d183e307867890471874411482180762082a2ac32528d14b1e32a92c6a82710dca2a53b782be4eda9e1c0e928254db6076936ca70b03a49c253b981d24f0a20cc43f08314d060ad93b8a467091491952f982ca4d0293bc04125f116a60ae92768463092c11843df8b520f7aa29c26528a550962359424a7bb05a49ee45db84be176a42cc61d10b14e4e30e9392a6fb06849be527b889a49ea067c0e3019d48c61309230a3ef18e48fb51818d66460240bc6c5102d20160aa8804861b039c18693390ee14ef604a93bca75303e49d452e5888e4b929abc0f726ad4c862289320a1a3080c86850cb888e432a85dc045217521061d3884121bd51a613a83a706d146ae8d592c6a8cf46cc9635465834e3d22a31d119106a1bbaa30cc930c723242a2fc27d05f1181e3cd836e84cf181c306924682e7099c0b9545d84c2087aa0ec409283a1032a2dc44101ea1bfaa2cc6b30b95515e0e9917aa8ab145c2518416a8a71704111545182ce1c3aa27c0fd2851513607c9198a89703fc246924ea89306d471b54478c3618a415f47778eee1d3aa22c6c50a71510e07d80daa13b09a484e471f84061c7aa20c81f032200d2a1fc45d08ed50f68768670a877467c18f91e0a87316bc2d686990d1a14bc17fc44908510bde17f862905ed50de2d386530e11497692e8496a86b086c1065433a38e1272a18d0f920fe0f8434f832b006950be418914d0b7950b62d785ab081950ae1c4836aa853025c85254278c724a5aa12c0bd0506029aa11c277098950866348cd6a4bb193c8528498a447041c911525b82aa496a08ec11d24b9507e045941ea117192c845541f81c602d2a0ec64b0b8d506e00a8216a83308041175417807e10ec87f54158896021aa09c093270950460d0803901e64f3e0ab93cea81f43fc3ee8544a81b03ec263536f81fe4dbaa05c6d10d964a2aa04c7250199161e2c38184a80f0cdc1ae42c78362036215ec2bd0c460b1aa02ca930835500e37b91fea80300a485245db8bb608f29ffd32f225344a40fd53fd88a610329fdc44d08554fe610f92e904454fde24980c2a66f4cdc0f953f5825643140f953f387c2111c20453f181de11d405a53ef811a02d28a3c1570366451c09e53ed84d6021a9f5c15904ae04ec9f4c35b27131e4439f522382aa488c9c453e783e620341ad53e58896109a9f1c74b03f94f8608a814ca7bf025407b80c2a7bb04340ec814aa7b704340a653d989aa15829ebc09710394f560879248a4cb014493253d3840e0cba85fd0bf02654f460898132a4b31c6492c53cf809a06cc88653cd826242fe85f8112a7971b14361842aa79301441ec919aa78f115c26453c5837e4cba93ac15d24e9026604c809b0c6504b601d81fd0e961d34397870f000e04b29e1c4a9038603329e0c2db01954b7612c92dca70b12940664a7380764e12511ca2313fe0e2c539441987b2174420c53bf83ae46624e4c9c7139216344e753bd81ee42929ddc45509910b9617282ef0c654ee628e813ca76f042419b812aa6db0a6405b42a784924db214fc29f0c1a0a9a9dac44d0bb645c29d9c0330445485e01e815b009a111490b53b1849e0d141ab524982e2492284dc07f21354ebe122820104314eb626985490d621432911d2230259000e3dc90ff0006105a9d5c0f125c5))) (q (q (ReplayFast.packedGroup 6 0x1fa62d2863f0fd23f92305c8290de111fe07f93c688f311fc3058478a10f1914a7f4f67a33a452c8fa4835a23220d437846739ece19cc33b90868ce7439c3398f66abcb0e9c96355e38c721bb2958c6b92561578632086a30dd951ae2f285e107ca51aa90ac26504410d063538393242a04a4417877d06813e8e77c81bb1f45577e1098d86abbb11b41f455db8d5a04a419f5229826a4cfc91455d98c8a467aaebc097006953b637394ecaba7574c37655d583be02740f14c71a27231c2ae9d11506dd41562d09054aba3093418487750eae1c3c004c00904291bce1c886f2aa9f553c40955cfa22a3f92ae6c20f2b2d572e2268428ab9301f406b55c782f20dbaacac63f2b2a16e2786c04b1e19537e2bd8a409d0f537c7434a9787562a5aae2c2a501da0a82ae1c469213243d2ae0c3b51569270e1da83b11385489629e922496eb0e3c5ba55bf81623a6aadec4cf07ea13c2955c3f5255647d2a45c6890d0a522c29750f38c6e0fd48ce90f329e556ee2f49578a7eb05749fa55b98d722dd2adbc3b12a71435e0bb90d6999b18e466655b588d2159aad9c49b0ae1435ea5c90d7233920de331827707560e4441b947eab630144027952eab5f00ec01f84f2a1d743ac87355ad889610aa9f6c09d032930ee36286dc9863115c9f64c17986230ec2c08c168d671acc2e355ab89a615242994b6f805600bc0ce47638e761d8c5b755a98116032a159c2b3289d569e34f811d0ab60672ad2c2af25b9568e0a781490d8a4a2aad0c451008e014c07c8172ab3f425c1fa92aaab3b00a403d8130ab371bf43a28182aa9342241ca82132a9220baaccc61708f5565ea3e9595a29646faac9c3eb0242143aac8d13f26f95436862812ea9d3041c539547f8d4a51faa34c43f2a1942c637390b08513192ca744027851251a200fc027003d050e0368142a3d7068c8f551f58d5247d2a97c6b52a5d425e354909698af18e462b52078c86481aac7c207260150ee353943aa8630164a1855578622555a3bfc643240e084c3bf558d82ba29caac5d52701f2078aac4c3a51531561e313855eab0b0e941d18a988fa70e1c5a8447d8fa611f2ac1ca8b15b2443c56546c78cae1b1aac0d485018a11bc87a557f896250faabed1150ff1473619283a5239955ee32b84b50cd955e6329866caaef0e8c5ac55758aea29023fcc3250ff1492e083924a86d309dc1b44c8b991615dc648557399a615dc661557187c2102aab7c6b325d155b625a8670aad712dc31d8670aad3195433652b3a5660c22ab3c6e70b5a199485855658dee0beaab1c3a72a7155860d48f1aa85705f4a1554538406514aa82c6452a09310e25a84b718852e9625b8ba4aabf11442874b1387d6143a4f0d55f16260e244f0555f870e0e34501555784fa0afaa57c3bf05f1437e0be94ae8cc3198c3304b75864a0e9c13386ed21be555a330c66116e954c60ee81df077e4d5aa11c77506114ce63319422a577137487e95310069442e14092ba8d8f117425990f1221619b423d82550bce02bc05586c70612104c3b89339095955762c98c18aab709c41828648aab315c42af555784ce46ca86fc8290c22425486f555582f2469a363c6650d8d554e2598a3aaaa305f4575554f8e0246faaa6c12907120cf2aa5c11702a11bce3798368a76319549d855498efa0ceaaa3c07b063547862d291e1237d5516196819106f9487690e882eaa87163451d5455871a5152aa0c275108154fe0178194982b12cc60a553d8b2630520fcc599182907de0fb805f03f14a8e26d85672a7a430a142c285254554f62348570aa770e548d955398caa46aaa9bd33f026a0cb41be54c38dca09d422e94c2a573063c41592b8aa6b084c1c98f2ca48f0eac3318277248d4c6e0bc83ad2636439aa99c1b5221918a631482c2aa63526c20083e8a8f351dca3c855eaa5f196c2eb552d8b122b92a5bc397296d54ae190827706dd51fe1c886ee900f0e2c40352978642478494b54638c6e18628fdd09523f5314e6298c770966334a5d3cba7179612cc5d65309831e430a982ca3107ea299a88bc275222d0ca60b4947e864f0ca419386f90ea6085264ec597193920f60c794868c1f1b8430747978f2e165c9844797a60a2b92341c66328c518563cb86148c1f183c341881b2232185641e92b08c1f185430755298caa46caa92d5252a5216642c88c6caa5332ec2c78c78aa4f078c0ef809d01b5518e3308b70900f518c403552595f22bac2c68ad2aa47022c07180b6aa43064c0c890f8aa3f05fca5c517fa2fe04f2a8ec06b0069546e234849caa3305bc09947818f0220d204cc0990189545e315869e8c130c943528608aa2b1114a07455982fa1562304c4cd0c11544e92b8acaaa2305fc0bc8a64aa1f146440d52a3846e4a8aa86c5b707f14b5635792d4a5331a2494c437f831e0dfaa85cb490bd22d2a2efc6c30bbd542634586910db9541e2f39256aa0b117430c46098d7e1822a81c6310581540611787650e7953fe22f847aa9fb19342e4512da25a07d2a7dc64b0b8953e601d803f09e11f1e2cd87a10f8d533e2d394cea9ef044c09a54f5806200cc8ac54f3896650fa8b1d1630b7953c6354863b2952425a955d2ab241d53be2d3865d0c3153b626d869ea9d71f8ca5c54e98066100496a436d8ab2185c1b654d78cae535aa73c61706dd) (ReplayFast.packedGroup 6 0x28a2670cb9316b20e5c4f74cdf8d361f4c8dc8b0b13d20e4c5ac47d3a28631043e98bda971b352c6b085d11aa92d2e312862d295d26d66b28d47068e35a2406c5ab0b5a0c0c1888b8b17262e44b2e863f2c3652a4a3e47078b5a33841718b8d0e0e37541df880d0b5a2d2c2d58cd90b6208948ab8bd4901b16b4312862d0c3a0c4415f82c321465592383c5ad0d3646e4b208c168cf3084c6c145578aae1fa21b4c549245d0b8e17185ad0b620b2412085ab06d208b46ce83cd078e19e461c8c412c3a1a8c10787f1187d19e66cd8d970c5a1a6c1de83810e0e19e467a829b0356279233ccd9b2c7e36642d585b10cf2089458b82971afd1c1e34d862d0702366cb1f8d990c3a0b0c33c8a07035234ac3c392fb1a96014c45681bb1a2519e699d937486d30b8c2d685b105920904316869b0b5618742d789b519b226cc60b8ce106e20da433c83c7070229e48df882f0efa1c1c15f82c3041e025ca17803517aa045418f839725fa200e6a783471b351c1e2d68b4b073236bcb2f8cde8cf316b42d58cd90d3616c49018bd516960894aef43718c5a1a6c1e683d306f50da62d68ce105c6305c2d58cd90b620b24120963f0d360da41b89203264a2f54aef8b4a86e316b42d58cd90c5a18741e39597237e083c41882bf229a2d2c9038bd486d30b24316869b1ba636ac6fb8dbf068e0f1c1de93471ac20e048cc8115013a5472171c369101a09dc19283630b5a16c416482412c7e197c116867922ba36ac6cc8d9d0ffa200c1e683c707861e543838d971b3606c41b882e301e2042c8f580930e921c8439b80cd265e1054ae58da086d30c942d685ab19b23384b3295cf06d159962d69641872229e2b0ecd7f0c5a16ac30e8d9b057e5872406c277064a0b242d585ad2cc220341168cd90c7e1a8c3799616901b0d8c2d685b1048258fc6cc8d9d04ae0f341e383c31b2e366c0d880f102c60e2c1c8835d101a07cab1fd64d079659a4b1f9665074659046ce563fac7e1a6c1e8862d07960dec2d585ad2cdb30e460b966b8bd230fab20d6690d360f4431683cb06f618941ea964d05f216b4b3296671baa5994b34822d0b5a18941ea862d2c9a0f2c17c869b07a20decb31963f19be59041c59618acd358fc2d585ad180630142f48c08accf0e8cb315665ac7e18941ea862d2c9a0f2c17c965cacc7305c1168b68ac7f1a6c1e8862d07960dec31283d52c9a0be436b85ad1b56379c6df8df711d60b445b48b6311d20d941a48d7d1ac2045487c80972c7e27bab1cd63913c95986b208ce2acbf0c14a85565d8b5616b45c68b910bd22e2ab2dd2e71ac1596666596578bd23352b2ad6511c0948ee91d84450886383a91dd23b1c3d594e21c84371c3d4c7e2d585af263d594670c85d11b4550be31f86a3285e46fab27c43f088a37fab26c5ad0b624b82b25c5ad0b5e10a2b24cdf90b6e362ab23c5b71b2213a4694564599fe34142748cecac875814a4348eb926a26d411688eaac2f585c53e56418b5616b4a4b563f83563422b02c187031643e2697cd2f1b75336e66d960517b155deabb8ba2ac7b302c5cd838b17bd58ee2d585ad08ae4652b1cd63918820e645145639871e0e3453f42218b5616c411056378e023f92b0ed1432c3a2f6a8a1d143072a0e3c5d15635a586102aa8ec5b10b5e01cca8e56339a8e58c60dd8d0eac5f358c6b3829919e158b612782531b0158ae1f5850c9a6f361c6e183371a6d58a66c085b71b651226244840aac4f16b42d78527085558966bf85b71b3d588e27f9606ac430e548ab5497a92e3372b0fc3051725587666e821316a158662d585ad2c3143663f790d8ac3719643298b8cac332f4c2f48bd4ac2f16ac2d68a790bd229d29cdc38503524e6c6a293d51c415856329865718fd584e6778d5708ea354ab08c32107160ceab07c3210e2534be69784e91b654d0e9a18e20ac1b16ac2d6960b80fe01f430255cb8b5a16bcae556098d4643baa85c5ab0b5a542ab03c45128590abe2d585b1055e08861308220a68b4d14710560584262d3aac8cd930b6e38029cfccff1ade03ac0ae959085bf00342d442dd822a4e7a0f6c163219e0d6c0f680e501e21e2416e82df0ebe09dc1dc56039a4a37dc16b8dbea68f4d1c6d55601866a0cdc7f755ff88aa131a904d2091931423684688ccabfb2f6c53f8129193557ee075815d034e07ca0cdc4550335423603a80730086011403c888512221444846897aabf30e541cc8852abef19342fd9254a43b487437655f589b64b12a22c4db288951eea3b909928f557ce1cb95e28f030e5c8f18781067d327e64f857d0b1232da64fcca70aee327aaf6cce319a6160464053c98c9a086c9e44997932e57b2af8c05500b214e2af6d5ed2be22bd42c08ad4abe357b42c2859918e957b65818cd5291b160c64154158d2252324cbd5ed0362265c1de9414932f57b40c795f103ca4b244b18581132d57c61de95ecabdf0fd48d655ed983230faaf5c311058156fe1fa95be983330cc2c08c18abd315242b85415987e2c0c4de89bb259140fe02c94148c23075493442e1a07e3d6c274904c85bb0b8430882dc869f0d3c2eb55e7871e09d41d586738cc619caa8bc64707321bb2a7fc3a70c113a160d38e84a8ff11242155115a22a51faa31c6e72a2e159a307c4cd0d6e183a8e2c38902fa471288cc5a528c5)) (q (ReplayFast.packedGroup 6 0x33423fec9b526d658a4b2481f124ca508a3b6c09307420b640e3963f0b5616b45d18c17187259ac33c41ed8b56024c0e3876d0ffa0e84b1f85ad10262aa457f8ac12b0a0b644978a8b042607b42f48b02925f024c1d081c70eda204c560958505b21894316861d125d204e04981c70eda0e84312862d0c3a0e941d78b6905b2204c497c31128060b02409c09307421db40e383af074a2da416c85ad182e2e8c2d587fd2c7e2c9c109966b03d91ff661c83a515f91db62d587fd0eda29d40f58cca901b1c1c5ac476d8ffa024c0de8093038e1ff41d7862d0d360e841c1837b2c7e1db45ac8813101a244eb0c8bd89027189431688128edb024c0e387fd075e16c42d5869b074218b41bd839d044a0e0cb1f86250eda07b4383880d10270c348e4480d8d1a1a1c36e92691ac11db62d885ab0d36024c1d0862d06f60e7411283832c7e1a3434385e70dba49a43b682131a911ff62d885ab0d36024c1d0862d06f60e741128383038e58fc346868715522bf454582131b0607b41a285e71a9249a436e45578c4a18b4029805706010b66312862d0b5a428c9bc82f8859b365c67281c701260e84b1f868d0d321a6c2d5868707460ebc16682d905ae310461c8ac11a26074c6b2946307ae30b41c285568fe3083c0e380930b5616b4110880d0746310460b8c39187e1a8c3f8476daa162d3a33ccdd314920d14b2d45d5964e16ac61c963f0b62089433c8ba286e3374c1a18daa83db360c6ca8343061a35fa0e3cc09038e0dc42d68c0503da2d8c32f85ab1806302c31f83030bd219bc40987012c7a3f920f6c1c706222c7411083d306e258f42d589b11805071e6048c0b03da16b4602892f126616ac601963f0d1a1a1c2f48dd31b7e094c2ea90a3038e24d435d8bf10dba152407888392c462fac1f98e028bab07b46df80930742189431682f91b560b445b141c78b5a301432985ab180617a411490a30baa071c3fe83852c6d07b660585e7122616ac60186a30c7e189404983a10c5a0c3417c8b630bce0e147f28831229a1db43f7947d0b7216b4602865f061a179c4978933012658fc604866f0cda0934168843b17fa07b46cc4b0b8ca643ba4dac3eb2c464c8498c942e926b58fc5248b9a812716b40498c050b56300cb1f868d0d0e30242f489350dba37dc1e38de72736286249ac5ad0126301460486530b56300c2f48bfd181624c449a86d525ee26d448983cd213a37c2489c913038d26d631f8385078e3f946f890d91061071e2d58c030c5a18740e349b1a2ae2e6a489c5ab2b9a300a0e3c2bf163a58845cd409381260f4c0e3490f8b5a16c412d823c85c70b8c02b86250c5a0f044d882e38d36590a0e3c9b5121e0b8cb1f86250c5a16b42d885af038e0efc5a58dc305fa36c45bf823d214602146c38429007a37ac21c816301e2574414693bd1615071e4da890f01260b8cb1f8dd51a32370c6d88b7f1b0e3f9c01e816301e216ac2d68bd517a6244c0e34d198126243c1dd89b51a320e142d58ba317a62aa450383250c7e1a8caaa4dd58c4a18b42d690a3078e0be268cc9b517b52c2e2d683bf169636c467e90a30532361a4dac093078e26d40bb8b0b121e18b434d85ab0b5a2dfc1c1966c936b18b4312890f22de58fc2d689b5077e0be417e8d6d2146354469b49b58c5a1894487916f012658fc68c92e71a9e35446b682f31369354602185b10b5e027408780349a33243c049963f0b5616c46a88d19010201ec111917b26613546312862d1a9f0f1c17e4d198c5a1894487916f012658fc68c85ad0292353c02290a321f202744da4d4f9a6e4cc41b993ec9a331bdc312862d0b5616b42d8801b0052036403e823d0446208c17c933106e60e7a585c90f01262c2c1e38b7e99c35444a6889ce96ff189431682f9061a37da585c36301260e7c146890f05c658fc312862d0b5a16c42d783c71b860be46d8835306aa08f485180f1010a020469b8d87061242d49738131007a1dd46b68d51020a1cec93281b3027a37ac289842a921f0b8c049890f16b20c7c4f7839d16d22e4c2d58b8b0c7e1a8c1c2868d0d321a6c34386ed10524254a15836b16fe05dca31490f921e024c17185ab16b21c1c1e38d86921f16ac2d882249007076408f47079716084c585430d8b5a16c412f823c81270b8c3838ce11baa58fc6e088030c5a1a6c0498381061a4354b0291b913de2a640f58b86861b1a6c8dc8b588127024c5ac83bf079a36bc18680e701da346437b8cfa861b58fc6e0809316b20c346a783cd1b5e094c1df8aa917b616ac5e9863f0d462e8c4878775222e0c22487d63f1b822d641e68daf04a60efc3c38d350bd7057c8f7430d812658fc6e085ab0b5a16c4026834702b2366c11e824105e64284121825f1a3236bc6f380e7121e2f4c0e3d6190bd6461a049d63f1b8216b42d8835306aa45746cd823d04820bcc85090a30102097c68c8daf272e379c8a18d4f012642d46b540938b56024c0e3830d0bd20efc57e5143821a450a8aed63f1b820d542d585b1068e353c8ae9143010205a41119376a2bb58fc6e085ab0b5a16c42d7810d26ee4c941118de7010a17442148ddaa28705240d881d503b235ac68c80e51c6e1c843a481f302624d9a401c05500ae200a670c2e30d3633848dc8d9d9ad22f6c5d18391140d35a66b48397071231026b4ca7f0716) (ReplayFast.packedGroup 6 0x36246e2815f1b660f9c033949919fd019e01d829901664964459800f00ce1c2a1f3c62d0c3a0f9c16048138b5616c49bc8db3044a432414688591b3e0c2416482d32332346a2f5c1a50bd63712406c1a51b8a1d3439c8d89100706946e293791b66094c0af803b0b5616b42d885af264a088c70180850fe3499446847d382be0d7239cc74d0f1a08860af824f280d06961108db302ba06943e9874d0e721fc23e9c0f103e60f2c0e28de88e7308846d9825501e20574401803b0fa61c3a2eac25524c9088611081a5834a17540d38cff07cf512c7004221834a1ce439785ab0b62088467f8041012e48c41598d891bb20ce40ae812b020a041c87c80551aa5088639c871901d60f9c68d808b01660a341108d89053a24ba1f3c3e7034a1ce43978053013a05740958105020e43e46a987fd80ea074c0a443e7a66a362419c892e834b35bc1f38cff0e721c640ae937d034a204c4068dd887cf200c2ea93351b120f9c3fe82512c76380a1f3c5d507ce1b6c70187d38fa623aa1f3c0ff008237fcb2783e7086e380c0b58df904d642b2401c04f1005069608487390e5e06940958339266a36223fecd6f02121ce4397934b02ba04ac99a8d89067237643fe880d879e36ca401d64d1b3d1ff601d815d01e21c3c3a68d6f269606e40fa859f0db237fa2eac7390eaa048401d86990d3616c42d78dfb0ffa59346cf804f0e0e17546d9824702ba244c6f4880d05920b4c68d8053136226cc02080f7012a00d440180d6936726c4b268d9f0baa36cc123804f0ffa00ec67f8813273d26c62ea8db32c9a367c01d804f0e721d54383824702ba37ec3fe89131bd220341698d1b059224d60eb918a901b37ec40687fd230d244e123804f05a220348c348138b5616c41468299248636222eac9131a3624d467f808b0e721d54b268d9f0e0e013c3fe8dfb0e3200ec0ae85d5034e3624a0f82450e1e1d3439289b10382204a4d8c0cd096207d249ac3cf0b6216ac9188d892c9a367c39c87550e5e376419c9233051a4b6c04b8d6f021206940ae812a92271ce43978053266a36240ae89130082025487c81050cf2376419c81a90255244eb268d9f0e721d5499a8d8919fe244c497c3cf1bb1244e14e92328e0f37ec2d585b101ea03a40778db31a3633fc33c92310e0e37646c4828d24651ce6b26873891d716b42d7843107ce1b6c701843911a310a46fc43e788621a3434d86930b5a1a1c6ff843726520f9a3fec8d11bf51ce63fe8d5302aa041c39c81bf05b204f2468c44126d21b6c6ff4813879237a2406c66b0fe11ff66cf83d51b66091c027803b0dae380c3e9815d01e21c2a3f8c6d71c050b6628985ad0b5e146c2908dff2b5a37e2117c04f04961c2a053cd39121e367c2d680a726f208b46c483371401029e0b180a70aae354a053c055045e010c08690f9014e1ff4124804f0f0e1fc416c880d01ca346a406c09501d633fa16cc78703620154021810d21f20224124804f05b2354404a80d51ade33fc46881a122190b666f48229009e18943168d1b06020b6446891de8fe306c402a85ab0b6207640ea8d1b22e635bc07292311019029e3fe822f00860924027862b0c5a16ac2d883470686354c6f48055021a1e1c87c81b103b207540538d1b1ade48c40b187f1101b38dc9b591de8ffb16ac2d68431222210c497893688fe303940758d1b19fe0764176809501c2035a117d379045e0d0c1e68de88fa710c4b2784390edb589c6fc422f9a72057c1248d8904020cdc11787150f120d5a383c09525b5155e2ab834704920d6a33cc0950181155e1a387890e6e1c542ab8013037e04ea2eac2af0442376414681ab01650f9e1f38df88aaf09241a3822e85b316b42d880cb27820b241208d9e859b1aac3538b4683db03940788d14838f06cc0da8d0c812716b42d881ed05b219e404981c70aae08f4186807705c61db20e3c2d905920b341c28cde812719e416c82cd03da071c04983a12c7e1894316869b04520d241a183010baa35340e983828cf30b6416681c701260e84b1f86250c5a0d8c3e9867904520d0c17c83d31b8119e616683632c7e024c3e98557121e0e7c1d083d68aaf0b6404983a10c4a18b43fe82f885b316c42d582cd044a071c04985ad0482155c6bf82d906c60e8c38395768aaf16c42d582cd044a071c049963f0686360c40685ad11d607b40e38093074218b434d9667045a0e0c4d9960485b316b42d882410b560b3411281ed038e024c1d0963f0c5a1a6c6cc8d7f068a352c02a82d907064b9cb028d2b066e244216cd5770aae084c59342cd838e024c1d0963f0d3616b42d8920305b20904abb867916d2598c6cc83451a960b343f88d7f06661ff61e98d9a8cf3024c0e382d9074619e41d0869b240655dc5c9838b0b56155c31f8fe5170e20c43f78b912af62dda33cc2d92cb9155e61c83a317150b6604983a1051a07b40e386250c5a16ac30e85ad0b6216bc16c8557062247fc17c82c101aa08a411e830d00824f7c01a808508521ff433c8cd919ba31ec53a8ccb0d7a19748f18831100243842ba8cad2b8633023fec1ed038e024cb1f85ad17aa2ecc4898dd31c1a0d1420a8d61028e2efa33cc5ad0b62189404983a10c5a0be411e8243061a0b6416481c72c7e1a3434386792c2e598436e88130ffa4c449908dce8ffb0d543fe4813acae)))) (q (q (q (ReplayFast.packedGroup 6 0x48ec02385b10b5e387c5bf816500aa043411d8035012a349266ec70716952dfe00385ad1ac22dfc8a3851320ed336600384890e0e48ec99386990b5616c434380830102054ca1684e50a164b9c1118e21061738746c9830b1ab91c1e00385ad21961c1a3a7c4410972447c2a047079c16387421b805102ca16ac2d7800708a64ff4272870709124c9c9928d93007a2ccc12190ff0e221d3c28988eb03f606c41944b338b562cca660c1b527851dde3bb830898f703c40758cf698c7302c3858719016a341a61cd6531c1211147064c0b82ca055c6ad4c058a3a1c42601c66b1a2a12946da4c0180a2013c6d04bf191d6382a5f5c16502c637325eac03d007233ca11dc04b000e16b40da8bd503ea0b243a4874f0e42432c11d90ff007a36349e18d8a8477090c11d915497ab06d48969448972303cc9ca4751894a1d425c5c03b007a34a25bfcd7d1c323584a6d8b4f9c3e4e947064b4b8d0e1a3436e4b338b5a181258ece19094a38324dac3a7012526ce2c095249363432c702492f82aa53a2489c43728a123ae70e851d1ab9234634c85ab0b5e1a1c207840b08a2142a459c34527d512262d585af089e122242ac3ab0125204e6319136901b1a8caca48039006145c28d8d54900738242908d5a8ffb16ac2d780970926474c9fb47f580aa04543e947f1888e592a391c5ab0b5a4442383c6990b5616bc34384532c6a4ff22dcc7870a69155ea168083026511ce25484ab1c0910ae39180b287cf1a3434c805500b214d21acc4fd0ae10c2e90b933c85b312342b842cb821a43e20d2c36506922822074d60d0027115c26340079c02001c69c8013034a4f540744215891a15b20d2c69b0d0e1a3434c9463000e34e4053801301d3167c6ff4013802603a46ff82cb000e34e434686990d361a1c0d2946305aa085468d42d580a63542165c5130a2e04fc6fc42158b5a16bca1c8c65085e12ac6fc41a581d2004ca1c8dff0b5604fc6fc851714a2328c654856d091a06945998215041e50ba10ac5ab194618fc35185ad194a18b430e82c5070a1bb4418914d0b7217a465341a58b56328c31f86a32a2e20c48a685bd04262ef209fc5ad0b5e51fa074c0071a721a3434c869b0d0e03a2009c0131bf6001c69c868d0d321a6c343859d1bfe03a69ea9463014f13f42b54013800e34e4009815702ca354c9c78dfe80cf1c649bd40139bf6004c6b781b901e6001c69c81fb0e921d3439b87db00ce37fc92480071a7204140868d5305b24cba033cdfb088215142d685af0a26145c2178df8802703cc0038d39021e4f546ff81650882004c0fd874d0fb6001c69c92e7026a354c27282d90a81004e0038d39008606fc0e18d531a36015416e4007834a37140af8013000e019c6d980a719fe010409f934b01e2025c700944b1bf616840748de9038a024c0fd93030e9a43e43c6811506ae0d146a940e98026001c0d48dd900ce36cc07881a51b8a4d2c0538cff02be03a43fa8105022a354c0df82d927fd03a60338db301e206946e28013000e4d2c0af81b103aa07ec6a98749020e0b6439b93c4814f004c0d3800680cf004c0038067034e33fa033c013000e4d2c0d482b31bb1004e0d28dc504a6093c6d993791b11001e0338dfb034a37140af80071aa6041c0538cff027e04ac39880130eb203a209fc1a51b8a16ac2d88337066a36246ec82b70449029e0038d53020e01340338dfb034a37140af803b19ce16ac2d880ef002604ac19b83351b124de48649325044a36cc6cf8e0326d20a341a3866b104a30041858c0708e60b5416587e88027041c0268dfb034a37140af803b0b5a16bc39687310e6e43fc2189369086a37e42158513027e0d1c1868d9e800f019c6fd81a51b8a057c090803b00aa0f9c2ab878f0e6203cc0038d1b00961c2c3aa87071b120cdc9db812b1ade041400982150fa633fc14c8db3014e0d623e9c5b10b5e0104aeb470780ce37ec07983e7000e346c0d293791b66012c6e2815f007616ac2d890c9264a08946cf8e03051a2152003c0671bf603cc2ab873107ce01540d28dc502be00ec2d585b10e0e36cc0038d89008a0b746b7810902560cd48649325044a37646cf8e03051a0adc1178cff0e3217aa003c5570e621c1c6d980671bf603cc1f38055034a37140af803b066e4edc0958d6f000e004c16e870b00821d5467f829904291c1e02a81a51b8a057c9bc8d89066e4edc0958d6f020a1ff416e455780ce37ec3ac855701d303d407487071b66346c6cf876d84b60ba411d45578076019c6fd83e7034a37140af90ff009e367c0d28dc50b5643246c4833710ad0f9e2188441086a1db46ff406780ce35bc08481a51b8a057c2ab812b0e661e441f381a50fa637122f5c08d01da02ca2abc0671ade06946e283e702be00ec2d585ad0b6216bc19b83351b1237649bc8223264a089415b8db3010a380c1468cff01da4dec3f8871a80cf06946e2815f0242019c07880eb01ca36cc67f8d1b26f20104159805305ba4e5c6a982d9037e492a033c1a51b8a0f9c0af85ab0b6220340f981c51bd2019c19b83351b123764022822322be089486482b700fa0a346cf8cff0bd602cc044808b21f2346c08a93bf1aa60b242ab45eb90061c6a1f3c5ab0b5a090c12b8e0308ae1812033c1a51b8a057c40681f3038a37a40d885eb0e361dd440983cd034a) (ReplayFast.packedGroup 6 0x48ec5a5825d108e150c0b285ab0b5e00ec034870f0f9a1d343a787c90926103c27291208f93001c98f8d03097a19ac1ea8cf68e9f069c0fe40038a8605941a88007263e011c2d585af00061394a16840f00e2020c24993650e0e1c2c03487190f9a12e47028d030e2e08ec6b981a7016a507c0008d1f0a3a0b746ab471783424fba383c03d00721c1a2a1d64d1801000e0b28007263e000c2a1855709721f242a3c7db0a8d155e003931f0a2e3812135c19f04d5150e003931f07cf03845c89365012a4fda001c1650a821f5c3da800301e603c45c88e051b6e10743b69650800715043ee874f0006381212ec0070b5a432c003810d263e3864079935b02ca48ec2d585af1c1a01441f38d0900720974385870f0e321d340fa81b10a8650b4207807f08e202d4a0f808901b234922a1c165000e043498f935b07ce342412e8e1901e648ec706805100721c3c3a681f503621c2c3978b4b09ca140c3888d450a262d3c2d4816b020a052a1f3ce0d00a2001c086931f1c3203cc9ad8165247616ac2d7936109263514207803b09ca1c443858b4f0e5e1fd493a8d7c84d70424539425d800e069c0d08d451afa140c0878556847734f49288d72821b001c34c868704760f9c227942d0a16043468381a11af242cc135810d04ba07bc0f886990d0e001c1f3844f285a142c27285ad0072068470e8e211b9e35e4222825705aa348c02580690fc2150c86592e717e1097608686990d0e001c1f3844f285a142c272825d007203ac0d08e1d1af2059416a90b31a46373c025826b1c42111412b912084d7043434c8687000e0f9c227942d0a1606846bc82d51a46022c8598dcf01d616ac2d7840b08e21c8c18693251b7a36a4b168d9305a60a64959936c84bb08ec683410d87ce001c227810d0b5616b49358604821b09740b285ab0b5e001c1f3844f081611c434c8687285a142c11d85ad0b622c7463d8825047a090c6838dbd021a4ca483b8c39265a23ac16a8716821b08ec1f385ab0b5e001c227840b04ba1a1c4128d070b5a428c5ea85b1047a090c0408241163a31ec0b284710d3250b42858047021a0b2c0a4808901aa02d4424826a904b2c7411d8d0726a608ec63d825d02ca16ac2d7800707ce113c20584710d321a1ca16850b008e16b42d8803916fe4ca483b8c3918021c2c4128719051a02d4a0f8089011a300c87c810f044a58ba601c0531a452c76487823b163a341c487825d02ca16ac2d7800707ce113c20584710d321a1ca16850b0b5a00e40758b7f265241dc61c8c010e161c6405a941f011a348c16a8d7896ff03ac01c8165000e011c1658089016a1c647108da9088a08ba135c26b227d2c762d585b10486088c8aa48eb807216ac412870f051a0a6438d90bb27de358a424c5ad00a2012c8658d1c8e2f00e42d5870f104a1c6c1468299283e42ec688426b800e16b48658c3884bb16ac2d7800707ce113c20584710d321a1ca16850b0476341407588490e2e1c8412e87231b7609ac69080eb061a369c16995a9036206ec475426b87ce001c227825d0d321a1ca16850b0b5616bc20584710476341407588490e321d2c02980fb05aa35dc58e90c102a62fac1359100963b06c40d988eb8f0e356a12ec6990d0e001c1f3844f285a142c2d585af081611c411d8d0501d6212438c88470072387c12e8c391b4e4be41174849816a507c0468d2105aa35da12ec3e7047634144238c391c3e382402880eb007216ac2d78007089e102c23886990d0e50b4285825d1a420b543b68d771b76023412a92e718c5097607580390b5a16c4a0f871b047a090c12e8beb24c9211e3f8800687cf387470a80f3000e16ac2d7861d047618ac24e840b088e10c420784e511a24c9c0b283e70a821f743ed874d108e21246838e0b007206840288d7921fe42cc12b8dce909303cc0fe4847800e16ac2d7861d0c56127420584531c410f9e70a80070b5616bc30e823b0c561274205844708a610c40428083081e13944688e2107ce095c6e785ad0b624cd411e91548e0f33cc99a8cf887cf144c38385ab0b620f9c1118bd48e0f4f6c99643e782ca03cc99391208477001c244823b061703cc70a423b8e0e388418585ab000e1a64343823b0a164b949c384890e0e48ec993868d1c3a350c705803b00a2211c6bc87f50a6a23ac1f348478b56001c34c86870476142c9728e0b1c3a145c4234751836a1d42423c00709124c9c383923b04764e1c1858e150b561a64343850b25ca382c42385451c39211e3eb87db0e4249fc6608d2287cf16ac2d68a5507ce294a185c23b0e0e0c2a421cd79033e350a1f3c5ed281d0c2e6a181a91bca0f445a5423b99b21c1c003848904760b5492887f525f6139402c83e726ba11c41858d25169e2c744ad430b80b21fd4605923b264e0c2c3e687e10a8e383c6908e09094a12e2185c05900ae01243fa8c0b24764c9c2d6830b26a601a44218849108e300cb2a430b8fea302c2d585b124620c2a11dccd9000e1224383923b264e337499a92f9026e4b9c2728b7f047633946be423b800e122491d823b19ce1f6c2a38d5b1b22013401e82510e1d339e3a681f50366071c93f8d5696ff4be491d9327000e388467283d116fd33962d68d771ac6351c01e8251009a1c44289851d20ee35c266fcd7916ff068c6f242cb80aa0b2a11dc0070912)) (q (ReplayFast.packedGroup 6 0x4b43fa8d5c825b001c00193211af1047e00380032642341a086c3e702ba00ec032800700064c84b1188d108e2581c272810d091231ec98a811f108e04b43a5874d016a33dc2ea8d00825b001c001962326420434244931500ca31ec1f3815d03f9047e00380032c464c840868489262a019463d83e702ba047c09693e3000e000cb119321262a019463d83e702ba2344238960709ca1cbc05a812f19f20cdc9928cf2825b001c001962326420434244931500ca31ec1f3815d11a211c4b0384e51a1202d49f1411f80061b6c11740b58e321cbc16f80b4821b07d411781f700ca047c086825704aa36b208fc4430aad0436086811f000e000c1f3960709ca04b2086c1f5023e187400380032642588c468862b093a0f9c0ae803b00ca11c40868e150fea110c6de93431aba095425e804d223908be0038003264238820fbc6d9000507d636a8002823f019407980f11b6d0196032800700064c84b1188d108e2581c27283e71a0e03ac4238e0b03ea047c6bc41f5800e000c99080651a0e03ac228962311a21c8c71083e702ba00ec1868471087207d4691941f0e361c64932822f04ae36a4b268dce83eb001c001932108a201943918e211a0e0f9cb0384e5008e014c3b682dd1b524bfc6ae413981d6047e93a92110e2d01962d480070912000c990830b03ee0acc0038489061a000c990962311a211c409c8d3d1a4e047c68581b5058e1cac39087cd0e9207d403284b90fe2129469d42c7800e000cb1185ad1982432c69d411f8b6216ac91880070006588c09c8d29091234f40fb82b317160c3422880470d321a6c02980950eda568487c8d2b1a62047c027824502c6589c69d8435299904e607e8007061a000cb0384e5008e04e4029809521f2041416393a6827307dc15980fd0b6216ac918800709120c34001960709ca1144023870702e604e43a787511a8e16c42d59231000e000cb1180fd008e11440b981f705664cc42448d730b5a05b4b13808704d2096c6b28d711afa12945d74751821206d49d3474f82ba001c001960709ca114468b8d0f1a3e3444686824f2c4e3474028843504d504e600380032c0e139409c874e8e0f057400380032c0e139402a80590aae1c1c3a7c107274e071cb184707800e000c990962311a211c46aa8d0d1a8e10d43a841f781fa16c42d59231000e1224186800308a2011c1f381f72b421c1c0b94557800e155c001470780b2015c0248055172205740038003264216b470587071b1a377468f8d57067206ec9258905082a23d2383c0070006581c2729321086a364c6ae8da9048a24ba0fbc1f70b53168400380030912155e9908e148a8f12240019321061507de00380032c0e13941f3830d02ba16c42d592312c464e5c097872f0e961ccc3c880fd0912151c03080f31722372404a876d03ee0d5c6d181b10686035c1768dec8a8f001c001960709ca0f9c186815d0b6216ac9189623272e04bc39793e287cf001c00196232642350a186c00700064c84b119315021a0acc6a1800700064c840d48de4821b001c00193212c46210a001c0070006114c2d685ab2222001c00184530b5616b48ca830d000e043498f85ab0b5e000c229840b09264d949fe84710a06179c2d685471c1e35046828dcd1b4e36ec01d81a704a6013c2ab83e7086a432c704455794ce20345364547800e043498f800308a60c342d585af0816124c9b293fd0a064e1c27285470aae16a42208b33048609944238b8b180244822d4cd03034e34f22abc5a3269e069c6814547800e043498f80030bce16ac2ab880d14ce151c2d44557800e043498f8a6d0aae16a62d18db68a8f001c086931f0b5616bc00184530816124c9b2847127fa16b443b8a6710e6151a2abc007021a4c7c2d585af0006114c205849326ca11c49fe85ad110221f453685478b463724681825307ce10dc4d8430d861a000a12ec5ab0b624d4c91891548007000c5a593352c9a4552001cb4b000e043498f923b0b5616bc0018e0f04ba140c9b0816f1a0a49446bb94110ece356a12ec003108e382412e8007021a4c7c70780f31c3e16ac2d793871a8200ec932874d0a8e139420784930e9e34122a3c0031a824e1c5a588470a86001c086931f1c1e03cc91d826b1aee151c3fe8d048a8f000c003810d263e48ec9c38d411c1e03cc5a588470a8600ec385872f1c3e3824932874d04ba069c93c85a903ea356c08281b1232d0f9e003810d263e13942819387269e1c2c0d38719016a0034539400380060976003810d263e4d4211dc70b0e321c5a001cb4b000e043498f923b108e16ac2d7800308e2103c11d825d0a86059427283510e0e448212ec10d000e4c7c91d8b4b108e16bc2d5800308e2103c272850304760974205808300fe150c0b287fd27be030c014808907ce00ec135870f0e2235c468787250a2614749c28d470362052a1f3c1651a76349c6858cc10a8e1c9212ec54302ca001c98f85571a7a00ec388423b800e4c7c5c893df26c9000e003810d263e0f9c0868007263e48ec5a5825d108e000c2a1816506a2209442487070f921c2c03487190f9a1c5c11d8d3b1ae2140ca5e423ba63e23ac281816f0476494425e866b07aa359a475c4a31a791f262a1816506a21c1c03487cd0f912126003931f0b5616bc9b084931a7a34ec25293df1a1520960868007263e) (ReplayFast.packedGroup 6 0x25ec4888129133e0b7416381eb11510b764cf89bb00e6010c020807912a2132425b80b11c8d0b1e00e804700ee0b1c846864b25a90b1e1df899f137e0e7c16389910aea25a2163c99f12f624441cb81290d5a01d4021801b00f220f40c792b7063a24c44c48553029a487429e8f63068a3c62159ce4103423c7a157c1631e990a9e2f385cb12e5022e04580e3085656a2118c23112b215f44af42318b02164c4c041fd83fa263c2c0895c845f1aa48b54219885214e20fec5770b1a257a0fbc9110afa23f20fac311299107b60f6889d0b26226a0f6c5970b32256a0ecc5b7283651a20d2c25f089a494a0c0c77703f505ce2239570827f061c1969486813f027c319412f85a60c22096c66b0886461a06ac1b302ae4cda060c4f70a021a7a05aca1d1442160451440638c824ab2030c5712b6a15aa02fc0230261005e3468699002e14d202dc00307d616dcb129311068e352200bc4492651001e03180e1000603ac072800700be4d94674810d0eda342467a81851a020f642e8801719de016c678810b0366018420d8a93265d01860c28d010a3a57fc682405b8006061468083d905aa33b40df8521280a201200bc0eb00be001c9b2810d1a120394674876d19ea061468085d100b6014c16e801680b7000c2d585ad008a01844d2401780be03ac00380e519d21db467a9365021a34240c28d010ba2014c001868d0d3218b434d85ab0b5a33c400b804302d2016c67d8381182e0d9467e81d927ba14bc0cd81b904c22bec030c5b719e5016e00b80430596017c075800701ca33a43b68cf526ca043468481851a02174400182af19e616dc1e28cf10c5a1a6c2d585ad19fa0e0c0db8c1715f6035442a8b88802f03ac02f8cf1000e0394674876d19ea4d940868d09030a34042e880e1000618b434d85ab0b5a01841578cf30b6e005c0978cfd0706305c4da8bfe802f017c075800701ca33a43b68cf519e608040019365021a34246768109033e061468085d107b2016c031803f0052022405a8cfd036e005c37e87bb0e8a10642c3841a816b000c0868d0919e616dc67685ab03b2465c67c81b9066e2a92030ccf119da067c3b68cf5021a3424316869b19f60e040308029016a33f40ec919726f24e5c0dc89c0816b16b41b28c170ba2061468040618eda33d40868d0900a616b40978cfd06ca06dc42f8c17138a43e42e88147027e340202fc00701e6017c07080030b5616c40209231016a2e4433c8d8d00a602543b68ddd21f2368c08280c10b6e386403081811ae605cc165812f025a34f46f68733067206dc3c88821054e372436d9350830316c42d592311b1a4bec69e9233051a513a0b9c0f3016a355c0038b910eda368c33c8ddd0c5a1a6c6b98381034605cc0d28dec82e70bb49ab406181e602d42d880070b5648c46c68b910eda368c10080530082025487c81050cf2017c03080e10ea61d64398812d1aae49f40b983471bda0f246e4412d9bba01040c040c181e616c400385ab246202d46c68b910eda368c10080530082025487c81050cf2377402f80c11bda04b43a987590e6205cc6ab81818fea0b2c9b38d3d067204aa0b9c05f00c203841a4927c825b08040308217051a4b6a060c007079202d4079800717221db46d186791bba16c42d592311b1a017c03085ad1b920ccc5e893af0eaa1e2c1ab82a7045a37b41768b56816b02d4003810d07aa2d2a05ac0e5016a061468e8003000e043469285b10b5648c468885b7008203842d68455018234344878d130ba2269c0b98d17068e2ffa060c4550006039405a81851a3a0f64003810d1a4a16c42d592311a2216dc02080e100aa05b4043825b1a26174406087b128d211c426040c180c601843d585f6816b02d4003809501c2036c188944e816b014c020809521f2001c3b6810d0b6216ac918805b01c21a6c2d680b501b60b24176880f0302061409680c11afe358c6c58d870ba2305c1b283d31b0904b608280030c561a642d68d471a92352c6aa8b8d26de08041ec8231182e15940968760830b16b42d782fe8183000c0c085b7012a001c8898053008243e43b6868d0d321a6c2d585ad0d0e0b2c0a39463027e024c06081851a5607b469d4185812a444c34680930d361a1c34c9463000616dc0d88053008243e4082876d0b5616b40c283390cf2366c6ed81ed98ce174465e40c181824d9a0c2c05f00c216ac095872d0e621d0c3ac93af043235940078c6703090606003809501c2036c17682c9016a014c02090f9020a1db408685b10b5648c402f80611ac236ac6be8d951bee0b2c6a2819f030204ac396871528320f541b841819a8a16c42d592311b2a0ce452483cf1bcd04be0ec82ed01ad04b6001803f0b5616b410085b70df6060465e410d88ae1c8a05ac007012a014c02090f90b6216ac918810526de001c3b6805f00c203846c98da91af208040d980db05920bb46f9834900cb540409d400781e203cc0f68c7b1b6e02549b78dbc8007001c03280030a8e31ea001c3e702ba001c00193212c4602d4086931503e6001c00193212c0e1394b1188d108e20f9c0868d07027235e402381bf1aba015416e81c31a4504360038489021a001c0019321023d02d6086800700064c84b11874b016a4c54244811f8b42385205ac0070006581c27283e70e5e49d4990962311a211c405a925b023e))) (q (q (ReplayFast.packedGroup 6 0x249c00a88e5220620ec380919d237e0a4a00ac01503fa0b1a01bc655076646aa00dc17721e9005601b846905fe10ac35282c700364374414907d0caa005405b91ab2bca0ecc0fa812911e207dc446853711f107d6436885f109615f429b8866816f217409488ec806f10ac00d801509ca15c401b80b703ea0e7416e807300f2132417f842b0d4a0b1c86e882920fa011c100906307ea24fcaf2892284030764af284bc83b3248425b8916816f0bfc21584e50ae21a94163801b21ba20c43f786390caa00540228047006e0f6435785cb0bce19b425b88fd025221b201bc863025223ca00dc0150aca10aa00cc3f50a79005621582ff0d4a0b1c00a80b7003217444934019816e006401b801b04260b1c00a82ff071e1954aa088ec816f005417f842b0082011405b827d2bd618d432781d90402261415188791296242426695ee84030bfc0fa838505ba10ac35282c70dc2578c417882920fa57944768923123a0c8426694cf0b0e24920ecc045008209f4af5864f0c4210ac27284db2ab102de00a842b05fe1a9416388c921ba20a483e95e5116d005614780b711920a3c05b80730082011c03c8037117611a400a84c7093500561478019016e00dc45d80150086011c10085b71ed6122c46081d91ed1080617f842b0d4a0b1c14790dd10621fbc05b86392ad223040ecc4b5117902de020804504fa07d41ce95eb0c9e00dc49b401585fe0a8c31c82c700321b9c21586a509ca0b240218041008e4374418882f105220043f787d1002a33b4724857108d202dc0ec8e4b2ad21b3c25785a923da47f446241d98082010c151807300f219ac2638e46816f0bfc1518639058e19540218041008a011c71e866f0622179c46286af0b95005632a86e105da19bc338844304a203bc1ed80b70e361d5c3d687b7042e07642fb8015040213cc3d3952e87b70944007808f0122085ca1b87ed0eb90bb612680ed06121dd43b987570e32085c00780b68547140435789a8851f00641478909042600dc149c9a912961abc2d4428f851a006401b801b04260a3c16382ff08561a941c295e3105e1f4401b839f11e623f4234922511f214dc2c2888c851f006401b801b04260bfc03a807300ee01e4afc885311e223f417681eb031e223201bc42b09ca01cc03c84710ae213241e7401b80320b1c17f86550c8e10ac35286e100ea01cc0218041006e011c03b8079003657e4af18f551c8234cc4188299052603ac40087ef1e7e155c30c83d5087e09441ed8f4907f2058c287401b8032010c02083d300360a3c1498e3c80370b1c17f842b0d4a0e14af188310fde1da400c83d309120f441e386550c8e0a3437080430082011c30c845b0baa391472182a31c7e0f6c126816300361e2c3d483f928d210ecab4401b80ea010c020801b06b60d1471a92d3073d175616382ff08561a941c295e310621fbc40083d307a2191c0218037008e0a647a18f3d0aae0f6c127816301d610fca34850f8f621ea43d5870b2b6217da244c043008233ac14c8d2c80331224163804300360064022850f0baa2174425819507660eec79745d5808a010c03a801b0a1e052478784891e3a0724425450f89120bfc02180450cf207d479691250a1e442442f450f831e217a244c2ff0086006c00c80450912175478e81950cf2143c79646798086011403980790362011c79883d107a63cac794816304a619e42638f328cf300dc2d0843b108a4eaa2eac043008a01040d08e388913010c02280411c721bec021804507763cbc1b1842b05fe3cd403a801b031e15749698f0f039e1224448888d068a0d0217fc42b058e010c02285d507760bfc48688cb0cf226b410986db10fe04a47978707031e229c1d9892c8e0f19e44d685d505fe232c215887f121a084c02180450252010471c86fb83423c7236dc5d505fe232c4868679135a084c21584e50086011443f81290ad63cd233cc6af0b5225342ea82ff1196243421584e50086010443f8129016215c472445d5928624b44db82c7074e175446582c72bca0b1c1d3807500e601dc03c883b0f2a515495288528bab10ac021804100360064022804704fa0c4416e89ad10fe0b0448681290c9e25341fa8f5f077e229c0ca81791e45174635c8b748b530114023864b0b99161e1638587122e559c48f858d1231161e21590f312311596484812910f1155e32a866e8a8f1ab437086b9063e1c4c273833e85bb011402382dc8a7b42248a5908085db0bb4021804129c9143e1cc838503ea449445c4501808a011c4d485cd0c9a232225ec937096e24ea25cc58112c9129635191608913225417f888a88570b1c215844792de16044ab442b858e08c60238043275a08c220dc9850b26258a20cc07500e601dc03c95f887cf0e5c42643d980ea01cc020804700ee01e41ec88b1120256fc42943d98086011402383d907ea3fd47b58213025221321ecc0430082231443a80b1025239221e7c0430082011c72494dd1ed50f2617e90d305ed0f1628684d50ad90dc61099596861b12dc95e42c7858e011c021899f275a26242bd89688617169489742ff873a07d2176c04300823f7216fc6850d1e143a163c2c711090b7635791ca858f24444bd81290082011416388cd04fa57ac4cf89bb00e6010c02380790c9a193c4d78951099212dc1fa8f68858f0a344df89bb0c72) (ReplayFast.packedGroup 6 0xd3411485e50bc20c0417c80f90ed92156212841a90a71a041b548518b4a0ce419894a70b79213618294a481ab0d1c06a484b807200f401f803b1e6a38e42498f309093216c1cc88b48f031a9c3c04845812e065223ec039007e117c31d847d10890c6e07e831a908f00f401f86ab0b79211626794f88bd703b4123913f0bd50b2e11f8241010a00cc2144015802a0b2a0cdc01503350b8e00a82e2907b0054b02482b802a40fa412c0152911208e00a947a90430054ae1481f802a4aea407c01525910a2e00a828a901b005484c4807802a51e2402c01525711ff600a949a8fe3005496547ed802a51023f5c01528611fa600a909c8f9b00549834603802a180a3e4c01510551eee00a91748f73005491b44dd802a137218ac01506291ec600a88228f5b005486347a9802a41e2052c01501491e9e00a90fc89b3005426c477f802a43e23bbc015103d1db600a90ac806b005401a4087802a021a3b0c6e90dce0662187c15b18090a6e14d830e85070b0c141828103291d7634c8b1300051d5e00a845522351d560ac813a864f00f4193412f81ce04ba06ac10b01a91d4e02889128ea3591c001474f8dbe1fa23a1c69d28291ce635395488d431a8c35046798cf2000a399c45716651cae35396108e4f189ca3547238d4e57ca38dc6a92b791c5e320959e8e2b190495546498d5a1922383c641255d1bee07195a889e7134c279432786420c9a36dc6df28751a8636f91e08cf304849c846758dbe5412339c6ab0efd1926190954c8bab1ab490d45d18d4e201a2e4c6e728e516a601f937e8b0f18eca7941cd8562513a008c1cd02aa041c2908011269915961cc8395140d155e35692268a2306d4768450189a615241fc44bd897a22b428084bd134625b425a89bc8a1f1a1434485348a03014c02a8fb903763c2a25ec4bd0a02160425e45018b0a226a25ec4bd12c113ce02c80550a9213b63628534897b166445144b980b20154a2244a5894a3a9421b8e9e894b10d42208ea08913005484f4447936654942ba8aee882f005461840c1818248ba11dc039047503360af81a70e724302008c7270f7203340088416885700e407186fe8837134c362914e88331b34369811c87f31ac428543e788aa49ca1edc43b0886417a1ecc0152a4253b20a0c35b271205021e7c2d705a6404a17fcef51dde0b4478242ed862247fc17b90d1288d0b7631e8271060a0a82163c0150d2e1fac883428f805a00c40ce421795f22ac41d38abc80830684020407982b604f203bc4b7182901d6279867509d901ce1e59202808f1994a5192dd293d01161a2938a80871a948c29492808300e407593ce803b09bc1604015842e007400a807500e601dc03c88e9137e26ec4b486590dbe1a9c31c899f098e12d4020895108ba458441887ef0ce20c1414788cd128a0b7413b91190a21010600e89bf0c72005447486590082011402390dd10621fbc3388303060a23343278042854f18c424d42a3860a51b2147c01d002a23a41818305119a0104022828e85270e8c90242318bce53f210bc01d1221080635591f883ef3d040d38e74803b007425c899a83b30c8492340b7871607d2021d5030935007600e8231016e0764021801503ee2354ab188d283ef007414941d98d421a9435185a912e5007605b81d9002a0a8c0fb88cf072a0074325821683ef010c05b81d9054608c431c86550402246c47b86b9076207da100c043016e076415183050caa011402386a5054e080432585c90bce43ba153c0b703b21064151c231008618e432a8015115e22dc45f88b10d720ec435283e72365085e118801500ea01cc03b80790402236c46992d9119e2144471831f0252084c3c042018462010c1009213105241f488188ed28ce248a100c8f728ce25ca00ec231002a007446d88bf11ee1a9c10b401d8086005403a8073003a011c03b80790d4a578c414907d0402085c46988cf10a20c7c094878104264b5447142178086578c414907d10621da432a8045008e440c138830511da43bc8b685e70b92248a100c015042e22ba0ecc041008a0a041ce92d0816f08c415181d904020e841d883b51236245c44880b7116e421484890d7123d02de8ce88310ed223b41ca80b684030a9c10086a70462010c31c804521ba1baca9c8829124a246c83e949f21d2248c33d83f5235a2172153c2310086251c0fe891683b300540ec88de854708c402180150526235c46d88d5233a20a483e82a2852708c402182931272245435295b68527010c31c83ab03ea0e4411888650086195435291ab10b90806118804311da23dc0fec6a52a7107d61d581fc83b308c40218655002a0a4c0fa80430caa08c414981d90402005402188d5054757944694201808618e432a84b704620a4c0ec82a3233a20c43f786710d4a0c0c039807909920804478857110be04a41e74201808618e40208045075607f4100838505790a8e1188446852718e40228047107e20ec3f78701199a251c25b9161094a19b435082a683b300540ec858111b1076602182310caa440c31c8041008a245c48d81d9233a20c43f7867106060c1445b828f873a0af20fac8d72206245a021c1f512ea010c02393ad0835085e88188b6840344948ad41fd84ee19ca0fbc6a72a7502de00a88d304e201dc00e82390086010442e80b7016219241688e3a83eb)) (q (ReplayFast.packedGroup 6 0x26ce12a824d04a626a47f549b19d3a19ac74c49af9352269a474c8e9044a26b62d8869e9353090c97582e8934f093c12b8fe2852f0a5c01b442b9e7a19ac7a843fb807a16dc21f83fa819f10ac39080ce934b01440278f909347013c0258ebe933f3fa412890389337093c12b8ff8932300ec9b1472d84ae1cb2157c165055d23d602988f4931f03ac0798e78931312dc25a8ac2930b03ac07980e51c5d26060b181571e2125ee2d0902692eb014c07b808692e703940798ef292df03ac0728e2891ef1954ab488f721d525a622983e102e617ec21449658ffa0fa2317c61f0c5e12724b1cfe50d4648fa4afcf1703763ad24aed1f1061123565b588d516d9256621a906c92af06ec7c149558206021a46dc15d03e5232e83985a320e920760258eca8f5f0a64465430f809a0c3a012c025010d1cd60ae950d2bf51cb622290cc8ae70b4416b8eae8a4f49c492f84550a190fde36e85510a920532172c64d020f1abc2e240458dce236c0ae859f0b422554708856b0ada139427d84711bfa01146ba819f021249d439a872d1c0e1cdc13581071ab2149c527857714b509ae2be857314c901162d089550b3e3844373856b09f637f42b6862f0c3e126c23884e511b61ba40cc8097036206740178105022a356436c8dcb103a09ac0d48ddf078e37bc0f1804501ee0cdc8558d8e84d701340ae803b0e6a496c9118e070e620b941a390ff1b4a10fc2ed8e1a8017057493a826b0e62002c3d783f691b71b9c2cf85a112aa38440538d3e91b3236c46c49558b42385a40ec2570daa386a242c03f233511662238ad886af1874315849a85e70bcc80b824d1fd10bce12782531fc10ba617482f304aa091c80442f385d23fec125901885d3092412b825320050b9e415845923610b9607080c3068e0d1407280f301e21234172901120423c04174825b84b608e2172c0e1018612341a380e501e603c417982e51de60b9c77542f39b720b9c6d242e581c2030c242848d214a193c1a380f301e2001c1728fff05e64d5a172c2e526ad055607b93bd04fe2072022c155068a01149c4835692a3479c01a4743865a1d0a404c6670c650ace15981ab10111e4e96b83bd28dd0ace3c982b2801b0b4c006494d8a2e128c6324011895600424a5c577149d251e1ff8034928b05140ba49438b02287249fc58d141924ee2c08a0c92730e9450c4883833a577401a486190c20e3c44149378d5a4832498c7a7216d24be13e892d8b56193431942c78d360b1a493d09520fa0c941d392b09247195449149258c8e579a491c275071e2102071c10f244100460718010840b0aac102821e82bf095c01d815f24c9147628e941315264f12083c1072789248636f9296923f0204aa3491d9dae06ec7bc491b8d521ab44ff49199e42069c72f49178252084c79a49159eca067c7e948f3805623ca11ec2090479244e5058a35074e286a488c3a3143124360d981bb1dc524266708ac092030c841928b9a90c7020c098886291fb29442c48a5c91f32de42c48b7c91ef1ae435a86b717dd23b619088ec91eb03e404348bf917e272caa88abc917f22fc510817b185122fe0bc817f14b921de45f887715f232ac2c58cba91e700a419748f184ee2102476c31f17b923ae02b825f010d23a6103822491cb047434f91b70339238e32c86570ca62dca46fd3ad02e6106a46dc8db0aee15f45dd48db978216245de48d9979e2f142b98bbe91af1aa43568bd290ef21dc64e8aea90ef1644a9642cd859a06a443b48d5970612cc5b848d3896e12c451e48d194d6554c51848bd876227a210bc217075a22f2467c387071a281c1d389f0919b0a74465c5b7006d232636295aa918f01dc6088c3280ef01dc60784b51819105646088c5082a2fb41d38caa918b2f8c1d38c7891832fdc1d38cd0917b22f45fe48bf917e16142bf8579194122fe45f8aef0ae62ba245fc57d0aee2b8a45ec3a5186d22ee45d8b53076a2a6a45dc3b107662a3245cc8b9186e2ff41d18b86917322e45b283b117b922e61d583a716b90ea61d48bdf076a2aaa45bcb69151e0ecc5ad48b5874e56221d4c3ab07460ea455b48b18b0615fc63548af8f2e2b6457c857b15d11e5e3cb85850b0215f45674813a272204a456c03100660cba454c9b30aee161456848a7810a02042a94813902631c465d45f98b6e10fc2fc489d97be0c7c5d1489b95060ed4583489196aa0ed454e4037967a2d2401b8585150d00de4488b23077a00da448cb471122277a44ac6a7071656e2448cb49006e22445438b1b077e2c2413b866307222102448cb490b0a2cf2166ce851ea500de5a38b3d169200dc2bb8b38806f2d1458889df16362d2446382cd072e15f401b95b9166a2a1c4028b22911b1a7c28383eb0005222e2f49206910b0cb40c3837c910312c4641487f90fe315425a8c4690ff12dc2598c7890fb06ac734487992aa26f425b89a290ef06ac72148759ea63d241a18f3687fb0ff42a7850c90e7133c22f83f523ea21b43fd859d0f8611da436c3f522ce47d2433c083239d219631d84b72af10c2e190830a90c7557c285485f84fe50d242ec29926f9216eabb83a707622d523b1c107271917962d586af0d3d04b6326925480cb00ec0ae80f10dfd003e12a812c801b091c3b18725019600340078064869b0a1c1dd82fc86031b0c1a8836106be) (ReplayFast.packedGroup 6 0x2dac51c419b8e520c22068c6c50d1241fc29c40658a920192066c0fb2bfd0196368806503a6014c2a586d50d960334373818909b6429ca3b87cd100e1a7c29c84290c4e08242f040cd83ae074c5b98981013a014c0d8819b268a0bec0ce80cf073a148c9de8955131e22cc06880cd193a23f43a692dd04aa19ac01c8cc119b240da17dc1050d2d066e2a6805324d6066a066c98f13020f8c4cf852501a222cc3a68c9d198219ac505406580ca15245b940658a92019203bcf611d2240c40668ff080cb0194a3b95f508120194afa90a70c56189c318845b0c4251dc98484db031a06243738177070a1b442a586d50d9612e434f85c5006a0c749e982090a4a48f42f082fb22e2238c29c81d5097e315c46d8c0f166a01dc2d2879891b728f44b982cf20e640dc831901520ae10fc5b640658a920f1c0324525935226ba032c0650a52078a032c6d100ca152c36a81e300aa045429288db019e067404b89550896385c9a288e491b72e2c21c94e308d618bca6c44398dd247ca067c6e9019d034646d81f302c63d3a067c375107a1a7a032c6d52bfe038422a926f03620f1c8a48a3922d2251c58489511296095402582d7087212ac068872100ca39247a78163019d28e666e8ce5148215dc51c4ce58aea16045324cdd94de28ec2c68a5c993b40e47dd905b04a6327266cc0f118222922660d05b24ca414a608c34506863e5a459d0171cfa408c7cd88b301d63272524c25314912cf61698e6c91670ba496e89a682bf2074584894712de45a412a894b12a210e416b80d1019e1c94741815f1c911a5e459811c8b771a5c34d8b1288574a6c2dd42cf88560b3a4a5cb3d1ed923f6753866b1d55188e30d862305f102de5368639016d040e0818c1084d723f4537826b14b523f647e826b129532f665e8cc103463c9a660c1a9197b3d6c0cf8fce994303940758e2a993b0d145244c7ba7a60cbc10582be908b211458843c386ee0f0a639d44f16210cce7ad8f4f06663cd24f6c6b703b125564a38b090cd62f02459cd5f1c4637d44598dd0843b04b410e82b712a900de31b863d006d00969e9832f04da009205bca6f13da29b451080b713f931c6442813098cf06e40df8f8498c703ec8cc4c4f821e0672605cc0b20d1310e3d692da987313542b34c31986a0e245e64c299cba06cc728496f81e225ba60bd09b2bfd30560df8b46981712ac785495f92be069c6054c11a646021a607c07704ee2352606c1712799302e72a81bb1c5d301619580349807025c1ba819497ff06a47b84aef95de50725f8caa715020e3c54e4befa11e1264a8d84e108a2471a0e3c1c72c652f7e081848897ab193c1614bd38c9e2f4613f82c0801b039c0064b6d8686433a4abcb6d036a255a5b6cee103663b324ddc263235d24760d08ea6921b26ec0da81b31d9117fe48e81b503663b02288cb6d121a14421e7c8f301bd0bfe2ff808685b70f3c17f82db204507060de81c11d892f1609893cd0052429424f4bc19ee2069c7534bbb9d22069c7b04ba5974a38f40d58f3e975f070c0df8ed296eb05645ba4ba5834e06a473942a78c460a9a5c8d60723c92e2eb03849688d71264016846b28652d265a48e8d03423f3a5a4c1a316912c267ba81a71d552b460268fb492a32c2475c49479cfa069c7a344978c3a18ac24b449f8c3a18ac24f47a78f4e251c5684861a5ae22144a842db85b64002427c861109d2e2654781e296ff01c403685529437262450d84b315a52dd61a3800c96e705c4928481d809a20724d2c2e9134a1c3a4d8c03f007226c25b6c90d1f092a962ad856a87c711441f1941c93672a9483949af935e26cc7ef825120312dae8b28f27034239225b2c007265a000c87f85a9169e1e3c6f58d8b1b8e355419b92ee96af20d41b54b55a9623a3c0d38f5c96a706a40d58e46969f000c69d8d3102c616a25a4c1ab1cc52d1e72c81a71e352d164fe8a6d071628821e7c3cf05fd2cf60d38ea29417282c8398fb9206e2a941a290ce9673058c86642c58c3a18b416242b585520ad43194b35988631cc62184b3189d2cce30e862d05852c8e7ab819f1f952c7682781a91ee92c6e31091dc8c53186c3144b11a98a06ac0d48e4891a35274468866b14572c447eb48d19fb6067c7ba444b91a2234c25a8a2a885b112c2164b1382e24622588c19f1ee12c260d38e32960f4f840f14afb8caa5852577c8e927a61792008cf572082412c7d38efb1d1210e40084ae39fda412c2db903c95072a0c1c58a8895a300d426c83e8954b10fc21c905c885705740b1842a859f05740b18f4a81170a44167808a9527236c8629274951f05b49f04a8d8f5a0f5a543c1c503863c02539c639257a293e35395e29493058c9f34a3d80a2013c0258ee8935b00ec01f80391c891d6e9fc875b13592076028881c86934bb41a44a1b93122b1a505c051009a3eca4f8cba7096a2e924d7c9b3135d26c64d88e76931f03c44c7499f807600f401c8e38886b000c15e8cf71b5e36fc4668d8087b710d41ed499b9336267a3aec6870eb90d261a490311f5a0d1c808434986923e741a18f9286930d141a4900493bf3ec47dd85b71f1127161a28349200d270622a926e937f16bca7a49bda5ba55bc86449a3809a268a4ddcedf03763e024dbc1c31d79269602689a4936b19ac75a497381e225ca4c0c15d1301))))) (q (q (q (q (ReplayFast.packedGroup 6 0xadc29c808708262acc1368b9f045254bc4cb87ff074e185229dc54b0a9250b42b8862b0c3a1ec424d807d2bfd139e1af8489017e1ec2258c549003a16ac03283850a7612c46488cd3198e32dc352863f099e1bb441787d109de32445358129179512c600e854900ca15ac9178d43000616ac2d6809318fa1ad464584b10aee55cc2738cbf17860c84350467f8126198e2c289b6803b0f4c00e46518b0631ba2fccc35170a4ce45fd44b198662b2461f443993ca281c51a801914e90096015953e803b1524032853b0da21b541e38651003a0094917843912ee32442c28adf100a322a21cc39d070a480441787d10efa12c421c8bcb17f204a418f80752bb60fac10785cb167d10e61ce83630d8a17e421c8571261215dc2c08c6e8bf316142bb899715d910e61c29201105e1f443528439172e24a4094880509de133c5f944398aee242c1c29201105e1f443528129063e01d4277878107d6132c10794fb08724adc4548b3b122e32fa258ca6b10f62732012c01d0ca21b54368854900ca0e1429d839f245e00942b88aef0d4a480441787d10efa56bc2588663186626645e5832102521924aed80751e8e3dd412780f102c617e2331c6a5240220bc3e895af0efa306433185811761198e19081290c92576c03a8f471eea083c12783eb01e207bc2db91cb135617e2258c6a5144a56e450a4025803a19442a48065070a28f400e865100ca0e149008829004a30cc4938bf8804b0e1400e865100ca480441483d10da21b542588c19124e20dc2bb839f078e2acc3628bf316be0094a7644b18ca201941c292011052007451289271429007632886d50da2152403283850a76326453e84b10d4a4804417882910661f443be90950e8e00741ce920917b201d427783eb0d0253ec66d8780803b29f461f89c7187e29f464c8385073e48245ec864f035e0c84aed80a906de083c00e4651878e01946718cd30ca226e4568465180ca1b542a48c9714f6338c1e386d107a248bc5eb8651025215c44b18f648ca3019461e8549192e29ec67186c5070a14ec1cf8bd706421ab40948a0b29da198cab390b118fa194435a931b1602009695b81890049198e61e8b8f12aa198c13b92470cfe19ec8914aef9922160462f44b18a9215c40328c590a92335491784bf190612c49048f70939b16144e6490b921620145e145d5863e175243dc87b100a27262bb8a609373334c4dc880513912b462c28b00959315dc6154a3d9772307c35395b917d1282e66989c9998615d464049c782fa33140bb92b6938316045f249b78aee2bb24d7cac909622b524b1cc3d074e301a4aacc3d07562e3a47ec2ef210522de31c81f48f3318e4a1e929c80cb0f4c032421d8caa194c57f4065843a1a34032879912c622dc2d686990b5e152c10c48b7a6421fd41ab95e88f33019410e89630f321a3434c81850a710e8e1d183b1116d1e662d885af00aa15242b5880d24d1122e07d93ba880306e40df89b6843b1b5410e43cf84a2095c17490c91fbd087603285490ad61b1436884db043a258c21c839e843b01941e385490ad61b1436894ed0ae2122c36c839d08021e641e780650db21b4424585490ae215ac1e3839d0802193c23484db0dce1534362854b12c623f4a6384b909360874206479980ca1b64368848b0a9215c42b583c7073a100437386c50f32255408e93ec92ab1524951479980ca15242b8856b0db21b4424583c7073a1004327854b0d8a53b42a682f700ae087486488d112aa4a8a200c64f08d21b14a7686e70a9a15242a592b7023a524401289af22921e6424d92e50802495410d880c935f1b9c9e9832f041608245e992850bc6199a012c4690dce15342a589af05ea034c01249afa5da0bda4d3c305164d122e032854912c615ac37386d10d8a136c21c848b023a06548db94ec8b8b166466b448b80ca15242b58963031a1b1426d95f10da21b9c08e84390ae2122c24385c50a9649c493580cd0eb60f1c8a4888317a60e7a4b1c0650a9222a6951856a820716ec4e440a38146040a2f0c115244116ee2358a6f0b222972235c5790b0a29920afc4472a4a22a456c406582be1b549a2815f00ca0f1c36886d50a921b142a585bb0dce136c91785e108d516ee032845889eb1a2c2dd43e389ea0f8a157c15d055d22d631f896291631614458489d920222721d1c3a311690ff626b83fc909b18f4426495d8c7255ea097c247025d255608d8c0291c7094c4d346c78c761b1a468c27d2bd508ee075823a801f03d400747eb8dd21faa235c4db0dce2344225908f11fa11aa468d057038a1d864e789c70b02272a34bcc7909663152235c6e717de11ac47145e192aa23f44684459947254940f5845882bf152c2a4815f097e49bc34b415f8bc2057a291c33712b9057e2a5926f019a057a17dc1bf03863b420afc54900ca057c917876105f5057e03286d10a9a152491795a300ca0f1c17d86d913021b4436a86c5033228e421c8c150a46111c0af49a98342341a47ec69f023a300a471c11d0872065222cc8a908b101961e8806491b7078ca48811500691786afa84be80cb152491785e10daa019486188d1147117864e085e0916703c40799026900f26fc5774799812a03dc4ba9357277a42ac17a826c8bc3152403285e1078e1d9c0ef472980a22b4234bd607093d178603290c305f7) (ReplayFast.packedGroup 6 0x164c5f649f3a51a05342d8862b00521dda441ccd5194e164c63a44fb831a062441184fb1105238eb2c8cd0879f238c1e78feb049a40624f0ccd5194e334c6488bf929fe30ca4dcc639245526be65d817d186d26261c1839e929b1b9c310862708d252b249ec6870d3258ac00143cf84aa0f3a1abc00307d60d5a01dc03b00723902446c6870d361a64446492f9ee240dc19a904891f326244d748eb925e09f4985429b84a60a6a0bac17517e1239e22988ea91c30b44123919091a7267447f893d0ba223823d3c63918a117260149442870f06d40d98ec481e70d143aa40e581e60394784417595060e1c1ca8abe800b00140ba8de50b9221dc3d389dc8b9300142cf8e1c82eb0014316862b0c3a18942e44005902605d4002892913d5136626c91d10069218e46989e11371217e37483bb062246e41eb82bd163618a4497958e800b05d4002881313d64f642078cbd16921d9ca98440f84fe29ba002c00510250bae64f8cd485c323e45c3421b812e313a002c175000a0e3c0bb821b267e211417091a9209a3d6c822851714a204a45de427f94a2164c51d421ba2f200140ba9477071e0fe485a808310ce109c473400593e6208c13f947702ea218c99f840f08d2193c2af85c90d3a253410d885f2bee0afc1758004929b277499f894d05c2321c64a859318b925364ee94772352103422788e7a09a41244a69044881f27749e4904d1bc6103c1708c93183a321c64a9461176a1a9c35b85151241218e411818928ee45e426a86b110c6239a4f9c17513d71e5c6558af90b2a31e24f0c8d3072e0e6458749dd968a30c45a28391072e2e724e9cb4316320e9c59049cf872222da491ca6d14de27745108a6b1246284a10bc217186e273c55e44c5898a2d024e7c3b317b9131613a8c3519ae334c5fd86550989270e6178b8126722fd24dcc9fd072a2772469cb4114da0e4c5e640b7816e29aa208d1d3249d0e3e1c78411072a45121c7cbcd173a0e3c587441196820e1c61a40858822103c04293b2908b307459782751089233e6198bcb240a2e0a422d461183a324c5da884511031a9c19095d2908b324c60e838b176920860b181571f3d10e621c8a7e82eb05d44094563944e28141c389e289c7020c92642f5889620820bac8a902ea216c2b1428387660eb45044175915205d4141949909c60bd40c881930796270a271d0b316210bd6141817511a60f2cb1c89cf119e2202141c17510b60a0c2af869d00e50a0e42d81750dce0bd41b093e121662c4492f80ff0ffe180c20b8b1d0796106442288d32a4e0a0cab384e31ad2525c1c88ba289c715f42c08c69072e2eaa17ac85b095e05d437383cb21660fe44e9818913720c44176827d097e193cab382f511a6208c63d82bf10be0a0c1078a230c6e138a4dcc1750796274c0c6836127c2510c0f144e3937215f427185e914a9276636686d318f61a7a4e9c6e7139e2494176809d083206524e3c9e11449270e96b9477006924964f489c3138d233e46789f3072a289a440c9d5074e274a0bac8a9147a05d4a4c8881077a0efc46989d9124918f631c863d13c5276656488d2924b58e42be8a59143e27ac49289d895a329fc2b289e4959306ac54bc59f1d51216e23484be82eb05d445443a390b60e8c6b4417582ea28f61eb84bf08d2157c979929892ef35a45d1839117b505d60ba88a892371b3c364869e88af19ac5ff4283a3ae280c53d838b144905d614183cd097e208c13f81d508d245e4327855f05860afc94c933f01fe099422b8175010d138e32a857d0856246c5214283897e0f34327897709c64a64141845724dd25de96284be87f313541fc47ff81fe493a393c87f0ffd0ea63618726874725dc1d1838b07522d6a048c091011e1862505ce811cae0d1c73749cf8b3e416242dc8bb10b62e6a396c1670e59273635286a30d4e2eda4e3c9cf075e28624dccd69140d10e621c8a4c936f113c22483e893670e64586489b871e0e544f9489192ee26cc4488395113526ce1c5838f075a2a024d5d0590b46415a4bbc977157e0ed45b34977875a2a5a4b1d28f012e4e4a4aac6b70d722fb2494c18f0f510c2e372830a922f582c9e3490b83763c22474c87f19a9239e35891b491a7167c82648b5a09a168c82448a98b3e1684837488191621e5c574857b15b1218e43193c90815183e35483250c1d21ee6108c3687830f0440243fb80060fec2d48d8a8f4f18b434d883d21ed02f605e87a6906f39c40d38f3a9043234c51947ff910231623d8c7b105a20b5c71347b1967a38b22b9c5731e720b4c7594681a102564c19f467f865e4f4c5e846619ef606ec76c453b99ae22d466544e79682335c3308c352a822fea1edc3db037a06cc7e943db9f0a06dc7d740f181e203ac73e43d987b626ca171c003087e10cc70642298c561f3487a4065800600fc0038d5d009a0564085917e803b08a400e86990d2616ac34385490d8a01941ce88e9245e0b8c6488a6b17962cfc0948d2885c70b8c114801d0c5a1a6c34386c5078e0e0c25c83d885c7007403282290a920f4c2b58dbd0cfe18b434d85ad0b620b8c1de8241070637cc6d4883d05a2239a258c32517f108a600e84b10c561a642af839f0a9215c400e85ad00ca31f404986b507a612c434c85b10b5e1534362854b070a12e4951882109ce1b5429d87f5017e)) (q (ReplayFast.packedGroup 6 0x1f0465d8c9522f231544748c79298650fc5398b4307d6179c17288e2840308cc10041d992aa0764619842d170507663418955117226e4873401183b20b9c4ee801119aa334c100cc3317f22f2c35395b880232774332801119ae30d45fd89550caa2e641d388410c2a09bc3c28300802327741b0835100220bac6558c3717fa22745e786bf0d4e293c417877d0e560cf42ea820f024232541008ccb0bf6202c8d4945884031ac43be866504020c2c5a184cb062209f48ff850d05f2034c8d488e70bbd0bae4ee823384661a9c5ce8b95124e20a494e42e793ba004427382e719aa334c6198bf9198e1a8cadc42e78022139c17382eb1952335c61a8bfb192633241d3860e85d7004427382eb046632ac61b8c9517fa332c26686bf064a1a82175c6a50d463232173c01109ce076436186b10dba179c19382e705d632aa193ccd7186a2fec6648655124e550431b913110222d04ab38c532ad10bae00886c30d621b742f384e70b5a1b7c1738c370a762ff4665832507d61afc2d286a31fca20bc40d84cb09a214342838cbb25be15a4373881502261b0c2d693cd10ce21fc1a442e78c7208cc3518c2f17ea249c30542338caa255431c88c5236507d635386a3178d07661b388b913ba13ec0fa82e707b2335c61a81d9170907d60fa89dd09f60d8445c86c30b5a1ac417583d10466077a175c9dd117205dc1b7811883eb27740fa89e107b2335c61a8b8517f61a0c47842e180c215820fac01109ce118c0bb86c30d621b742f3846505d60b8419389af006e07d443d44658d8616b461c88150c4e0ea49da91a088c722e408c8463186e33546658bfd0c721a8c19295d304ee2e1a231c9550d06270c31f84c486cf329c6548cab1846273c5bc41d98cb21adc92381d90cee2f3431c836683eb07d4899432785d60b8443d8327135e05f445b432784ee196414684b11342335c6658cbb0c721a8c3a7959721de574c2318465064d12c635b84b089f733546198b8313da2f2a273c6c30d5e4aa2193c24d064d131635191b28963076446c449d923a3f5a228c6e9162510c64d48d7887b322e41ec442d8962491a20ac4070c05102648c81a1033e390a03bc6990d1a2892008c077079a00421f1c0fd0135004636a801087b34a74414907d07b232ac61b8bfd0c1232521ecd0e9258e1adc5f6436f8c7202dc37886770cfa20a483e90e9170e454461b42e782320b9c31c86770cfa54a444e42e78232278431c80b6823317e466b40b78de220a483e909506d630dc61992c717b9004603b80b7002205b40b881192a620f1c159840e823301dc0bb83bd0742220c4ee94210ba64a74414909523b60dac4768b94816f12fc60b91791025004636c8077077a0efc08c80112a621b2c36883c7016e248c40982b3245e499c9ec40b796662c6c05b881305661b9c61c93d08023046403b83bd077e1b2c36883c706de0e3c409818d09ce248c0eb817707424b3c4c082e72136229c44188451056429431c88d30d4a2e945aa803b0022174c8a8800e85cf1b9c1d084d522f226fc06287a727ca004417388ce86df4b3c08c898100ee0f1c36886cb03ae25cc0bb8119077a0efc1d081b1016e204c1b7909b114e154c441882b0862114440e852505ca07eca1085d30e9a18e44e6870f22a223721b7d17912c627740bb83a10312205418e8c7b0c6a50845ab85d2823301dc308814d0232045c36586d128c6204a03bc6d500ed0bbe58381e08467375c946407780ee08cc22a92f0846701dca48823303be07840b6814d25be03e49d480290232045c1c180db06220bbc9de892300c22daa177c5510a9e0c52119c8130da21b2c03b83d3151e078c07c958b062250a417793a92baa5244373880f0f9a248c1c782330aa205c458885710aba2e441b7423386220e3c49186d10d960f4ca14831508a2153c928836f0ae22c4203bc6d50db208cc84d807b0d961b4403b83d9102501de119807b00ee03ec583407782ee08cc84d807b0d960f5c3688385292206c440986e7101e45e426a81890f9a2c4c34f928d063a4f4c0f180f701a622e403b88c718a60dac3d3883485cf231c34b81f511a908ceaff88130da21b2c11982e684db0c2411ac573034e1ec2119c55107b20624373949109aa289434f880f0a9e021c1fb93d32a4e09b411a8233085a13ea1ecd49109aa2894373928d03bd0b9e40986d10d9627cc1738a8f2a4d0b9e36886cb13e62e24a48880f07ae0e1436886cb13e61f340c6818916e6074c173808307c615c4a3b93e508120f6435a43e38dce0e141b783e30d3e4f4c4df941c87c711a42ad84e107c610348bb85c309390dbe234888302ee1b9ca7d925d2b4e0c7420a842d2ace174c262929d105242541b5836f04ea274a20ac31d110605dc8d8841485cf074ca48880f0f9a06344538087105610c422882e70cf61ad64c081b10ae24f7c4118729135a263c0fd874d134a1c3c101899a8cf7220c0bb86e708d2101492e95a7063a105620a85d3984654f461b4415882a333c6478bf7194a23043044415a8421b9457d89cd0c72578c8d38831105e105440086b50cf6231447185d293e7524437381df02da27ca1b3c67d06ce0c848d98bce8d6b169c40d94cf0d6a32aa04dd179249e030c04d8c38944b1a6c3e6946281cf039c5ba48b7916e32e2462c8c52a7a308a462c8c52b72) (ReplayFast.packedGroup 6 0x11c3628097277a50a403584dd0a5e1ff497085f9116a48e422b8b4c84df027c023801d0d8a1924023926107a20f1c00e8097073a4ef4a429429008e1ba40c3951d0d8a01ec9e682af12e622a40f180470a021ba436281770a2606c42fc866d05e6212c32e86770d3e14b426584a918ee31e45d68b2b18da2f8c32386b904dd19de36286890d5e1b3c29792e507d119760fd874d22563c3438745f985ee0b6c5b88b7d0b1a2e1a2ecd0b304360ef41eb4565879a52443d644a98952302a2a0d5611f5512a625184a91e0d14ee0f181e1028e538a201c3bd2922078caea93bd073a480c3c986910f710fa6201865d20e210fc830420d83c2051ca48820d11b6137429d83e884831ff4120453b85ee083446d87fd07ca20221dbc2d106860eda248c51f1645101e3ed870f0a82013c0258eec8807110434143ffa3fe434417b4367846a0602118c3670a7615920cec5f91f99028e8578530813f011c362856d0ad6134c2a484f31192106c35883a9028e051411892c30bb224f420183ff090e101c248867707a20f4c1e383f7034a027c0e980cf073e028c0ce409f808e1b140f0840924f6027c1cf945f0cf5027e374809f0fd519ee1cf88b9008a19fc34f4677808e152449e88c9028a051c35884f309a61b1415981d503a6145416685fb11ca0c5402288b88a57095c125887d098901764b986c50a26059434b86770a56246c2f283cf0cf6017489546778a2619dc89546978a2625cc220912a8c23184471846838876110c833467ba81e545421e90648cef10dc21e905c85ff0bfca50466d8e3e4344872465d887a111483240e781ce407a324c097033a008c5b787b9028e067230ac1a71cd5184e2a6854b010d067e7e4819f1ea50bfe2fe82fe8c23069c75b460fa81e3ada305c04f00963b9a304c16502ba3d62285c1870a15180e07d90ae8ae740ac7d3901d0ae63bea2e8c5d12405180678981a71ca117ee5ef83d681cf40b47d48efd01ce403a2fcc1a11d1517c60b2912a8bdf4ef418893568bb34eb42b545d785ae3b9a2e9ca47026e48bc98994f68ba3563ca3845c39eb2069c745457381ce403229fc5d90ccd148639388e88a3f068c0d48f248a2b152426986c50a5e142e0c587ea89072c44258895107a61482232c59f208d116e04b837b03390ea697392670a650cf67a681a71d010c2e2208710828704dc09a922f02850c1e220854485d72dbc0ce8de50046047436887b8854b4b5c5b7423384662e9a149cffd1de108ce4f88ba88463142c241850c83df1454a87419b8426190c15240cb9ee24cfc09a81371fae00a403d80c3123902be0cd80ca81573dcc0d38ea8808f011c0558bab177e160400840ab808e0bac2b98bb2808f011c6348011008e08cc0558581072e1a9c1858c12815700442be8047902600440f78cb318d608cc6138977008e32bc658865d064212d453985e70bd232b435780af191202ac8a98c4c815f1c8c417877d10621fbc3e095db041e171c118864b1899011e6588c6b008e02ac8bc8c4c8157195c25a8a730bce1c8c41887ef0f821e6412a863906421b7c4c3898b08ba55fc849910f07d610fc05780ab166e0b9419e8cad0f0244641f68123024e09e441640478e4620bc3be87d110621fbc3b487c10cae12d453987990642322409486492bb6083c1188c4d05262cdc2328213008e2dea149c20f04aa18e44c3898b2ace57dc5bd8cad05260c1c2f985b7219e14fc03a41ef902600440f7857b19090bae2bd801083df00442bd8c830466306c190896712d61a9c00886df12ee18e4a138831105e20a43e088010fde1f4484a855718c245e4623887f0b860ea459682eb18fe2bec35d94cf10ca19c428f85ef0be2175c0f881ef11c217448c843a984ea02c4440847b02ee116c61c42eb81261b0c40a8c1b075205dc0c482eb062209f4944832e875345e46238c1b1872188422d83a917ce11dc23d87f907d602a45bb88d1219217ec4de45c387420efc2e88b768b4f16dc2fb45738afa00422b2c391136515863c9822286cf14ec1b38ba08a770e4c1c4839716491196a3382dd109a119465643d987b215941cb8b168a430b5c4a344058d5e180420240c78a2e14847d440c5818a567406344fb9f8a068473e44d9a9a63d3a268cf4f034e3a0a266c1a30356396a262d4651cfd12c65b5837322d1011e0238cac88cb083ca8344638cca0b1a19ec20f0c72195c259833d0b0e29cc65785b72bee32b2216c18f0f921fc2207c6650bbd0f665ed839316a10e3633282fc86df4b0c98b84d886db1da4aad436787120e3458a416b82d64a321a4c2c1073d0cf625985870cda0fac2f385e92ade32b2193d0430a363e92118c6570c7212cc879858721e219b465683eb04622cda180c3a70d720c02185d5b917c10c06192839104cf249c133860a85d72ecca958b7685cf05f4429836c80230044207426f8d4e0e5c37686db1052184ca6a42338402204a008c813002208061de81e5831e079440741d98d1a2232008c01103b20efc66b8cd50c7230dc1d08b87240a2f3a0ecc011074207646198c23186a195435b90e710761c043918b9c83b3277400883a103b2334c65486b721d220ec3ca83bf170a1fe45fd41d9872200441df81d880232774a108011040230dc5e78cd519a2194c2d3863917fa32ac35f86a7149e248441884d1099a))) (q (q (ReplayFast.packedGroup 6 0x433c2e787ab0b4e3e1a051c047000212e411486c5031e062426d86e70a66074c0ea82cd07ae4b349e992ed057a0bdc04fc2311172167c2e140138002063c0c4805d008e136c1e3839f07a652441e886c5003a08a41d485330a5e004c2b88815275a1ac41fb867f0b7e05ca009c0470002136c362801d0a66074c29783c7292208a41e8818f073e0a341e9818d0312017437384710c9e19fc00985e51236027c8648bd30481027e02e80470002136c36283a912de0abc0d882e9013e02bc13682350eea1dc43b9878d0e421c64051859f1e06548c74940a3855e167c19e80a306860d6a057c59f1e8a069c73d40a38c221bec737409f92de06c445c836703ed0176023800109b61b1425c805d27be4ef495b81d703a614cc2a5854d0db20074546405d8002011c25c82290d8a0174368801d29da10b405190f5256e0774310894d2b02051c04f40a3808e000425c805d003a10b40c482290d8a1b44a76854b0a9a1b6405192ed03aa0e840bb831d24e2152436a81b10ae20efc1e68493092a31ec9e985cb046215cc2d0811923ee02da051c18d18860f5a02ec001008e12e411486c509b61b9c299852f028e017487a92b703c21884318862708da11bc4a69581078e4a8401a807f085a4f4c10188191236528202ec0470002136c3628533028e14bc25c822907521b9c2ae818f03aa01748bc8815275a0f8c3589581115a4bb419793d30416104417b864d125a14fc2e3409f81fa31ea02ec0470002136c362853303aa15740c681450a5e12e411486e70ae201741e992db0f5a0ad417684230ccd017624a8493008e000426d86c50a660754a25818f0aba06340a3852f097208a41d486e700ba1b5c48d83d725da0e7c04f82f70a7d0176023800109b61b142998147097208a437380a300ba27641eb405d81460a3408383e912e6011c362800109b614bc29984b904521b9c0d883d1056e0ab41579509109608341e785dd015e0b2402e85a10b3e40d47fb8f6f0a46409202ec2af12e60174971804b11fe3b9475b83371ded02be02386c50002136c165852e81470fa44b980470002136c3628533028e12e411486e70a2606c41cf823107ae182496692ed05ee119445c912b207502661cf80991621027e15682bb0c6500c629880590f71004e13e83ff0581000604f80470062000400980a316920da407f92e7215e138c09884df09d9028e97380a3078e03340ed40a3a5ce028c07d90af09c6131c0988137089e137c29a86850a0d028e97383c703b5004e0008031013e2dac07f95ff0062027c000804716d632f407f90af07a21b14297801325310006018813f008e027c000803116221b1407f95ff0ffe1204a4c80a3015e0ef432440af83c614ec3fa9491012e1e4c4428403240642dc01a81d3217a10941768666800300c409f8047003a00c407283c707a20f4c04f85130362251c2689169055e094c07880ab168e074c0008b6f051e0e7c14680ae81570d140a0400183160dd43748363003a02ac1e980f1128e0f442688253055e0f1c8b486c50a2606c4a4880a3107a078c4a884830302033c29684dd03fe03d441b866d133e252c21b84ab0ea60004a044181809602ac362851303621a24367852f161241fc22289ad0e1e503c39286fb152d04fe27190b4814703ec0e980a2815f45a40d888db12a2022416b80ae81eb094c1a19291076e1d943d140e5a93203fc1ce94e3028e137c362801d215e14d2018c09f006203d40728b49197a4b9c1e685ef03b5039607a8031013e011c07292cf18e615342a5856481cb00c41ea80f5013e011c0728b1125ce4cfc85a810f09a61b1435887f70dba141c285896925ee2dbc317915881cb00c41e683d501ea027c02380fd289e025c92782a905620c5c188813f01ca4cfc087821b0d621e4c1b740e58d8a04fc29789450eda1b74927884b012e036c072413f8d3a137c22d40e5855e140428981b10d161b3c33b837b1336538c5b78105028e08e44d18541265e1cf43a090ff0fc207c42a280e481eb0f4c018c09f008e03d40188b1125ce2d2409ec8c9267d00c6023801d0062011c0c092e71191032e0d08e948063011c0c092e7024203d44c7809f267e04d409b8a47296613ec018808300f6054c40b842909ce4b9424c8253020a00a404f80470a2606c41e381db01b6032c164813f118e14841cf828d06121dd43c6873b06b604f41d38fae834b06847544181808e007407a809f008e144c1e888a9178202ac22082af131e06c489540f5808e027c07a81fb197a050e97388c90d8a050a07ac047003a0f1c1e881fb013e011c28981b101ea4b9c0ed9357277a0b2413e828d056e232409a8137006204140418153102e0bcc21485cf09ce4a1c20681a507d2060491c88cb03e20c243ba873b0f6e4cbc4ef85f6830322cc8958181205103d6515949d09b203d448a81e1277a0a348488253055e06c445488b9059206020fdc09f008e144c0d880970d8a09bc2ec82db0daa1b6458e83d7077a07540eb94e3130225cc0828541265e1cdc3a481fb008a25ec20f82ea85b7011c36282db0c91107e22b91d685b7027c023826f0bb21b1404b83bd0f2622141eb835f06c21b5c58e84a924061a7429780590fd61ff401a82e525c2107c2e8862312ea0b6c45488e316e216345be44a984de027c2ec83bd07ae1b5c58e88850f26) (ReplayFast.packedGroup 6 0x776156935107a224f40328871055e15ac1ab82b50fa6277408281dc855b0f5415640b980064dec05c8d72855f000c2d5930514890ab603b938700ca000c01f86250c5a1a6c2d5861d000e1b5cb2683d107964cd49a9838105f2024c15f82ad26e237c444881b1269e4d6c9ce910d15260d943a88940855b265408f425d9a3e168c690421f8b62098c10f41d783ae000a0bac1c703b605d2128c07700ca000c01f870b22421c6470793f11a0909360b28de0843337846f386791a69077603280031bc2450469a41878006378469a93491ad5047e9c38065000600fc89e40a7857658b41268d82809701440258d1c80ef000c21d843d1c1d0196032821904a2086403b8065014e047c9678cde823f13f416c40778c561a6403b855f00ca0074000887680ef019400e881300ca00740538687023e01dc0358b7f0ad24eea08fc065003a0972053c065014e0da410c40a780ca0864053800307d618ac30e849b06b2097408f8010814f1a6c34386990d1a019410c82ad28c605c400183eb014e125c0c393df27b607720c3c06504320ab434d86870d321a34a3180a700060fac24b83290dee10040c342ad80060fac08793d5055908660008218855b125c93b421980ca1a3434c85ad0b5e097400e854b26aa4d9c3fa821884bb1e5c0494187830e3852128d267261d085615b921480cb0b440328215169603a400183eb0d1a18ac34c861d26a2126cae5852f00220ca44018ae5189606fcb09421585a242cc032868d0d321a6c343946308624e042b6835707a20bf2032c2d10d1a1a64349806525f61fd403880592be204cc40181d9130649c49a8406585a21a4c10a8b4b04a21ccc179826503b21d9c03242518d1a1a649a8825104ba0042128c68d0d320944194825dab9614ba128d3510d1a1a642d685af0a664fec40186f708022b9210ac69b0d0e1a64346946305b6085436b83d105a24cd434686990b5a16c49a882510022144c29992e10ece005412e84e50112025415782ac84a318b434d83810d0e1a643469463000600fc2d588bf1aee358c6be8007055e09442db8af1132632d42c5951485fb03a45a54065800e000c2d685af1c3a35e46c98dcf1aba10f41279263021606cc39e80652682144c9fd8e0a85e7123423f42db85a20b4e34981d9148d0b4649e80030d1a1a6416882d3262a38743fa85331a863574274859f0a36321a169c2d326aa1a3434382d105b624f42b5806f23850bae2be858112b501be316861d021a1ccc0378265056a0d2216dc2d3127a000c1f5862b0c3a56ca169c2d1127a1a3434c85ad0b5e0b643fa93510a66004421786990d1a1fd42999351127a000c2d588030dee328c4c18c8718ca0fbc3e98473020a347c68e8d0d0a3a3482168c93d0d1a1a6434d868728c615ac42142cb81fe18b499a83d107aa4f5a15dd62d1b590ad631585b10b5e064c3f642af82ca35dc0d18de0855b000c1f5936926b2000c01f8007080e1c443928e0f27723482155c04f009a352a147c28f1fa10aa62d181ab141504ce011806d02650a4e0d18ebc851f06ac732426f82ae058c6a6418791f2061a136c1a11ce109061c98aa6846b1a4427a420b84160d141a18e4f03423dda105c20b068e39b40d08fbe845304dc2829188843713347e1420d8c520af458d90e3044506f60de81b71ef5082e72981a11efd080e33081b503663b0a0ffc39707322a020fbc1f70cd63a5a0fdcf7d03763b6a06ec0df2b3a03720ebc433087a38220eac2ab125a43220cec443088225620c5c1651041061e50d8af4830301f4040932a828f06740d581a31cc1051685c8428828321840c5803481330264149413fa75a25a420d40f58d8a03d209ec1870a2a4eb208ccf57034e3a22083c9a716d103f634486950d1e1a6426994f6813701ec04d40f591922a9429940e58356068c72640cf826e04d4066c07b280102de4e28c111f4102be1e38b48815752ac26240a389a614d204fc49b0ad9026616885d680bb402c80d82d31df1011e1e38988807716846db4013834e3c52000c0470002004c85390c300760f4c02e92e7027901763158c7316220c644a6403b8002011c00990c30312429c31586270c621884afa84bf26121b9c362803b259e00743688099057e4f4ca76403b8d8a429c3138631261257d486184db0a2606c4299852f11524b9c0e981d507f225cc17e93f31172414482c843d0be1004e02e801300760f341e981df25ce0aca01dc00104020004023801321ea18ac310805d09b64a8c362881511920ea40a382b30cfe0e7a009c0a3002600040c7818900ba011c26d86e70a2606c41e683d50d8a12e41d48229059a027c36885490a96153436a94ed0f5a2d5411884c504ae02ac0e98b55098a095c01d82cd25da201c743843f0c16328441c83430c2a21d2055c4c5130202ac300409f80ba028c1e68013008e000426d86c507520b3425c83d5031e251429780af089a1eb418a809e815f011c00084db0d8a14cc0e9852f0752028c1ea801300ba063c2ae8b550dba1ac483f8571015e193c18c90af093502be15780470a2606c411885c3088a32842cf912a8147004c000818f0312017402384db0dce1b1425c83a90452028c2a586d10db21b542a494ed07ae2d540ea81d725da14ac4c0853912de268c4df93d3057a267ca0e82311d0e131421f84290e1a)) (q (ReplayFast.packedGroup 6 0x4c7425b8e1880a3000c2d58e211b2623346834041800610cc21d8e04802b00542d685af00120074ad68065000600fc705800700a210cc36c86d51b9e388412b8163221a06c48ec81bf1ab900ee9a280030b56292c53883f51465005600a9267001100561e98014806f005c886401580121b5400a801d00ca00dc135803b097e15a445340378012005400e845500ca18b434d861d24e20b04023839f097e00dc2b4826a806f2dfc15a856a802b0f4c00a40199b9236b43358dd2802f057400b4015803200dc31280150012002c00e800307d64da431683c7007601f412c917705f22a3ca9385ad0b5e0024ad68c0100ca476449291268077000c1f5868d0d321a4c2d586870eb500de00c800b0b5600541e7861d0b5a16bc004801d2b5a000c1f59369007e18b404983c7006e139401d839f05821fd44c0804127be11c45b2404183c61e5a01dc00307d618ac34d861d240600ec02993bd056a027a01dc0070c4a01942d585ad21ca27a4b01930d263a34dc01d83b507620b5c5248d16806f15ac5bf87cd0f2d0066004801d00ca18ac34c856704d5005e0b18d30802b1b54004400b8db20026005800902722d2c032800307d618ac349861d002a0764928813301024bec399849b0431005609c8b4b01d204e4005800905aa043c5a585e717d6019400183eb0c5616ac30e82ad093626142b8935109ca01dc51881090111002e09c8b4b0016005c09c801516964c949cb85e700ca18b430e8019095e043417982bf127a000c1f585ab0b5a27fc50089f9140627443548d2f2c8a00dc3298299085500669a8800a802b002c00481391696005400bc0e9264d005649e85710ad64d44246806e801704e45a5806500164c949cb89fc801704e45a585e700ca0f4c49e8beb000600fc2d5807714ce21bc522820f07e6029c003913c801304e45a580e900121a4c0ec806500060fac10f400982722d2c032862d0d361874004811f0702002c399810d05e6097c13282c3049a04e45a5810d095e179c03285ab0b5a4b9c4e38017006e0f5c1d088f70125002e316869b023e0e040048139169601942d585b1003201049b880152746025490a83cd1be2000c1f5862b0c3a126c9ce81dd00160d9414e824f26662c7a04ac28d2746001c05c87190e964e745f581f3036e0f346f84015808204e45a580192c1a4bdc134800900ca16ac2d892310262001c014890f214a077400a824f048a366200acbeb0029010609c8041003101de533959714d901065a583030bce01942d585ad14ce29a453586370ca619bcaa78a6c801701dc9ce804125ce002a00ac077000600fc9ce93cf001600540b4809501761db412e804b2a65047e09c8b4b01d20f4c00c4109849e4cca044c06510de21c412880890efd006603b8007001204e45a59325014e05d4973807700ca000c01f939d279e002e6ab85a31ab5002609c8beb1696019400183eb0c5a16ac30e85ad127a0614992939700121ccc08682f30486245c15f847113a227fc4fc88572c5e0fcc11d9644801304e45a593250012002c00c400982722d2c992939700ca00241e681871be2001c9a7939d021206dc9fa400982722d2c1819325272e24f42f38beb00ca0a3408f8077000600fc003934f273a0774084812b0e621cbc3ac8009049e4e62004c0090e15047e2d585ad178e2f245da8bcb179a1aa4585400b80ee04e45a59325272e18b430e8007057e029c00588ff023d002e003813900ca002c9a7939d08e204249fa921f036a09720c3c62d0d360e041c78186830b04e45a5862d0c3a0614399810d05e60994160862d0d36011a0c2c93d00060fac315861d030a56ca00cc1390c5a187400382c1014e00649d1806500060fac005934f273a07749998475276e36dc398871d10b90066003800307d618ac30e849b00ee24f42d5811f12e2230c4ce89931292006447f4185827224f45a585ab0b6215c423883d3042a04e40038077014e05d4005c0a700ee0194001934f273a077400584e91b9a4edc940822082eb04e45f58065000600fc437913c827304e40b790b502ea0b4c09c4175830a04e499a85ab055e0f4416286d707aa10d40eb862d0d360e041ea816f0c4a18b4b2683cb02624b9c0ba82f90b910936001803f1bc235ac1268cfb1b0a36bc6cd843d0532013c2f542afa6de00a48c74185827242cc0c242ada5f64d44438421f892e086699382ae830b1b5c316869b07a20e040038077266a019400185ab030a4dc49ad81dd0b6e288a0eecd910b4636320c2c0650b5616b4533886f14d2061427289dd000600fc6f0824d1bce17b48904185948e04e636b818500060fac34686990d2616ac34383d10272388410f86d70b5607741ea843483bb0b1434d86d7127a019431685ab03ae0f2c3d2837b043104e60ee82cb0271087e131875a84331d4451141d7800616ac67d8d850f5e379a0c2c3d503ba04e41e8944b0c5a1874161869b0dae087c49e80650c5a16ac1e5821906f6277451193a10ea21e9209cc06502721b5c70e8d430cf2388209cc93d03ba0b649c380650c5a1a6c2b8847106c2593499a83d1070204e49c9884f030a150c0eb82ad0796024c1ea9155000600fc312862d000e443417c81b1112233f411d8d6c855b583420b41398006378469a8d6b19f613a409c41dd83ba4c9c0ee800307d6125c49e8065055d) (ReplayFast.packedGroup 6 0x21320a0caf515ee272c54283990dd2228c14383bb15461c8c418882f105220cc8a6877d0e8e0a74569858d0b262bac572917908d220940c984db0d8a050c11d8177025206bc05681410cca2bcc4458af10d5e0a242f2832b0fd9050655189cb02522a1457a88a1113e0504a47864b25ba2bc4a9a85a50426481c84085f507a23cac2f9854710710a764e58af515ee2a8c39188310f822a1456390f115a50a5e558821727622be2137c011139509a60358071099212f212fc00114f909769f480f284b30af43148b1b11d509462d0859f206909364858fb6849719144e686ec848b29fc52c8593147d08c600e8c3a817708c405d415d82ba44d2121c64723061dac150411f823e09068cb95088447179435785cb25d226eca8442218446088211dc23b0443088456e423b84463252114c6c50371088e2cc8c5c8443000452240df989a28b4625858500022b12050d1bd0142037a10fc6c50d62134c09c421989a61b142a4850125ce14d205dc0bb0ac5029e6708a29014e30b210ac1ff13de244451441ff917a28241d589e680cb071403241f782fe1a94190838b0dda010c414861723f502860508140818f031c19341f388ba1f049534003800608a20b5c00302d5078e001918883bb000c22841d98006246a0ebc0031819075600192cc838f000c49841bd80061062060c003018106e600194ec836f000cad141878006569a0c2c003216106060019474823b000c08e41758006502a0b4c003217d058e001852c82bb000c94541558006123a0a5c0031029044e00181128283000c319413980061a7a099c6392ad104ae1409228823f1e1c09f410f917a54e2086c9e52112281a084caad063e2a7a07fc5e7187503a62c78c6081ab1f1c25d40cf80f60362062c0c504822a22062c00103fd02f60e282cc8177226c4ea838b13a102e696b814080a3014458240a782f6242204fc0030dd2462204ac1c3037e3b3a049c3cd078e2e945aa866b16a60462044c255232101f61668bbb07a607da03bc76f252501be14583c7104901960dc81bf1efd017e87694d680b707140dc81c31db9015e49c8a2880a32b5c2c98ae680970e2c4404049873a217a020c6b107f900ee16486c6806f1aac428402b877a31c200cc6a910e5005e21b830e802b00ac0aa400b834e1cd2004c6a910d9001e0358071098d000e0328015002e002c00486d50032015c020805905c6000c01f804900aa001c137870b0e5e00dc036805e806f016402b80550b5616b49bc939711de240c482805b171a374c6f387631a890066004801902e2005c01d83e70eae11c4121801726f2002436a800b245e4b9c1378036807700640048171216a012c00c92e70075012e00b804b00060fac24b8019001205c49bc86d50016019499d806f0a9e1eb4028406f80060fac9b4803f0ece001c6ae899b279e35e2025c00924ce0062020c04104ae092c6cc40419ba609246d5403b802e002c48782ab26f2002436a915504de001c0328003007e0fac9b490ff0f1e0f348869127012606f41d9835a8033002c00b9379002a4e5c1818065012616ac2d689ff1402281498e8a030cb6582200bc00b00060fac01d8017093e11c400480650c4a18ac34985ab0b5a16c42d786870daa149400c933b0082089411181d526e64b9c2728549000e09bc2d495ad1b8e35c46aa80d51b41010600b800307d600ec24f8019001205c424b80ff002a1874346862d0d260afc5e24037800e000c2d685af09ca15242d495ad1c1a4cb41fd4019802e1d74004800307d6002c34386d50a4a0054003806f006d005e00492670076006424680150c5a187416180090daa16c42d5822500060fac00586870a4a001c23880650b5a16bc9cb8017008213949d685a92b5a4c747064041801616c400a862d0c3a00ec00c848d058616ac112939700060fac34380090daa1494003803780ca000c2d5804b13fe0fcc4fc4019807611c400a800900ca000c1f585ab0b5a16c42d78687000e0d5c00c84e509fa4eb4ad6804100161b54292804b272e08948af89bd017a3004082958d169d006601d8357000e0054004806500060fac312862b0d2616ac2d685b10d0e002c36a93690a4a01dc11281d524ce012c00c8a7b14ee29c41eb89cd0c7e0e8437580928033000c1f580090daa4da400a800700ca00fc167801926ea013c01b913d0b0a024a03bc00307d6002c34380090daa14949b4861d002a001c01d862d057e01dc9cb804a80ef033c1ab404b80ca000c01f931d10ae2ce46e9403b809600ec3ae80150b5616c403b80090096005436a862d0c3a0afc00183eb0b5637946de8e211b26564414b4077844a088c0c08b3280a303143ae403b809600ec00a80090daa0142037cde51b9e0cd46a1405188aa16ac9dd84c100fa216411380511bc900ee00486d50096019401d404b8012005403784550b5616c4025822524e22cca025c00307d6002436a86870db215c427e85250b5a16bc9d695ad09ca01bc00486d9002a4e5c36a82e300ca000c01f93bb091603840258b39002e2644698406f80120d6400486d500060fac00380150db201942d585ad0b6216bc34385250ae24eb42a895ad00de08941118259166601f4600924f00060fac9b4928f27be00a403b8037800600fc01b40778362052c0e3406f80121b5436c801500ca4e5c4fa8a0313fa)))) (q (q (q (ReplayFast.packedGroup 6 0xe141cb8a1923d20a2453c406380ce18fc17180e900d205dc0468063165902360bb863f04260e548448043105e11843be8be7063e576c520406985c603a403380370b66235c034855506e2179c109863f0dda20bc3be8287077644241c1868b063a1ce4aed8351046209aa01bcb2d0b1e00da034c3852211018ea6587051066018a033cc8514fe00042c78b0480c7467c0864037951600044f2401981d2006401e800102fa2aa41908389006e20a47f28b04807b55d4537401981d200645038a7d0c6e07dc53f401981d200645ec8ce30c7e07da00cc0e906c625dc00c858f190900de3f1909529ce019a00cc63702fe16cc46b86ed008620a430b90951202571a004c00901d1003e22484c08013018c1fa84cf00120b8c2aa800f1452000449b80a729d61f3a007c06307ea133c17186ab001e1f9c3f28705229a1f4441991f500d213c419c95e114fd003e0078063099e0b8ca5c817700321efc1fa86410ec246b458240198aaa06c40bd8102801300dc17180090b6e00643e7803d189228d4034c4cf126d00f600c88290f9e1ef401b80090b6e0b8c10885b5007a0c84007828d0d5616cc22f80b11936133c90789370e360584275847701de0ce422288870e161c649bd80b3011e181a00cc019011a0b8a00cc2e3006e0d8c1908009007a16d410885b700321f8ca7084cf08be1aac2d286e3110e35a453f86f5106220bc3e087d108ee483c0b084eb0886167407781ef281d006684a87e3189228d48e2861700cd0026004861700d21f8c00c8c49146a019e2678558803301a400486170c1a0b8c190800f051a1aac04687e30b4a1b8c26783f500321c1c8fa871529c21c4c16b87fb0a321f0c3ea847702c203bc0338306811b42543f18a4d00020e24a4182e680d3002413c827b0c1a0b8c19080370d561fcc3bd80690b7a211c8fa83f107da29344be800107122b8419f833b024e048c12b86f903d21bfa004c009099e03a2004c2e306421aac2d286e3011a0024389408d85c61fcc03491f5011a2932058c38b0495023686f879b238901a63bd8321189228d41c495da80130b8c84a91c5146a0b8c84a91c50fc600dc2d286e308be19043848a4d07ea00648fa87152a3e00243fd84450a321f0c23b80ef0cd2129c06a400f8b6610e401b82e30d5600041ec800f1892254c4a78b291596316c26781290c86084c0bd8579233e0d040218831105e162c12b86170ed21f44ae284ef02ca5452007c641001e133c1fa8703235a2d42007c97d12f22cc45708c9b0162084caec883103ce1f043b4908703360a7c138800e806f00dc031ca3500022b2c2c78c46806f060c17186ab0b4a1b8c22f80e9099e11f41fa8717212e08bc3f987fb0fc61f54a5c871b126e023409280370b16145c28c83df0e260c8419188872b3500de171818301d21b8c2678717045e1aac22f806301de12dc22090970fe61f8ca5c87fb0faa1c6c0b083f5126e049404684b308fa16942a287df0fae1f643f087b50f421c642cd80b30396072401b80690e260c7c191822b083a0f7c49986f88457425c3f98637045501a684b85450fbe1fcc31b867d0ce601a4360822b8ca650dc14894f080d30d4c443940e806f1ed43c18637052a00dc1988335286e1b0420e834b07be013c37c822b00d103a6526800101d22b820c1cc9918b2133c17186ab0b4a1b8c22f83f50c821c5c84b822f00c61fcc3fd84410b3a1f8c3ea94b90e36058449b808d024a268413987dd0e8a15142c585192c1e060a139c0ef00721f2c38e84bb0166129c251870907be09cc37e4161899e0fd438d816109d50b8e5e7857517650b6e0008a6085b30b643318cb685b315dc2c8814083db064c0f641d183a2254216bc6a922c613aa033c0670fb10b56220844520d501d6094807482370eec18882ed0dee096200fd07b0326007c003411382265462003c00702350a2600382888173001c05c406f800e01ba169c00705fd0b460038612859f001c2fd42cb800e10b2163c00708290b160038928857f001c1e04005800e00120e3c007038d0aee00382c6856f001c41142b5800e207a145c00705150ab6003880c84d3001c40241ed800e1fb2061c0070fd1029600387ba810f001c26e4071800e1eb2036c0070f5101ae00380a480b3001c3bb4035800e00d202ac007010d014e00384888047167c82a40218ada052c2b84007800e008415a800700420aec4c6857b12d9001e156800109e612e4003856b0979008602c8055004214c4011402180d600848bc806d00e212e42a94023836207b2010c1b1004600840298055032e1002035c07100d6130c02a805300420ab406181b1004609a4924895f056e21e20f6c1ed12da16544c642bb85d60ad215bc5850b3225820ddcf7703763b5215ac01102810abe31b95ba855b222443885770afa21ac25c88688557195cab6419589b61b9c36285e48237046c60281948543070c0df8ec8853b55f437742978cbe1af4116834e85130eec231918c848707742dc415d82ba14a48ec414195462bdc35389cb02822af41c8829715e905060a0839d04862a541dd82ed0dee0122121caf515ee2be455889cb220620ec38087231545050657c8af713962a141cc8af502822a545518723048620c41b68ac684872bd4182827113960e64353872328ce090c4188af1041e1fbc357864b23aa) (ReplayFast.packedGroup 6 0x2ebc04a94bf0e5a00fc150400d8316039c0d58a0b1cf6395c718800d1cdd047e26a810c822f070c0df8eac82231ac409c84f70db9043610786e90ae2157c344868f0ba62c4426d810d148629645298f6701bd043602282cb0afe1d82085d0b3231e04441be4025a5ae0092025c2010dce050c02590f5256e4a8c310813f043e232446f86b3022e4f4a025c0450096041e53f81058b0228fa025c045031205dc07782010d4e0414514889d1b3a286453e829d0dde18e44f488310096469c3f7827513ca290401e957b1226179cab38a790bd229d40ca93d30259041602280ef0402041444a8942820b000402280011275016e02d81e10ec103e6065819d049903ce49f8a1081e30e9c19286b904cd03be4fb8a070b02011200fd295003e052a076c469058e15448c040eb8afa0112046c217011903a61ec8ad08117022c0cf40e189622c42062c0010189035603581ec819f119c94f40cb886e0b52064c0ed053502e62a7855100a902de55a8a9b07162aaa059c8bb01660e5cae040b396c20e5c45d40af95820e2c582407980f20ecc1d28ba280f32a741d38aa8808f02dc06a402da38242444138006802f000437b8001008e398c0758b4916d600e403c802d0052463c09881351f8e020c0b884e51fb202bc3c38f8502ae0134a068fd70b460c2c00b8513084e3f52057c249049e094c7e08fbd2b4a3f1203ccb6b00f2033c098407996d604140238e6301d61e1c03c804716d635ec36581d680f3319c7c281571fb2167c28d912900f1011e0578b6b25ce2d2406483db0166042c0658047034a056c05c83d129660d1412e40b981720f44a59404781922d241e894b3017203245a48b6b0166032c1e980f109f608d40b8810b07b652cc079873f0ef2000409880e105920bc4184828d008d038601495c9257d02e612782530172569427d40d5a02602dc7d78347206503265b592e704da0f6c059810b0192054c0b794b3041609243aa873f0f220d6ca5940c996d64b9c059810b04da013c1ed8b49000204dc09880d501c203ec07c849d09f6091c1e894b302b2082c09d888f0e7a1cdca0b945b034a13fc06440d58052000406c40c983423a6a05cc1a11ccd02ce0d08e5881632a7c0948acc814f05d489a40a3837e070c72986f71d8d02460468787012206fc0a040918282070c763808fa2f601ec85a408d808a023c204808d0281023e0a086f700b502363c380648117068c0d48f2080d3050402fc05f07660ebc5c3405f96ba0ed45fe404594da27f4353804513ba288453795b914250116537827f14d6017c52e8045007a28c202fd54314dd0116234853714761d842cc8a6e807b0114034808b011e00f451c8a4d14fe1b7c22e86570c7611c48ce90f300be20c453a85e70f821fbc357943f08f619c41f592e913ca0c1414889e929de0efc53c86c3050a15c415b403d808a00f4058808b007a11c42b780a7008a117432b80690c761634879805f233a179c41887c10fde50fc23d867107d602341488675097e384a01ec0b3014e023c04580450cae01a431d80a300be46742c988310fde19c412a809100ce0ef401e409188ba1f0423d86e108e212fc2b88e1326121864048858114420a4413b92b48147028c02240b3814e011441d8701233a028a058c58d14c5029e04580450b020882047c0450ec2166402287610b0629ba045c0450116152404785810b262942047ca6f0af6296a045c0a70d620114034808b14de15ec52d88c90c7611c450392e72526023c0f98830811701142c9804501161604528408b814e1b7c022845d0cae01a431d86c509a628e437385810b32106c20980b10f821f143f7858708f612b4099867107d6179c04582232232299a058c831252627f2053c04514fe028e2c08a6c811f0f14284405f8c76017c8ce408d94be0b944ed4077a34a432c0514045947e290451d80450afa28da022c47100ee15b42b884bf147601142a4821f1192045c08f8a0d1482080450e889513ed01de51d8a410afa28e42c28a3721861d840c78a1d13ee2254506406988e2112a01ec1b104d200f4137400994ea0024532406794b627ec50f8a59112a283a031c8850171010e4fd8a5900ee00f650780372bca09ac1008a1e806f16143b040199552084c54540098b6600242aa8019008600dc01e8c41172629fcafe8281073a00049148793160a49149c18c85019215ac75c403d8aaa03a401b82e30032018c140839d245215aca5b803c80c728a40008ac10af230da01bc0370086019c031961f19c5018e00c804300ce01a41718037042603a426785b311ae15541ca83712112095441787d10efa02342b58063000204a4aed834109de0c7c1e3816706b6009c3c482250ebe3fcc0e283b8811b00dc17183950032010c033806904261554046856b1fdd02362d985550f260892034c107187d019e17180370426010c0748067072a4224418882f0ed21df48b6827116c60c7caed89e880c727a453e8a7f15a204343b582a280870b8c00c80e900c630fc620863700d235a40218461183501a62aa8a290002029a031c2e301d2133c2d988d700121554033863f00c601a40bb808d011e286418f81031432193ca4382bb0d42199435e8a78811f1554000817b088d0236520800102f62b62034c64f00d229040008ad90af231e2034c4cf0dc61184a6580430fca)) (q (ReplayFast.packedGroup 6 0x24bc065800900fe043415881cd297602ea03fc49924da114ca2985c100fe1282004c04b079a30eca8486af044e0024188920303fd01564a286c50202030c02a9299089214ba038c3cd009615342a58071011a098447a81e1054a5172046c0ef026e00e2045d53701750226a6094bf066a045a03fd2e509ce432a03cc00114ad01ce039886280eb520406b407387b21614062406b896e12d4622402585b233140128b0280cf04c44574065960a01860288581028101460a0805100ca2b3a028cad515b2195422c806b15ae2b5431c806700c2050436286b10a92007c0168051158501ae0a08ad7159a2b5456c857d159e195466688330e8e20a483e882f0efa1f4441887ef0c72226444b8aad22062a7c084845925461d840bb839701621754aed81af03e20d542d0859f026619c403a843f05320222033cad70d4e2a7a032c57d15b1018655c8ad7155a2b6402fc3010ec1017602e81b3037501767bb81b51d7d016e1c381fa809b013403340538ec2161402240518bce00ba027c305055628fa026c0eb29be0112020c4b50f3100de0258036805f0c348b0402d80061b72012c57919a900562b592c30ad9000e1e88002800f0cb401a400386c20f541e586e70d9a1b4c36c8003000207940ab8007023a0ab40c68045009605ac1778067004a02ec002818727a6005415e402588ca180c063400780021b9c0ef804b02d5000e1b083cb0dce1b3436986d9036e490400280030d3a13542ad837d022601940aa8141000e009423292710892031c56d8aaf15d22a845738abb0d5a56e2012c0b700f202bc1d3857d1575001e37383610da606dc36c86cd2482000c26a80050ab60f2c0898065028205549af802280071b6436686e706c21b4c0db9241000a0f541e581d5004a01fc0168003000e01bc96b837901aa01ac4db80410ae21014ac793d725a20132003c15711e6014400380d70746022c02d402d80fe0d7c01788f3005a0364176402f80fe551441380ab01f208f2016c0bb00a1009637381d50db21b341b086d3036e49041af83d507961b5c0298025005a013c01780fb009b27ac232879701d100be37382f7059e0824026885b005e0cba027c97505ee08f4104804d081e055c213402d85da03dc02740258dce075436c86cd06c21b4c0db9241000a0d7c1ea83cb0dae009410391af2b1e1c7c9fc864d2352040c02e805f059e000c1028667125a11b42ae802d011a039c02d405f890e12fa02ed3830c520282012c6e703aa1b6436683610da606dc920800506be0f541e58003004a014496b823900be1194a06805d1521017e022814100be53049c182cc80a3055c479800705c2023461c885b08c9009636c86cd0dce0d8436981b72482001436b83cb07aa0754029800306be00948bc850d00a2055c05d812d0815014636c86cd0dce0d8436981b7248200141af83d5079601bc96b81590152512c37b80610ec201441cb8797155101860518a87012a168c02f40258ae2018408e8025065e0564a2580bf01d2218c011892500e603120acc20d01d2218c2c280c50ec1055e37384e1137d0556159876082971bdc47e8628807300e4199414395520e545454017802e144209dd07f0db904e652d804314ad03460688cbc826322c44f541298c36523a076c56901d9049e19083ad06d50496094823a80b3084c3d9877d0d0100be0178029023a0162091c3bb073a0bb2043c035010e2592009c1bf002502660e78b4680bb026402e411f82aa1ffa086c2b104c20c6a081c6c30bc503e62fe808300fe199420782d3084208dc01a40e78b421242068c2b3091a1242065c2f5008903260008a3881670e4c90540578506015a055d4952975021600080ee80e700041d980b2809f09f4161861f04b1013611c90d3069900e6b008fe9067240ba006c1290f01002e006800b05022f542b6400b801a002c88582bd0dd21e4c980820d07ae020436886cb07420ef40f180e1020500361408bd51636442c15e800d023e157a006c28b22160af400683772b1e0f5a006c00b05022f5436580208017442c15e8039001a0a045ea8b1b22160af4374804f009a0ddc1de800b220a04540a4821f010204342b0404d857a4b5c02691c0809f0af414092830702013610682652a1101265178589146900e6ac78072801b0a045ea84be80170f5c1bb83bd00920a045ea800b0d920084454814123160bea005c3d7077a012415e910b2192002c8c58095001a1d82005c281057a442c864804907ae0e841de862929420a345ea800b015601344c7818b0b3e05040df814105d200e40278ab3170608b463e404f810a013a055c3e902e6032a042c5170b2e2ff45c38cd1063e0a5a027d40f12fe26c40688c3a80733e3c7c68f931f163e6472784430cd600e4064404d809e01347c98f951f163e642cf866b1331002e864800b009e013447f859f1f29002e86482e9131e0f5c1bb818b077a0e841b180e7015605cc04284e5126a08cc09180f9094a032c0058f6e8247062c091846504a20d743c5878f0f3a43fc1cd8093120d048e0a088fb22420252055c9ad07d21c3c87f879f0f1e0d7412880ab179e2f2c5e681f5172a0e6c9d840e78dd24cfc4c7821f000a140c85a812300f64664073412387d2263c174818b0ec20504232825106ba1e3c09190ff009e013444982a91f25048e4d888a481cf) (ReplayFast.packedGroup 6 0x48c020800d05021ba40058057009a44140a480a70032014c28986c50372136c297807b02a61b3c01c93d707d21c7c011806100c60114232833504a1018e0f5812480c3070c75d89b51d61008e17480ef004606a4232823b172a2f3c0fe8bcc804725cc01181c311f623fc307404da982022408b81a901dd00ee0178377079a010400686e90016178417d80358ad6087c43b402f805e00d4901923500cd00be01a804102461b64967800d0076022408b80ef009a00ba01ad2030082048c37480a7065a09040a491050f0e4b5c00690bd006a064c04b80bd0b7500d6196803500aa0f9433390e325e9016637480a68033178426d801880af48a485a809b01c5014e854809b0bc101461d080e125ce0bea024c03d0092037a026c1b111762e6c1d78b58803b1b640d883d7003a019a020c39d001d00ee0e08fa2805f06b4051402580060f5a00fd4c109c642a2009c0130145006e0e891688033047ca259586801f003c00680190036171463b40198032003c0f5800c8037003c006801b179e16645d6401b93ba0064007800d003607e461b401b801a05e48f18829212a47340938bfc8033004400c8a7f001e014a00cc0ef001e003405a80450b0a00641c586390d4e0134190801b02ee015c8d3401ba1864a8c01e856914690066022800f08d60032007c0010192012c026400d801e018455b8aa900ca00340a18a8b211220bc3be8019041e057c18f807100ca1a9c26a80ed0ad21ac402c8afc803301940308aa9001a2a2c844882f0efa057c55b831f0d4e1d840078471003602b400c8afd21162b8403182990022495ca4f85e7043a43ba00cc06515522a2c844882f0efa20c48a6831f0d4e22ac2d2920700321ce429e878100c60d4c1aa83eb087e12140908ae1275a0f740128ae8803701940308aa9151642244198747105e1df43e888310ed2050c18f801b15fa006429e819b0f02018c1f5827502422b84560801f0ad20b7a00dc469028201848458ae10aae02cc00d8ae8801f1d84032806115520034545908910621f04ac18140801b057c0308ab7155200ec006831f00ca1a9c03081410ec20e5c8f188310f82003c560829d15320c44aab82bd288e18d4008864f01521bdc8ff8acb074212dcacc86f2801f01943b091e310621fbc3e083970d4e0184008802d1532196400781810082511a007c01100c200b454c865900ca18e40a08acb096e00bcab585e7060604b415e944715fa02a4157847915fe0fac2ef800f15c500360308ab702be083c554831f00ca1a9c00690db106220bc3f7877d00060044028807195c21d84031c3972bb50036032863f0c8a2bf456580ed0ec2003457040518d6205040328051115e25742a480fe8077057c0308aa9156e0c7c03286a702820e141ce8ac10ec2478c14e8831105e2a643e0877d0076083c15c95db067e2b840288063159619140d3909280c70e74234907b2ace15a445794c7028a086201dc06500c22aa40a0876123c620c43f787c1156e0e7456083850d4e0a7454c803b0c36004433288d10c72014457f80a9096a257415790930bce544c57e403b80c22adc032839d15820e1455486a7053a2a6413e83d302be06146a7806115962adc032839d15820e1455486a702821d8414e8a9904fa478c41887ef0f8a1f041e986f700220b0425b864d15fa0abc57f88af00760142020c3030081017e1f093cb02750156196832b0ffa1d0a003c32b000d01060a08b050082014201cd07f02c500b637480548053212449540258dbe4224960882880230094008858d0aee31d2012ccd5002215d46414011805200441b18996802300a44cb8011004a00b46588cd50afe2c0a016c05f004a57b4180804c802300e40128011005a017caf680f1004a32c42bd8c82805b00940164039804a57b40268391005b3094aae8c3e805300e43288cb6804b009465b802500521944576402985b60096012820100510096012802d047632642c28ade805b1524464878722f21b14358813f0059017e60489c117f100e616d8aec804b00e402f857d00c601c4af680250722265a012c077004a012c031407780f20092038c06300be57b403880f1132d01c601c89c100bd018e012800100be272401c405f84be009602f8025291a00e202fc0390b0a009601295ed1606017c5594025932e0092023c181032a0cb4195866702960ad40c994248073011401c8047008a57b44cb839117f244548e64055873a046a023c1b1004900e60008140805357b40008085016a285444a8a7c804716842cf8f6e80130f5400483cd062e0c4418c80b900464b5c03188850052480c91684d70d22542401c80050ada071c29f80ce807302e4358813d10aa4b9c03b8667038e15b2011c009062e0c6405c83d50d62013461d8311079a085402292f3004500a61e68269005100261ea800880530f340144009879a00242b5804b009a00a6442908506fe063c9d4828703b6247c0a64009879a00240268885058a00a4038804d079a4b5c0a6825b008e0152014c009009a00a407783cd25ae0c44a2e803880e3002402682c5079a4b5c12d8055000a05b40234055941e28442c48a1880530f34a9b4009808a01c4014894500120984046402980e20f343b3813700f603f409a933f0fee00a40ed90af01b622d4188808a801301c41e68945011a03bc02a88b51356))) (q (q (ReplayFast.packedGroup 5 0x11a425794b5003a50a403d92d2803b0044009809306ee076200dc02d001a003c00ac3bb0027005400e81b100360104009401b8012006c37483d7004a06f48598197012e0b32009c011001200740d8801b0dd20dd400990a90f0e441403d821f285245a42b584db03b2138c03e4013801206c400d801303d60242009c1b10012006c009401580460f4c00e8031289e0052011c01d036245f200ec1b10031006e004801b005a00340f580688037007400d83d322120e84016800d22fa002a00ec01b06260c441e991b9235e0cb434e86910d160e8496b910907aa00b400682870dd2007401190a901061b743a185db007a01543f586050252173200ed1052431006e0138037005a006400683a10036007407a8066804f00dc016801906ea0a1c1d09105022a42a4041808100860e341e48033004e08a4214948a808700b400c90a900f6515a00dc0190012010400683a100861e1c854807b2852515c00d4043801200341d0800b277a023c04c4037874244240168037001a00f604b809d002900de01691b9065a442401281968063001c016c001001100560d8800900161e1c05e40098022002401689e88013003c0048045073a00f402b94df0271002601689e901de002400a8a4f105241f40189103008a15f42c28043001a012c0794031805a27a432c80ef0012005452788310fde1da44f29467060a213416e8a750bce083c92b80452ad628d2016c00f005a0114520857514ca15ec52d82bf0b060032016c00f008a15f40218585001a0afc51c4015801e29fc0228245002a16142bb800d057e298a00aca7f13d200b441f87ef002900b68818a16801300b4004805701d1005602289e30c7a013c4f44009801e00241de80528013003c140802d070a424490180070d161a74004837f00920f5c5ea86d921660054002402d870a003c37486c5006e27a414383bb22124b5c0238123005a0c4412c809d03a6034c9eb83d70062098c1684047808a03bc0748047072a16044eb4047820a011201bc045070a00f40748037147100f60228107001e0a04164803d008a018c032806f148228d403085750c4e299429b804700da001c0a5928307025094922832d010e02fc9fb406f81de1a9c087406da10a001c036406592762862031c0ef001e0b240228667252620a483e8061220624ea030c03d148228d42ba818114c9015e022857d0085014e00380188077066400c4039837e070c712402f877601d2011c68b02b9006622c806f001d002e0e281bf03863b1a003c00b000e0eec8c540078016006404e804124060f5c003800321f50066188944c801700ec0c8802f06ee00441e583cd0742) (ReplayFast.packedGroup 4 0x44499f401d89f22a92003c00b00061a4436286c30d961b248dc92df0316008c040807b047e00040068013000e0f341c0802f003e0a048dd805b13460174101896f028e00740728445068e00a489d40078d8a1a448dc8001001a008c03d800325be001c8cc9429298206ac01c4023800642d4001802b0031007e00685ff0dee086a00ec28f03460684614400b80060f2c08540038016000c000800f000e01ca005ccbd003a007c2b8800b01a1007e1598cbd003a000c35884d520f6149c28f8023072e27c2001c003003b0004006801d002600ea00ec00f0dd200641bb8035001e2c4437b802480070004006801f00060acc37b805b2a9600748c9800e8007009c00f800d220a5304007801518c6000a013c01f001a32f458891050dee530200fc019003e2c44007802716221bdc77f800c803f00643628031001e003400a801306ee0084005811918c6007a018c00d0dee003ca608027a15201ec0039428804b003402885e105f5008e0358c52803b00241948151029e0334159401b80260032005c00b005a019a001c0030ab6003400486e70026004488283c706ee076404993830099002e01680190ab615a400d800f0032003400486e7095e4cfc00586f70039002e00c800d00461b4402c82290786002a011c6e700320644003800d0012)) (q (ReplayFast.packedGroup 2 0x3400983cd002a000c3c3800700161ba4345869d06ee0cac0ee86dd0486027c00f85d32346062c03d90af01ba00742818016800b0034009800506ee006200ec05b00ba080c4b989a312ae24341249417007e10ec3c790cf0e1a0d741a38779072604bc1494005800e002c37480030182001400c801d03b2) (q (ReplayFast.packedGroup 1 0x43748003000a003410f933f0dd2000c0038005001a087c0b4807b010603043c3800b0702029409591bb0a1e1b3c5a4805f215e0a9c010400d800a) (ReplayFast.packedGroup 0 0x4801100020064001800f06e600b400d4003801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28469 : (runProg 6 (evenMask 217) (s28469,get4 s28469 0) p28469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h90 h91 h96 h103 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s28469 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R Z7574 u46 46),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4794 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5495 u91 91) u120 120),Z1744,Z1744⟩,⟨(R u124 Z2706 124),(R Z6614 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4043 u78 78) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R Z4905 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R (R (R Z5748 u103 103) u120 120) u126 126),Z1954,Z1954⟩,⟨(R u57 Z2928 57),Z6834,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4290 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1181,(R (R Z5052 u120 120) u126 126),Z1181,Z1181⟩,⟨Z2178,Z6002,Z2178,Z2178⟩,⟨Z3331,Z7003,Z3331,Z3331⟩⟩,⟨⟨Z619,(R Z4594 u112 112),Z619,Z619⟩,⟨Z1498,(R Z5292 u112 112),Z1498,Z1498⟩,⟨(R u47 Z2409 47),Z6354,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3570,Z7180,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3856,Z7654,(R u65 Z24 65)⟩,⟨Z913,(R (R Z4819 u78 78) u112 112),Z913,Z913⟩,⟨Z1794,Z5551,Z1794,Z1794⟩,⟨(R u117 Z2740 117),(R Z6694 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4095 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1098,(R Z4943 u90 90),Z1098,Z1098⟩,⟨Z1976,(R Z5795 u127 127),Z1976,Z1976⟩,⟨Z2946,Z6864,Z2946,Z2946⟩⟩,⟨⟨Z440,(R (R Z4342 u91 91) u112 112),Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5108 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2207 47),Z6082,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3382,Z7059,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4671 u112 112) u127 127),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1553,(R (R Z5338 u90 90) u126 126),Z1553,Z1553⟩,⟨(R u47 (R u16 Z2463 16) 47),Z6422,(R u47 (R u16 Z2463 16) 47),(R u47 (R u16 Z2463 16) 47)⟩,⟨Z3606,(R Z7244 u46 46),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,Z7748,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u91 91),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),(R (R Z5586 u126 126) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2759 53),Z6738,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4162 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1125,(R Z4978 u127 127),Z1125,Z1125⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5827 u127 127),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R Z3024 u60 60),Z6905,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z518,Z4399,Z518,Z518⟩,⟨Z1314,(R (R Z5176 u112 112) u126 126),Z1314,Z1314⟩,⟨Z2264,Z6150,Z2264,Z2264⟩,⟨Z3430,Z7109,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z713 16),(R (R Z4735 u78 78) u90 90),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1593,(R (R Z5390 u90 90) u112 112),Z1593,Z1593⟩,⟨Z2602,Z6494,Z2602,Z2602⟩,⟨Z3675,(R Z7328 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3996 u78 78),Z7803,(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R (R Z4879 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R (R Z5716 u103 103) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2820 53),Z6774,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R Z4227 u112 112),Z334,Z334⟩,⟨Z1154,(R Z5020 u127 127),Z1154,Z1154⟩,⟨(R u121 Z2126 121),(R (R Z5868 u126 126) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6926,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4528 u103 103) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z5220 u91 91) u126 126),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R Z2344 u111 111),Z6226,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4764 u78 78) u120 120),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u65 Z1689 65),(R (R Z5455 u91 91) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6550,Z2661,Z2661⟩,⟨Z3732,(R Z7508 u46 46),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,Z7586,(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R (R Z4799 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1760,Z1760⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z175,(R (R Z4048 u78 78) u127 127),Z175,Z175⟩,⟨(R u117 Z1067 117),(R Z4919 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R Z5760 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2933 121),Z6842,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4298 u90 90) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u32 32),Z5067,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2184,Z6022,Z2184,Z2184⟩,⟨Z3341,Z7022,Z3341,Z3341⟩⟩,⟨⟨Z638,(R Z4618 u127 127),Z638,Z638⟩,⟨Z1506,Z5298,Z1506,Z1506⟩,⟨(R u47 Z2413 47),Z6370,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3581,(R Z7211 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7678 u46 46),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4825 u78 78) u127 127),Z917,Z917⟩,⟨(R Z1814 u103 103),(R Z5559 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2745 117),Z6719,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R Z4118 u127 127),Z228,Z228⟩,⟨Z1105,(R (R Z4951 u90 90) u127 127),Z1105,Z1105⟩,⟨(R u47 Z1986 47),(R (R Z5800 u112 112) u126 126),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2954 57),(R Z6874 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z459,(R (R Z4356 u91 91) u120 120),Z459,Z459⟩,⟨(R u57 Z1254 57),(R Z5137 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2225,Z6114,Z2225,Z2225⟩,⟨Z3388,Z7083,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z664 16),(R Z4678 u120 120),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1567,(R (R Z5359 u90 90) u120 120),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6434 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3629,Z7252,Z3629,Z3629⟩⟩⟩,⟨⟨⟨Z88,(R Z3958 u120 120),(R Z7755 u46 46),Z88⟩,⟨(R u4 Z978 4),(R Z4863 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z5671 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),(R Z6744 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z301,(R Z4174 u120 120),Z301,Z301⟩,⟨Z1129,(R Z4998 u120 120),Z1129,Z1129⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5841 u112 112) u126 126),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6909,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4487 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1358,(R Z5182 u127 127),Z1358,Z1358⟩,⟨(R u124 Z2271 124),Z6178,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3469,Z7118,Z3469,Z3469⟩⟩,⟨⟨(R u47 Z718 47),(R Z4743 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u96 Z1637 96),(R (R Z5398 u90 90) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2609,Z6510,Z2609,Z2609⟩,⟨Z3691,Z7353,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4016 u78 78),(R Z7819 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R (R Z5723 u103 103) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2865,Z6807,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z341 4),(R Z4250 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1161,(R Z5028 u127 127),Z1161,Z1161⟩,⟨Z2151,Z5954,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6964,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4550 u103 103) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,(R Z5234 u127 127),Z1469,Z1469⟩,⟨Z2379,Z6250,Z2379,Z2379⟩,⟨Z3531,Z7146,Z3531,Z3531⟩⟩,⟨⟨(R u16 Z760 16),(R (R Z4773 u78 78) u103 103),(R u16 Z760 16),(R u16 Z760 16)⟩,⟨Z1706,(R (R Z5469 u91 91) u120 120),Z1706,Z1706⟩,⟨Z2667,Z6570,Z2667,Z2667⟩,⟨Z3739,(R Z7518 u46 46),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,Z7599,(R u1 Z14 1)⟩,⟨Z879,(R (R Z4805 u78 78) u91 91),Z879,Z879⟩,⟨Z1764,(R Z5528 u120 120),Z1764,Z1764⟩,⟨(R u53 Z2729 53),Z6656,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4062 u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1079,(R Z4926 u103 103),Z1079,Z1079⟩,⟨Z1967,(R (R Z5770 u112 112) u120 120),Z1967,Z1967⟩,⟨(R u121 Z2938 121),Z6850,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4310 u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1210 96),(R Z5082 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2188,Z6046,Z2188,Z2188⟩,⟨Z3355,Z7042,Z3355,Z3355⟩⟩,⟨⟨Z644,(R Z4646 u127 127),Z644,Z644⟩,⟨Z1510,(R (R Z5309 u120 120) u127 127),Z1510,Z1510⟩,⟨(R u47 Z2417 47),Z6382,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3586,Z7220,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,Z7699,(R u65 Z32 65)⟩,⟨Z940,(R (R Z4842 u78 78) u112 112),Z940,Z940⟩,⟨Z1818,(R Z5567 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z6726,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z248,(R Z4126 u90 90),Z248,Z248⟩,⟨Z1114,(R (R Z4959 u91 91) u112 112),Z1114,Z1114⟩,⟨Z2032,(R (R Z5813 u120 120) u127 127),Z2032,Z2032⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6889,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4366 u91 91) u127 127),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1294,(R Z5156 u127 127),Z1294,Z1294⟩,⟨(R Z2237 u111 111),Z6126,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3417,Z7087,Z3417,Z3417⟩⟩,⟨⟨Z705,(R Z4692 u127 127),Z705,Z705⟩,⟨Z1571,(R (R (R Z5369 u90 90) u103 103) u120 120),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6458,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3639,(R Z7268 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3982 u78 78),(R Z7772 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4869 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R (R Z5689 u112 112) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z6754,Z2806,Z2806⟩⟩,⟨⟨Z306,(R Z4193 u91 91),Z306,Z306⟩,⟨Z1134,(R Z5004 u103 103),Z1134,Z1134⟩,⟨(R u57 Z2095 57),(R (R Z5846 u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6913 u46 46),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4510 u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1394,(R (R Z5192 u126 126) u127 127),Z1394,Z1394⟩,⟨(R u124 Z2284 124),Z6198,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3475,Z7126,Z3475,Z3475⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4752 u78 78) u90 90),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5403 u90 90),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2623,(R Z6520 u46 46),Z2623,Z2623⟩,⟨Z3710,Z7360,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4024 u78 78) u112 112),Z7835,(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R (R Z4890 u78 78) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R (R Z5731 u103 103) u127 127),Z1924,Z1924⟩,⟨(R Z2883 u64 64),(R Z6814 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4258 u90 90),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1167,(R Z5036 u112 112),Z1167,Z1167⟩,⟨(R Z2161 u46 46),Z5966,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6972,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4563 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,(R (R Z5261 u103 103) u112 112),Z1473,Z1473⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6266,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3545,(R Z7159 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R u16 Z773 16),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1724,(R (R Z5480 u91 91) u127 127),Z1724,Z1724⟩,⟨Z2673,Z6582,Z2673,Z2673⟩,⟨Z3763,Z7533,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,Z7641,(R u65 Z20 65)⟩,⟨Z888,(R (R (R Z4812 u78 78) u91 91) u127 127),Z888,Z888⟩,⟨Z1788,(R (R Z5538 u103 103) u120 120),Z1788,Z1788⟩,⟨(R u53 Z2736 53),Z6666,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4079 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R Z4936 u127 127),Z1088,Z1088⟩,⟨Z1972,(R (R Z5785 u120 120) u127 127),Z1972,Z1972⟩,⟨(R u121 Z2942 121),Z6857,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4326 u91 91) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1222 96),(R (R Z5095 u91 91) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z2195 47),Z6062,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3373,Z7048,Z3373,Z3373⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4659 u112 112) u120 120),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1520,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1520,Z1520⟩,⟨(R u47 Z2421 47),Z6406,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3594,Z7225,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R Z7728 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z4851 u78 78) u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5576 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),Z6734,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z254,Z4134,Z254,Z254⟩,⟨Z1120,(R Z4968 u103 103),Z1120,Z1120⟩,⟨Z2052,(R (R Z5821 u112 112) u126 126),Z2052,Z2052⟩,⟨(R u57 Z3012 57),(R Z6897 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z493,Z4382,Z493,Z493⟩,⟨Z1305,Z5166,Z1305,Z1305⟩,⟨(R Z2241 u111 111),Z6138,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3424,Z7098,Z3424,Z3424⟩⟩,⟨⟨(R u47 (R u16 Z709 16) 47),(R (R Z4716 u120 120) u126 126),(R u47 (R u16 Z709 16) 47),(R u47 (R u16 Z709 16) 47)⟩,⟨(R Z1576 u32 32),(R (R Z5378 u90 90) u120 120),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2581,Z6472,Z2581,Z2581⟩,⟨Z3647,(R Z7279 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3988 u78 78) u90 90),(R Z7787 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4874 u78 78) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R (R Z5704 u120 120) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),(R Z6760 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4210 u103 103),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1138,(R (R Z5011 u103 103) u127 127),Z1138,Z1138⟩,⟨(R u121 Z2119 121),(R Z5856 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6921,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4518 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u60 60),(R (R Z5207 u90 90) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2320 u46 46),Z6212,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3493,Z7132,Z3493,Z3493⟩⟩,⟨⟨Z748,(R Z4759 u78 78),Z748,Z748⟩,⟨(R u1 Z1663 1),(R (R (R Z5414 u90 90) u120 120) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z6538,Z2645,Z2645⟩,⟨Z3726,(R Z7388 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4034 u78 78) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),(R (R Z4897 u78 78) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1946 u46 46),(R (R (R Z5737 u103 103) u112 112) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2920 57),Z6823,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4278 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1177,(R (R Z5041 u112 112) u127 127),Z1177,Z1177⟩,⟨Z2169,Z5986,Z2169,Z2169⟩,⟨Z3317,Z6992,Z3317,Z3317⟩⟩,⟨⟨Z602,(R Z4585 u127 127),Z602,Z602⟩,⟨Z1490,(R Z5278 u112 112),Z1490,Z1490⟩,⟨(R u47 Z2405 47),(R Z6278 u46 46),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3550,Z7176,Z3550,Z3550⟩⟩,⟨⟨(R (R u16 Z782 16) u32 32),(R (R Z4789 u78 78) u90 90),(R (R u16 Z782 16) u32 32),(R (R u16 Z782 16) u32 32)⟩,⟨Z1735,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1735,Z1735⟩,⟨(R Z2692 u60 60),Z6602,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3780,(R Z7562 u46 46),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,Z7576,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4795 u78 78) u90 90) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,(R (R Z5498 u91 91) u127 127),Z1749,Z1749⟩,⟨(R u124 Z2707 124),Z6622,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4044 u78 78) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),Z4907,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1955,(R (R (R Z5749 u103 103) u120 120) u127 127),Z1955,Z1955⟩,⟨(R u57 Z2929 57),(R Z6835 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4292 u90 90),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1182,(R (R Z5053 u120 120) u127 127),Z1182,Z1182⟩,⟨Z2180,Z6006,Z2180,Z2180⟩,⟨Z3333,Z7004,Z3333,Z3333⟩⟩,⟨⟨Z620,(R Z4596 u112 112),Z620,Z620⟩,⟨Z1499,(R (R Z5294 u112 112) u120 120),Z1499,Z1499⟩,⟨(R u47 Z2410 47),Z6358,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3572,Z7182,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7656 u46 46),(R u65 Z25 65)⟩,⟨(R Z914 u90 90),(R Z4820 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1799,(R Z5552 u112 112),Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R Z6696 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4096 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1100,(R (R Z4945 u90 90) u112 112),Z1100,Z1100⟩,⟨(R u47 Z1982 47),(R Z5796 u112 112),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2951 57),(R Z6865 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z446,(R Z4346 u91 91),Z446,Z446⟩,⟨(R u57 Z1244 57),Z5109,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R Z6086 u46 46),Z2217,Z2217⟩,⟨Z3384,Z7060,Z3384,Z3384⟩⟩,⟨⟨(R u16 Z655 16),(R (R Z4672 u112 112) u127 127),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1564,(R (R Z5339 u90 90) u127 127),Z1564,Z1564⟩,⟨(R u16 Z2472 16),Z6426,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3610,Z7248,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3930 u103 103),Z7749,(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R Z4859 u78 78),Z970,Z970⟩,⟨(R u4 Z1837 4),(R Z5657 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),Z6739,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4163 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1126,(R Z4991 u103 103),Z1126,Z1126⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5833 u120 120) u126 126),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6906,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z523,(R Z4414 u126 126),Z523,Z523⟩,⟨Z1346,(R (R Z5177 u112 112) u127 127),Z1346,Z1346⟩,⟨(R Z2266 u60 60),(R Z6154 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3441,Z7110,Z3441,Z3441⟩⟩,⟨⟨(R u47 (R u16 Z714 16) 47),(R (R Z4736 u78 78) u91 91),(R u47 (R u16 Z714 16) 47),(R u47 (R u16 Z714 16) 47)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5393 u90 90) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2605,Z6498,Z2605,Z2605⟩,⟨Z3677,Z7333,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4002 u78 78),(R Z7804 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R Z4881 u78 78) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),(R Z5717 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2821 53),(R Z6775 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4230,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1155,Z5021,Z1155,Z1155⟩,⟨(R u121 Z2128 121),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6928 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4538 u103 103) u120 120),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1447,(R (R Z5221 u91 91) u127 127),Z1447,Z1447⟩,⟨(R Z2345 u111 111),Z6238,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3501,Z7140,Z3501,Z3501⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4766 u78 78) u126 126),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u65 Z1694 65),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,(R Z6553 u46 46),Z2663,Z2663⟩,⟨Z3733,Z7510,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3801,Z7588,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R Z4801 u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1761,Z1761⟩,⟨(R u53 Z2724 53),(R Z6638 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4050,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R Z4920 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1964,(R Z5764 u120 120),Z1964,Z1964⟩,⟨(R u121 Z2934 121),Z6843,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4300 u90 90) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,(R Z5072 u127 127),Z1205,Z1205⟩,⟨Z2185,Z6030,Z2185,Z2185⟩,⟨Z3351,(R Z7023 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z639,(R Z4619 u127 127),Z639,Z639⟩,⟨Z1507,(R Z5302 u127 127),Z1507,Z1507⟩,⟨(R u47 Z2414 47),Z6374,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3582,Z7215,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,Z7691,(R u65 Z29 65)⟩,⟨Z919,(R (R Z4838 u78 78) u103 103),Z919,Z919⟩,⟨Z1815,(R Z5562 u120 120),Z1815,Z1815⟩,⟨(R u117 Z2747 117),Z6721,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z237,(R Z4119 u127 127),Z237,Z237⟩,⟨Z1108,(R Z4952 u91 91),Z1108,Z1108⟩,⟨(R u47 Z1995 47),(R (R Z5801 u112 112) u127 127),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2955 57),(R Z6879 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z461,(R (R Z4361 u91 91) u126 126),Z461,Z461⟩,⟨(R u121 Z1279 121),(R (R Z5141 u103 103) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨Z3390,Z7084,Z3390,Z3390⟩⟩,⟨⟨(R u16 Z666 16),(R Z4679 u120 120),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1568,(R (R Z5364 u90 90) u103 103),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6442,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3633,(R Z7253 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3974 u78 78),Z7757,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4864 u78 78) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z5673 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),Z6746,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z302,(R Z4182 u126 126),Z302,Z302⟩,⟨Z1130,(R Z5001 u127 127),Z1130,Z1130⟩,⟨Z2083,(R (R Z5842 u112 112) u127 127),Z2083,Z2083⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6910,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z541,(R Z4498 u120 120),Z541,Z541⟩,⟨Z1362,(R Z5186 u127 127),Z1362,Z1362⟩,⟨(R u124 Z2276 124),Z6182,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3470,Z7122,Z3470,Z3470⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4744 u78 78) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5399 u90 90) u112 112) u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2610,Z6512,Z2610,Z2610⟩,⟨Z3692,Z7356,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4020 u78 78),Z7821,(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R (R Z5724 u103 103) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2878,Z6808,Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4252 u127 127),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1162,(R Z5029 u112 112),Z1162,Z1162⟩,⟨(R Z2157 u46 46),Z5957,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6965,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4551 u103 103) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,(R Z5247 u103 103),Z1470,Z1470⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6254,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3534,(R Z7148 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u16 Z762 16),(R Z4775 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1712,(R (R Z5472 u91 91) u127 127),Z1712,Z1712⟩,⟨Z2669,Z6574,Z2669,Z2669⟩,⟨Z3741,Z7520,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R Z7601 u46 46),(R u1 Z15 1)⟩,⟨Z882,(R (R (R Z4806 u78 78) u91 91) u112 112),Z882,Z882⟩,⟨Z1765,(R Z5533 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2731 53),(R Z6657 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4063 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1082,Z4928,Z1082,Z1082⟩,⟨Z1968,(R (R Z5772 u112 112) u126 126),Z1968,Z1968⟩,⟨(R u121 Z2939 121),Z6851,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4311 u90 90) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1213 96),(R (R Z5084 u90 90) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z3357,Z7043,Z3357,Z3357⟩⟩,⟨⟨Z645,(R Z4651 u112 112),Z645,Z645⟩,⟨Z1517,(R (R Z5312 u126 126) u127 127),Z1517,Z1517⟩,⟨(R u47 Z2418 47),(R Z6386 u46 46),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3589,Z7221,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R Z7701 u46 46),(R u65 Z33 65)⟩,⟨Z944,(R (R Z4845 u78 78) u120 120),Z944,Z944⟩,⟨(R u4 Z1822 4),(R (R Z5568 u112 112) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),(R Z6727 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z249,(R Z4127 u90 90),Z249,Z249⟩,⟨Z1116,(R (R Z4962 u91 91) u120 120),Z1116,Z1116⟩,⟨Z2033,(R (R Z5816 u126 126) u127 127),Z2033,Z2033⟩,⟨(R u121 Z2980 121),Z6892,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4367 u91 91) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1299,(R Z5158 u112 112),Z1299,Z1299⟩,⟨(R Z2238 u111 111),Z6129,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3418,Z7089,Z3418,Z3418⟩⟩,⟨⟨(R u16 Z706 16),(R Z4706 u127 127),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1572,(R (R (R Z5372 u90 90) u103 103) u127 127),Z1572,Z1572⟩,⟨Z2560,Z6462,Z2560,Z2560⟩,⟨Z3641,Z7272,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3984 u78 78),(R Z7778 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R Z4870 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R (R Z5691 u112 112) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),Z6755,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z315,(R Z4194 u91 91),Z315,Z315⟩,⟨Z1135,(R (R Z5005 u103 103) u112 112),Z1135,Z1135⟩,⟨(R u121 Z2112 121),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6915,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z546,(R Z4511 u127 127),Z546,Z546⟩,⟨Z1396,(R (R Z5193 u90 90) u91 91),Z1396,Z1396⟩,⟨(R Z2290 u112 112),Z6202,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3488,Z7128,Z3488,Z3488⟩⟩,⟨⟨Z742,(R (R Z4753 u78 78) u91 91),Z742,Z742⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5407 u90 90) u127 127),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2634,Z6526,Z2634,Z2634⟩,⟨Z3712,(R Z7366 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4025 u78 78),(R Z7838 u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1030 53),(R (R Z4892 u78 78) u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1928,(R (R Z5732 u103 103) u112 112),Z1928,Z1928⟩,⟨(R u57 Z2914 57),Z6819,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4266 u90 90),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1172,(R Z5037 u112 112),Z1172,Z1172⟩,⟨(R Z2162 u46 46),Z5974,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3183 u46 46),Z6976,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z592 68),Z4566,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,(R Z5263 u103 103),Z1476,Z1476⟩,⟨(R u47 Z2402 47),Z6270,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3546,(R Z7163 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R (R u16 Z779 16) u32 32),(R (R Z4785 u78 78) u90 90),(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨Z1726,(R (R Z5484 u91 91) u120 120),Z1726,Z1726⟩,⟨Z2678,(R Z6586 u46 46),Z2678,Z2678⟩,⟨Z3775,(R Z7535 u46 46),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,Z7643,(R u65 Z21 65)⟩,⟨Z897,(R Z4814 u78 78),Z897,Z897⟩,⟨Z1789,(R (R Z5541 u103 103) u127 127),Z1789,Z1789⟩,⟨(R u117 Z2737 117),Z6668,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4080 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1090,(R (R Z4937 u90 90) u91 91),Z1090,Z1090⟩,⟨Z1973,(R (R Z5788 u126 126) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2943 121),(R Z6859 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4330 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u120 120),(R Z5096 u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u47 Z2196 47),Z6070,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3375,(R Z7049 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4666 u112 112) u126 126),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1521 u32 32),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u47 Z2426 47),Z6410,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3596,(R Z7234 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,Z7736,(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,(R (R (R Z4852 u78 78) u103 103) u112 112),Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z5580 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),Z6735,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z257,Z4142,Z257,Z257⟩,⟨Z1122,Z4970,Z1122,Z1122⟩,⟨Z2055,(R (R Z5822 u112 112) u127 127),Z2055,Z2055⟩,⟨(R u57 Z3013 57),Z6899,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z514,(R Z4394 u112 112),Z514,Z514⟩,⟨Z1310,(R Z5168 u120 120),Z1310,Z1310⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨Z3425,(R Z7103 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u16 Z710 16),(R (R Z4718 u120 120) u127 127),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u96 Z1581 96),(R Z5382 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2582,Z6474,Z2582,Z2582⟩,⟨Z3651,(R Z7288 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3989 u78 78) u91 91),(R Z7792 u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z1002 68),(R (R Z4875 u78 78) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R (R Z5707 u126 126) u127 127),Z1871,Z1871⟩,⟨(R u53 Z2817 53),Z6767,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4214,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1146,Z5012,Z1146,Z1146⟩,⟨(R u121 Z2121 121),(R (R Z5859 u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3098 124),Z6922,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4520 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5208 u91 91),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2328,Z6214,Z2328,Z2328⟩,⟨Z3495,(R Z7133 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R Z752 u80 80),(R Z4760 u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5417 u90 90) u126 126) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,Z6542,Z2649,Z2649⟩,⟨Z3727,(R Z7393 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4036 u78 78) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1948 u46 46),(R (R Z5742 u103 103) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2921 57),Z6824,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4285 u90 90) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1178,Z5042,Z1178,Z1178⟩,⟨Z2173,Z5990,Z2173,Z2173⟩,⟨Z3319,Z6995,Z3319,Z3319⟩⟩,⟨⟨Z603,(R Z4586 u127 127),Z603,Z603⟩,⟨Z1495,(R Z5284 u127 127),Z1495,Z1495⟩,⟨(R u47 Z2406 47),(R Z6280 u46 46),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3563,Z7177,Z3563,Z3563⟩⟩,⟨⟨(R (R u16 Z783 16) u32 32),(R (R Z4790 u78 78) u90 90),(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨Z1738,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1738,Z1738⟩,⟨(R u124 Z2694 124),Z6606,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3782,Z7567,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,Z7582,(R u1 Z8 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4797 u78 78) u90 90) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R (R Z5502 u91 91) u127 127),Z1750,Z1750⟩,⟨(R Z2715 u120 120),Z6630,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4046 u78 78) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R Z4914 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,(R (R (R Z5752 u103 103) u126 126) u127 127),Z1959,Z1959⟩,⟨(R u121 Z2930 121),Z6839,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,(R Z4296 u90 90),Z387,Z387⟩,⟨Z1186,(R (R Z5056 u126 126) u127 127),Z1186,Z1186⟩,⟨Z2181,Z6010,Z2181,Z2181⟩,⟨Z3337,(R Z7005 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z621,(R Z4606 u120 120),Z621,Z621⟩,⟨Z1500,(R (R Z5296 u112 112) u126 126),Z1500,Z1500⟩,⟨(R u47 Z2411 47),Z6362,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3575,(R Z7184 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,Z7673,(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R (R Z4822 u78 78) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1805,(R Z5555 u120 120),Z1805,Z1805⟩,⟨(R u117 Z2742 117),Z6714,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4105 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1101,(R Z4946 u90 90),Z1101,Z1101⟩,⟨Z1984,(R Z5797 u112 112),Z1984,Z1984⟩,⟨(R u57 Z2952 57),Z6869,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z450,(R Z4350 u91 91),Z450,Z450⟩,⟨(R u57 Z1248 57),(R Z5113 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z6094,Z2219,Z2219⟩,⟨Z3385,Z7062,Z3385,Z3385⟩⟩,⟨⟨Z658,Z4674,Z658,Z658⟩,⟨Z1565,(R (R Z5352 u90 90) u103 103),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6428,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,Z7250,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3947 u112 112),(R Z7750 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4861 u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R (R Z5661 u103 103) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),Z6740,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4166,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1127,Z4993,Z1127,Z1127⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z5834 u120 120) u127 127),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6907,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z526,(R Z4418 u127 127),Z526,Z526⟩,⟨Z1347,(R Z5179 u120 120),Z1347,Z1347⟩,⟨(R Z2267 u60 60),Z6162,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3446,Z7113,Z3446,Z3446⟩⟩,⟨⟨(R u47 (R u16 Z715 16) 47),(R Z4737 u78 78),(R u47 (R u16 Z715 16) 47),(R u47 (R u16 Z715 16) 47)⟩,⟨(R u96 Z1634 96),(R (R Z5396 u90 90) u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2607,Z6502,Z2607,Z2607⟩,⟨Z3684,(R Z7339 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4010 u78 78),Z7806,(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R (R Z4882 u78 78) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),(R (R Z5718 u103 103) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2845 117),Z6777,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4238 u120 120),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1158,(R Z5022 u112 112),Z1158,Z1158⟩,⟨Z2136,Z5903,Z2136,Z2136⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6954,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4546 u103 103) u126 126),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1450,(R Z5228 u112 112),Z1450,Z1450⟩,⟨Z2346,Z6242,Z2346,Z2346⟩,⟨Z3503,(R Z7141 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4767 u78 78) u127 127),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1698 65),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z6554 u46 46),Z2665,Z2665⟩,⟨Z3737,Z7512,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z7591,(R u1 Z12 1)⟩,⟨Z859,(R (R (R Z4802 u78 78) u91 91) u103 103),Z859,Z859⟩,⟨Z1762,(R Z5521 u103 103),Z1762,Z1762⟩,⟨(R u53 Z2725 53),Z6646,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4058 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1076,(R Z4921 u90 90),Z1076,Z1076⟩,⟨Z1965,(R Z5768 u112 112),Z1965,Z1965⟩,⟨(R u121 Z2936 121),(R Z6844 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4306 u90 90) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),(R Z5074 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2186,Z6034,Z2186,Z2186⟩,⟨Z3352,(R Z7027 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z640,(R Z4620 u127 127),Z640,Z640⟩,⟨Z1508,(R Z5306 u127 127),Z1508,Z1508⟩,⟨(R u47 Z2415 47),Z6378,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3583,Z7216,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7692,(R u65 Z30 65)⟩,⟨Z935,(R Z4840 u78 78),Z935,Z935⟩,⟨(R Z1816 u103 103),(R Z5565 u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2748 117),Z6722,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z242,(R Z4120 u127 127),Z242,Z242⟩,⟨Z1110,(R (R Z4955 u91 91) u103 103),Z1110,Z1110⟩,⟨Z2000,(R Z5806 u127 127),Z2000,Z2000⟩,⟨(R u57 Z2956 57),Z6884,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z462,(R (R Z4362 u91 91) u126 126),Z462,Z462⟩,⟨(R u121 Z1280 121),(R (R Z5147 u103 103) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6121,Z2235,Z2235⟩,⟨Z3412,Z7085,Z3412,Z3412⟩⟩,⟨⟨Z669,(R Z4686 u126 126),Z669,Z669⟩,⟨Z1569,(R (R (R Z5366 u90 90) u103 103) u112 112),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6450,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,Z7259,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3978 u78 78),(R Z7759 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4867 u78 78) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R Z5679 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),Z6748,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z303,(R Z4186 u127 127),Z303,Z303⟩,⟨Z1131,(R Z5002 u103 103),Z1131,Z1131⟩,⟨(R u57 Z2086 57),(R (R Z5843 u112 112) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6911,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4506 u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,(R (R Z5188 u120 120) u126 126),Z1363,Z1363⟩,⟨(R u124 Z2278 124),Z6190,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3471,Z7123,Z3471,Z3471⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4747 u78 78) u120 120),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2611,Z6514,Z2611,Z2611⟩,⟨Z3696,Z7357,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4022 u78 78) u112 112),Z7825,(R u68 Z161 68)⟩,⟨Z1018,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1018,Z1018⟩,⟨(R u117 Z1914 117),(R (R Z5725 u103 103) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2880 u64 64),Z6809,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4254 u90 90) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1163,(R Z5032 u120 120),Z1163,Z1163⟩,⟨(R Z2158 u46 46),Z5958,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3180 u64 64),Z6966,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4552 u103 103) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,(R Z5251 u112 112),Z1471,Z1471⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6258,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3540,(R Z7154 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u16 Z767 16),(R (R Z4777 u78 78) u112 112),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1718,(R (R Z5474 u91 91) u112 112),Z1718,Z1718⟩,⟨Z2670,Z6578,Z2670,Z2670⟩,⟨Z3750,Z7525,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R Z7619 u46 46),(R u1 Z17 1)⟩,⟨Z885,(R (R (R Z4809 u78 78) u91 91) u120 120),Z885,Z885⟩,⟨Z1782,(R (R Z5535 u103 103) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R Z6658 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4066,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1084,(R Z4930 u112 112),Z1084,Z1084⟩,⟨Z1970,(R (R Z5773 u112 112) u127 127),Z1970,Z1970⟩,⟨(R u121 Z2940 121),(R Z6852 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4314 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1216 96),(R (R Z5086 u90 90) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z2190 47),Z6054,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z3359,Z7044,Z3359,Z3359⟩⟩,⟨⟨(R Z646 u78 78),(R Z4655 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1518,(R (R (R Z5320 u90 90) u91 91) u112 112),Z1518,Z1518⟩,⟨(R u47 Z2419 47),Z6394,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3591,Z7222,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,Z7718,(R u65 Z34 65)⟩,⟨Z950,(R (R Z4848 u78 78) u127 127),Z950,Z950⟩,⟨(R u4 Z1825 4),(R (R Z5570 u112 112) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,Z6731,Z2753,Z2753⟩⟩,⟨⟨Z250,(R Z4129 u91 91),Z250,Z250⟩,⟨Z1118,(R (R Z4964 u91 91) u126 126),Z1118,Z1118⟩,⟨Z2038,(R Z5817 u112 112),Z2038,Z2038⟩,⟨(R u57 Z3010 57),Z6895,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4368 u91 91) u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1300,Z5159,Z1300,Z1300⟩,⟨Z2239,Z6130,Z2239,Z2239⟩,⟨Z3420,(R Z7091 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u16 Z707 16),(R Z4708 u127 127),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1573,(R (R Z5375 u90 90) u112 112),Z1573,Z1573⟩,⟨Z2573,Z6466,Z2573,Z2573⟩,⟨Z3642,(R Z7274 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3986 u78 78) u90 90),Z7782,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R Z4871 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R (R Z5692 u112 112) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),Z6758,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z321,Z4198,Z321,Z321⟩,⟨Z1136,(R (R Z5008 u103 103) u120 120),Z1136,Z1136⟩,⟨(R u121 Z2115 121),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6919,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4512 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1397,(R Z5194 u90 90),Z1397,Z1397⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨Z3489,Z7129,Z3489,Z3489⟩⟩,⟨⟨Z743,(R Z4754 u78 78),Z743,Z743⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5411 u90 90) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2635,Z6534,Z2635,Z2635⟩,⟨Z3713,(R Z7379 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4026 u78 78),(R Z7844 u46 46),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R (R Z4893 u78 78) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2917 57),Z6820,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4272 u90 90) u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1174,(R (R Z5038 u112 112) u120 120),Z1174,Z1174⟩,⟨Z2164,Z5978,Z2164,Z2164⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6978 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4574 u120 120),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1479,(R (R Z5266 u103 103) u126 126),Z1479,Z1479⟩,⟨(R u47 Z2403 47),Z6272,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3547,(R Z7168 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4787 u78 78) u90 90),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1729,(R (R Z5488 u91 91) u112 112),Z1729,Z1729⟩,⟨Z2679,(R Z6588 u46 46),Z2679,Z2679⟩,⟨Z3776,(R Z7542 u46 46),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,Z7646,(R u65 Z22 65)⟩,⟨Z903,(R (R Z4815 u78 78) u103 103),Z903,Z903⟩,⟨Z1790,(R Z5544 u112 112),Z1790,Z1790⟩,⟨(R u117 Z2738 117),(R Z6674 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4088,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1093,(R Z4938 u90 90),Z1093,Z1093⟩,⟨Z1974,(R Z5789 u112 112),Z1974,Z1974⟩,⟨(R u121 Z2944 121),Z6861,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4334 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5101 u91 91) u127 127),Z1235,Z1235⟩,⟨Z2198,Z6074,Z2198,Z2198⟩,⟨Z3376,Z7054,Z3376,Z3376⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4667 u112 112) u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1528 96),(R (R Z5333 u90 90) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u47 Z2459 47),Z6414,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3599,Z7242,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,Z7742,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4855 u78 78) u103 103) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R (R Z5582 u120 120) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),Z6736,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z264,(R Z4146 u103 103),Z264,Z264⟩,⟨Z1123,(R Z4972 u112 112),Z1123,Z1123⟩,⟨Z2056,Z5823,Z2056,Z2056⟩,⟨(R u57 Z3014 57),Z6901,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z515,(R Z4395 u112 112),Z515,Z515⟩,⟨Z1311,(R Z5172 u112 112),Z1311,Z1311⟩,⟨Z2243,Z6146,Z2243,Z2243⟩,⟨Z3427,Z7107,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z711 16),(R (R Z4720 u120 120) u127 127),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u96 Z1582 96),(R (R Z5383 u90 90) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2585,(R Z6478 u46 46),Z2585,Z2585⟩,⟨Z3671,(R Z7316 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3990 u78 78) u91 91),Z7797,(R u4 Z147 4)⟩,⟨(R u68 Z1004 68),(R (R Z4876 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R (R Z5710 u103 103) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2818 53),Z6769,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4225 u112 112),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1150,(R Z5014 u112 112),Z1150,Z1150⟩,⟨(R u121 Z2123 121),(R (R Z5862 u126 126) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3102 124),Z6923,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4522 u103 103),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5215 u91 91) u112 112),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2330,(R Z6218 u46 46),Z2330,Z2330⟩,⟨Z3496,Z7135,Z3496,Z3496⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4761 u78 78) u112 112),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u1 Z1668 1),(R (R Z5424 u91 91) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2658,Z6546,Z2658,Z2658⟩,⟨Z3729,Z7491,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4041 u78 78) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R (R Z5743 u103 103) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2922 57),(R Z6825 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4286 u90 90) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1179,(R Z5046 u127 127),Z1179,Z1179⟩,⟨Z2175,Z5994,Z2175,Z2175⟩,⟨Z3323,Z6996,Z3323,Z3323⟩⟩,⟨⟨Z609,(R Z4587 u127 127),Z609,Z609⟩,⟨Z1496,(R Z5285 u112 112),Z1496,Z1496⟩,⟨(R u47 Z2407 47),Z6286,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3566,Z7178,Z3566,Z3566⟩⟩,⟨⟨(R (R u16 Z784 16) u32 32),(R (R (R Z4792 u78 78) u90 90) u112 112),(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨Z1740,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1740,Z1740⟩,⟨(R u124 Z2700 124),Z6608,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3786,Z7568,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R Z7584 u46 46),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4798 u78 78) u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1755,Z1755⟩,⟨(R u53 Z2721 53),Z6632,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4047 u78 78) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),Z4915,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,(R Z5754 u112 112),Z1961,Z1961⟩,⟨(R u121 Z2932 121),Z6840,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4297 u90 90) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1192,Z5059,Z1192,Z1192⟩,⟨Z2183,(R Z6014 u46 46),Z2183,Z2183⟩,⟨Z3339,(R Z7018 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z637,(R Z4617 u127 127),Z637,Z637⟩,⟨Z1505,(R (R Z5297 u112 112) u127 127),Z1505,Z1505⟩,⟨(R u47 Z2412 47),Z6366,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3579,Z7205,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7674 u46 46),(R u65 Z27 65)⟩,⟨(R Z916 u90 90),(R (R Z4824 u78 78) u126 126),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R Z1813 u103 103),(R Z5558 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2744 117),Z6718,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,(R Z4114 u126 126),Z225,Z225⟩,⟨Z1102,(R (R Z4950 u90 90) u126 126),Z1102,Z1102⟩,⟨(R u47 Z1985 47),(R (R Z5798 u112 112) u120 120),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z2953 57),(R Z6870 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z452,(R (R Z4354 u91 91) u120 120),Z452,Z452⟩,⟨(R u57 Z1253 57),(R Z5114 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2224,Z6106,Z2224,Z2224⟩,⟨Z3386,(R Z7064 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u16 Z663 16),Z4676,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1566,(R (R Z5356 u90 90) u112 112),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6430,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3620,Z7251,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3954,Z7754,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R Z4862 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R (R Z5662 u103 103) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),Z6742,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4168,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1128,(R Z4995 u112 112),Z1128,Z1128⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z5839 u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3039 121),Z6908,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z532,Z4474,Z532,Z532⟩,⟨Z1349,(R Z5181 u126 126),Z1349,Z1349⟩,⟨(R Z2268 u60 60),Z6170,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3456,(R Z7114 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z716,(R (R Z4740 u78 78) u103 103),Z716,Z716⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5397 u90 90) u112 112),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2608,Z6506,Z2608,Z2608⟩,⟨Z3689,(R Z7349 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4014 u78 78),Z7810,(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R Z5719 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z6802 u46 46),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4240 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1160,(R Z5027 u126 126),Z1160,Z1160⟩,⟨Z2145,Z5923,Z2145,Z2145⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6961,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4549 u103 103) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1459,(R Z5233 u126 126),Z1459,Z1459⟩,⟨(R Z2347 u111 111),Z6246,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3530,Z7143,Z3530,Z3530⟩⟩,⟨⟨(R u16 Z759 16),(R (R Z4769 u78 78) u91 91),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨(R u65 Z1700 65),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6562,Z2666,Z2666⟩,⟨Z3738,Z7513,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7592,(R u1 Z13 1)⟩,⟨Z864,(R (R Z4804 u78 78) u91 91),Z864,Z864⟩,⟨Z1763,(R Z5525 u112 112),Z1763,Z1763⟩,⟨(R u53 Z2726 53),Z6654,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4061 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1077,Z4923,Z1077,Z1077⟩,⟨Z1966,(R Z5769 u112 112),Z1966,Z1966⟩,⟨(R u121 Z2937 121),Z6846,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4309 u90 90) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1208 u32 32),(R (R Z5081 u90 90) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2187,Z6038,Z2187,Z2187⟩,⟨Z3353,Z7039,Z3353,Z3353⟩⟩,⟨⟨Z641,(R Z4622 u112 112),Z641,Z641⟩,⟨Z1509,(R (R Z5308 u120 120) u126 126),Z1509,Z1509⟩,⟨(R u47 Z2416 47),Z6380,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3585,Z7217,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R Z7693 u46 46),(R u65 Z31 65)⟩,⟨Z938,(R Z4841 u78 78),Z938,Z938⟩,⟨(R Z1817 u103 103),(R Z5566 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2749 117),Z6725,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z243,Z4122,Z243,Z243⟩,⟨Z1113,(R Z4957 u91 91),Z1113,Z1113⟩,⟨Z2030,(R Z5810 u127 127),Z2030,Z2030⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6888,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z466,(R (R Z4365 u91 91) u127 127),Z466,Z466⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5150 u112 112),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2236 u111 111),Z6122,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3413,Z7086,Z3413,Z3413⟩⟩,⟨⟨(R Z677 u46 46),(R Z4690 u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1570,(R (R Z5368 u90 90) u103 103),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6454,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3637,(R Z7261 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3980 u78 78),(R Z7764 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R Z4868 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R Z5687 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),Z6751,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z304,(R Z4190 u90 90),Z304,Z304⟩,⟨Z1132,(R Z5003 u103 103),Z1132,Z1132⟩,⟨(R u57 Z2089 57),(R (R Z5845 u112 112) u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6912,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4509 u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1367,(R (R Z5189 u120 120) u127 127),Z1367,Z1367⟩,⟨(R u124 Z2282 124),Z6194,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3472,(R Z7124 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4750 u78 78) u127 127),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u96 Z1643 96),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2613,(R Z6518 u46 46),Z2613,Z2613⟩,⟨Z3707,(R Z7358 u46 46),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4023 u78 78) u112 112),(R Z7833 u46 46),(R u68 Z162 68)⟩,⟨Z1023,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1023,Z1023⟩,⟨(R u117 Z1917 117),(R (R Z5728 u103 103) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2881 u64 64),Z6813,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4256 u90 90) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1165,(R Z5035 u127 127),Z1165,Z1165⟩,⟨(R Z2159 u46 46),Z5962,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6967 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4562 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1472,(R Z5259 u103 103),Z1472,Z1472⟩,⟨(R (R Z2399 u78 78) u126 126),Z6262,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3543,Z7158,Z3543,Z3543⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z4783 u78 78) u127 127),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1720,(R Z5476 u91 91),Z1720,Z1720⟩,⟨Z2672,Z6580,Z2672,Z2672⟩,⟨Z3756,(R Z7527 u46 46),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7639 u46 46),(R u1 Z18 1)⟩,⟨Z887,(R (R (R Z4811 u78 78) u91 91) u126 126),Z887,Z887⟩,⟨Z1787,(R Z5537 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R Z6660 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4077 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,(R Z4935 u126 126),Z1087,Z1087⟩,⟨Z1971,(R (R Z5784 u120 120) u126 126),Z1971,Z1971⟩,⟨(R u121 Z2941 121),Z6854,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4322 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1219 96),(R (R Z5087 u90 90) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u47 Z2194 47),Z6058,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3372,Z7047,Z3372,Z3372⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4658 u112 112) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1519,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1519,Z1519⟩,⟨(R u47 Z2420 47),Z6402,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3593,(R Z7223 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z7719 u46 46),Z35⟩,⟨Z956,(R (R Z4850 u78 78) u103 103),Z956,Z956⟩,⟨(R u4 Z1827 4),(R (R Z5571 u112 112) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z6732,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z251,(R Z4130 u91 91),Z251,Z251⟩,⟨Z1119,(R (R Z4965 u91 91) u127 127),Z1119,Z1119⟩,⟨Z2044,(R (R Z5819 u112 112) u120 120),Z2044,Z2044⟩,⟨(R u57 Z3011 57),Z6896,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4374,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1302,(R Z5164 u127 127),Z1302,Z1302⟩,⟨(R Z2240 u111 111),Z6134,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3422,Z7097,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z708 16),(R (R Z4714 u120 120) u126 126),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R Z1574 u32 32),(R Z5376 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2576,Z6470,Z2576,Z2576⟩,⟨Z3645,Z7278,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3987 u78 78) u90 90),(R Z7783 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4872 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z5696 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z6759,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z328,Z4206,Z328,Z328⟩,⟨Z1137,(R (R Z5010 u103 103) u126 126),Z1137,Z1137⟩,⟨(R u121 Z2117 121),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6920,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4514 u103 103),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R Z1415 u32 32),(R Z5202 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2310 47),Z6210,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩,⟨⟨Z745,(R (R Z4757 u78 78) u103 103),Z745,Z745⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R (R Z5413 u90 90) u120 120) u126 126),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2639,Z6536,Z2639,Z2639⟩,⟨Z3725,(R Z7384 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4027 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R (R Z4894 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),(R (R (R Z5736 u103 103) u112 112) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2918 57),Z6821,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4274 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1176,(R (R Z5040 u112 112) u126 126),Z1176,Z1176⟩,⟨Z2166,Z5982,Z2166,Z2166⟩,⟨(R Z3233 u64 64),Z6987,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R Z4576 u120 120),Z599,Z599⟩,⟨Z1485,(R (R Z5267 u103 103) u127 127),Z1485,Z1485⟩,⟨(R u47 Z2404 47),Z6274,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3548,Z7175,Z3548,Z3548⟩⟩,⟨⟨(R (R u16 Z781 16) u32 32),(R (R (R Z4788 u78 78) u90 90) u103 103),(R (R u16 Z781 16) u32 32),(R (R u16 Z781 16) u32 32)⟩,⟨Z1734,(R (R Z5489 u91 91) u112 112),Z1734,Z1734⟩,⟨(R Z2690 u60 60),Z6594,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3778,Z7552,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7647,(R u65 Z23 65)⟩,⟨(R Z911 u90 90),(R Z4817 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1793,(R Z5547 u120 120),Z1793,Z1793⟩,⟨(R u117 Z2739 117),Z6682,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4093 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1097,(R (R Z4941 u90 90) u103 103),Z1097,Z1097⟩,⟨Z1975,(R Z5792 u120 120),Z1975,Z1975⟩,⟨(R u121 Z2945 121),Z6863,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z436,(R Z4338 u91 91),Z436,Z436⟩,⟨(R u57 Z1239 57),Z5103,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2200 47),Z6078,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3378,Z7058,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4670 u112 112) u127 127),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R Z5336 u90 90) u120 120),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u47 (R u16 Z2461 16) 47),Z6418,(R u47 (R u16 Z2461 16) 47),(R u47 (R u16 Z2461 16) 47)⟩,⟨Z3601,Z7243,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,(R Z7744 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u91 91),(R (R (R Z4857 u78 78) u103 103) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z5583 u120 120) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),Z6737,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z270,Z4150,Z270,Z270⟩,⟨Z1124,(R Z4977 u126 126),Z1124,Z1124⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5824 u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3015 57),Z6904,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z517,Z4398,Z517,Z517⟩,⟨Z1313,(R (R Z5174 u112 112) u120 120),Z1313,Z1313⟩,⟨Z2255,Z6148,Z2255,Z2255⟩,⟨Z3428,Z7108,Z3428,Z3428⟩⟩,⟨⟨(R u47 (R u16 Z712 16) 47),(R (R Z4730 u126 126) u127 127),(R u47 (R u16 Z712 16) 47),(R u47 (R u16 Z712 16) 47)⟩,⟨(R u96 Z1587 96),(R (R Z5389 u90 90) u127 127),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2598,Z6486,Z2598,Z2598⟩,⟨Z3674,Z7323,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3994 u78 78),Z7801,(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z4877 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),(R (R Z5713 u103 103) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2819 53),Z6770,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4226 u112 112),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1152,(R Z5017 u120 120),Z1152,Z1152⟩,⟨(R u121 Z2125 121),(R (R Z5865 u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6924,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4526 u103 103) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z5218 u91 91) u120 120),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R Z2342 u111 111),(R Z6220 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3498,Z7137,Z3498,Z3498⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4762 u78 78),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1680,(R (R Z5430 u91 91) u127 127),Z1680,Z1680⟩,⟨Z2660,Z6548,Z2660,Z2660⟩,⟨Z3730,Z7501,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4042 u78 78) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1950 u46 46),(R (R Z5746 u103 103) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2927 57),Z6829,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4287 u90 90) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1180,(R Z5050 u127 127),Z1180,Z1180⟩,⟨Z2177,Z5998,Z2177,Z2177⟩,⟨Z3327,(R Z6997 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z615,(R Z4593 u112 112),Z615,Z615⟩,⟨Z1497,(R Z5291 u127 127),Z1497,Z1497⟩,⟨(R u47 Z2408 47),Z6350,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3568,Z7179,Z3568,Z3568⟩⟩,⟨⟨Z811,(R (R Z4793 u78 78) u90 90),Z811,Z811⟩,⟨Z1743,(R Z5494 u91 91),Z1743,Z1743⟩,⟨(R u124 Z2701 124),Z6610,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3787,Z7572,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28469 ok28469)
