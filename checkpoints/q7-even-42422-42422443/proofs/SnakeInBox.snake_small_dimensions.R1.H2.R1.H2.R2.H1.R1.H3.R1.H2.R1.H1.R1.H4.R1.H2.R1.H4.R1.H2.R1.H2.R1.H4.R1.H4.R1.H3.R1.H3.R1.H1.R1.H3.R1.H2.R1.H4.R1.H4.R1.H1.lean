import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s35747 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375405) (lf 7674701306558673305632) (lf 155653)) (node (lf 125906229436579) (lf 139646433132549) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 8855274923874838855732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 1022420480244023328) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1646761) (lf 3473755) (lf 7674701321951836094524) (lf 1646761)) (node (lf 1433647) (lf 1026916379263352860) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 9298239979323086733370) (lf 5436448837) (lf 5436448837)) (node (lf 16980484301) (lf 140754334220348) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 113254932381703) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593222676) (lf 1080983764853276700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134467) (lf 1080981565829988436) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 6936804511016068513804) (lf 1859795) (lf 1859795))) (node (node (lf 120409073868939) (lf 918833288956182580) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064504349) (lf 1080981565829988396) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101288663) (lf 1022405085738827788) (lf 15101288663) (lf 15101288663)) (node (lf 17249067249) (lf 1153018271562596372) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597575) (lf 3211577) (lf 7969840206738331500580) (lf 1597575)) (node (lf 15503515811) (lf 1135026961925505114) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 9298122882434240004148) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404841) (lf 1022424878559035428) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3309929) (lf 1153035866970128452) (lf 42334217805837)) (node (lf 131403519221903) (lf 1144013269854748700) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 8265105227498765598796) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1022435876628267088) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840614172431630340) (lf 126452897726492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308723) (lf 1144052852273938460) (lf 12819308723) (lf 12819308723)) (node (lf 14564384967) (lf 1144040757645852756) (lf 14564384967) (lf 14564384967)) (node (lf 16443547829) (lf 7674566188674247294990) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830093) (lf 102260219002885) (lf 2214830093) (lf 2214830093)) (node (lf 12685099188) (lf 1135039055815114796) (lf 12685099188) (lf 12685099188)) (node (lf 2089175) (lf 1022413881966198798) (lf 2089175) (lf 2089175)) (node (lf 3547567) (lf 7674566193072293806102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3178821) (lf 8560118009296671146032) (lf 1613957)) (node (lf 12416524455) (lf 1135033558861054054) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 9372080995515052818484) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 140754334040102) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11745239183) (lf 3539315) (lf 11745239183) (lf 11745239183)) (node (lf 7583703057) (lf 1008918473160097820) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434573) (lf 9371954907919625748556) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 6493920523659648335884) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253401) (lf 5637505029) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 918836583665713196) (lf 3825639449) (lf 3825639449)) (node (lf 15101272279) (lf 9298239994716249522262) (lf 15101272279) (lf 15101272279)) (node (lf 140753864687800) (lf 1153035863346249742) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10403111055) (lf 112155823800325) (lf 10403111055) (lf 10403111055)) (node (lf 1564847) (lf 9298077843139431333934) (lf 1564847) (lf 1564847)) (node (lf 123709622460577) (lf 936830092997951508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244303) (lf 8560009910810986151962) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598057) (lf 3244369) (lf 7969930285327948841008) (lf 598057)) (node (lf 11745452195) (lf 117653515894812) (lf 11745452195) (lf 11745452195)) (node (lf 5302214723) (lf 1144016568389894202) (lf 5302214723) (lf 5302214723)) (node (lf 1941613) (lf 1022424879901212728) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 3473791) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 123151745450012) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 9298122896727891165262) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 6936696424625011425292) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 918829990421299246) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 113255335444524) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107603021) (lf 9371972933313251541088) (lf 6107603021) (lf 6107603021)) (node (lf 1153060609606975724) (lf 6936696429023057936404) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10625756950164750401552) (lf 1080977169192976462) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1441185969377509408) (lf 8855401021365870575662) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 134705812644005) (lf 1022405086678351898) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195163) (lf 6789194540624220913696) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3522861) (lf 7674737335355692335136) (lf 548871)) (node (lf 1026919682161262724) (lf 981902375571374166) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 918844288368394372) (lf 8043699249423435006004) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243941) (lf 1022425977802244128) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812045835) (lf 3440993) (lf 1153029269363392572) (lf 1812045835)) (node (lf 26941189316623) (lf 1144009971319816220) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 8043708269816829296716) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523751535) (lf 140754334236734) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 9060384796) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995749) (lf 1035951066443415580) (lf 103915996995749) (lf 103915996995749)) (node (lf 981902380672499858) (lf 1026940568519524436) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 1153024868095590412) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477275) (lf 1008905281503756340) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 1135026961187029036) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101255887) (lf 1022420478901846028) (lf 15101255887) (lf 15101255887)) (node (lf 17249050849) (lf 7231970434992514236436) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7969876235535350530084) (lf 1335443)) (node (lf 2751782949) (lf 1080987064931844192) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 9298140896832749518900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241449) (lf 1022435873675477028) (lf 15638241449) (lf 15638241449))) (node (node (lf 79174300680324) (lf 3457387) (lf 1153040265150922822) (lf 79174300680324)) (node (lf 8781505959783715651750) (lf 963872580610506780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364581849158054887438) (lf 9298122895628379537484) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718415) (lf 140751448006736) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 138546786828295) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308695) (lf 963865983540641836) (lf 12819308695) (lf 12819308695)) (node (lf 14430134423) (lf 8265123247394833252438) (lf 14430134423) (lf 14430134423)) (node (lf 17248985321) (lf 1153012773601722382) (lf 17248985321) (lf 17248985321))) (node (node (lf 4093878293) (lf 963872583899070522) (lf 4093878293) (lf 4093878293)) (node (lf 16912982196) (lf 8264952088618760306734) (lf 16912982196) (lf 16912982196)) (node (lf 6510288977) (lf 1022431474152505358) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 7674638250666331865110) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3342661) (lf 7305757426680649449520) (lf 319495)) (node (lf 15637749925) (lf 1135039056419192944) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 8043699252721969889338) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 1130506872374657072) (lf 1941707) (lf 1941707))) (node (node (lf 113811198697611) (lf 3219847) (lf 113811198697611) (lf 113811198697611)) (node (lf 131953275027624) (lf 1144026463994478620) (lf 131953275027624) (lf 131953275027624)) (node (lf 62127843434513) (lf 9372026965513663807564) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 7674512144379207122956) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5972893719) (lf 119855693643820) (lf 5972893719) (lf 5972893719)) (node (lf 1515701) (lf 1008908577555300396) (lf 1515701) (lf 1515701)) (node (lf 15101272265) (lf 8855446081551400173658) (lf 15101272265) (lf 15101272265)) (node (lf 1024123) (lf 6789077440436839301140) (lf 1024123) (lf 1024123))) (node (node (lf 1269903) (lf 981896877879017548) (lf 1269903) (lf 1269903)) (node (lf 4228358193) (lf 8855364992568851546158) (lf 4228358193) (lf 4228358193)) (node (lf 827491) (lf 140752723279892) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 7674638252865355120666) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253511) (lf 3490133) (lf 1153049059767681072) (lf 1253511)) (node (lf 12550758539) (lf 126450682658844) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 9298122885732774887482) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 1022435875017654328) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 2953019397) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 138546787287068) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 9371927887421373104206) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 8560009903114404757516) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 963865986829303854) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 1135020364117164076) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107537437) (lf 9298240000213807661152) (lf 6107537437) (lf 6107537437)) (node (lf 1139548161054703804) (lf 7674566191972782178324) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1335331) (lf 117653516222469) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 9298140893534214635566) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 1022420479841370138) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211553) (lf 7674638256163890004000) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3522863) (lf 1153035864554209312) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1008926172358901850) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649892996) (lf 9298086853637220974644) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227529) (lf 140752723378208) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403029131) (lf 3375461) (lf 1153040264479834172) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 98961684070428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 981896874993287244) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 1044959921273897028) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 119852807454727) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 1080989262411497500) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704818709) (lf 1144034160575987796) (lf 5704818709) (lf 5704818709)) (node (lf 7852564565) (lf 1153035863212032012) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946378261) (lf 1080962875541815348) (lf 1946378261) (lf 1946378261)) (node (lf 4094009373) (lf 1080987063388209196) (lf 4094009373) (lf 4094009373)) (node (lf 1843407) (lf 1022435872064864268) (lf 1843407) (lf 1843407)) (node (lf 3162371) (lf 7305766418486741418004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3506491) (lf 8560081975002093977638) (lf 1089541)) (node (lf 3288670245) (lf 1144037459715145824) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 8855446060660679245876) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 1022413883576811558) (lf 909421) (lf 909421))) (node (node (lf 112159850864772) (lf 3408241) (lf 112159850864772) (lf 112159850864772)) (node (lf 8781505959233624260750) (lf 1035930175722176540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 8486484170782192386124) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 140754334449752) (lf 1974385) (lf 1974385))) (node (node (lf 1252013892092182534) (lf 139646432673799) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12013854871) (lf 1144009971319816236) (lf 12013854871) (lf 12013854871)) (node (lf 53332287348821) (lf 9371927891819419615318) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 7674674275065304383502) (lf 16443580601) (lf 16443580601))) (node (node (lf 12819112091) (lf 1026922978682372154) (lf 12819112091) (lf 12819112091)) (node (lf 8523341871) (lf 8264979110216524578862) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401054597152) (lf 1022401787740766228) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178765) (lf 7010609507207108591638) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3342663) (lf 1153024870511509552) (lf 1368199)) (node (lf 1400875) (lf 1144052852273938439) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 8855355991966666555450) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 1022425978875985968) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 3441021) (lf 1140973581) (lf 1140973581)) (node (lf 131953274978448) (lf 1008919572671741980) (lf 131953274978448) (lf 131953274978448)) (node (lf 101553901350691461298454544) (lf 1008919572671791182) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506789224625) (lf 5903651734897633214476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825475609) (lf 131950321729580) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 112155823800364) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388194831515674) (lf 9371972930014716657754) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072827) (lf 6936669407425293664276) (lf 2072827) (lf 2072827))) (node (node (lf 1564823) (lf 1080976069681348684) (lf 1564823) (lf 1564823)) (node (lf 4228259873) (lf 981880382318870574) (lf 4228259873) (lf 4228259873)) (node (lf 1859779) (lf 1022413882503069718) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 7010609509406131847194) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253509) (lf 3178841) (lf 1153024871048380472) (lf 1253509)) (node (lf 33538124849165) (lf 810743593928343580) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 9298140900131284402234) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 1022424880169648188) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 95666437472284) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 1026938369496236060) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906966672) (lf 9298167932724164952142) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111830139851395718072385586) (lf 7674584201973245181964) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404224881745549475850) (lf 1008901983103090734) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224218816401005428890) (lf 125351037141036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510256157) (lf 9372026978707803340900) (lf 6510256157) (lf 6510256157)) (node (lf 1720444884832141374) (lf 6936714443421567451156) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12013838499) (lf 119855827861588) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 9371954891426951331886) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1022431474957811738) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 6936804522011184791584) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 7231916400593078714404) (lf 1335429)) (node (lf 127005338443943) (lf 1080983766262743130) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 1135006070466052148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960214593576) (lf 1022418281489170468) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11476885643) (lf 3539301) (lf 1153040264614051902) (lf 11476885643)) (node (lf 105015240155303) (lf 1026919677798285340) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1080976068271833164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 1022435875957178438) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801122323) (lf 125353251864604) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 1135033558256893980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 1135030259721961556) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007269) (lf 1153002877996924942) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 1144013270459334708) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810925) (lf 1144039658134208556) (lf 68723570810925) (lf 68723570810925)) (node (lf 1794255) (lf 1022399588314824718) (lf 1794255) (lf 1794255)) (node (lf 3260675) (lf 1153035863748902932) (lf 3260675) (lf 3260675)))) (node (node (node (lf 565253) (lf 3408193) (lf 1153025969352065062) (lf 565253)) (node (lf 7046832169) (lf 1135032459349426276) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 9371972909123995729972) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 936839988602601510) (lf 909387) (lf 909387))) (node (node (lf 9961593089371192508422) (lf 3539313) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7583703087) (lf 927853678659469340) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 8412724216084984234060) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 7674485122781442850828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253527) (lf 102263507337260) (lf 1253527) (lf 1253527)) (node (lf 101167016493206) (lf 981883680853491756) (lf 101167016493206) (lf 101167016493206)) (node (lf 103971162662587912732344344) (lf 9371954913417183887446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17248755897) (lf 1153025967741452302) (lf 17248755897) (lf 17248755897))) (node (node (lf 1319063) (lf 1135009369605242938) (lf 1319063) (lf 1319063)) (node (lf 17114325179) (lf 7896125293534955274286) (lf 17114325179) (lf 17114325179)) (node (lf 17248821457) (lf 1022418280415428628) (lf 17248821457) (lf 17248821457)) (node (lf 3293453) (lf 6789122479731647971354) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3457359) (lf 7674728336952530599984) (lf 335889)) (node (lf 3020251147) (lf 102258474057756) (lf 3020251147) (lf 3020251147)) (node (lf 15638143177) (lf 981886979388637242) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 140749300326448) (lf 2056395) (lf 2056395))) (node (node (lf 2214731789) (lf 3359103) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 1135020364117164060) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353743) (lf 8043744299713359953998) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 8559982881516640485388) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805780631) (lf 139646903238700) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 1026932871938015276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305365) (lf 9372026973210245202010) (lf 6510305365) (lf 6510305365)) (node (lf 2072701) (lf 1153006176934510612) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 963883579015348302) (lf 2214830097) (lf 2214830097)) (node (lf 3825606689) (lf 1144009971320127534) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280644) (lf 1022431474689376278) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 6493992592248802672672) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384593) (lf 3342681) (lf 1153030368606601272) (lf 1384593)) (node (lf 90673421184014633310388236) (lf 95663149137948) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 9298167921729048674362) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 1022435875286089788) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674638256168252850316) (lf 98965106622492) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93089501971846011145191444) (lf 1144031961552699420) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 9372026966613175435342) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 7231916387398939181068) (lf 2007219) (lf 2007219))) (node (node (lf 12550627467) (lf 1080959577006932014) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 139646433132588) (lf 4094124077) (lf 4094124077)) (node (lf 8389304397) (lf 1022395190134030348) (lf 8389304397) (lf 8389304397)) (node (lf 1153061709118554302) (lf 7010555462912068419604) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 55528894308389) (lf 126452763508820) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 7527109350565335220276) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 1022407286104293408) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162407) (lf 7010609512704666730528) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 1153025968949411872) (lf 548869)) (node (lf 810740302977712260) (lf 139646903238740) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681115941660810297348) (lf 9297996781644673400884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1044962122311188646) (lf 1130506871300915232) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7379454317793767374980) (lf 3490139) (lf 7969849227131725791292) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 1035923578652311580) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 9372026955618059157562) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399366860) (lf 1022424880303865918) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10134659219) (lf 113258757996572) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447603) (lf 1135026961187029020) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 1135024762163740756) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7674674273965792755724) (lf 1859763) (lf 1859763))) (node (node (lf 981886983751221386) (lf 98964972666932) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860085) (lf 1135024762163740716) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101288655) (lf 1022407284762116108) (lf 15101288655) (lf 15101288655)) (node (lf 17249067233) (lf 7010591491709087449108) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1204363) (lf 3227961) (lf 1153024869706203172) (lf 1204363)) (node (lf 15503581351) (lf 1144034161046044762) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 8265123228703135580212) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257833) (lf 1022425978070679588) (lf 15638257833) (lf 15638257833))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 1153049061109858372) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 918836583665713180) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139599) (lf 8412679180088710447180) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718439) (lf 1044959922079203408) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371656237060) (lf 131950321729564) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416606375) (lf 918829986595848236) (lf 12416606375) (lf 12416606375)) (node (lf 14564384919) (lf 1135039055815114836) (lf 14564384919) (lf 14564384919)) (node (lf 8523800679) (lf 1153009475066789902) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093911069) (lf 102263507550266) (lf 4093911069) (lf 4093911069)) (node (lf 138551150198964) (lf 1144046255204073516) (lf 138551150198964) (lf 138551150198964)) (node (lf 2089167) (lf 1022424877082640398) (lf 2089167) (lf 2089167)) (node (lf 3383707) (lf 8560009908611962896406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1153022671488221232) (lf 1105927)) (node (lf 15637749927) (lf 1135033558995271782) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 7600977394952135344186) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 1022418282294476848) (lf 1958125) (lf 1958125))) (node (node (lf 13892722831) (lf 3252619) (lf 13892722831) (lf 13892722831)) (node (lf 91882494582086001678942224) (lf 1035940071326973980) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750412361) (lf 9371972922318135263308) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363561) (lf 6789068428839538032652) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677910037) (lf 8926167084) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423310975000) (lf 927843783054671916) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123709622509721) (lf 9372081014206750490710) (lf 123709622509721) (lf 123709622509721)) (node (lf 134155989614776) (lf 1153040261392826382) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12819062935) (lf 112159112200268) (lf 12819062935) (lf 12819062935)) (node (lf 17114325167) (lf 927837186387722286) (lf 17114325167) (lf 17114325167)) (node (lf 141302345441441) (lf 1022431474555158548) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260687) (lf 1153009475872096282) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869320014184452) (lf 3260753) (lf 8560226095687728234544) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 119852807585820) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 8043744288718243676218) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 1022425979412856888) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 125351037141020) (lf 1532083) (lf 1532083)) (node (lf 123709085556881) (lf 8265123242996786741326) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 7010483400919983849484) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 927837189676056622) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 981897974504865836) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389353557) (lf 8855473106447699329120) (lf 8389353557) (lf 8389353557)) (node (lf 9445872513900345131196) (lf 7010483405318030360596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15100813465) (lf 1135020364721520718) (lf 15100813465) (lf 15100813465)) (node (lf 1441184869865881632) (lf 9298122879135705120814) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 128108474179749) (lf 1130491477735243802) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244315) (lf 6936768493214165762080) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 1153030366995988512) (lf 155659)) (node (lf 1026919682362613892) (lf 1135024762768031830) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 1022431475360464928) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5033271307) (lf 3473761) (lf 1153030368875036732) (lf 5033271307)) (node (lf 34637904994319) (lf 837768490630152220) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 8412643151291691417676) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 1022425980218163268) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 117653515763717) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 1080987063388209180) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385285) (lf 1035947767908483156) (lf 5973385285) (lf 5973385285)) (node (lf 8389566565) (lf 7674701295563557027852) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214830107) (lf 1026919680013271092) (lf 2214830107) (lf 2214830107)) (node (lf 4094074925) (lf 1144034160575987756) (lf 4094074925) (lf 4094074925)) (node (lf 17114603735) (lf 1022424876948422668) (lf 17114603735) (lf 17114603735)) (node (lf 141304224686305) (lf 7674692292762348781588) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1153035864822644772) (lf 1597587)) (node (lf 3288670247) (lf 1135030260326170720) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 9371927873127721943092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 1044959919126413348) (lf 16175145161) (lf 16175145161))) (node (node (lf 918813498284261508) (lf 3506539) (lf 1153040265822011472) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 981886979388424220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182758551566) (lf 9371909871923351961676) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718383) (lf 140754334384208) (lf 17114718383) (lf 17114718383))) (node (node (lf 98966046916740) (lf 138547525812252) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416508055) (lf 981880382318559276) (lf 12416508055) (lf 12416508055)) (node (lf 14430036119) (lf 8486484176279750525014) (lf 14430036119) (lf 14430036119)) (node (lf 17248985305) (lf 6936768483318561112078) (lf 17248985305) (lf 17248985305))) (node (node (lf 4093878285) (lf 981886982408585274) (lf 4093878285) (lf 4093878285)) (node (lf 1564735) (lf 7527109347266800336942) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 1044959917650018318) (lf 6510288929) (lf 6510288929)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3162439) (lf 7674692308155511570480) (lf 581639)) (node (lf 12416589993) (lf 1144046255673950320) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 8265060181606887161914) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 855780692867924016) (lf 1941675) (lf 1941675))) (node (node (lf 13892968591) (lf 3375485) (lf 13892968591) (lf 13892968591)) (node (lf 1080961229026295952) (lf 113255335444508) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192781) (lf 9372081008709192351820) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 8559955859918876213260) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214797333) (lf 123154228576300) (lf 2214797333) (lf 2214797333)) (node (lf 1515689) (lf 1026922976333217836) (lf 1515689) (lf 1515689)) (node (lf 15101272217) (lf 9298167939321234718810) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 5903651739295679725588) (lf 1040507) (lf 1040507))) (node (node (lf 1564827) (lf 1008918475643289676) (lf 1564827) (lf 1564827)) (node (lf 4228358177) (lf 9298086850338686091310) (lf 4228358177) (lf 4228358177)) (node (lf 843875) (lf 140754333892628) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 1153018271965249562) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384583) (lf 3424599) (lf 7231970454783723536440) (lf 1384583)) (node (lf 837765199679471754) (lf 131948911886364) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980291) (lf 8265123232001670463546) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 1044959920468590648) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 8925839388) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 139646433132572) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 8412724217184495861838) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974899) (lf 1153009474932572172) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 981880385204600878) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 117653516222508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389353501) (lf 9372026976508780085344) (lf 8389353501) (lf 8389353501)) (node (lf 2089087) (lf 8560009907512451268628) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 117656670355540) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 9371927869829187059758) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1130506870898262042) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244321) (lf 7969786161343779700768) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 1153040262600785952) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1026940570734198874) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 963869282075836468) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 140754333990944) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476770955) (lf 3391845) (lf 1153049060572987452) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 963869282075574300) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 1008918473160163404) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 140752723673156) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 119855827861532) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 1135032458745249820) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974708232082422267924) (lf 1026943867054456916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852564533) (lf 1153049057351761932) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 1135006071070359604) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107757) (lf 1135030259721961516) (lf 8389107757) (lf 8389107757)) (node (lf 2089185) (lf 1044959917515800588) (lf 2089185) (lf 2089185)) (node (lf 3187075) (lf 7674701299961603538964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106501) (lf 3522875) (lf 1153018272770555942) (lf 106501)) (node (lf 3825541157) (lf 1035953267547095140) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 9298167918430513791028) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 1022418281623388198) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1080966172666970140) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 8855419052257054507084) (lf 16040730831) (lf 16040730831)) (node (lf 62129722695761) (lf 140753059471464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777027746147745798) (lf 139647037456412) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 837768490630152236) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348809) (lf 8486511197877514797142) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443449529) (lf 1153022669206519822) (lf 16443449529) (lf 16443449529))) (node (node (lf 1319067) (lf 1035930177937129530) (lf 1319067) (lf 1319067)) (node (lf 69823216705583) (lf 8855274920576303972398) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272273) (lf 1022405086275698708) (lf 15101272273) (lf 15101272273)) (node (lf 3195149) (lf 1153024868766679062) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3457357) (lf 7674701315354766327856) (lf 1630343)) (node (lf 3154485291) (lf 1144052852877934716) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 8265069188806141919290) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 1022431476434206768) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 3473789) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 1026933971449659420) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 1080977167783460942) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419117745) (lf 6493947545257412608012) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972959257) (lf 131948911886343) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 963882476215304236) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 9298194960918998990938) (lf 14698569883) (lf 14698569883)) (node (lf 2089211) (lf 7010456383720266088468) (lf 2089211) (lf 2089211))) (node (node (lf 1564815) (lf 1135019265209892940) (lf 1564815) (lf 1564815)) (node (lf 4094107697) (lf 1008901980485746734) (lf 4094107697) (lf 4094107697)) (node (lf 1859747) (lf 1022420479572934678) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 7674692296060883664922) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384581) (lf 3211609) (lf 7674701319752812838968) (lf 1384581)) (node (lf 59926403915789) (lf 837765192095219740) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 9371927876426256826426) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 1022425979681292348) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 95660598853639) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286613) (lf 1035945568885194780) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906933904) (lf 9371954909019137376334) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056437) (lf 1153011673955860492) (lf 2056437) (lf 2056437))) (node (node (lf 10404368996933625331722) (lf 1026916381478387758) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9224227823600260169882) (lf 126450682986540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402701) (lf 9372081021903331885156) (lf 8389402701) (lf 8389402701)) (node (lf 1720444884832075838) (lf 1153011674492731412) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12013887651) (lf 123154228576340) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 9298239972726016966702) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1022435873004388378) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 7674674284960909033504) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 8560081973902582349860) (lf 1597573)) (node (lf 15503532199) (lf 1135026961187028997) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 1144013269855010868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 1022420480512458788) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624369291) (lf 3359079) (lf 1153049060707205182) (lf 13624369291)) (node (lf 97318524477583) (lf 1035926877187244060) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697804) (lf 1135019264605585484) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175194343) (lf 1044959921408114758) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 125353386082332) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 1144040757645852700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 1144037459110920276) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007221) (lf 7305586271203111387150) (lf 2007221) (lf 2007221))) (node (node (lf 33537319477269) (lf 918836587491065914) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810909) (lf 1080990361923141676) (lf 68723570810909) (lf 68723570810909)) (node (lf 2089179) (lf 1022405085873045518) (lf 2089179) (lf 2089179)) (node (lf 3326211) (lf 1153049057888632852) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155205) (lf 3473729) (lf 6936804530807277813808) (lf 1155205)) (node (lf 7046897705) (lf 1144039658604183652) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 9298194940028278063156) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 1022431475763118118) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 3391859) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288702993) (lf 112155823800348) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 8486511192379956658252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225344864161882050265136) (lf 1152999579327774732) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1237139) (lf 102263641554988) (lf 1237139) (lf 1237139)) (node (lf 104465954029718) (lf 1008905279020367916) (lf 104465954029718) (lf 104465954029718)) (node (lf 12691760790363645214744) (lf 8486529212276024311894) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 15638143161) (lf 7674728318260832927758) (lf 15638143161) (lf 15638143161))) (node (node (lf 12819112079) (lf 1135009369739460666) (lf 12819112079) (lf 12819112079)) (node (lf 12819325103) (lf 8043699246124900122670) (lf 12819325103) (lf 12819325103)) (node (lf 15101206689) (lf 1022420479438716948) (lf 15101206689) (lf 15101206689)) (node (lf 3326221) (lf 6936696432321592819738) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598033) (lf 3490127) (lf 1153029268558086192) (lf 598033)) (node (lf 3959808043) (lf 112155286667292) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 1008908577555513402) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 140752723509296) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 1144027563506122780) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573265) (lf 8412679181188222074958) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464107209818288) (lf 1153006176397639692) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12416393367) (lf 810743599364210734) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 1080976068271767596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305357) (lf 9372081016405773746266) (lf 6510305357) (lf 6510305357)) (node (lf 14020088513050675347516) (lf 6051252713483388846100) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509830173) (lf 981897977390645326) (lf 6509830173) (lf 6509830173)) (node (lf 1441185969646010416) (lf 8043744282121173909550) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076773038304280612) (lf 1044959918186889238) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 6789140497428692369440) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646737) (lf 3359067) (lf 8560226100085774745656) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 963865983540641820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448843) (lf 9371954898024021098554) (lf 5436448843) (lf 5436448843)) (node (lf 16175177933) (lf 1044959920737026108) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 102263641554972) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 1008926169741606940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 9372081009808703979598) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 7674638245168773726220) (lf 2056419) (lf 2056419))) (node (node (lf 14698111115) (lf 1135002772535476270) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 981902372551442476) (lf 4094124061) (lf 4094124061)) (node (lf 5704884253) (lf 1022398488668962828) (lf 5704884253) (lf 5704884253)) (node (lf 17249067261) (lf 7231916391796985692180) (lf 17249067261) (lf 17249067261))) (node (node (lf 55528894341157) (lf 131950321729620) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 8043618184630142189620) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1022408385615937568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211559) (lf 7674692299359418548256) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3440941) (lf 7674728328156437577760) (lf 90119)) (node (lf 1026913085091496068) (lf 981902372551442437) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943860034904068) (lf 918833285667848244) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1071983720075411622) (lf 1022421579755667488) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1138699) (lf 3539291) (lf 1153025970828460092) (lf 1138699)) (node (lf 26941189349391) (lf 1080959575597105180) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436448781) (lf 9372080998813587701818) (lf 5436448781) (lf 5436448781)) (node (lf 1957999) (lf 936853182742134846) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 8926167068) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 1144034160575987740) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 1144031961552699476) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7010609501709550452748) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 98961684070407) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064438813) (lf 1008926169741606956) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114603739) (lf 1022408384273760268) (lf 17114603739) (lf 17114603739)) (node (lf 141304358904033) (lf 7674674278363839266836) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1335435) (lf 3277113) (lf 1153025969217847332) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1026943869269082208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 8412697181293080428596) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145189) (lf 936838889090973732) (lf 16175145189) (lf 16175145189))) (node (node (lf 81000833945388945089052676) (lf 3359083) (lf 8560226107782356140102) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 927843783054671900) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 8486466156383682871372) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 140751447810128) (lf 16040911055) (lf 16040911055))) (node (node (lf 810731505810817156) (lf 131950455947292) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416606359) (lf 927837185984806956) (lf 12416606359) (lf 12416606359)) (node (lf 119311441649815) (lf 1144046255204073556) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 1153011674090078222) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537050976269) (lf 102260219002887) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198964) (lf 1144052852273938476) (lf 138551150198964) (lf 138551150198964)) (node (lf 1144037465285902542) (lf 1022425976594284558) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3178761) (lf 1153009475603660822) (lf 3178761) (lf 3178761)))) (node (node (node (lf 122887) (lf 3227973) (lf 7010609521500759752752) (lf 122887)) (node (lf 11879653541) (lf 1144040757645852679) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 918836584202731578) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 846773493613166640) (lf 1941731) (lf 1941731))) (node (node (lf 113811198713999) (lf 3449251) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030849681) (lf 1080976068271767580) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843434569) (lf 9371981929517390020684) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363537) (lf 6936642381429482881036) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214797335) (lf 5637505031) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 102260219002924) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 8412724223781565628506) (lf 14564384969) (lf 14564384969)) (node (lf 140753059381432) (lf 1153049057485979662) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1269911) (lf 112155823800327) (lf 1269911) (lf 1269911)) (node (lf 2089151) (lf 8043708253324154880046) (lf 2089151) (lf 2089151)) (node (lf 141302345375905) (lf 1022435872601735188) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326223) (lf 6789194537325686030362) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1106053) (lf 3342673) (lf 1153035865627951152) (lf 1106053)) (node (lf 11745452171) (lf 123151745122332) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 8265105217603160948794) (lf 5302214667) (lf 5302214667)) (node (lf 8389533805) (lf 936849884207251512) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 1466531) (lf 126450682986524) (lf 1466531) (lf 1466531)) (node (lf 132505178579089) (lf 8855419053356566134862) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 7231844329804901122060) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 95666437783598) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 1008919572671741996) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107602973) (lf 9298194964217533874272) (lf 6107602973) (lf 6107602973)) (node (lf 1153060609606975676) (lf 7231844334202947633172) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15100813457) (lf 1135020364855738446) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 8265123225404600696878) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 1022413882771505178) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277083) (lf 7231916398394055458848) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3408175) (lf 7969930276531855818784) (lf 548875)) (node (lf 1368103) (lf 1135024762902249558) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 8412634130898297126964) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498665) (lf 1022435873407041568) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812062219) (lf 3490145) (lf 7969930291925018607676) (lf 1812062219)) (node (lf 34637770711055) (lf 918833285130780700) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 9371873843126332932172) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 1022431477776384068) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 117653515763719) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 1135030259721961500) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385237) (lf 1080983764853276756) (lf 5973385237) (lf 5973385237)) (node (lf 8389566549) (lf 1153025967607234572) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944730714125) (lf 1026919677798285319) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 1026943867054456876) (lf 4094074909) (lf 4094074909)) (node (lf 1843415) (lf 1022425976460066828) (lf 1843415) (lf 1843415)) (node (lf 17248952545) (lf 7969840197942238478356) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597603) (lf 3440955) (lf 6789194543922755797030) (lf 1597603)) (node (lf 3825541159) (lf 1135030260460388448) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 8412724202890844700724) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145129) (lf 140752723410980) (lf 16175145129) (lf 16175145129))) (node (node (lf 918813498284261508) (lf 3285391) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 1008908577555300380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920480632667160590) (lf 8265123241897275113548) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 1044959922616074328) (lf 16040714415) (lf 16040714415))) (node (node (lf 98966248267908) (lf 139646432673797) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819259559) (lf 1008901980485435436) (lf 12819259559) (lf 12819259559)) (node (lf 972895731106496662) (lf 8855419057754612645974) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17248985273) (lf 7674638246268285353998) (lf 17248985273) (lf 17248985273))) (node (node (lf 10805797015) (lf 1008908580172857402) (lf 10805797015) (lf 10805797015)) (node (lf 4228341807) (lf 837765193840148526) (lf 4228341807) (lf 4228341807)) (node (lf 6510223393) (lf 140752723230734) (lf 6510223393) (lf 6510223393)) (node (lf 3293449) (lf 7674674279463350894614) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1171591) (lf 3260743) (lf 7969840213335401267248) (lf 1171591)) (node (lf 15637815465) (lf 1144052852273938437) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 8412634134196832010298) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 1022421580829409328) (lf 1958115) (lf 1958115))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131953275027600) (lf 963883575726948380) (lf 131953275027600) (lf 131953275027600)) (node (lf 62127843418129) (lf 963883575726997582) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419314385) (lf 1153002877862707212) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825410069) (lf 125353251864620) (lf 3825410069) (lf 3825410069)) (node (lf 1515673) (lf 1080966172666970156) (lf 1515673) (lf 1515673)) (node (lf 1008925627905540248) (lf 9371954915616207143002) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 6493947549655459119124) (lf 1007707) (lf 1007707))) (node (node (lf 12819030159) (lf 1026932874152804428) (lf 12819030159) (lf 12819030159)) (node (lf 4228325425) (lf 9371873826633658515502) (lf 4228325425) (lf 4228325425)) (node (lf 1876195) (lf 1022401787874983958) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 6936804518712649908250) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646727) (lf 3473751) (lf 7674692312553558081592) (lf 1646727)) (node (lf 24741897609229) (lf 138546786959388) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 8412697184591615311930) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 140752723574840) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 9060057116) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 981902372551442460) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 8486511193479468286030) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 6493992581253686394892) (lf 811059) (lf 811059))) (node (node (lf 32437539397651) (lf 981880385338818606) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029082) (lf 119852807913516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510256205) (lf 9372081019704308629600) (lf 6510256205) (lf 6510256205)) (node (lf 1720444884832141422) (lf 1153009475469443092) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11208532131) (lf 117653516222471) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8855446057362144362542) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1022424877887946778) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 8560081971703559094304) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 6789194542823244169252) (lf 1138821)) (node (lf 10847144907794660253702) (lf 1026940570868416602) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 47834057990211) (lf 981883680853753908) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282160193960349040680) (lf 1022408385884373028) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624254603) (lf 3424613) (lf 1153029269497610302) (lf 13624254603)) (node (lf 97318524510375) (lf 981883680853491740) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062963875027697860) (lf 1026932871938080844) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735119) (lf 140754334285892) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 123154228576284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 1144039658134208540) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1035951066443415636) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 5903624714399380570126) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946378253) (lf 1135006071204577332) (lf 1946378253) (lf 1946378253)) (node (lf 8389107741) (lf 1144037459110920236) (lf 8389107741) (lf 8389107741)) (node (lf 14698602703) (lf 140752723214348) (lf 14698602703) (lf 14698602703)) (node (lf 3195139) (lf 1153025968144105492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3350935) (lf 8560118003799113007142) (lf 172037)) (node (lf 7046766629) (lf 1035953267681312868) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 9371954894725486215220) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 1130506871703568422) (lf 892971) (lf 892971))) (node (node (lf 43433863553039) (lf 3457393) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719405) (lf 1135009369000722460) (lf 3288719405) (lf 3288719405)) (node (lf 14027448463) (lf 9298140910026889052236) (lf 14027448463) (lf 14027448463)) (node (lf 62129454063665) (lf 140754334580840) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1252047976952643590) (lf 95666437472300) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 104465954128038) (lf 918833285130780716) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332287348761) (lf 8855446079352376918102) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248887001) (lf 1153024868229808142) (lf 17248887001) (lf 17248887001))) (node (node (lf 10805764239) (lf 1080966174076698682) (lf 10805764239) (lf 10805764239)) (node (lf 12819325103) (lf 9297996778346138517550) (lf 12819325103) (lf 12819325103)) (node (lf 17248821465) (lf 1022407285298987028) (lf 17248821465) (lf 17248821465)) (node (lf 3244301) (lf 1153035863883120662) (lf 3244301) (lf 3244301)))) (node (node (node (lf 139271) (lf 3408207) (lf 7969849220534656024624) (lf 139271)) (node (lf 3020251171) (lf 95660598984732) (lf 3020251171) (lf 3020251171)) (node (lf 14564335817) (lf 8855364999165921312826) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 1022435874480783408) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 3506557) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 1035941170838618140) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 1135020364117213262) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445818464107210014928) (lf 6936669403027247153164) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5973155865) (lf 138547391594540) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 981896874993221676) (lf 34638710399003) (lf 34638710399003)) (node (lf 14698504347) (lf 9371981937213971415130) (lf 14698504347) (lf 14698504347)) (node (lf 2056411) (lf 7674539170375017906196) (lf 2056411) (lf 2056411))) (node (node (lf 855771900466610318) (lf 1144026464464650316) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4094107681) (lf 1080959575597416494) (lf 4094107681) (lf 4094107681)) (node (lf 1876069) (lf 1022424877619511318) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 1153024869035114522) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646725) (lf 3227993) (lf 1153025970560024632) (lf 1646725)) (node (lf 90671650296583557193433100) (lf 918829986595848220) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698504387) (lf 8486511182484352008250) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 1130512370738184252) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 95666571690012) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 1080981565829988380) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 9371972923417646891086) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007267) (lf 7674593209172499939340) (lf 2007267) (lf 2007267))) (node (node (lf 12550627475) (lf 1035923580733145134) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 131948912214060) (lf 1548349) (lf 1548349)) (node (lf 6510190621) (lf 9372081023002843512934) (lf 6510190621) (lf 6510190621)) (node (lf 14093884496544902529086) (lf 6789194534027151147028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 125353251864660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 9372026949020989390894) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1044959918455324698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260709) (lf 8560118000500578123808) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 1153018272636338212) (lf 1138823)) (node (lf 11745419427) (lf 1135026961791287386) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 8043744285419708792884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 1130506871569350692) (lf 15638257893) (lf 15638257893))) (node (node (lf 7453250302387237781643) (lf 3424615) (lf 7674737355146901635140) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 1080962874132037660) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062962225558880396) (lf 1144026463994544204) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114734831) (lf 140752723689542) (lf 17114734831) (lf 17114734831))) (node (node (lf 83417800140907063963435012) (lf 126452763508764) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 1135039055815114780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 1144039658134208596) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 1153003977508569102) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214830101) (lf 918836587625283642) (lf 2214830101) (lf 2214830101)) (node (lf 68723570745373) (lf 1135033558256893996) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114521807) (lf 1022407284896333838) (lf 17114521807) (lf 17114521807)) (node (lf 3416479) (lf 6493974572352735019030) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1220741) (lf 3522881) (lf 7010591507102250238000) (lf 1220741)) (node (lf 11342766245) (lf 1144039658738401380) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 9298239976024551850036) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 1044959919260631078) (lf 811051) (lf 811051))) (node (node (lf 9961593105863934074886) (lf 3424627) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 7583703085) (lf 963882476215304220) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 5682263784414951669772) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429642899) (lf 112159112134700) (lf 14429642899) (lf 14429642899)) (node (lf 104465551376534) (lf 1135006070465789996) (lf 104465551376534) (lf 104465551376534)) (node (lf 12691792317210438467608) (lf 9371972927815693402198) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140753864818904) (lf 1153029266276384782) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1319055) (lf 1144016568860000314) (lf 1319055) (lf 1319055)) (node (lf 140200551866543) (lf 8265060175009817395246) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248821409) (lf 1022424877485293588) (lf 17248821409) (lf 17248821409)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335897) (lf 3178833) (lf 7674737344151785357360) (lf 335897)) (node (lf 3959775267) (lf 113254932512796) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 1035930175722389562) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 140754334122032) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 1482931) (lf 117653516222492) (lf 1482931) (lf 1482931)) (node (lf 132505178595473) (lf 8486466157483194499150) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464106941382832) (lf 6493974566855176880140) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14563877015) (lf 810743599498428462) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 1135019264605519916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402715) (lf 8855464099248444571744) (lf 8389402715) (lf 8389402715)) (node (lf 141304224719037) (lf 6493974571253223391252) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6509830169) (lf 1008919575154917454) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969646010400) (lf 8265105211006091182126) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076771388835266596) (lf 140752723296278) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326231) (lf 6936714450018637217824) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384601) (lf 3391835) (lf 1153035866164822072) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 981880382318559260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 9298185936127558189114) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484325) (lf 1130531062436134972) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 112155286536199) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1026940568519524380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 981902372551442516) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 8560081960708442816524) (lf 2056403) (lf 2056403))) (node (node (lf 14698373275) (lf 1144009971790233646) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 1008923970718318636) (lf 8389107771) (lf 8389107771)) (node (lf 8389304349) (lf 1022399588180606988) (lf 8389304349) (lf 8389304349)) (node (lf 141304359002353) (lf 7674638249566820237332) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88253503491431971867082756) (lf 138547391594580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 8264979113515059462196) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984270166999238) (lf 1022413883174158368) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3227943) (lf 7969840204539308245024) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 8560172043696106668064) (lf 155655)) (node (lf 8412526037914533249156) (lf 981902372551442439) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 7896125296833490157620) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 1022424878290599968) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3318163) (lf 7969876248729490063420) (lf 1006739467)) (node (lf 34637904994343) (lf 1135002771930857500) (lf 34637904994343) (lf 34637904994343)) (node (lf 5167947789) (lf 927853679062138956) (lf 5167947789) (lf 5167947789)) (node (lf 7584211047) (lf 1044959920871243838) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 5637373959) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 1026943867054456860) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 1008926169741606996) (lf 14698569875) (lf 14698569875)) (node (lf 1126034062429536434) (lf 7674692288364302270476) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 18143888236557) (lf 981883683739484212) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860077) (lf 1080983764853276716) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843419) (lf 1022413881831981068) (lf 1843419) (lf 1843419)) (node (lf 17249050865) (lf 7010609506107596963860) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3309881) (lf 7674728330355460833316) (lf 1597579)) (node (lf 1384489) (lf 1080987064797626464) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 8855419039062914973748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241481) (lf 1022431475628900388) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017453136398098436) (lf 3391851) (lf 1153035867104346182) (lf 81000834017453136398098436)) (node (lf 7010555477762724118670) (lf 102260219002908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920481182758551622) (lf 8855401037858544992332) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911023) (lf 140752723771472) (lf 16040911023) (lf 16040911023))) (node (node (lf 83572884127876) (lf 138547391594524) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819308711) (lf 95663149137964) (lf 12819308711) (lf 12819308711)) (node (lf 14430134471) (lf 1144052852273938516) (lf 14430134471) (lf 14430134471)) (node (lf 7986798679) (lf 7674593210272011567118) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946329101) (lf 102263641767994) (lf 1946329101) (lf 1946329101)) (node (lf 16912982202) (lf 8043591159733843034158) (lf 16912982202) (lf 16912982202)) (node (lf 1843297) (lf 936826794463068174) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 6936768487716607623190) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3260741) (lf 7231970450385677025328) (lf 188423)) (node (lf 12416524453) (lf 1144040758250029158) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 7896125300132025040954) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 1022420481317765168) (lf 2056429) (lf 2056429))) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 97318457376912) (lf 1135019264605519900) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192783) (lf 9298239989218691383372) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 7010429357724455305228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410071) (lf 117656670355500) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 981886979388424236) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 8486511200076538052698) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 5903633724897170210836) (lf 2056315) (lf 2056315))) (node (node (lf 12819062927) (lf 963882479369502796) (lf 12819062927) (lf 12819062927)) (node (lf 4228358201) (lf 8265069182209072152622) (lf 4228358201) (lf 4228358201)) (node (lf 1153045214162190496) (lf 1044959918052671508) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178773) (lf 6936768489915630878746) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187975) (lf 3424597) (lf 1153040263674527792) (lf 1187975)) (node (lf 12550758563) (lf 125351036813340) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 8855401027962940342330) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 1022431476971077688) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 95666437472263) (lf 10805715087) (lf 10805715087)) (node (lf 1466515) (lf 131948912214044) (lf 1466515) (lf 1466515)) (node (lf 132506252353737) (lf 9298140911126400680014) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 7674566187574735667212) (lf 974947) (lf 974947))) (node (node (lf 14563942553) (lf 963865986695086126) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648923) (lf 1080977167783411756) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389353549) (lf 9371981940512506298464) (lf 8389353549) (lf 8389353549)) (node (lf 1153060609606910140) (lf 7305631310497920057364) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 123156108083344) (lf 1144027563976278094) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 8855419035764380090414) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1022418280818081818) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 7305703374689027883040) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 8560226086891635212320) (lf 286739)) (node (lf 10846892702916925472774) (lf 1008926172224684122) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026932878448541828) (lf 8043708256622689763380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243881) (lf 1044959918857977888) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722763) (lf 3514795) (lf 1153035866433257532) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 927840484519739420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 963882476215369804) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1022435875822960708) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 117656804573212) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1144037459110920220) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 1135026961187029076) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 1153029266142167052) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025429) (lf 1035926879268028468) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107765) (lf 1035951066443415596) (lf 8389107765) (lf 8389107765)) (node (lf 17114603727) (lf 1022431474018287628) (lf 17114603727) (lf 17114603727)) (node (lf 1157564759124345056) (lf 1153024868632461332) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 6936768496512700645414) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1144037459580928096) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 8486511179185817124916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855486620552901755048) (lf 140754334023716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112159649513604) (lf 3375473) (lf 112159649513604) (lf 112159649513604)) (node (lf 8781505959783715618958) (lf 1026922976333217820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448519) (lf 8412697194487219961932) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762097385646) (lf 140752723837016) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1237015) (lf 139646903238684) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 1135002771930857516) (lf 12819259543) (lf 12819259543)) (node (lf 1777753) (lf 9298140915524447191126) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 1153018271159943182) (lf 16443580633) (lf 16443580633))) (node (node (lf 10805797007) (lf 1026922978548154426) (lf 10805797007) (lf 10805797007)) (node (lf 8523341883) (lf 8043618181331607306286) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 140754333843470) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 1153022669743390742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3293511) (lf 8560136023695180660784) (lf 1237127)) (node (lf 15637881001) (lf 1144052852743716988) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 8486421110491804434490) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 1022424879364341808) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 1080961229026295952) (lf 981897974504865820) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553310987325458780586000) (lf 981897974504915022) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419314353) (lf 6493929530858903093260) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5972893717) (lf 126452763508780) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 1135009369000722476) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 9298185953719744233562) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 6789095454835348815892) (lf 1007675) (lf 1007675))) (node (node (lf 1237135) (lf 1035940073407561804) (lf 1237135) (lf 1237135)) (node (lf 4228325409) (lf 963865983540953134) (lf 4228325409) (lf 4228325409)) (node (lf 1892579) (lf 1022405086409916438) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 7674674281662374150170) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187973) (lf 3490135) (lf 7969840217733447778360) (lf 1187973)) (node (lf 26941055082509) (lf 139646432804892) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 8855419042361449857082) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 140754334187576) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 95660598853637) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579221) (lf 1008923970718318620) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855378520966094717072) (lf 8855446074954330406990) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 679987) (lf 6936714439023520940044) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 1008901982968873006) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 123151745450028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402709) (lf 9371981942711529554020) (lf 8389402709) (lf 8389402709)) (node (lf 14093884496544902529086) (lf 6493992585651732906004) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 119855693643860) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 9298167915131978907694) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1022425977399590938) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 1153018272367902752) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 6936768495413189017636) (lf 1204357)) (node (lf 11745435815) (lf 1035947769988956250) (lf 11745435815) (lf 11745435815)) (node (lf 56630687948871) (lf 1008905279020630068) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960348811304) (lf 1022413883442593828) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403045515) (lf 3457381) (lf 1153035866567475262) (lf 10403045515)) (node (lf 97318524510351) (lf 1008905279020367900) (lf 97318524510351) (lf 97318524510351)) (node (lf 936861435992506508) (lf 1035940071327039564) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735087) (lf 1022431477910601798) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 123154362794012) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 1080990361923141660) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 1080987063388209236) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 7010429358823966933006) (lf 2072821) (lf 2072821))) (node (node (lf 4093878299) (lf 1144013270325116980) (lf 4093878299) (lf 4093878299)) (node (lf 33538661785629) (lf 1135032458745249836) (lf 33538661785629) (lf 33538661785629)) (node (lf 1794263) (lf 140754333827084) (lf 1794263) (lf 1794263)) (node (lf 3227907) (lf 7674728321559367811092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 303109) (lf 3375425) (lf 1153024869840420902) (lf 303109)) (node (lf 3825606697) (lf 1080989263820882020) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 9298185932829023305780) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 1022424878693253158) (lf 909411) (lf 909411))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 1144016568389681180) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893198023) (lf 9371927886321861476428) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992464) (lf 6493893502061884063756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893331) (lf 98964972404780) (lf 10268893331) (lf 10268893331)) (node (lf 104465954128022) (lf 98961684070444) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287332425) (lf 9298167937122211463254) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248886969) (lf 7674701296663068655630) (lf 17248886969) (lf 17248886969))) (node (node (lf 12819112087) (lf 1080966174210916410) (lf 12819112087) (lf 12819112087)) (node (lf 1564859) (lf 918829987132964910) (lf 1564859) (lf 1564859)) (node (lf 15101272225) (lf 1022413882368851988) (lf 15101272225) (lf 15101272225)) (node (lf 3260685) (lf 6493974574551758274586) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204817) (lf 3440975) (lf 1153025970023153712) (lf 204817)) (node (lf 3959791659) (lf 98959536521244) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 963872580610719802) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 1044959919931719728) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 3539325) (lf 5435957263) (lf 5435957263)) (node (lf 3557187603) (lf 1080977167783411740) (lf 3557187603) (lf 3557187603)) (node (lf 132505178595533) (lf 1144027563506171982) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107210014896) (lf 7674539165976971395084) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268893333) (lf 138547525812268) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 1008918473160097836) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 9298239996915272777818) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056379) (lf 8559982885914686996500) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 113258623828046) (lf 1318945) (lf 1318945)) (node (lf 4094042145) (lf 1135002771931168814) (lf 4094042145) (lf 4094042145)) (node (lf 57731139018789) (lf 1022425977131155478) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 1153025968546758682) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253521) (lf 3277145) (lf 7674737348549831868472) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 927837185984806940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 8855446063959214129210) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 1022431477239513148) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 98964972404764) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 1135024762163740700) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 9298194954321929224270) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 6936768482219049484300) (lf 2007251) (lf 2007251))) (node (node (lf 14698111123) (lf 1035923580867362862) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 138546787287084) (lf 4094124085) (lf 4094124085)) (node (lf 8389402653) (lf 9372081028500401651824) (lf 8389402653) (lf 8389402653)) (node (lf 17249067199) (lf 6936768486617095995412) (lf 17249067199) (lf 17249067199))) (node (node (lf 1351717) (lf 125351037140999) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 9372080992216517935150) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 140752723329050) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309861) (lf 1153022670414479392) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 8560118002699601379364) (lf 1204359)) (node (lf 127005338427555) (lf 1135026961187028999) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023060679) (lf 8412679166894570913844) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145191) (lf 1022421580024102948) (lf 16175145191) (lf 16175145191))) (node (node (lf 1155085) (lf 3457383) (lf 8560226106682844512324) (lf 1155085)) (node (lf 105015240155279) (lf 1135006070465789980) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027648652) (lf 8043744298613848326220) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194319) (lf 140754334302278) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980732527781374738436) (lf 126450682527751) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 1144046255204073500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 1080990361923141716) (lf 14564384979) (lf 14564384979)) (node (lf 16980549813) (lf 6493974567954688507918) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477261) (lf 927843786880041018) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021045) (lf 1144040757645852716) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761487) (lf 1022408384407977998) (lf 1761487) (lf 1761487)) (node (lf 3514795) (lf 6789122477532624715798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3547567) (lf 7674674293757002055728) (lf 1351813)) (node (lf 11879653543) (lf 1080990363332509798) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 9372026952319524274228) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 140752723427366) (lf 614443) (lf 614443))) (node (node (lf 9961593105863866925062) (lf 3473779) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7583703081) (lf 981896874993221660) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412365) (lf 9298167931624653324364) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488242360368) (lf 5903624713299868942348) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1761431) (lf 113258623778860) (lf 1761431) (lf 1761431)) (node (lf 1515577) (lf 1144013269854748716) (lf 1515577) (lf 1515577)) (node (lf 12691792317210304249880) (lf 9298194958719975735382) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140753864818872) (lf 1153030365788028942) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1564833) (lf 927853682350473292) (lf 1564833) (lf 1564833)) (node (lf 17114325179) (lf 8855355985369596788782) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441489) (lf 1022425976996937748) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211535) (lf 7674566195271317061658) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598041) (lf 3211601) (lf 1153030368069730352) (lf 598041)) (node (lf 3959775243) (lf 5637505052) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 1135009369000935482) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 1022420481854636088) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288604689) (lf 3441023) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 119852807913500) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 8855401038958056620110) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818463007429755056) (lf 6789122472035066576908) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805780629) (lf 837765197128482862) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 1144026463994478636) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510305309) (lf 9298185957018279116896) (lf 6510305309) (lf 6510305309)) (node (lf 141304224653501) (lf 6789122476433113088020) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509830161) (lf 1026933973664432206) (lf 6509830161) (lf 6509830161)) (node (lf 1441185969645944864) (lf 8486466139891008454702) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 134705812644037) (lf 140754333909014) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162395) (lf 1153011675298037792) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646745) (lf 3440987) (lf 1153040264211398712) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 1008901980485435420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 9298194943326812946490) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 140752723607612) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 112159246352412) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 1035947767908483100) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 1008923970718318676) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 1153018271025725452) (lf 2056371) (lf 2056371))) (node (node (lf 120409073868947) (lf 837768495663366196) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064504365) (lf 1035945568885194796) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389238813) (lf 1022401787203895308) (lf 8389238813) (lf 8389238813)) (node (lf 141304359002337) (lf 7969786154746709934100) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88255274414891845003001860) (lf 138547525812308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 8412553066105004310580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071984270166999206) (lf 1022418281220735008) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3309863) (lf 1153024869437767712) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p35747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x359434787231cea05741d7877511c222dc44f91c10be939d663c8a2d075e020c1628bef17261c8c347852f226a1dd410688df118a0ce4435812f1cea460c69b4e7d92ae1cec368862d23a61bfc4d98e7c9d6b474c4ab86d10c5a39f67178eab0b5a384a73ac5470a9a38d609f83389c5f059c5ffc0f301052d2e37f83ab066926ce02780510671255e49d91d30df6193c37986d70daa1cfc8e7824b01ee26cc5a58083220a014c2ff8957148526ce4d98b4b807e010475a8e2f0bae3a52523c387070624da4d9c0f70de61cfc12582b3239e020c882864f0df617fc029870b0cd61bcc39f833f0ea61d1c3ab89571366291c1be83af07b622343ad49579d6a39042f88e9e9277474c37d864f0de646dc5ff8b4b0c4a1b5c36a85e50e7e092c07b8041010644144ab87571d020e4c1be893a92af193c37d85ff00a61d5c52189bb1c6a0de44ab4e359cfa38d42f88e74a3a7193c379862b0daa474622a873c98fb03d40414b4ba36e1d5c63e8e8107260df45a54c7da36e1d5c63e8b97186f0de47404bffa36e1d5c37991cf1d022ffc3a08e6f02ce0f547094bff8c4a0d445ff8c7d06ee30da5ffc3510c4a0e3c1be8bfea39f1bcc39e81690e7d47362d68eaa942b28545098082a39714fc3d5c0630f5621da8e4c7a9118621828e3c04d05611fce46187f2a38b28ec51e8082a38703ac04151c1841a0ce28dfd0bd07b546f647091a5231d46ee0b48082a373135c2d251b78eae0e9a8dac257070e0d728d9c14702aa146a8d8c35d236215421dec7530d560ef28d8c833107e22128d7c7530d461de28d0c74d234146b6462886aa357223c42d515f8d121c948af51a982d2092c07b8082a34f20fc41951a5916e227a899c641226620ba8d1c2b5052146861d78772a33f2364414876f8e961dbc3758358a33b43b4465519b8d720acc154519981ee13d48cbc08105a146563349146a26f172c89b51938e461a3c3b651918caa1c042ab518f882e17ca8c6c6090d713d4e0c5819d1ea5462e46d8836a313135c25d5187872642ce15a83de88eb1d5c858837121660ba417584748fbf231c3ef51858f56018a858c7570cba099c13490b090470d0c3f588c31045209e4438826a30713f428d47a38f462002466c6890ed922a645486408f3b1e74466518189821af28bfc2e3227d45f60b582cca2f71e8c465875aa2f3098c32f5177a2ba197a43dc8db10f545d63a58772a2e7109485751718d2a1dca446c8cd119e20e23cfc79f111943363ab90cca2df09a40bc916d876e454a1b6c5310a350b363ab82e3076e0db2164c2cd00f20b228b5c13f067911c62398471005d45a640891678e961c8c347876e8bef172c2fb51658efa1de21dec3bd0ef1458e1e18778a2c3173c2e98224a2bf430c3b648a58f46229432048838c82232c46d88a490fb1e7c4414477919e21f223ac47708ea00ba898c75705c644c28aec46f08d600ba278c4f110f9456e04d83f3022600ba8acc2bd0d71455e89e88dea2ab17442e9802ea2a71d5c1718372a2a31c943b64853916e214a8a7c8cd119e22c23c9c7930f7a02e28a6d0bb115d44e633491390d72202c46d88aea2971a248a4c74b0edd451e15e86bca28b173438e867d0bcd450e8018f9503323c328a0c0cb04c60eec156513f827e0cda408d12b11b11e863d08810a26b1d2c89a513d918a227289dc25b051d44e612982b7051d229e4538640a26f105c2fb486d913e22dc436513584a60ec415a91278eea449c1475133916e22a2898c3b706d543ae8758774a25f13e428c476d8e961db2896c25b05720a3a895c8db119544a645b880ea24f203c45b88e08f5722b43d5512585ce1c1c0878336a2470fa42145121807e08f40f68206a23f03cc0f3511d8f92446e46487e8a23304240838706a22f0b7c1b540a98d4202c4054867b012a099432f511585ba0cda889c03d0e3604b27fac51f0e0d3f867fa8fe104763fb27fac23704723fd2888c03d02c2020a887c1ed0409443638d831a87df014c1f78469084d44262e685d10815403e88490070876403a885c4b707de109a884c443087e4012883c6a508d2197a7ecc239046a3f62882c0510482020a092c10502c20492881c5270e0d440622484af09e543fe029844d010543f62e787530e0d43ee01d80a88fe323243f8484b918e212a055c0ef015543e63a8867d0e3a1d8a87bc457010543d6081812aa1e701dc2a650f189f214c428c50ef82ee05ec01750ed91b620a2278c79d11b913ae275807b09e1347e58b85711a3d42e615a90b8a1d743541ae50cb8b921c4c33790caa1d30b7c18f50e78b9a1792872c7d711861f02871c75508da155a870c3af219d437e47283df107b1e8441e50dd88a21cf286dc2e30e0d4366203802ea1af1c3c33983990eb543463ab82e306d520ae3a590d10f46232c864882b0f3a23743b887730dc218c43ad50c986b61b9486450d591ba434e467882aa1a31d2c41488d906b61bac3b850cf85aa0d62866c2e304c60daa865c1fb0bb943261ae86350eb5431e3de88c710b943163a5869704a61dbc861c64111ba229e46788a6a1830fa42238719081942fe15a869707620f6c3b790bd906e42ee46d88d8a173076c1c883dea16f1e7c47150b58722028477050b38aae1c141b850b18aae1414283802ea15f173c35382230c0942b603b807d05a1) (ReplayFast.packedGroup 6 0xe2c2ed8277213722544628804a12b264c7b8c71b1d3d21ae15a886a9d6307141b94e9f807a00fc16e8e9e9d57236c4054e9f86920c72737c1fb1c351dce3b9803f1c5a1dcc020889f14723a4c2eb8eb29bbf46e403147738082227c51c87730e3627f44c98ddf1cdd029e03191b9014d3a5613183b5056139be4aa838b1b2e249a6efc99303f625526e5c69d0ef1365e01e803f02360ea47b84a2b8d3617fa3b9c0ab0ee6293c4ecc69d078a1de24abd0ed106d21ae129828e8ee71dcc4f1869f0daa136426b89d3145615b44fe47738ee628ac34a874b13b21a6c3508a4112f61c8c1d8877511be2314435873d0a82255c6cb49d98ee628ac34a86d5097a13844e9845d13b2129c42b88c510d61cf46cbc52f0a82282c4fe8725225d2766209873d0bfa15045208957882e282a3b9c4a10b4e255c35086d500de01d43b984ec92af01bc039895512ae290434d82c70dad255e4bd872312ae1cfc1c583491325255e3a5873f067e42fa44fc5cd12ad227644e88c510ad1dce26b89e30d2a12f402087bd08b6197432886550ee629048c988e1116e216425384ab082e02cc505889f1472255e38c86250bc9227e52087230b92227c4bd83b112aa19bc862493b80de01cc163489f878200fc02082ad0da2227c84d90950bae409244fc3ab075e26e41719131227e1fbe1a483a88ee71a543a5861f0bfa17fc20984a710b6223c47187730762088c4bd47bd8076010424e40ab815600ec0208659093a1d543f787bd143a15844fe47bd8eaa15e43de4875916e225a3f7c9d31392158c3dec9c30ace27ba3c9c0450f251ea634785f28e8f230c3d480628de721940f088350fdd13a626891c900c502ae05586f323a6255c316864f09d21b6c49d889f13b2475430f86070e8e1bfc3588e1310ea1cec3de808302c6372c6cb8e6e9b971c2c33585c9063a0c6c0fb83750bb61d6c44a88c511a1365e3ab83a307aa3a023dece6f02a23aac07080ef01d2365c6d78087008a02e43de88c70fce47343ab81e1072a0e9c74048759d561bcc8ea8e1301c21d04758844102a616bc268886110ba230c46388750f7a14fc29e85151bbe10ac01583e91d2a143c6e58161024d377e74f804b0a2e377c0ad808301de03a46cb8daf010e02e2055c6f323a6255c316864f09d21b6c4ec91d50c3e1ac42508eab1c2603848ec87411d62054c2d780ab085a473c0748e4081573aac758844109421bf428a853d10ea230c43084d30156473c29680e923b7056c04140ab88f210a489180271d2a120c0558d96a3b347642a3808301d214848e751d989421d543a9842d239e03a4041854b0b49475e14c8224a3ab38bc5218740a23721c43e9c8c70fa52ffe2a58082948705945ff49d98c9e196402680530976290c39d911b239e276245dc8cf11761bc28e7ceab1d3e12946d749d98dfa013c029852d13b23ac428b8e9ea237013c6ef465b894a145c4ec44e992ae474c27486f322361d04368862d0cb639061a68082967b078459e87d68cb73ac472e86fd0cb6193c027804d00a2014c6ef8daf1c820aac74f852d0512145c4b451c1a37a047c8dbc8730f9323243e444e9a3a624ec4ab911b01e203d427484e5236d46f621e853ea36f17547588e13236e365a8dcceb50f4d46de2088e950a16121c2d58c92a2371b4439d91b701ea39bc88d8e5c9cfb157473e51b78e761b443168e6f1cba290c041816722370f647094e899a0e15e46564e7d8ace158c6494a4380a2013c37f8338932b03f4099489f92ae18b48e987550ea61bfc32786f3113e1b6c4ca87411366290c74480830a8e46e473e4e8989ca39f63aa8bb5976a300e6018cbf0ac23462601c5590ab6326a5dacd4b196a15b468747b3a2361eca521c54b141b13a404149958c9e227c36d89570c5a474c32d8995075628341a6808301d60ab43a98757148632141d88bb494870ebc1d68bf6941b0eac37f89e5809e014419e499592ae187c316893b23a627941a6899493cb193c44f86db09ba03ac27489570e76187c3168607127617542e487550ea61d1c37e865b0eae3a248db8349064e0ca410582ab13ca16946018c8518822fdc5d28377056a39224cac73b0b921d543a987470dfa1d5c04190ff009e288452989bb148614b43478723141a13f41a48775132a237c16a8e1d8e2622f646288bd0de1332e461887498771f9c61bc8c70f792e760f08875167b230c3f5489f92ae24ec44f8b3c93cb1d5c1d18b9d18fe279461d4c038e461a3c29684130eea455c2f949e586ee279259ec62d0de61d041a485d50eae0e8c1058b3d169e300c0fd838b1c392cf63ab83a3186e2cf41bb8e8093cb07ec70e489f913e2794665486d8e4e146443685f299971d4c3aa8b4b9ab6349c2ac8d6c93cb474c4ab862d0ea6227c52986d10a96020c69380ef0ea61d546ad865909361584665489f92ae1cec368861f0c5a181c49d85d50b92474c32c86b1113e169c2a585411cfa470439287470cb2193c026805100a6290c5a584bb0d1e1dd48de89e4a38338bc04180cf01de03a424d84111d56384c6cb8daf1d2a00cc2428087034210ec26980a510bf217c75ac8c90f6539f637f8a0d1a7e020c3478723058a2e0c5f19135041a39d619c81d10669227e3aa889f1a96288475a489f92ae1cec30f862d0c0e24ec2e491d30e8e1bfc3ab8e7d18f2)) (q (ReplayFast.packedGroup 6 0x10aa217c053085d10a60298428884f014c213442d80a610b23bcc7530ef1081601f820486e71d5c1b945578eaa155a3b2c7510ec902be01d80ae83eb174c0fa412b807a04aa093c03d024d033602680cc8c0b173c30250f5807a43d2056c03b015902c601d80b0825300f409451fd807a04b22f3c5cd0bcd17ae2e685ea8c07173c30146018b9e18022ffc5cf0bfd17f62e785fc840700fc101420b807e082a103c03f040d082601f820888170104205440980821022207c041081d1036020840c88230104208436b8eae0daa1b7c75706dd0dc63ab8370a1af1d2486b45e98b9a17a22f6c5cd0bd91da63a887688ecf1d443b347638ea21d8a3b0c7510ec147ae3a491ea913f19dc44f51918eaa46428b0c05122c144260209108a183010486047918f22004a8fdd1fb05720af459751fb97e60ad45d051f9885617441f88706a3ef1c1c08a91eea3eb195c13482670e0e47ce2808503005d47c67ff908f0b5e42428f7c65723dd3a7e0a780391d3d47be32a809d22a942de7ff907107b2414242dc68f0be91dd63a5869509561dd485b885aa3db1bd439e480f8b9e088c40751eb8e9a1d3c63851e98e32189439e51e78cde07ec13b51dd85c60edc8b550dd8e461c9469f50399e720a2481c4f91869a3e422f2c71921ba17928eacfcb030e3bfa8e9cbff0b8d473e0b381e697ff15245ff519fa33e2b1c64d856519693e4e0ae815b0e813e461a580829ecf18b41a5873e9e2b3da478a84a51ecd3b8e77181a71ec53c5e78b8f93094a3e428e4c1b30b8d467e8cf857b0ad2343a8cfcae90ac22c0a26ec69f09ba1b6a09cc34d02720cda8bdc833107e4752899c57d140544ae12d89d987661a5c46dc749225520a64cd857913451e8e3d1882891b3172444888150bb60bec303833f0e7d1dce385866b0eb71d243ad46938b9e203a14cc9d90082227c14c8f7113150a663b99133233e1d24335870b0eb6232c46d8f7111b21dcc8bd86932266467c4ec897f07460ebc14c9084a2f71a4c4ec80ab1ee245ea8cfc39306fa24e28bdc6a122c6265a899cf710ee602ac34989d9077a44cc13191dd0e92010444f898b0e1619ac3ad88cb11b6236414c82e3239d0a661d59167131e173c14c51339ee2265a4ecc2ed0ee60e3c89989d9074639fa899c77305da1a4c05589d907460e3c3508041113e458c8bd9133147626bc8c5c3af210944ce1c7803f2266408c84281fb075e24e240cc819100f22dc403517b871e1c3c020889f07560a648bd838f0e1e00fc335913321c2408c0fd894ea26700fc8998958a2f728ec8f3894c85331a8430f85ff0532478a758d0231f1e0bd483849d98d26098c17680ab23a525d601d804109c2127a349c7730082227c0558eb10d263dc48cf917a8d271dcc3878eb10d26173c020889f01560e3c8c5897312ea19ac8e489d912f9462e3498eb105da1dcc1c783a30c9a01bc01e804100e639c46dd918b058e1b5c723873b056a39e42878942a3cb06346f051dd86ea0e4c8ec8936a31700f401f8dbb1c360bd472f4eb18d2602ac032807322c2195c38183b71d620cf2349c77301561a4c8c5519fa3821d244c5895b12fe19ac385869706fa467a8ecc03d007e1c6c874518b80de01cc7b8918b131e0b1c8f1518ba3b23dc44ad83b10082227c4c5870b0cd643841ca88f69017462c40551d99ee245ee4ec8996a28742f41ee50cf84b6433a4decf6d031a3baa407c61f14551a4e34987730e1e010444f806f00e60b1c8f1880f12e62534519838f076219cc870480f8cd647940fd839905da00fc1d490228d2702ac34989bd0082227c51d80ab0d26203c4dec1bf1b95203e3b9838f0156203c335870f0e9225f44de825b05aa0eb48bd480f80de00fc03991d912fa0b1c8ee46938ee61d24020889f01561a4c4b9838f13b228ec1d8880f228626ba8f3c67321c228ca407c6970082227c12d82d506b220bc41988b7107e203c47291671466187c51591dfa3c60834159828ea28700f401d8919076e450a349c7730e1e0bb40378073015619ac16391e323be0e8c8f3866b0b9200fc3498399226707ec811469380320054135874912b224e449a894f0d3a0df412d82d5075a1a4c32f835908b644ca8efc06f00e60b1c335870f23b2477c8f3d1e5073207ec8f344d98d3e136436d51e7807e3f7c80e82b507a243844ba51e58e1e24d44a7838f076243828f1c61f23c31a6c36b51df80de01cc163803f12fa47764ac82b503f640728ecc3b91b95467e12d912b8eb644ac8cf4859916e21628e4d0e123830ec41d7895ea2f70d648bd8828a373235c8b4c83d07b543863a491690eb53a7e28791c0913707ec8dc47738082227c51c91d90d421dcc30f8a410156472484a89550cde181c2e487130716176c44891631d3e236c52782b31052226c46c874b0e461a3c2fa820d23ba0aa4128826321c226e28eec3ab22cd47668e48041113e28e43b9860712f63dc44c991b912a947564729166a39b200413b489785f6225c45b88189d3f255433786070b92473474f89930e260e2c2ed8895118a201413b825104ae26e48e9c2e3076a473e1d4836aa39b19bc30385c90df21c2438d87310bb6264c44888950716236c462889b100a09dc31d825713720ef41da8a4f066a1c8c10685f4a3932554020889f147207ec84a51b98e26172433782b504a6) (q (ReplayFast.packedGroup 6 0xb3c03e81e6a60703b48e75301a4fa049c38d9118a5ff10e43a352fd81ee13cc04082cea5f71994387838f0eb54be616e8334a5ef1a9c11185fea5eb1c7c3b452f38916124432f52f1846600dc023814723094bbe0a780fd25db145c09952eb822202441b381828f5b46943d652e98a9a135421352e782221c1a972c0fd023d4b8e16e870683e307c410352e1849200a488c831725bf178410352dd823a002c05152db8cfe4b6638c85e6a5af14542a652d5820a049a969c3250e0d4b462f1840ca59f12bc2958426a59b10a430d84f2a597024405652c9823e1f1c963c7d311594b163fb87cea5871f1c3d78212a5831f4c09952bf810e02e405287bf9d6a1efa95ec2e7005d4aee75a80a48177021c05d5293a5261f0295cc10102e604cc3eb87e2a56f177c20647df8112028c0b987df0f611dbe85d90ed0edd4ad641c883721a642ec3b752b38e060ce2958c74f0dce4abe450882f11c21dba373c6e70dda4ab68a492aba1aa0d62954c245040d4a9e1238204a54b051494a81010f821f5c09952a3a30a018c3ec88510266004420c52a18bc6104294fc4fd09f2343a94ecb49072631e294dc6eb06b14a660808130a52f03540698fe8a52b023405c4f1f81c2035c78f52938fae04c2875c37b21d54a462208ea2a51f07ac109528d8a1a047a30cc7a710861862945c1db16294a26339870d0eb5202e40583da9b2f111c6cb528783d607f2942c37707160e3452c528387260df41c78b32a133010401d8498a0ff426483f83cd20cd4a06209851ca4ff1d5c16f871b06e2195c38350db8eae436a93ec16323f949ee1719264a4f30f4c7fb50c9a1920ab293bc0ed016149d63e487d4a4e7039405852718d2e4522937c11b05f949b61718336a4d708d48c2525585c60ee492a9256a47b19b491e52698f6e1f32933c2d506ee0d6a932c3b504c60dca931d11b0a75498634b8beca4bf1c5c39e525da3ea0daa92dc7250ee14966111833ca4930d249244c5598aa12fc628525787721de292ac65306e5494e38d9240a4a301dc09348c98d2e2322212c6a5084a17f2927c1fb0e26176a926c3831169492e34b9174a4930b7488652478e3e1d8a45bc6ab116d491638b8740a4870b94112524186921d0291fc2dd06920c6291ec3fd0bb948ee1b38706a473400c1b28fc2a46f1c848735235811e00ba919c6070bfd48c63a387c086db13e41b64c3d81da1262600cc01187a0e046404c0187360e24600522f8c0e179a916c07709e948ae3e487a4a45319fc206522786f2489612b835ca4471ab432f522185be1c1a90fc09321f548761f68408a43719cc1c9875aa0f31cf42fe852f082614627d7d0790a2e3eba90cc8110eb5485e35385fca42b07c4101521381d60ab2908c3e9084d483e1ff883500c5483633e871d0ec1482e225844d0e793e96809900b0a2e3e922f2c6270bc9482645d88dca2c719f48b152078e2e449c22c8740a40b093c31751d78f4e1ffc10751b5845e1d1a8d8d1190251176633685d8a31f1e543df516582661f4c3cd51638e3a439a8afc72711c2237c8d291ad0f521464303852f0e8944e63408760a26b091410551278e2e1cfa867c24d0c5d432607380828bb30ff42ec436184b60d8242bc857217f46b428c4d9787d210aa46cc71311b1029e01980a694870bb46cb49958e9e46c2467c74b22bd23263a5912690db172c43648c7856e44e2054c03b015123163a490c891871d2c85f45e58b9a1792460c727231d22fe34b913490b7172c42d48b78ea6458a45ac74f219d22b602389948f53172c3d448ab80a2475a454c24b1485228e3a791b491271d4c8b2412d807604b2447c0ef05a10d763a7835c8bb317242ec411d806a04722f9c5cb0be507fe01b81fe83fb00dc0fe4401807210021ffc03907fd100e01c8402814700cc05140a580660292099c047026504d602381348263011c0984121806a048205bc045016d02ee02280ba8173011405c40bf808a02fa05ec04501790846024821084270124109420f8092083a091c0350245101601c8404842b012410a411f806a047a20dc04b08351076025841c8833012c20c47718e961dc22fac5cb0be9200e467880290c7233c4494799915a1e62423c8ad108d1fd645687f48f6f22b43db47c3915a1f0a426c8ad10c52116456884c8f2f230c3cb483f918621123fec8c30ff91f5e46187d68f97230c3e5481d907e2072404c83f101121be447886e90d3223c43448a1916e22a244ac8b71169205e462881690cf23144334849918a225241ac8351091221e41a88a290f320d443c4865906a2192428c83510a1210e44388a09027221c40947ff910e1ffa3fbc8870fed1e5646487948ff3232442147e191921f823c8c8c70f211ebe46387f88de3230437847ad917e1bc2320c8ab0c81018e3d780628f4f1eb403147a58f4e018a3cdc7a500c5004e3cd80128f331e6400947978f2e004a3cac795002543ae1d986970e9605bc12d90ea906720cc41f88e5229145c63a5917086b31d3c1ac43618e9e0d821adc74f06b50d7e3a7835e8aa31d342a845db8b92176a2eec5c90bb9372e3a98dca9457173c51549758cf625d2055c7510155480e07790faa247014c89151418d5a4502900c69522a1445e3ab9116a217014c885510f847a443a092c03d024947fe04890fa844b0144112442b80a6) (ReplayFast.packedGroup 6 0x498a9f6c1e700fa05649f5c7030b9e174c19b8339078208929f4ce2b1b8e0bd473553e780de01c40f353e582c247f29f0c5cd0b9e4f8457353e380c620d420253e195ca182457151438d1e450a9efcab10c122aba8a1d14322e94f769e08a9086b72374869835aa7b70ecc8bd88b4a7b306740d08d7aa7af3d0c3a153d5836a0cda9e9ce6b07b2395a9e8c5cd0ba24f3e228840ca79b38642eb8e60a7972c243048b0aa79303c427653c78e06173c2e9807d02d2089419c51d18dea115c8e8520b8dea482a0bbc17b02ee45529e2c247040d4f0e8fe8dc8a78337fc6fc82f51b654efe7088e6d07b2396a9dec6f50ec14eee1e28778a4c704147a2c09122a93d0e2e685cf00fe01f43174f3f9a9a159468d4f3d80f2079a799c0f709e53c9638e87689e3b498c099498d808e263478e47ab8f5614e278cc6430c960ab26d7c43707ce143c20e853b108a21da4c6cdaf0e360124794832b1e6636bc0258f3f21ea3c647928f4321821c643978f3d224226347a24f25a1ea3c640248f2906563ccc6d78f250a1e4eec79e4f2580923ca44c282f51e4a1c6489053bb9b5e012c8608f3ea7730fa4206498d9e4a0bd42eb898c9b5f0124794804b1e7e36bc9dc85250896013c198832b0e7e17e48fc53b980923ca41958740a76f07b410153b585d2099c1b553b38bda092487353b181de03dc24c4c3d81ea30f29d7c0ed09354eb607991cea75713f42a853a98cf21e1c9d0420b848e082a9bdc69323c64e9c11f937aa74f1a6c30f86d4a74b19e497ac39f25e91f963e187e4a48f19e452ac39f248d1b7e5438a7f27221b7c52a8a85274719e49d0c7170ec14e7e33c8766a71f05ac2a8887d11c648029c5d2190ed91b7e36f8a87903a161c9c58a868dbf29fc52a8a85271e1e1c54346dd8dbe190c36e48c18b9623029ccc56d14f14e5e34e9256a6ab1c149aa53898f3a4bea541d21b229e40a252aca5514fa2a0c40e8a7f14aa4e5c53e53819fd240041e68ff294ab29542cd8a88a6ab1414283817d06e6099c134802e95074e245434a7788ba129a52aca5514fe2074543868914ee1db49c088dc94ef295453f87250b1a29ea52aca550e461c945418a7b27224e7c9cc8a7c94ab1a243b688e1112a29dc53a84cb0cce1af415e8a5494ef1a243b688e1100e22549aa8a870e2e29dc540c6810ed129de1ba839f14aa29c415e866920521af430384bd098e132c53b8a750d0211a4540827f013e126a9cfc4ff0b9e4e7638b90daa737131c23184a6a733207453f93978ab229e29caca7d27274dfc53c51078b9e441a9c8ca87271f15bc53c538d844a0cd29c5ca7d2713158c53c53878d3a0f1444953858c124e0e3439028a7031e74920921b14a94dfe2b1855914fe2074543537d82fa0b3240ec71710394dee07b82c6a6ef452431d8358a2b30af413b50298cd24562540c1f703f6179c54048998cf21d8240ec78922721d843b286610cfa19e41ba8a55150a207416482bd14f229d454083fd0f120d24903841120b5207653c8a7515020ff45428a55248229c40fd85dd11322074814854908220b2415e905aa6df092410550298e7a40a49b5c453082140a639e8741067e093c180820b0a1a40a2920d24126d54db63c59138a4834db4543867d0e1249043b053698d120ebc9585241a4821e2453f5363882e48044708859094d49069b793631512169c92086810cf229d452a8a8509961dec16482bd20ca168c27552418e124d8c544877b0ec629549208a73073e4da2920c35326c62a243bd870907420d24920920726f22a1415e9376a6f30f146e5537785ba1d4c2d386b10592396c7fa854d02ba0f1488a53758ea64b8a9b1d36326d72a043888a78a6c74d8c9b4d36914e14d8e9b68a870cfa4dac9b18a54a6e71a2433384cb0d6d4dae9b68a870dc21c249b58763073e29cc1d78770a6c7237486988e1112a4db454393630cea4dcc3c38a85057a1a2426586bca6e71b94384876306ea0e7c53983af26e3095c1ac5363a6c64dbe543936d8e1a29e29b1d36311ba1b849b58a750e1244e29b5c787119a2a129b4c71514f14d8e53c90d314ea1c3438a8a8714e21a04384876926c60e7c539936784ae29529b2c60705661ae29b1c6e50e121da41ba839f14e60ebc1ac5361a6aa15f42b58bd30b0e2f429afc2df21d20c640b0812690c7218c4584629a1764522313c67f092a127487380f10c52189c041535d869244529adc70f07061d6a9acd14d0ed94d5e0b1854ca6ab15bc2bb8a78a6a7453435b53519a3e358a9a7c62d0532020a9a6c4f30c3e10b29a5c10d021e4d22974d2e908114d263978706a68f065495f5345851a083a9a1c2f503f94d06087810d0e0d4cfe42887c4a67b1a9c154533ba65a1e6a99cc50f266f03f409053358c86194424c449f8c0a18ba24bc49f0c92125a379c0e10de6133a999c43307ce047c98683fea663057c093532f8fd60782996c7d302614cae01980dd0f354ca6325865d09354c9e07f8185023d4c961878128a6471c842f6532190a21f72409c50f07ce0ffa161c7a710260b0a98fc3ff106a1eea98ec0f709e94c6e07884f2a633020403e854ca62f04c4007820ea62b0b3c125824d0e894c4e0b281e6a62301ec0f3530f8c86194424d530d906a1f42985c08100f213ca984c60908011e4e0468792a60f040c093530581e6)))) (q (q (ReplayFast.packedGroup 6 0x17542888402a5df00a49778206a937007c00b80cf0106059c7f180d901c2034c77b904b1e5616cc25a93c9039211e4a4e8fc6a5df0b847bb82a3209a1cec88652e1a642107296fc02b25a10a8e014802b054653f2182c2ed02410a8e97787d50f92050ca0893390baa0bb4103405d860a40ec11d904f0466405c7238e4925c20c1481d823b209e08cc80b822d205e089c014802b1c8e39247bb92d1208e53dc10392df0baa541c11282e729f64d241408305207608b4817949b1f4e017402c80fb1c8e392408991251f8e0a8c7959509a52651faa7dc30520760b9c11d904f29363e9c030802b1c8e392482694112092440ca7d54118a1e0f9c97794110805541e182903b0466405c11d904f0052089ca7b861d040d541620e88510fba04caa81c167294953de18282e1221947ce3e888790a753c7601190fa8bbf16bc8258449095e109a182c023003e005c014802b1c8e39241738305202e08a411a902f209e177c2fc94fb23e61cc438345df860a405c11a904f05ce526c7d3806100ba03ec7238e4920921cc439d9119209a3ddc28b8f1d0a1e411c0158e471c92114c20685df22321c1c7bb811329ee3f1aa80c18d29b953fe229840ca9fb4b4482354fb889a10aa182c2e7044e00a47238e4929f60c143838719040d53ee08481131eee3f1ca7b94f9a09a1ce482854f78a1a526c7d380fb032251a2a7ad33929df4cb43e3549b844e391c724949b20760cac817822f0452413ca749016a93753bc7238e49045a08cc11d902f202e526c82754f3803e005c2278c7ca937526c9a054f18e664d02a77ce471c921c6c9a054ed88f2120ca75c0ad1ded53a6087802926820c1496f54e78a1e102482354e587d2111c20454e3891e13b2a70c4510a99537e06e84830149537604480a4a90b052ca424b3d828a2cf40995489849e020aa34c143291251a2a6dc4510105536604380d10171535e31286770dad0cbe1978706a9ab034c0e98f2a9b971e046e554d38896109aa42c0fd2909533e75a87f9299d53462e19050a99f121c0d083ff001a0292a66c105291d4bfe02592fea997005c00f8082a993005400e8082a227444c0934311a232049a182c311060a1c1a96eceb525b9531e24380a4a5af011c0a1879b0fa64b5c09954c588aa03d427654c388aa12bc2908426a98304a4889d113223152fe02583e7241d0c1e094830706261c1aa5ec6a50bfd4c9e0a59326a9770c3409240938126025432f54b988aa0574a5bc5230a9952d62f1840aa5a3114c96854b3851a02daa58c23d276d52be25280b8a95b0a2405b54ab80f2020405680270811518e01a946295332abc54c8383162552a61f385f10835529e07290faa94b00ec0768082a94711542df84f4a9430ddc1d688b4a93f0ebc12b876e9d130fb42074bb5a93e2ed4744856f0ae63242a4fce7d1769467e8cf82a1293e15f42bc8abea93f0a8456f857f19210a862b585630ace2aea14bc2970542197aa4ec0ff03221444999427f81fe0bd408e427584ea18d413f549b8bc24482a4cc049087217c43d382138ffe084aa4bc0370292011c222926aa92b05140808b3d0261524e07f8191029e14348dbc11f236e14e2a48c42d085e01ec01380cca91f058c093548d8972109a879c07b21e5522e11481eb03fd522693a811e800721148c280030831521e27984ed0cf61272a42c19d223b078488e811ea907111c25c9210a1ef03dc87b5481807210f48c2547f811a02daa3ec31327c95186a30819f031235fa6edc5171bb551ee1e883cb1c8d51e61a493e4a8ef025c8aa53cba7962c1aa29c0d325493d16a1d8f449cbf514c70c8e5f05ee36e2a3ac0d31b5151ce35a8e0aa8e30d249e2546f82ae373aa36cdb3029e3832a35c14328d303f409851ef8e060cf44f2813b23dd519e38181bb036a0cf2a23d4471d2210ec751546582a6052c6e25463a30a1f3408f54619bd2061c6c452c7a58e1e6aa2fc0d928bb0224051545ba8b6397c1eb8e42a8b70f541ec8e46a55317342e992a8a8b3049c18d531180fe4c42a2bc0e301aa36a2983c31b066e055e0ab9306a8ab06f41585453a8a636ec1788db4a8a70bcc17a8e1aa8a346144128342a89f03b40f3544d9bfe38041e98dfca89739dc2d78e78a89300e401b8e20a88f110c21f8e8ca88b51140cd81891b6151166dd81851bd1510e0b092d4a88317342e8840ea87f03640708d8ea5bb1f2496e543d8046049aa19d4331b1206646dd5433833650caa1dc01d00ce02b2a1cc30f278950de02480451b3d50d604780cca867067c6bd53f988964fe2a18d1850fda0782a17c7d9026550b670381851bd950ae3689204a8530614a13c0ff1d3d50962e28760a84706c40d68336a843057c8fe511b8266446c29c541f8dea1cfaa0ec1050255506e3d981e0a833113c9ff53c58b9a174c9e25417804602b2a0ac5d71c0d504e0a28132a823211c3ec540f8096011c6eb540d87b236daa05c5111b89502638085cf0ba214b42578428a7df501c9f78e0ca80f16b42d58ea0a80b17342e98249040d500e749850f1d5d5006703850f1c194ffe2e685d108194ff62e685cf240a433c9df53f7a7ee37ea9fdc8430f4d4fe62e785d10a4210aa9fbc5f11c1123e647b88f901054fd647888f501054fce7578ea70b5e38429f8c6091d6526ce38189b2a7df16a47055263807a) (ReplayFast.packedGroup 6 0x41c0148e471c92100c2ea85d7202e081c18b8706a5934bfc99752c7811247cea0d80a4818704ec0614843839e3cac3d5c0d303723f8a09ec4490962109a09bc52b0545030e09b904f0186413422294eb1eee017407d802b1f4e011c09e8843208e143ca3192c90a2a145c82482a3854611243d5904a908704f47d38137209e030c826844529d63ddc07d88430a1a4b22421c047006a017407d802b0a2a145c8248447084e0a8c25084af0e8e518c82588610a62539c23c84ce8a7747cc08f413d9f4e011c09b904f0186413422294eb1eee00d402e80fb027a412428b8843208e14ec06791649087030c8268137209e11147bb949b202e175ca08453b9eee008c29d904b25be185624780ac8a7704dc82780c3209a53ac7bb844500ba143429d413d9f4e008c09e807b0892111c825904729da18543d5c0e10bc23f8a30ac0c3209a3ddc2878047026e413c22294eb006a017401491850f4a1f343fc9339080a0bb42ea85d7040e405a29dc047006a14ec30a8fe28a77038429d4615808e00d496385e181ae06f4795453b8b5e1eaa09ec13d0a2a3e9c09b904f0186413422294eb1eee03ec09987dd10f214ea09ecfa7027a00ac0238137209e030c826844529d63ddc01a805d0fb20a8c8c2453b8a1a14ea151c427095e523482580d71e5504f67d394eb2599030e09b904f0546412c22194f71fc6038409e9049089653ac7bb803500ba00ac2908427094217847d3810b02ba3f1ca6580c31e56011491892948bc30384a7444e380ba03ec170c04726750a8e09e9049089604dc011802b054603ac258842925ee0332151cf7729ee3f8c0ce813d209200ac22594eb026e413c01a805d01f6007c00b8f2b008a034c151808302ba3e9c2a3842709420b84823843f26750b862048479091e4afc77b42a381a6067422580fb00560a8c2d384e3223a10242f042a385463e9c0788ef7010e034c022802b033a112c01a805d01f60b842508427085214542f794130fb61f543ec88431d6a461405283f90c2a11e435884ea85c302e43e087d721e6145445642a380ee112c015852505c104f6a758137209e3ddc01a805d027a412c22a93331f4e0574a6580cf25fe1fac15194b8a6673ddca7b8fe3027a412c0ce845529d603ec00f801700524ccc0678083026205a43ea903b0f92047417682f50406405a999cf77026e413c21c804b29d64ccaa4ed0510e564d0209ed4f71fc604f40ae949d1f4d04f67bb8035009604dc827843900ba53aca7b8fe301c21e943fc91850f9a03ec0118029027a532c228904707ce53b420085d50bae527480b8fa7040e042c1768fc7030a0472a4ec04b00ba04dc827843929d63ddc01a80e1293904f602e8137209e53ac7bb803529ee3f8c07092ff0fd601ec09e819d0b4e07847f152d7830a0782151c5a729ee3f8ca758f770546078209ed2d71f4e04f42a652d7826e413c21c8f7729ee3f8c070803500ba03ec96b54f7a9d604dc8278f77006a01742a1904b29ea41240d981bd1f8e3cac06b808d094a4bfc3e080b8a9eb112c0b385210b6e1532a77d2ff0f824a52a75cf770286053c0a68fa7209a4d2c81d454388aa150a9a5ce471c9253c2968d4ef02391ca628b9483209104de09b872920a104de7bb8e471c9204dc0a193411f4d04de7bb92d1026e03ec08f87c70fa6391c7249341259a3e9a1fcc479086217541fc840b208d4b9e08992e6826f3ddca7592d1026e405c7bb805d01f6391c724934b0e763e9c81d814305ea04743e7c7cf104e0d0aa75c50d20994b467bb92d1033a3f8aa74c047266700d402e949ca5df1f6409852d19eee4b4496fc1a71ded4b4601180ed21f50a8e00f810b1f8e06140c68fe31dee0564a5241379eee0a8c7d3810b1f8e4b440c88136a5a300ac96885e18a22411a09bcf7705463e9ca7492ef026e3f8c0ac85e100ba03ec011801f002e4b7ca319047019e020c87f84572092412c99980dd08f253aaa74ce471c920534a74903aa5df00ac0258049209240bc09e844d0bf210aa09bc02b29fa0a8c7d3801f002e4bbca7a904b08ae04dc04154f585463e9c0858fc71eee53dca7a904ca9ef03840c2814b01f653da977cf7705463e9c0858fc7030a052c2f080fb019e4bbc82594f5209a53de28785af223953d615194c39f4e391c724934aa5df033c0858fc7030a052c02e80fb01d63cac022851128c517861518fa7005610c4977904925be411c21e843b209a412c0ae852529960b8621384db0a990a8e01582a320924b7c82382e1087a10ec82694c32095150e0b380f529950b8615190491eee050c023803500ba0b842f08542a93b1e6c3e992cc8a87050c023803500ba03ec00b8029005643fc0b38fe3259a1f543ec87c9230a150c10382ed03b20472966c0fb0261150e0b38fe3089a0384069904b1e5612c4213854325990b86014904d05c2080a423c5150265178607d80cf26750b86a4e85e10baa3ddc151904925be411c2878143008e00d402e8023002e0bb4170933906361f344239185080a033c23c90ff015a059477b80d91fc5527696f90471eee050c07d8029040e0bb4a7a549b828603ec01483e70a1e527499c82ed040e1754201949b1081527607d87c729371f4c97642a385464bbe21992df208d0a8e7bb8143008e00d402e82a3209a116496f904707ce526c031883525de)) (q (ReplayFast.packedGroup 6 0x2040158e471c924d2c292903b084e10ac35293410bfe430438c871b047a411c80b85d705ea307a086c1071f4e043408780c300fa0204015831720960fe48278445087e4134823852525d10fe601581071f4e043c08683172096016c15181031eee042c7e380c300f203ec01182430492093c817901720760bd43e7904d0a1a04843e687b70fea522c1fc9501087a3bdc30a90468f9f041ca6145e1820e3e9c086810f1c8e39242f08437087241349a4904e8bc3041c7d381031eee042c7e38191020e3e9c0818f77018617848178241207608f480b82f50546042c7e3805d0f9e09fa3d5c1071f4e040c7bb810b03223f1a2f0c5e11e56041c0e78fa68bc3041c7d387ab020e3e9c0858fc7011a012c15181031eee00d402e87470f8252cc0e890448547041c7d381031eee391c724814f029a4134a78903a820f391c72481070286051c0a48f772076100c82641078bc240ec06182a3209a017407d8e471c92041c124872f202e44647bb82f51e7b0d0c996881e820f178408385150186020403e82a3209a4b1c79e80c300fa04bc95252c78186020403e8e471c924b9c395854d0b6e42da952c6f70df21c6c8fe81149e7b1cfc2da854c8bc30a8ca7c45df884e52f421542a3820e145402380c30102017407d802b0a2e412421382a3095e412c22085df1f8e04147bb80352675081e04382068bbf041c28b90490056030c0408515084e523479584a1054603ec9499294822317140f34107820e04447f185df0b8a41422efc0c3062701f479e420781a20292083d04b020e050c7bb8147207604447f1820701f604d2103c0c3049e413c1239017048240bc040802b0fb61fdc10390470bae522c1769420840f5084204840d0626044e33f85e6820f011c061807900ba03ec011802b02263ddc0838109062e04cc3e9932b21f63bda089c035008e030c02e802b02261fd410384e3230a411c221904f04860924127902f202e40ec0f582f503fe1754a7f420781ae3cac08881bd1fc5044e3ec80fb02650446023805d01f600ac0a282071f8e044c08881051eee00d42ef904b01c20c5c8b245df840e3f1c0828f77028a030c04080fb00560674a0987d51d6a1f2408f8511208e102423c848f1dee0364052808703923caa103c0fb28261f6c3ff82071e56177c82585e1096a030c03c805d0046033414094d5208a0f3c81d8241048e40bc80b872983d6083a2f0c5df2096011c0a280fb28261f640c582071e561f5475a80c3010201740158b3d0b4e17848238039230a10cc21f9049209e12c42148621261517862d380c300f2020425a84ed08f2123ca6e8ef68bbf03ec0c580e10b5a2cf2271c03908764612103c18b01a64a94250808d01f6504c3ec87c30faa1fe475a81450186020401592b9167a081c82484270a4216ac82642078b4e023403c80810a86412c2768479014a3bdc247904707ce10cc2ac83fe818703ec061810502063f1c7d382071fc60514271904b0bbe3cac069808d0bc2413495b80f11dee061c394941325722cf43ea8eb50ab60292394c5150b6643ca2f0c729040e3f8c2ef8f2b0186040c7d381051f8e178482480d3028a03ec015818b0b56078459e87e70a2a30dc21392c189424a522f0c2071fc6177c79580d309c6412c06181031f4e0514023805d01f64bb421b87d9230a520401990471dee03c42f04729840e3f8c2ef8f2b01a6138c82580c302063e9c0a2804700ba03ec2248455089e4124826904725da52043ec45df89c6412c07585df1dee03ac78e45df8186138c82592b7209a178482381031f4e081c7f18145020a3f1c023805d01f600ac06c81870e520784a4087d902664bb428a85df20914ade00f801702c6115404147298bc2411c01c80c302063e9c1038fe3028a011c02e87eb0fda1d1ca408431209a058ca6545e189c6412c06181031f4e081c7f18145020a3f1c011802b089e4adc826818b0b56102430a84791dee036496344e3840e3f8c06181031f4e04147e38109020e017407d802b01c20c5c1708ef709c600e482385e101ca4adc82685af03162cf428a8728a56f007c00b816329b5178606182071fc603840818fa7028a04147e380fb1e56178482492930a8517862718039208e00ac223840909c600e4823844701f6030c0828fc702063e9c1038fe30056041c084831701c2051423c818b0b5a1bcc2f08b3c89c700ac061810702120c5c1038fe301c2040c7d3814509c5210622580828a870234a5743178862110c18b904e85c300cc070814505c10c5e7238e4908762102103c0c30212041c00f802b1c8e39240af820720960c5ca6594a51dee150c221843b209e210682392b70e0d150e0828fc701ce3cac0678841209212942a14841820a3f1c0818fa70066011c02e80fb005653d482681490f3630dc3e99295026617862508515084d150e2429346862f01ec061815f062e079a201c73322310c5e18b94d120990c5e21882072096030c0818fa7008e017407d802b02920c5c8248447208e00e4201851505464cea201c03902063e9c0a4804700ba03ec09987d90bc2461218bc0c3040e412c0818fa70a2e0524218831710e216a429e42078186057c0818fa7003e005c2a180f529e641340419047029210c422b8449209e412428b83e7062e21042858206862f030c0818fa701f64b02103c0c30212) (q (ReplayFast.packedGroup 6 0xf7aaadc727117948ce8948895051e1ae41069232aab3083419f8334aaaf11442045555857a0f7aaa8c47d0d794c8e99195510bcd554e1bd837914d955462298408a5774aec3d2554f8d1a40a2aa6c6ed1141552e050867504f5552603e8077058d551e07780acaa8b19d4450554384960b1aaa0c4630aa146063459180a1b30e445c444938e424362246c48d0926197aa9fc8950d7954f607780b0a0ab190c32884949c9339241b84bf597ea067482a553b8d1a1ae286cc67f21ce43642f34201840200baa9cc3b7208943361da90ccaa6f54dc7f154f9877653e20c9cfb703263b72a9bcef7030e3f1a82acbf503223eda771cf790a1a4152763cee3033a06847634bf59e9a062c7ae4b3197ea2cc45d1553580a6108c017421b8716086aa99c241044954c607891feaa5f443c15482b1048a544aa96c157063954ae3318609270a218c9275529897a125a99ec2232679549e12682d0aa4b2a842b28c2a97eb0af415a8bf4a32f01ec8cb55238af6159465b552181ee0b421f9c3f30a112cc615c8b30aa3b4ecc04084532a39547e4f2802eaa3b080c2f3551b8c0e40a2a8cc66904f5545e24b849b00824572a8ac74d09f622eaa89c0e905a1436610090d8a76717b49d98202aa23356ca87c5651641543604880aeaa1740a4a83c8a5115d53f61bc837b14bd516616f9459020a43a4953831aa8b30b7c9af820500fa091ca2c53658d4e0aa49b285fea9f7181c35c54f984c6445aa7bc261043a07d2a79c18707bd413e346904ea9e30ddc33194e70f464dc2a76c38b056a53ae12991e6a9d30e341c58a5ea9cf07ec12b9158a3371a9c97b82230c0e466aa3ec8cb0c7651f28efd1df0d25536e85792f729ab1134213518d85724632a68c2e306e1533e34b82b921be45d2a65c0a1072e3bbaa62c39904a60adc86b91e72433202446b4a0da4324522273c4e7141949369ad919d24994dc616a837f26e150461bd9410a69f18ac9a746278e32189a000c047000149763ab925ca1871d2c86152cd8b664b3288ec14b223914ee0a7853aa97f10cca5f4f3d828e3cf2a4cc22f29310c1e0b08306a3eb1d5c8fa51f980a647e2995c4452655430633290c0a09f1994827549f86f2527a59ec10116790b8608082e0a95b0364a675363811a52b296bc14525ad36be0a78dae8dcf1a549b146378c6e1b9a463c68d118d31f60278c7c84ff053413f454381ae150aa57c0d7295d52a621f94a8a5db052497645e18aee17827a2c03b1e894afe06892be902710dc409533982924ce29a1c23326854dfe2b2937ea98703bc9a44f2b873e3caaa5cc5b3297152d622994b4a94f1704a62528784524a1a9e3c15d278d517e0c3945ea64b058499252f986924be2460c69111814b3e22492ce8177034405d549d848a081294bc0d7252d3c7e0718f1e90b71c8c42d48ad828622b23d4c7230f5122ae11f88aa91271a74449412d82be04b2539c24b111d1b7e36f8a72a9371e248245435811e529a4c6c04513194ee622393b881cb0394a1a5211888e4842055c6470155448e2239122a21f00fc88754818d5a032c15850c38b96430c8b3534da69a345c3348b6ea36f053c8db547da1da0d62a34c3b91b9550be312889f0d36506ea7285fca69b2dbc3398d190f0e4d32a08c3af02de20cc1ae534d96de19bc6898673241a34629a5c6310c6a4ab260fd1a7183d46ee12591baa6930914168400382c2000a089c409022610329a3c0f101614a8e22484af0859000ea3e831080034a8c0018001285d4cce040807b059d4cbe02381490e8d48de101923704094cb635684baa543114c950528d81fe053c0c8928ca65708ec0aa8746801300e441f874700120ffa974c0ef23fd431e86384cea5cb03d40f352df9d6a081a966c4af0a424d32963c02108194ade0b192b7024d4b0e0868afb15be15bc58150f781ea473a04dc24d21ed026604d80990cbd4a960868afaa52712d4914c0eb09d9488634f84690cf6197a63ec15918f9453e3ab9220a1830af490d914f0d79413e15c86b8a0931c5c89c503b8dee1d02817c44908510abe94a810125250a9e1578653054d0a4634682909f4f187497b4f258cfa3c92795d1170e3e39263258768983f23948ba486da452126a421c15f024e4b5408485568feb1be419b47cf81da47fa086c10d0ab2157c2ae8ae88f572bec683857d1a9518562f08ae10af22b022f0c57f0afa324a2efd0fb092d0fe620b860910d90a8e0d98556843707ec80b413781fa51a2086c10d021f2c342b18ae0821b15ac2b28d18820f050c97240c3a30a21dc29e405d9c8e39240838fa700ba5274826405d820e3e9c0818f770186143402e40c3886e0434824405d8546041c7d381031eee017407d80c32092012c3d5884328c5030e087802b026e030c04085150856086c06180810056043c28a85de826f00ac0838fa7018602040878515085617bc15181031eee017407d82430492093c8179017207607ac17a92c30241043e15181071f4e040c7bb80350186017407d802b0bc24124086810f209e090c124824f205e405c81d804905ea0fe409087cd026e46121fcc10f209e1f3c82681071f4e040c2868f76821f043c82681071f4e040c7bb850d0f56043c82685e12092043415181071f4e040c7bb80fb0a750c5e33b85e6821f181c2f09049020e3e9c0818f770186) (ReplayFast.packedGroup 6 0x5a360cc8e9ead17419c7c0850f20b541d61e89074a457053c07f922aad131f340905687815e02c4a86953d24ee008c03b812917e9576eaed87729dbf3b7c0d38f5ead0b543c89c5683871a49bab40c0af2a1a09a41b8522384c6488a6efcddf28bd59fe1bd837914dd59ce33d9672acfb03f4a3151798eae45e238fc7510e3d14162c38504ab6b0e44ada556b8cfe55aaaa9c37d2aa54d8e06a9362abab19dcaea56458e4a5912ae9c9752ba548f6388923c8bef1c8c2fb44d78cf6135aadbc6572b6d176638885d8a49f19bc927567b8b864eb299dc0492675225e337924f03f6225ab3cc67b0dad59de0a59462aceb1154276536784b64d9ab39c4e10db559c625e849aacdf59bc2b0857b152959be6048565151959b6697856515ed59ae3039660acd313ec27c8d30accf19f499156658f460d62b31c07709d9598634584c70d6d4ae604692b8acbf096c1ac51818cce4602b2ec37b06fa2c82b2dc37705f559661bd8377153d595e1f4840aa8ab06fca2a5655898e1af2b29c4cb0cce1af2b28c6890d6d29de25f8a76abab1a6caea511b8292446a264c4c9094d593e2e4866d2c9b1d3c34b825b1141592e3a782570cd22282645c4c70996322ab24c56d0ae22b12b23c6ad2c8d20c68d388e5106221f427e91490c7318e42a8522ba4560482b23c0cb0555591634a9148ac871a5c34a8bcaac83138436e47218826129a203c67f22ba00bc2038494840319dc3908200ac7f4d2c506563d84a60adc13c55d38cf6010401d84d72ba558ee321930f093a113c2794f9582363e52b1cc6890d2a33bab1bc04f009a07525e3cbc70ed9087e130821eac6b115c276563384b6562a52ac39f222e192c52a55458e9e095c22e9544ac6313c48a8562f8d124542aa6c38504ae19a4aa6562da21e0ce284dd09b23cd58ae1c0838516754ab61d9869704b64ab2b14c0b30561589e8768890ab171a6422e88a49037118cac542fd90360bf285fd0bf11bd589610e83348bef1a3c2fb49d9870e095c33989d8ac4743349da8224ac430b64a4c561f870e4a22a8ed51d2646020a95ec2e5257920ae1d7882a812b02bca8680950aad58762bd89caac37527c400519d95820ff458348a3a33a228ab0cc6752c1508069918200ac2f434c37688a6ac2b15ec5865613a1762002b08cc4b0af62ab2b07c7c3016d41be82683d920dd583601f803d063d582e34a845d25611c7e38f92e2ac1343b49b85607876249c2afed5fd2c0d439e34d90e6ac0f2e4c1ca8a64a8371c7c3b250e78c36506c873560581960a9ab01d53f17220ad45f65601872a0dec63c529d83024a72affc0ed262557f61c983911619547e0be92648c7b1d2c31e45058d020edc171846d2b3205f413482670aae166428285072ba6547aafdc17d2b6522ee3a790d3117557e62b28c6aabef15946a4557ba32255ec2ab55f58aca34a2af9c57d1ad92f1e34b8bc6abbb5774af8c39515594dde1e09114917b0e2c46146f18df20b4c3b4837506b118f631b86f1117a469c46f93768c6f18f431b55ef8722230aaf3d5e718f60ec45d855ed80a21d5c33d86a124f6098c10e81752b6e45da5e3c695178d57ae1bb8c32abb35764619838b172545e63509178abd34244844850f1f1d579e1d783ad17e1579611f82c683030df41bc8b9282ff06040bf9154abc71c7c89c55dd86ee5772af0c16f1329577e45a8beeabbb0dec54b55db911a0f72aecc395071e2a5aaebc3690cbd22ee37688baabab186c36c557b8a0a141cabd865eaba701d4020803b00de521c84c44d789ae57462348498951f168c547553f857a0ae4596488b9116131c345953ea5a303f40a192d080070c64001831eab9f0f1489f55cd8ada2afaae5c57b19595726097851aab8f0dec1bc8a64ab8b1a8c2fe553b857254eaae1c4510821570615c868d0d794c8e020803f0bd908061009322ab7f11b424d55bd8af215f456455618ce6486c15a82532ac2234aaddc5cb0d22118c45055b98c364bda7e6c3d91f9956de17183b722da05e44f2817522a956d612982b52a9556ce1d482cca3370f048cd554daa9a0d7aad8c3df02a247ca376c63d0dda0d62ad7c6072b511ee61a187b901491e463c887b0ab5b04bcad5c20d06794d960ab935c843f087c9b255a98e360d243a1436f86e60dbc16f83a8ab4f110ca1853b38e324ecaad2c6f70e85217e052844310bd568e2218746aa1f161ca8787832b43158c2be8b04ab3f0f04164559d8236265aacdc2632b3305f48b6559782d645b23dcc8270f7156565cc8609173d564e0a89430ab23035c3c9c4cf0f262172149c049008a0a4aac7c6f90e85563625e90c0ab171a6445054f384ae0af491394f32a31562630392f6ab0f01440298604ab0b2e1c15a8be6ab07160457a55818ac615f4580485f90be133aabfc1ed067155f60f68224987730ec0f051f3811203640c391f2aab719fc2f4550f8f061e24a8785871ab5543e3c187892a1d53de2e5955aa2334464095486985ca53da40dc869103555ee1328261005d55e610e92f8a47f1c6c91f557782de55caabac3c124b155ce1d6825b06b955c610685f4aadf172c34888a0aadb13fc383556b805a101c9d955698c7e0d72ab3c40d092d55961e0833aaac74b9c0c15561900e09ea431c8630d6d557e12b8379244e0af441790ed100e20dca8c955d8342))))) (q (q (q (ReplayFast.packedGroup 6 0xedc8bf813f26ba0b8c09c89e50b2e47743ab8a1d0e2e52c4a6091f521b645b4280850302f200bc10e822111321e2439b8787228a0b247b9899f2a4a2cc47ef8d50933f287444c87890b42267c5ca4fdf83f63f7c7b7811b163535466a885591ac13f7ea958d590ab235aa7b9cc1b1a422de4692952b1a3922662d085970b1a22646888d1b1697157c5754899943a1c5c44c8b4a9b5f046c0fd8f72969747741db880b05c604e42c689e52b6e287438b90db0a0247d48b681790a0600bc10e813f26ba1d5ca6085a1059236bc61a8b4b161d36be1db813f26ba168450e8757101656dc1718139298247744f2871721b614048fa916d02f2140c017821d0592165c5988f810ab230ac08d8b0496972cc408d8f80943b28742d085970b1a2d2a50ec58d0b42165c3ac810d2d763532507c02d044210a24ddc17502f2202c8ee83b722fe09041b482672a6a588a4d3c7331fe9202e4d385970b1a202a4d8c03d007600fc7b98ef303323f7a4d3c13f076e0b8c2fd9259219a47748bf824113ca165c1cf8717137626c44d3803d007e252450b8a1313de261ca9581fb023628643c38f72936301c438b806f00ea23ac48e88f9123254ac49187871131269e2fd90cd073e269c2b28982934f0b8c1db89e523ba45fc12085fb219a0e7c38b89bb027e49644d389b0937701c403780190cfa54724d3c06f007a00ec01f856513f227d4a9581fb13f61e1c7b98ef3033202847ef89c329364c4a48ac399073a23e2405c10d258628742bb8a0e8f7b1a5c1d882b5101621aa2fdc3b722fe01bcaa1813f26ba00648ee8241044a45844d385970f7a1c5c86d81b30bf6187c34d89ba8f7b0ea48cf87bd226117ee00c91dd076e45fc120822522c2436c48a85f90bf626ea48ad1dd076e45fc120916121b601bc2c68041003208942f7803b00ea145483089bb0e6e1cec4d8859f136e13cc6d78497122a421e2d685ab215541861db806f0b1a010400c91dd22fe090411285ef22c200ec03a851505c61d5c32886a5210e521c7fa89b1136e36bc48a8fe78b5a16ac8304915922a58744f94daf807a01047f58fe71fca36bc7ae49bb8a4e17f24d3c06f076e45fc171813f24ca269c2c69312936f0ad415e8978934f01bc00a859f134d26c64a188eb0b2e15944a449ab8ab2297a4d4c55f16d9269e06681d4933f165c5c5855916f12676315862d0105180603680690a99160634f8053009a11a48c4449f893e26b4034806d0a9a269c2cb85591355127e2d985b52de6267cb7a89ab0b0226a44d3849f137615f447d449f934e014c028802100d601b438b9139241a1d844ce84091362190c33c83fd136e127c2608601213a105c55856f5934e159447d56f38b6a160c4d589a70ac615844dd90491339533e1c681db299d5bc630f85fc87370e6c3364ef59dea3c2c1938f02a347094c8d156ef872619cc1d89271056a094c31488e1100e5bb60d0827aadd70f5c1e890849083014c42047bd8cba192c3de56e981de03dc9945225870a4892b14c20d2c515b9e93d82630d4e088c92c81c105615b9646e90d32dc70ebc9b847a3a9421e8ca7656e18dd21542b6fc38704ae0eccb6ec69711b520c63928830a1871a3c12b867521855b6e19a81c30671550627e9540adb3459c8ab885aad635ac447056d7889210aab6ac77d116d1b96372875aa26f1c9c89b56d391c24802b27c45d2c9e238231ec4f90e4a18f2b68d37121aa5912a08c257282155a61d7872509fa0dec0b78551106255a2b67c2b72301220e2e4866b11061dcab66c875249d4aae12b8387075e236e46d96cd0dca4aaab66d1490dc2236ab65d1af044919b6332875a8c831724336845d0c814a6e43e88e3110a469c94d518784920812174c2e904ce0dca446d2031e1918a634b9187111a20dc370862890f711ac8bc4639a17621ec27e863922a144de3489136a45f1d7c91786b8ac7f1c949c5556d812200ba419c7552ad90d8637786e9076620cc1b0547d875e4d2e9a5963f28fa1d6ab2ed65d156e0e54642563b8e3600fc01e831ca10f194434d963a80071c6c0014f8d9f1a144484347858f0a22dab64c6ef0aa1576e1ca81db2bb5223690d888d230d5b1e56f85771a0d5b162268428ac671d3cb1956c38cf613842368494ad83197424a56bfa0b6175c80e55e581d20a6caf256bd8ac615f457656bb8aee4b0ab5cc27d01b609dab5bc0e301ba09eab5ac587233d5ace2b8856d158d5ac643a85d8ad5f083489d56ada5ee2f8ab55c3b124954a6e1d7863a902320448ba463ba2ea1dc431d929aab5b56b428e481b84b6206a3dcc0d903ba1ee2957c74b0d2a117495756a98d1245d2b53c6091181427e304909eac3f131cae048a39146587a2fbc04b009217da8bcc67b22f15a962be8a66979b1a2c3468bccad47234c44a904ead2f1daca8754d78c4a1b729fdd3fb0c2d5226225842aa6a70ae48c052698d124d4c46651a98cee1894a6b91e90bca1b548d4873e98ff03cc1684c75a4d2041a62ec4572911313e8a696a2956331745588c7518fe5a5ca4d8c4ead470af48c0569f8762533a558cc5d0ae22ac263fd69f18fd5a863c09378ad3f31742be8ab0ad3b181c927569b8f0e1d82b4cc2b904a65462b4bc57b15615a56012802903055a4e06584baa62f1f5c3fe9316ad23021c05b568f88a2010402680e92375) (ReplayFast.packedGroup 6 0x4dfc18e88730206523a439c7030b9e174c19b88ab25651ebea0a8df889b756a41a486f50e0617342e98319293a193432286d921ee5132266c5cd0c0e0bb426684db278a083c5d2838b1c35136e17686f50e86136c954927d1cbd136e5278a530b9a35cc062864d0c8a1b6422a944d02ce4f5407a8083228656dc5fb8c850f462e92266c2ed149e0ab6adb83a4841f35cc0fd8ba4818b2e8c2e685cf041e0ab42d380c51e86481439d8737069251c42188457089a114ca2484db1c5a3abc7538e9d1d26012c8fe8dc9029e143c8de8c1b10e621dc0fc87f9230a133440944db818a083c2e685cf240a114c1a487370e763d0c2e68d1d1d5e3a4c28793c2818b083c1a482ad0dea031426d873d2a1e17342e78f7289b71ce43d78eb2818b0d2c32686550e061bec2e685cf0dea28ec51e8d6f1a3a543c75991ed0a9215045ff91f91a7a3a742f884171c7e33d48b084db018a12ea1a6c2d507060bea156c20f06922e8c2e685cf198a0d34156878f0c8a1bd4107834900de56dc1d08768869b083c15687370e720d341a58ba305a22d7c0f38e871cda39aa743ce571c1e2cc41e883c11d0d39b615e85ab1bf92d7e7568e55057a39aa156c20f0b9a173c5af92050e762e7c22b82ad041e173c2e68349174633166b08d67186a54ac5ca4b5f974617342e78b5f1ac24fc46b34b5f841e2e8c759834b1cd60af472d8a7305a203a46ca80f701e636b47538e110996131c0ed92be8f5f51c471685d727a23a4a156d31327e5083e38186f5041e0ab48c446879c5a396c1378d94855b083c2e785cd0e060ab431782431ce90ab64d987030b9e174c03a808127d604ec8aa82ad039a031c9c642ad81024fac09f820f089a115c3d785cf1cda1e2432286f50ed21a1c45c883d116644f41ba87350c0e193432a8657097633145af8b3103a20ab2662cd391ace23046794b9f8b9a173c03d80790c5d2d7e3818e550b5637f41ef83ab03720cda343c5cd0c0e2e8c2e88b5f29fe1a1a5afc5cd0b9e2e649c18d6e8d0f195432285cf0cc633145af8495097a1adc3608687057a2e7a662c663198a359c5cf84cb057a1b02662c6630d0e4e1435b84cb17292d7e662938516bd497609380f11e3939b6107878f1986173c2e686071746543c5bc8d1d1a421c2c3438a829c7b17342e894fe9987543c693481f8b9e1744b6247af8b9e1734107824d219e01ec168420f8dea1cfc5d1925d1cda173437a87430f12083c9e88e6b057a1ebc40f8e171c9e175c9458d60903f0b2438183c1227e0cd4879823f05a11ebe5d186f50e8649747368789041e4f4432a87030b9a191440f82c90f5e37e470385d71ac20f0419a823f05a203dc9d88cc31c15207e5d1820f1cd60af440f8e3c9cd717342e79594903f193432b8dfd27aa207a71ec6f50e8639b43c493c7166237f471e854d037e1c0c89f4e3d8e06173c2e9808127d60894715c1b70669083ea92820f1c1e1ebc72b8b310c9a195c40fc3c105591ebe38182c901e60b441e082170669083e735925d1c5608cc38185cf0ba605449e983cf05923a1c14088ab067238f40f5820f0f5e207c1a182ed21ea4fa2a92d5252a864f5638181bb27a9550e9e98e0eaa4b0a7c1644cc38996330aa8ec6b51cb539b637a8e6d0e7d516e39f87430a821e3a14fc703053e0a6c19a544da8b6513292ed25d26ff17342e9949ca4bb49749bf93bf28e652de8b094878c9a195c1e093eb036a0ab2a39c70328ed4dfe11e870306720cd40db93bea4bb1c0c2e685d30dea1d0c92e8789040a443c9bf8338a83f383ca398dfca6ff01f404094b6a4bb1bd4736c7430b6a1e3a641ce7f1cda0f547084ba394962e8cadb8c82a31346243a08335067211640db93fca3eb095c16a83d9079e59948f34ba397464974a0f91f526fe507a92ecba30e06497422c873527fa4624a3bc335036e0ce292ecba30dea1d0492e937f8f1235ac58f925f8ae2349292ecba30dea1d048fac78f23bb543c6924e6f8b86473a40cc2d50e26095c0fd91e710320bea6efc6550b9a19142e8844f1ae3126c2074c3f9c0e362c6f680d90296377a5d1cba306a60d241d04ba3869217346b893c5187e0ddc7378ba2a387042ca3b50c98c9a195c8649160a31317342e786f504861d048bfc4590c5d450e3268657042e0aaa855d50f0f1d427622a84f2a0c356744974fdf8a82497a76dcedb1f8606547754edb8316068476d499f933e3db40d08ecc933f06744cf4ee381e6550a5b9c45523852876b5d810d258615c4687499f834e3baa44cc559161d1ef6a888d268def0edc8ee917f048204fc9ae8b73133e0b8c4f2880b2b6e1c5c86d850123ea45b40bc8503005e08743ab81392982163437b8375113208342cb83530f7a28724cfc7870cf2267a3decfdf067e0b2477193a10d021ef46a8964917213f7e36f937f0ae22f92771c33f0e723b8c2b28571170a1ef45f24ee38dbe0ec43de8ee3057229aa6a8c3b10572415a5b9c6f7076e04fc4ddd35d07511bde40582e3076e27948bf813f059a44c492e89bb0dee1ccc2964a1d9132202cadb83b705c647748bf833f041a27942cb83530e2e47d486d916d0a02140c0bc802f043a08842c68a1d1aa20ec43de8a5f16e6076c8a14d518dbe157c5e84a1d96de1ef45e9499f943a267c8664a1da6f6588c4cfd3a1075122662d0880b2b6e)) (q (ReplayFast.packedGroup 6 0x59ec747405f867e083402f92b2866b01248a1405f80be08b4024833526fe450e710944903d6475a19ac20d0669017e11685cd0b9e10c47499143238e375402f805b08623a44a238e1f087203dc36985bf1d1613cc25084b11b4602f498b87c0a38f17342e784312372450c74851b98862387c21c85e18bc23a2a19ac3351c0e0f3c0698e83039a368a19ac33f066946260479202a2870934367862ea26747e474550d187b2381a84cd0df22cd3a1e06980df1b412e6e344868f173539b60268051056139aea068db89c7f1b3c71f4d619ac2014432686570776471c6b04e63a46251fa6b0c7031ac1394601e85d30ba2025c082802e9c83073408a4e3f973e549a71dd26300ce47fa718ce311d2d389e7138e089c6738cc22284431d4138ce9488eac9c633a8c2f88e3a9c57059488f4e279bf617c47074e1f887e11147474df79bee2bac590856f161d37de6fb8e15abe6346a6fbc5771a4f15c46934de788523a2a6b7d1911769359e2eb8e290a1e36d26b0cb9924c934f66fa94291b8d33d61259520998b50046d94c39861a4f925d1ceb31d26175c71647af8f5e383a5ccc17502f245525afcdc9285237da59fd4291bc929460e58370949b17342e7845728552916927962726e1083ea6490fa818b03141078787147b19149de4887910e06640c38db087474c4c9f642fb9b16121474642ada8063722107ca3d05f60d24a3882ad041e0e8c5d292831489083e1d1820f0726291673d87371cfd28f6adb89e7949e44cc497431b9b0237f41378df8835b06b419e42fb8e060c6c17d944d07520e9cb1d95b691ab37946f383d91bc1185ea878d10899b090c11242fb85f60ab40628873099a1bd4381831921ea397c5508c41072a185a443d1e51b65133643982fb0e061bd4a9683a88637173c2e9831b10e6133411f8225110e0e9c0d6927a910f031418d84cd10e60ccc17d82ad0cae1c0c37a831921a2083c94186179cf61b3c73f420f8b9a2e946208c8506f2083c70d44cd863621cc19ac7031c550c6e06285cf0ba651cc18d84cd04860cd218dc7030c2e0cdc0ac93e703ce01ec03c831a8c2f0ccc18993ea8bbb08cc11b8e16899b193432286d70b8a1b6219ad48704490c6e4d994730666432217dc2fb018a1934322831b26fe1b6218dc5cd0ba6461a17dc0c50602177417d43018dea1d0c366874085f7031415683010dea0bec39f86d327a50c0670782fb8da21b349df42ad818a173c37a8607099a0ab43a1873f0a5e1e3417d8301097a1b4c4f3831b066a359c2ee8dff1bfa0f4c3b988d50f3e16c22eec03f08aa26cc38180f502ce020c11e9476866b1bd430387430636115438185cd221e0cd419c85e1036e4fda18dc5cd0ba608240fb86070dea1d0c22a80c50e7e1b4c385866b0f1a1c0c51e831b06ea1dcc46988750bba00e421f80c50d621c0c2e685cf0ba608148878227067217845268a450c2e359c44381df03ba018a526ca4d07b239442f88e30949b38cc2f88e62947b075c18a944c93cf279c30382ad0dea1d0c062873f06021e3487b49e7818a1bd430382ad0e7e0c0436982fb0e864f449e687af07b2385c2eb8e4e89b7123c205430185f6031437a8607055a1cfc3c687430c9a191436c887302ba0c042f0937f27a2136a4ccc5ad1d2d136e32686450c0e031436c89b30d62195438185cf0ba6136c11f8225058a0a7c041932d2c76265c84c8a2f12b2279c0fd89d5097e389a26dd3cd0c0e511c4398703066a06dc26d45e18b9e1744292842a8603181c15686f50e86193432280c50db221cc0ae82fb0e7e1e3435885cf0ba60204218845108960c0445581b726fe4f3426dc23b28921ebc0a884db009217847138e2301c217c49fd45e18bae07ac7468e8b01c2526226dce150bae38da180c64d0c8a181c06286d90b9a174c10293cd09b6175c1808e8289b7387c180d11f079e1eba17dc0c50dea181c15684db0e7d0ab63038645018a193415686d70e720d24a3884cd13321c2c335833f05f6234c4688875102e17844cb838f12b2280c0fd8e290bba143c18042fb8e160bea2f0ca3d0c0e1914062864d055a1b5c3c689990db20cfc2668a4d1f2213942f04a4d8c8a031432686d70f1a1c0c4f28a310756576c4994a3d8c0e1914062864d055a1b5c3c686d9099a137c2f0c5e12b7a2baa4ccc6070c8a031432682ad0dae136e26685cd0f1a35842b78d1c855b0acc19f84cd018a19141a484db055a0a643c68a2f0ade280a26dc7030b9a266451e89e5071e0eac16bd1b90ee50ab61a49471018a181c26684db0f1a1ce436982b3067e0ab438582d705f7486c3b9838f167d0b5e46b883d05ae30d459f839305f60f8a16bc8d7107a1c2c335838f07c60b5c5ca82fb8752512a16bc8d1102e234c403887503f638a471385dd04ea0bec18085af05ae5a32156c5cd1ac230e45cc838f0e1e486c46b883d07c60ab4a25460ba4364864a7644db8c9a191436a91d101ee3e42266c607018a193432286f514a6293c26686d50dae3d9c39f91d101ee3902266c0c50c0e17346b985cf1aea1834305864d0c8a1e346b684cd18820d24ad484db16be1b645d190f7149a076c5904a4d94a229346fe8dff1b6605341a18825230a0aec5d24ba38c9a191430386d91ada17346b9831521ee2c849e881db0f5d2d7e30386f5099a3104ad483490e06) (q (ReplayFast.packedGroup 6 0x398401d80ef0586055471b8051047e0aac439861902b23a3404182c726210b0e08e800725d250b2155c2ab017a39849bf8e2105ea04740a6803500a208fc439945101de00ec37a8431238e3e4c04142ab80920114526411d817a398411b82331c9e4dfc710400785863a3405e8e61029a001c6ea80fd066a047415580e310e6393a19ac0bd1cc217342e982ed06690aae07e80471d1a02f4730814d006a173c2e887c70f9a1f4c8c28431086a3a2c423842a800f02f4730814d079220940038e2105ea0d0a0fec5d30ba200ecab6400785863a340038da30c9a195c2e686450ba64dfc7279187221e3a4436c8e3705561ad41448a84800f0f243e6804f017a39840a685cd0ba6001c710803f238637b407f811d05da0822003c3c90f9a30fc72782c31d1a18642f0804f017a39840a6803505ea09fc08e8ded000e003c8e187a500761fc46c5826f03f930fe05e8e6126fe388413f81c11bd9186606b80e11b4606d470343c985860f2430c4a4d9b4638dc40fc23f0536458230cc2c31d1a178405e8e61029a00d437a918500963a2c30c844b089a1d0a30cc03505863a342f080bd1cc205348c280451b46012c74585cf0ba212e421445e18862110421a85e11d1d0cd617a82091c410b0e1618e0701ea0b1c1d142c3817a39842e785d3079e0f647498e831c9e1b4c4558e3700be0a0416441ad8b9a173c113823b046e3a4472786d108ae18ba05ed1431d6a02f41618e4f066a381c0ce80df0c3206b48ff81ad0586393c19a8e0707ae39c41e88e8306ca037c0ce814b2286362c40f92dd05da0e8230cc0f101d6362c6d1881f010e028a19ac0bd01ea05940f382c78b8a3a4a161c2c7017906b605e91431d6a37b40d68d8b031a18647278335149a0b0c7484335a28637b40d68d8b031a03fc05e87c9023a053c0a18e8f29723752161d1431d6a37b40d68d8b031a186472783351c0e02f432b82c300ae053c0a195011d1e375423c94a706560ca4a408ee28c33036c40f945c85870cd470382ed278a388416180bd1bda06b46c5818d23ae450c75a80350c3203446d1881dabca519a30cc23528ba07ec67a86b10c310b0e05e83351c0e03d46f681ad1b1606348a18eb500b6517440f8e4f04960b0a19acded035a362c05e91431d6a517c40f8e4f058f092c07b82c385a21b4c74941ad9bda03fc8eb80bd22861f241618e07285a052c08e82ed278a388416381ad046208d47278a4d1d210b1e05e85cf0ba210c402d82c70e763a448dc843925223a2c3ec84290f86128425892951b450b1e078803b1d1e387c89984371d22056c745824f21fd0b0e05e80f122861f2498985c1251a3a3a0d6c0bd01e237b407f91430f92381ca16814b023a0bb49e28e2105ee39c40d68e4f04960b1c93d83a0835b381c0a58ded006a037c3a387c1035a368ca3f8289051638dc1938e82835b00ec08b87010e06174c2e8804d011e00bc0e78114817b045c01a87010e06174c2e880bd1c6e01241e483351c9e08ac0d68e0702960f4474182c30512368c026881d187e00ec0478e41005d30fe40e81ad017a38dc19a8e4f045601246f380351b16207c61f481d866a393c05e8e37006a01241e4822b035a381c0a583d11d060b0c14481c71b450b0e746881d1bce1d1c3e086550c8a0b0c40f8d8b286a368ca3f8ded092a543240ed1e51d2506b60d683351c9e02f471b91211d060a1c32686570552059432a87010c8a079c24a82a3233e207490cc191034e37b49658d8a835b0cd472780bd2242450c1e48eb50e0603b40738d8b1b46207c04380a3031a06b46f65121817a38dc19a8e4f04560f240248de7006a06c46f681b7037637546d1814324624d8a40fc5cd0ba609bc9538e20866b450c75a83351b46207c6c591211c0e486495982fb040d4ace0c681b11bd948668908e07066a02f4326865705623b8a890c3351b46207c6c58087228602f471b83c90092379c7468eb5006a052c9bf81991c42081c11487470fd61f0405c84bf03c1207e19a8da3049602f471b83c90092379c01a864d0cae17342e986f5293a03bc7108229103e29cc97482c71bda0a04158808d2242381c0a587470f8202da890c16503ce49dc1dd936d074d207e2e985cd293a388419a80bd22861f2432686571ce20bdc90180911bda03fc0c7811d0296050c7038dd51dc60ca41584335817a38dc1e491211bce207c703814b1c4208a4074824b058e0a0419a5121849617342e98204903f02f4a3343c99d1a038c06b80dd1c9e368c8c48d8a817b379c746824122c202f407180d71c9e0a6c6d140bd817a0cac6ea814323ae00d48c287d928d502f61209161050217342e992190fb21f0c1e48e4f0536368c05e84a1094a52747458e21103e08d474843c9864e3a0c2e682311c42448418583c91ce1450e3ea921922854a466ea85cf0ba210c46f391330e763a4421c8e8b08564a2e28a88aca26710c438186fb0b9e1bd47478437281244ca6f3d28b1d1902ee2e785d100f603a407b80ef1b463a346c580bb094212946f3528b8882511c39d8e8ea3cb1ad439b8e90a28738dc8a191e4a50703840f05143a2860ca474187fb28e238840f59345039e368a8a1c22f22863a428f2c7d523c9486619591e5a8d637528ebc049008e38dc1958dd4a2871cdc7494155841a0cfca39405f9d26017c0a881551c0e) (ReplayFast.packedGroup 6 0x4f443c9810a88a7173c25091231c1212943e740018002001c22984d10b9a13a69dc8e0889a3001ca0c85cd0ba2001ca7f80b30c9a19542e686450b9e13440af8c3d09763a6c56a8ad30c122b5c36a865b0db11346059864d0caa30f425d8e9b09d203b432685cd0c8a173c66e8ad515a6182456b84d10da913a60598c3d1b7e00d474d86550c9a12ec66d80d7008a17342e88dbd0816114474c814f088617342e78ad515a6182430693110b4e13a26decd8d006a336c22186550c9a02cc25d80d7008a17342e78479040e4f4456a8ad30f6a3a64306814f0e8d336e2e693b91d2d114e00080b3000e010432686550b9a19142e786f50826114c3e78e3d283212ec75193d115aa2b4c481860915ae1b543a1878d0db24c44454485d828659f23e2c5cd0b9e1f123e7d4191c151f1636890ce8cb703cc268c78d03cd114e20984350002001c268865b0caa104c32680b3097a12ec00385cd0c8a173c2e88ad315aa1f1424d840b1572114c22884851b26364430485a915ae2b443c686d48f8b001c66e86550826193405984bd09761f3c42e87c515a12176076885c8f8b1c0432a8557159e17342e8840f1596158ca4d8ad88f2716f48f6465b8caa193405984bd0976378432d890324c64f446d98e0d0a1a2b2a32dc0d7097a19542e686450ba2126c6c0840b010e121405284510f76383443285a9099d1346380865502d6155c209864d016612f425d8acf09a2156432a84130c9a02cc25e84bb1595134632a808d0826193405984bd097610d406b85cd0b9e174432d8479090a102c03d8453295e1f1443284d115a62b5430480b11b25196e21a80d719b5000600380010cb637843df84db1c16035c9e88e0d0b5211046de84790f2638242528cda9b8719ac38590e08f27035c2e7912309421e4a6dec5cd0ba2102c03d80b08f7f37840ca8d808cb7001c3df865a9b473acca8e8ea69b1701a40f34c3d8b9a4ee242ec5a703cd1efe00385cf0f7e448c2cf8d968f7f001c00087bf0002001c076885d0b6e473a485d0e51159217648580ed288211e461e80d7086a06e466e81e70b4e133c430885d0fae30dc2a194af1be6373400592ec99bb01fc9ff4cdba18e150a485c90b187b136c6f881911b86057ca2789b38b7a3a9a485c5cf0942448c25287bf9bde065c0c88e731b7e4ffc9e886f508a630e43a144db8b9a174422784da8cb7377c9ff42ab8b8243da085c5cd000e1744988840c8187013c08581fc8003001ca0c81b3000e4f4405980070c9a19542e68001277212ea000ce0b1c1a11040618db3029e0aac06b80070e0217342e791231c12129432d81fd021614b46e7851719b6337471e8e0f0c1a000232dc0c305f736cc0d38d808187030c00342ab9c163834059864d0caa013c0298c031b9e12ec32d8e08818704149ff807f024d017e3df80a2800f001c02f85b51d25001e74780071b7a055c6ea82fb0556030c07d913312150aae28a85170555242e0a4805f0b4e06b609987dd10f214f2061c701000e36f40ab82fb22663754747805f0b4e195499881270256381c03f940902aa3a2c28b80c31bda155c080818b15da446c2b08563157a59b42dc95e281873a3c0038dbd02ae375417d812700fe50240aa8e8b0a2e058473081ad2662381c8998149008e017c2d382c31366368c48580d301850bee74780071b7a055c6ea814900be169c32a86451d1a125461e8e0701c2379c08282c313663d146d181e11b160bec96f87e89bcf1c0461e805f0b8e191432a84950aae30fe3c4919e987b191432a849500be001c6de86f51086467c2de876098071c0402780530a592a160269234817b08b41a1405f950a017c0038dbd0caa1c042e78557017a381c6018c3d0b563a3c74993f908aa1cd439c8e8b1d22398461f926300a224842f88e36987f1954322849d07b2393c369931c987b001c6de805f0e0219542ab8a85007a174c2e8891721dd300e05e8e07000e36f402f87010caa155c0828a850c8a3a3424a85ad1e8a0bec5604a8580be1954380855713660a8c70349b3800e36f40d181a11ce2362ca5d89b324c529360819154866b39f460140bb8b5a0684560405f9d26017c3c3810d0669017e74980bb0b9a173c2e98a4d1d224f2c05e8e07150a393c1648281187a39841e7805f1d0622ac71b4c3d8e7233d474785af1d1902f60038dbd007a30f205dc0071b7a00f47498a4d1d2202f405d8e07187b057c0d981e7037a06fc03d807900ce03b407990c923dd02ee6ea81d9150a393c439937f1c4208d4a2482c905021ce41258e8f1c3e0b4499787c101752a160038dbd07ae0f647388c391cc129365cf8f431c7e1cdc0f38e4f21a23982423c6450dea30e43b143c985da43d219ac0071b7a0f2457d83351c0e062c0d08ded1c76362a30cc5750aee32d21e4c0071b7a0cd470385ab0b5a3a3c7468163079249746c545e1a87a43ea1e4c3351c0e191432a809f0342127455f856d15bd0cd632280071b7a19540af81b303ce37b407680f5187a362c17d8195157d0b1e0af92e48587013472842ab9d1605562e785d12dad04765be80a1194102f600381571b79001e05e8e6102aa393c86882c30556362c076811d000e195432282c7092a4862161c2ab1b1603b41d142ab817a0474003818d1bda066470387032845055608e800702aa069c6c54155817a)))) (q (q (ReplayFast.packedGroup 6 0x16241618155014e0344047805700b60164067800103761f3c7068dfb1c4e38241f38517083a5414427800f04251f3e3e794671b591f3e125864d0cae1b4ca2a82ce8377029c068808f0e06373c0dd8d9885871c04161852c837706ec19e4589814e03742c48ea701ba023c70580db2cf6394a2c4c539019e473c22a8539014e036c068808f019e366c6fe84b509e61b4c7084539814e14e42d980dd011e382c2e18ea68a73029c06e808f0e0214e429685890f8a26cc7054539814e023c3e785f1109621c429c85bb1b9d21c62dd8e0c909700041fa881d8caa191424e45398b4e036c068808f00ae016c00085cd0b9e16ec6cd8dfd1c121e4c40f83e70a2e389c20e8ca51a76212c1fe88710a7117c605380db01a2037404785f08f9f029c06d80d101ba023c0aa85f19c1636a440e8e5285871124a0440a7811e360405381bd1af1029e0478d81019e035c06a8d8f1b0e16ec0f387930dea05940b38742811f016c00080d901a6023c053943f1af21e4c40f8d931b0a1f3c6c683e70be20b0c6be81c91afe04044438953083a4c84a0949538f9e363428a85171b2216cc22a9356910f029c06c82c31afa016ca1f80d31af2023c40f8d850f26364c3e78d8d0be2221c00083e7009a033c6bd89530a2e364422a887692a74b844564887800217342e7803f1466175c6c142c3814e036406981cf1af1029e04780a723120b0a053c0a7011e1e4c37a84d10e7a1b4c67a40a781a6029c4438da50002023c3c98dab0ba61734a4e8d9d0bae00ec06785cf08aa52e44a98d9f0be228d443b495380a221da443c4af0f8921de8dd88728f9f12c43e2c5cf0ba240ba3c9c4570f890f261f3841883b3015c09840a7a312023e06f8e8701c2394c25a80df01c2394c00081d90a16395422a85111b6e058c1e48e87019e00ec047864d0cae03340e98e4d0552029c1e78e4283b3037c74383c90f2607643e781d31c991f3e1e7947b1c8604dc61c8db68f27013401d808f22aa04ec6e844db844e08e411a84da8c1b1b34279400781fe4472000c00727a2000226dc5cd0ba6081470b440f9d5a08d471441fd8f4a3ad40dac18729b904560c2810381fe518a000c0072832000207dc5cd0b9e0c0431740a78c9a195c2e785d304820894882832701ee484a000c0070b9a174432280010caa35c2000c001000e136c05394350585029e000800709b6501c2e685cf014e38cc207944108f24ffc9dc806d0f2604547568ea31d36371c2868ae501f6040c20b80c3099e37d443087cb264d03ee28691b7292603ec0fe8df4822b1e4c2e680070e024ffc00084db280e075c32a85cf110e155c08a812f0c1a171c3c487cf12a65a5c06291930e46237c8d681b510ee13e428e49538f1a4f8243bc78d10ed1f3e58c8ae50ac62bfa0dad4070e0219542ab81b50c1b173432285cf0dea4b0cb4d93ca836b501c0eb858d0b8e1e243e741158e021954000800709b6103c37a93ff0b9a4ee43c988870aae02040369465280e010432687030c8a173c2e985d1022a14b4017808f097608140da8953149a30ec30681af15de1e243b04c3b8e0219542ab8001280e075c2e78b0915fe171c2b187891631183600085cd082e2b4c30692c8949b2b7457284171595254e74c8dbf1bae1434a42488780f647fa43bc41710ee18245898ad30ac6160c57e4877963a2b5c2c195808f9f17342e78add035e2bcc5788aef0c12171c3c695828f27001c20793ff00f600048ff818b033a36c232dc19d1b89103e207865b23f9114e0c584528cb7029cad4453f809e2932268c6f50e85114e0d18de8881f337400343c981be03646c34373987651fa161c0e128e906d601a80371b69040e7568ddb1d35000600381b50002040c66e85bd03cd06beb5e966c820717342e8807b035d029e71e80068003000400385cd0ba2366ca7f94191c1e114c6fc8235006e01340208e0b0886029c9e88e0d058637f4a0f84d101c60dcc3f9932f1b9e040c8aa808f06360cac6fd83c9250d0dce071886127a238342d484d308f212149398d808587029c705804d0082174c2e8840f01ba3604047802f020621cc053804d0ba2174c0208e0b081e03746c0808f005e040c6e793d11c1a16a440f80e905861c0432b87030b9e092c88884471c12389c29685171a66164c0e980c51c0a0dcc274c3af1561103e229881f014e37ec0248e0f1c16110c6fc8235006e103c3d387ff1bf6383c11a85cd2772389c947440fa7a238340a4946e814f383c70584431b6613a46c080dd014e103c0a6814f1bfe5a3c706440f88a637e440f8dfb0092383c11a8037008217342e887a51d6a14fc6f0840f2a0114fe40f8dfb009a174c2e88097238600bc6e780fb2675029e70584e91b0203746d98e0f0886114c6fc8235009a01043268645283e1b6418d89530a7e470c6e781a7028617342e880a7081f11e4207453f9b02221c53544e99b6613a40a7865a89d3382c27480e31bfa207c02685d10ba60104047802f0e021c0c0e78115038e0cf2274ce0f08a637e411a80371c16110c274918510ee4f446d984431c1a16a4286853e89d3173402584e88cb74f4470644d18dea14bc3a14453a8e21bd49e88742836b000470881bd1b5906be20586550c8a03d49d7410b8ba61744026808f005e1c0438181b5035e0452000c0070b9a1744000845329fe) (ReplayFast.packedGroup 6 0x264408d892292eb19ac4828711136615e449b838f0eb6234c44a89490076010449e8951092e12f4b284949920a24f44ba95d3129611b42ac894893df19ac3ac89050e2226cc038806f00ca00ec02086070af224dc1c7875b11a6225449e8497097a59444a886cd0cf64d3a4c3c6890d71253e4488937129e224448e8683120a26cc4c38a490d124bdc3038a1511c227bc8ba8725075e282c37b89b8942b198c01d804110ea22542ec86b72a52274a4c3c9870c0e253c448891d120a1a0c38889b300de01cc16889510cc6336c50a893912960ebca4d96a92d6224f250ac9051366336c49c83af06ee0b54b54863d11c2251c44a91732cc224fa4c3d2f7129f22444a78891123a26cc34788910d06241401d80412326238443a889512a2198c30485d90d6e12f424b893c923b4ea44aa48918d06261c1c58891142a4ea4493880f1366435c46590bb2326247250ac1fb120a00f401f8daf0f0e290a448c9870d0607ec50a806f00e60b44482838b17364a2452481fb1366224451f919311c221d491e89d11af6526c50c8559144d22464d992f70c0e493c44890ed2dc626d466dc263076a4cf25cdc9b311a6232c43a90bb249e181c6be4a15920a01bc01e803f008201cc35882bd05a2262e80c85111edd261e341890500de01cc4c58993142a0b444c882bd173626046bd949b130e15644c44b9b93222414037804100ea11e41fe905b0f12262427a84cb20b128564c593a91325262e34189050e22486c46590bb131626444d9880f2326263a4c5c9050e22486c469889513661a249c28a832b12263a341c905136600fc0208683131617c444f87190bd6264c4c88607126e1c343448a828d071a0c4a689050e2a26cc01f80410be2227c38c85eb0bda1874330894f12aa2e6c391838f27151a0e4d9803f00821a0c66d88af217628542f887190bd61874520872313dd28563418905147228544e68d99144a1e246ce4d998d0628e450a89cd120a169c038806f007a00ec0f38919023602840ed8ebe99b71a0c66d8a391b32273450ac07100ea01cc0378d7b142a2414a4d8559144936663418cdb1472241433a8d990f0e367648c803d0076046c0508ecc9b3326cc037803b008201cc1688a370d120af435e84cb144a1e2466ed05b09063bfa66dc9b3007e01042f887190bd636443038d928d0700fc02090d711a6225466e8cdb0e3217b433f868299b7337486b88cb2176234c44a89b3146e364c3038cda8d071d6448289b3007e010434187190bd615e43038d9313a1337686b88cb217626cc020889f101e33726c9c689205127ce7b883a893df26cc8c9876d14821a244078a48920b24147b889b3130627f44a190d711a6232c43a90bb232627e47d392f72d3a27d2482c9431b263dc44c189b3120a27e440792f713f6181c344924f109222cc81449059b263dc44c181fb13de270c4d9803b007e464c4708875249e182448289fb01421e1c77949ef9af6526c4f989ef0abe24126c9c5f113e936460208a39113e292242ec04710b936362bf89049b0b187c39e4d83a5ee253a6bed2f7232628fa6bdc68100760104236849c9af30ea4a654d71a1ae1d6c1c3897e9a77011c8b24cdda32628ca66dd19325ee28ca452c8a5093930f62e48e1c98773f6c17b8ff0950b0df4b2c49b3936622dc51ac593143b166c3bd810c93cf1dec45b49b39ee2254e4f3895312b1265e2b2892e92a7280c830892f0be228ec4cb807100de00f401f81fb0af62754a4d8a2f03ce076c7ad48ab87fa028477c48a588d213ca443c39f23b121de20b912e90e30e9c2e0484f935e17c44dc484b8cd619cc4a64833810e034402f9690903f1724452880123cd1fee927837f21351f3e33f871926451eae260909e8f2b1e249d046cf8e360b7441945f18e3a599a2e0c71b05ba58322c4c7891fbd14e6028804f0e0a0cf21d1c051009a197432882b084ff111cb2b421382ea0bac9324211a6864b1413f410b80fa01e408840b581ae138a053c7510eae0e9202acaa700aa2ab438b805b8ade2ad202ac717156a2a9c02d8aa50b06015202dc719155e1c6c5458717156a0e3c02d8ab70ee6232c85d92010b1a2aa202dc717156a2a9c2c280558ac62aaa009c563154d003e02d80b5011e004c6e7800f0076033c37a931303ce473c03f807d02be3d0c07d810b0e821b3c02a405b8026003c00083f50caa191402d80b5011e004c6e780cf239e004c05a808f1b9e033c37a81bb014e1d0a05ac08f0026373c007800107ea195432285bb00b7376406b8d99092a49ca009c01300b602d410885c50b821bd43a04211819e0e8c00941bb8caa1c04151810d943a04343d540b58026016c2dd80cf2625029e32286f5284a4c4a02dc013001e00041fa86550c8a125493b4055a8ae368406b8e528027003c04780a7011e003c1098de1020206ec0478de1001e00ec06785cd0ba6016c6cd80d5011a37f4a4e87931bf20154009805302aa112443b82c280ab174c02d85cf11560752009c001011e38241f38e0f00aa016401c8dfb1c4e07ac009879510a21feca5480b50421084e047800f0392366c06a92e91bf906ee0678f1c814f382c06b94351b35016e01d85d30ba22a12007c0a7001e036c0688da1011e06f46fe400f90e614e405380d1011e033c007881f2626366a02bc50f026d003e43985f10f26)) (q (ReplayFast.packedGroup 6 0x252449b893908fe0fdca4d8789128624f41fe905a87ef54e41fb866111d511fe1c688ea86cb01bc039807100ea0d941c8838b11f10d9608c86690402094c15c868300de01cc01882cf051e1a5c3a5803b007e01041b290171dee411c72285fb03f6175ca85845b08fe2604340849c8bf71a0c037807300620b3c100811905720d941d8904500ca0edc42743658402046415c83b10d0601bc0398031059e0a3c2f88065007a00ec37485fb109e0d9448c46e98402046415c83b10d0601bc0398031059e0a3c01e803b12fe23dc1b2c6611f023bfc6a8818d06ca3f2a330c07100de00f401d878903ce3b1c1b28bf48bf7046410083b129da200485d96a882331a0c037807300620b3c14785f104021a5c3a5803b007e010451b8119136a221c4c889510716094c337889b03f626dcb5f8eed2032405c40f875f08fe116c24e89d082330a3c2f88031146e1c5c10086971ee2264438994a106ee0b54417882d234e09cc43a8867102e2394374892313f626ccb4182ff067e04642ec89d11af6468450c45ed8cc60ec434b918d229a459a2f4c1a511d50a3e14780310d0601bc01d803f00e617b4167901d0bd23bb22f6c0650062292415c8200851f01940188a4904020ae40328f711326255414780650062292410086970e961a0c037803b008201cc129866903f60b2c51c905b1dfe396438c85fb0bda22c44e9847f114d0a3e2f4828e8bf700fc02093230bd61984a7d45e980ca00c452482010ed61a0c0378073059e1e3c15c85fb13fa010401e8f7b0bd2142c7bf45fb80ca17ec7b88993023627f22fdc065124d17a601d803f00821cd439585bf0bd6125c51c89d307fa17062429058851f0194147892687f70bdc17a8f00851f01940188a4904021a0c0378073059e0ae44f9803b1dee0e444aa427385aa4ab2091c20104a61a5c4c0899b23ce0ecc3b788008063019410085c1076217a41298697056a17ecb0388e122520a3c84a82932346239441e8683127600f401d8031007e01041cc878706ea40747c0905b1dfe396446183df046609cc0688087029a0664862847f014a1ed43e587f30e8e048c1fd948a8bf7170403290950e46170434186790f0e4dec7b8898e8b8317a410082b507621a5c03285c10e4617ec33c85f10d0624ec01f878726f640740fd8a328bf71ac45208d910d2653b410688011d5621aa2e0c2010bd20e2c341893b056a0ec435880651186581c47088e5100e20f4a7683df1b2217c43c385c112310e6633c8717073117a6032891c8b8300f40eb83d913620bd47c043f791d601c4037803d0076252c0f381db137a48e21ccc7870ec508067b88683040225e44ad806512f601c4037807300ea24d49fa89650d0617c44b9803d007e36bc3c5857112dd080634189650d621a0c4ad806512f617c44b9806f007a00fc0208073059e24d40fd82bd1315046630385d70e8614bc28940658d06019434485fb0e1208044b28f7112b61a0c49a90d711a6225440388750732239c03786b100e60b2c3328759007a00ec018803f057a2a0c86088290c0e096412a888312e607ec8658a431dda3dbc1fb94df02321e42100c20105c601942fd87090bd21704b1d8375067e19b446b83b1057245a22f4c5fb0e120194344880b0bd1220e01f80412ab5202e01d80412b1a125a2f4c065126e17a49c488dc8bd301942f4962f128d17a640582018bf61c2403286650bd2220c7b8820112712456038806f00e601d44c1857d11f123c61c182d691071a0c49a85e980ca199434486830bd2257c1c382572382236a414c683007e010435c91e70c0e556c4b945e98bf61c2403286650d1200fc02089d9056e3dc44bf8d71298a234c4d788950cfe53ec2f447098e121c3438585ed13e917ee44183b1105201943418f7111e2260448a88dd22961c942fd89c6922b4e2403248f18af23632441c683110520a6341882911072584438c57912c920a603286651052135e1be82d7876627ba032c9670082227c03289890d060b5c4ad893512e607ec341893512b61d6401d803f1af223c216bc4d71286019426b89f500e201bc0398075122a094c34b89890e9601c4037807300ea1dcc44188d310ea0b5c050847f219623e216bc77311a6201c4c482530ce2135c13e81fb13050806523912a80cb262423c806505ae1d64438406580ca005c00a801b04010b5e26b868312ca0b7cb1d833f0e3600f401f90e906ea262416b894d1232230c05086e12ac10b5e1d882df2c760cfc38d803d007e43a41ba84d705ae0ad44a14a158d365bc24c4c98909ae250a4f7c25b2db9262626b89ef1311282e1c388da93df1c6c4e185ed13ea1c2c341896507260ad41d889d905ae268c19f82df2c75262633984d70d0625944c1869704a61c3c1cc83b111b628344d18725101627aa4b3c9fb09af27bc26b8f711312232c87690bb0d0647044b3895f06fa18ea4b3d0bb0d06470492544d78d0600ec0208f711312232c85d96ab12ce258c26b857912c1259e34192010bf6259a4c4c5790082227c3868759243625d414c878d13120e3c3b9856f144926262b7898893df15f449149758cf624f24a7ca370f9e27424a4c9550be22532341cf710d0517b601f80410cfe17b2482c1db1ec922468df91748d072244482894f0d0615e44a446838d0622444a7897513de25443048d829367) (q (ReplayFast.packedGroup 6 0xe7c86646218d02441a0bfc01502fe4642305c7170ed117ee3218649097517ce1cf8f248be3483439a9162842307ac108431d8e360c722f5cb9d0a7917a600a912522ed163e31091e08b17005462e41fd806607f2003c0d3000d0dce06983728a030e3c1c98a5688331f0c42280b9001a1062277c03301ba1e9a183c16308a21534399873b08060c1c9928501022512a609f852c87f317cc44e84a687ef0cec92183368137005404d86d121590d7e06586ad1d2906d606c81b485ff058c98042cb86921c6c171910f06390a6622e868b094d0a161428d6d0aea2c82142c5730afe2c3a13ec66904a60adc13b410386fe095c16a81fb0e2619bc46988d1119621d4403881721da432c13b96b904fa0d3417f835f087e08dc0c6814d02050a0e0b7835e84371c4c1bf82570ff6225c1e68a448057009c01581828247032480183cd1fed03261ec907480eb10f41ff4073806e49aa038c149026501be13280c90139010626584c118a500fe3c69640807b005404191bb049a1cfa01dc01501ee026c8dd873e80631bdcacc8508803719dc31292d88033005402791da802f00e4241843b241d00567b88017003601d403883f907ee005400c8607006229244e988831472182452095c50b42109a018c0190c0e005401f8041006200ec14c89cc8077005401883f9137e01c44e8868312c2199409192fb11a62254ae084c713960ae400c806f00e60b3c1fb803f00821e0cb5f40318032181c341806f00e601c416783f707f2048c01f80411106212c0188951126a253449f82b925f65afc4698783112a587c4a540318032181c44181230e1e1a0c037807300e20b3c1fb83f9007e0104018897912c625cc34589b721825afc263878312dd00c600c86071106048c018868d0e1e0fdc1fc90c1298a277c2638593144900c600c860711061a0c037807300e20b3c0918017007e28dc4db83a90435006603880150246006401889511136253a018c019002a048c00b803113a6255444d87cf147100c6b5192fa80331a0c03883f90246005c4bd897912c61c3c3458a831269005600c83f90d0600544b1807113c21a3400b89e30ce2048c01892fb0572234c44a86bd09962774a8789d6803301c4341806f007601040398019007a0b3c66e403d87f2005403889e10d060ae44b1401987f2005403889e10d06258c15c806f00e21a0c03982cf07f201c4037807508f213bc8324015802a1a0c03889790d16048c00b897b0e1e13048608934802b01bc038868300e60b2c03a83f908f213bc09180410506005401e8019056a121c82c401980e2005c4a8801912a90a0e1fb8071002e130425f8a49050a289a01ec03d007600fc7648ef11df60bd414582891de9005603780710d0601d41fc847909de00540668282850b16142b38a1880331304333806f00ea01c41fc847909de048c01e803f00821d2438780190eb60a14243902705ee3e5a142c03d007600fc76482f71de10a0e01d80411e76121c75c40198982199c34c845d00de01d403883f908f213bc1fb80150d060334091801900e6234c4658859112a1af435b8607050a12a46d384132b16571414182251e4d0a162608667007a00fc14582850512562c71c8e851b82389419382f51cc911fe32e849888fb0adca7543f98b460fde018895285331c642f5407180e2048e00b8915132501c600b80310d06010444f8071149e25ec51c8dcb12aa1e8c1dc89b880e3010444f80310d0601c4037807300ea0a644be91c50246256214cc041113e0a644fa85630b36284a14cc2990d0621c46e583f70af2250a1fbc7a30af20ee44d14299802e1e0414c867b1b96010444f868312ea27344b087a30772266a147d37103f643b446c41238e1e182a00bc68300de01cc00b83f7059d005e341828f07ee26dc0918017007600fc8288eff04e240721fbc01702464e7a147c017051e0e644a8428f802e00ec3418935024600f415c90511f0217a477f41238ef6048a00bc1230ef6005c38d828f065b190c3b0419983320614769428fa776048a00bc3a102461dec38b80170be201c40398075077e372c8d785a10c5e153439e42019eba069c76e41238062280c01885f1147608045118d7b02463dc400b8a2f00e201bc01e8041125e079c8308904840300c44cb40178f124e8c147878929361c5c2f8803100de006c03980750402280c4e189fb0b0a163c00b89d709de27e4214862f098218247ef90a5082e27aa100c0310d060cb44be8a4b051e526c4ea806f00e6256416582b7040224ba196d49b0d0616142c783f7065a25842b0896a87ef26fc2b089da865b01cc2f880750e2e1e242c280170c5e01bca4d858f09de0a3c020869907ee272450c8a1707fa1eaa00bc58f002e006c03a86a3235e162c284842721fa0cb430243f789f60a3c3c4949b0e2e17c403980750c5e1cf47ef852f0ac227444e383f9139d0d9638d9374851f17c4018807300e201bc03a91c50b0a284c48c856513e9080601d80411155048e01889d507fa280a08cc66f103d01961d9825b2bc100c6100803102320ec47b88065126e52848d388e52d510196100803104b60d4c08c82b9051e17c434b866906f2527c9b48801115e116ca8c95c108fa12f403281231399019601d80410d021262018cf7106ca080408c82b907621a0c037807300620b3c14780650082) (ReplayFast.packedGroup 6 0x31564ba8b2385722c8a5efc2b317be42da5ffc6a72b0d2f7e1eb9278979b41f41ec9010979303547904bbf9f5a0f647d04b9d891e52d25cdc053088e020a4e6c0451e3509be13789cc80bf017ca6c4b998ba61914381923706392e5e21f885c971b03c427a4b7f9ed621747d1479b808e00d43cd87d3251615325b9c8ad24ea041a5b8c039241d1bfe37f833696b31f4ca35464f8ea6193c32387510f1e1cd436c4a838c8a195424c44a5894a150c99f83c894cf03743cd8747186e1ed4a6c84bf014908ae5338a83047208ac81a4a8394ce40b4117904094cf08b411d82372061293e11d95a29497036402581fc8a1f4a14545837914ad004687991ce80173a7c287800b002225ea524cc750145291e78188331e6129162888487034e2aea520ca41090a12047874a438ef61c5c3b08643147d290685084871e2128fe0df877894773cbc252905e947308cc11b901c946f0f5c1ec906c946706ac7754a2f83223db2372c38704ae19cc3728358928f1c644a344ab858212aa513c2bd164d28964a6881894471c6c2e792e28b17059407a858a9417095c5054a198ce65b7a50bc1490a2e14f24a8c04d12a1284e0f78202835b040422081ac9407195432684ba883712942a1933f083527f6078844f29c5183622b860c93f7178c88749f98a2e27d607e853a93e7059c2a6468385aa0ddc387868293df4a6cab447ab875a0ddc3d549eba3660f744f1c14502a6146a4f0c6ad2d25277e80284871dcd27760ea80cb0b49276e2f1936e93b3013c028833a93af182465d437fa26a532a147c2d506fe0a3a4eac7170ec9274e26584bf15ad27465858ac109822b424e7d61118b509c613889cd8bae26c2020c04118aa31da020c0411896131c62149cb9e8220a478849c98c96190c73649c78e360b7c1cf8e4893632dc44d889c729362d645b8857b14cd26c64d88b8c938f2dc4b528b9687030e0413949c3a76a08124dfd2f9221e268a4ded10f247d26e638d83490e7d26de12d83b306b926d638f83a08957225442c84c72cc20afc25584a70872398a4d9c2d506ee0d624d8c57114cd22461598890935f000c38d807d048e0c4488649a385ba0d2418e421b85aa086a4cec609249d266e3448257057a0ebc1bc949f11064ac44579550932f01fc91649938492093c18e49918cea451a4c7c78f0e79262e16a8c3c9313181c106885a92c7088c4b14983895e16924c0c3af22924354933497f8616080a0d6c149035925f606e950092f7537c241931e92f304040b94975857a0ad45df49738b9a1c64383496b8e461c9437b896b1a7e2bcc1db897292df0cfc10696da92d71c8c39286f712de1b845bf921b119642ec4b5927b24962f7a4b5c6f70e461c940be896a92df1c8c392896f0dee2bcc1d5897385c6279438b893b21b624bc695855f0ad234cca4d8ca492df0b8c39287230dee34fc1d88bdf2a3e25ae695856b15e5259e16e831892cb058ca7049638d4a181421080cb07820ac41328261128600bc09d957492b30ecc938495791c61dc447191750e4a238cb54855d12ae169c8b393510d2a25642af8ad722e62bd24acc8e32d5215744ab86950d2e1c944ac44b1889212c4914495791c645c44b193a911c6459c67b880f12ad258e4b1859f2752238c4b2861f24b65ab24b2c59f2752238c86e877092c7238c92549618e2e187c8f193a72b0e449c39e845502d200ea4afc16f2449256e50a861f08261cf4297851892b32f242cf8be092af590c8ba488384ae1a2415e961b2a31205611e957c8f570f7c4ab88b48e531c4c0fd88830e521eac1e896091029255605780b10046494242bc66910ad12260198037057a09d20f2c0330072117433384c10911078e0f181e50105254e46091572401215e01980372c7907660808c370fa60764a3f453f8e4e105c348846309fa215c2534015802a14fa4a8c01516e5253e00a91c2929b00546b0494b802a2e624a4c0151339210600a8840928f00548d44407802a101a4a1c015257924fe00a957a927b0054af6493b802a56da49cc0152a69124e00a849289cf00542734937802a31f249ac015237505de00a8176925f00549aa4627802a189a493c01523ed248e00a915a923b00548e94919802a3e4248ac01517fd241600a8e2e9153005445448f7802a42c223ac01508e911c600a847091d700548ae48e7802a441246cc01521fd00be00a802e8107005404145c191b2121c2e048d99df6120477c4811902219b2455c8b72d9522760a38130912f0ec4a6747f38e361fca443cd670001220e1bc91f48177121405d481b8e9a206a43dd5a12a211f2e33787ca800f06140034307a7a20c1a37ec6fd05fd0a66260829890331d5c91140b5808a02d207dc45701f51ca61bf8818869b1c3c1a646198abe18621cdc70f07350d8634b836088e715bcb5943c988660f22037c47300dd08a6114872890e3034ca3f484f8ba221ea425c689179920a60689690903f1c6c8a743198e360c6218fc71b063d1d160b081630e89202e1c294f28ff71d3caa647f385ba4c1a3e7c71b28b11f2e1bb94e689931a2c26447ab85aa596a3d3c71524dd19de33b90e68e9319a48ac473388ae4b3200bc039297d002638d935e800b120c00487b5014a001400680168e130fb4a7f46e9890606d2351cfff079e41c2280c3950a011a0e392947c8cc3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41240864e9381d64272747d35d07411d1e0d9874698bb0b741d0486d8abe15d42b88c908e8f53342cb81cb10d908ae115874690db167c43686f9227d21b674785450e6a21b462e8cdba5d644fa62eccdb13a23372436c51f1ba23a4443692eb0c9e3fd2436c86d18ba558a748c75724753a3e2cf86b1213a019ca5c872b1d1e072c88a83a09d1f1d5c1b3894b1fe93a36746855f0ae22f42746cbe50aca2f4a6b3c19d1acd389e8518e2720b525e604689789d173a2c2ac856f17d13a2e5f2856317dd3a1e79192bf1dd53a162d692829d07043473e90492596267a73ec10d241a4e8434095c30162290455d8ac10ab22afa738c81f074d398677f81a71f01389609b8fb49c4348342288e3d2b8529167108a451c4939467308e630afa15ac667486390c6176a720d14b229a261a4efce5113bd36660c581a11b323b5a594c2b9057a2ca2717c5c32cf60aac9818e2f1c823b5c0d38f549c8336640d38f4d0d6a3d5a6cccd991da538be717819503223b22717c191032a3b0435a8eca9bdb38bc7208ded032e3d2a717ce411bda3d826f5c1a3031637aa6d4ce2f1b523b440d38f4a9b5306540c88ebe99d733ac6d48f6884e71c941394cdb8402037435a8cdb19d706746754cdb8402037435a8da919b51b063608dbc9bb74d6435e41839bb626c2082c105030539b6a0b93309ccb37bc7f74e498df20ce271bce371c923db271bc19d1c6d398e7308cd599aa15946734e6195962b642b18ace9b3b035c0718f2e9b23036405240dd9b3a36447b540db81b603748324e57a1e64272728c48509023b92727ca130cbd393645b822487ef164c1fb4e4983463e3a71bc1a91ffd28760b4854c87ef28741fb81cb0ef2190c2cd8e369c8f144482c4e4587da1422720c1a91bda06447dd4e278d6a42821fbc59307ed12369e8848c945f389c517818b1eb138f624b8681241a126c235840c9c77554c52c839315690fde35890f307ee168c84e4e07830a066c7ea4d7b88d24cb21fbca1d116e381c1fb80111af60f143bc81d502ba1534228905487ef381c1e28a1d263246bc3bc933508a20fdc2a64e399fde0f3c8214e37a7420432719c6f50e061c044934e2f833a062c0d08ebc9c4f0674517ca2f1f852f260c6818f1e110fde0ae816907ed1afe35f8bc896674a141c88b3297bf2f7c85b8fef07aa410a01ec0ef0079389677f8f130d6a3c421fbc8b707ed38867c08f9b0d6a3e62003cf2d1efa3f2482c8511000d37d67c0851120b536f66fa8dbd1ed138767b48ee7148a401270bc6b109d61b044e84e078b26166c1e28a1d0ef2190c9d08bb498ab1ac4a9f8c750ab63152702c0e9007937d60ce818b1ea937c61b783a69bdf3e040c28fca9bdb06740d1818b1ea1379e14d833a9bbf377c0d181ab1db9377e7f181a11ded376e3048a689bb311a4340849a9baf0e9c4e9447f8c9611fa6eac2b9057a0f645234dd1a7a236fa5bfcbc916fd21b624b802708de21b26cfc5ad2b4d33769c08d9f19b928762da8a1c9b9b166c0864dc785be5a026d5c1a31b5537060cb81ab1da136b61bd839507222d3a100c2010342067476041999b5a06640c38ec09b7f191432a84948d832fd435a86c086630cc41584dbd83223efa6dac16325aa35ba6d8d191233d273602389cc96ff336c5bf8511200e3f9435a90049ac311441f681128e8f35843a39015046a41026d6c1991e9936ae0d0818b1da936a60d38ee69b4b51846d0ce01032e3782501d3f9140533ae0d08ec8878f0bcc7f99001078e3fea645c9d117ea1ad46d04a37991633ac64584c1197102b62ef80ac87a728dc1e949d39b4a274c0d481ab1d7d369e5428ab09b4b068c0ce81a11d89274e77081a71ec11b06360819d03163d5a360ccdb03223f020a6c6c10299274635889d113a6131c55c4da19b3a3dac774818d1f81367e1ec83d120e536760ce81a11d95366635a8ed89b23069c7744d8d96b21f1a6bcc2e50bd12e5e23884ba907f20fc5cb47ab85721eaa6b8c8331e150bce6c69073079641b2178c2f31eb63d7c1788f609acf35e46b84115829604520f8c20303e2359a6c6c3cf07aa42024e6c04b139905360a68f47028e3d7a6c3d30b2a4135863a38d609b071ebc18d89b09afb00046c38e471cae09c470b4d7b8b46039267bc64b2d812dfe5bf8cda987733dc83683d7207d2dfe8078fe116fe30ea1e9cfe91fe60f4c7fd46bf81be1afa66dccdb1ed12f265e486be9af30f641e88f828d83052c3604d719ef20f3c7ba4bc981c62f223a3c239046208dc115901e801b00e43a387b5090e531c006920e9ac308ac6b04d678ba61c1a115c227276e08aa6b0c2330476406a66dcf5d0d6a3daa5bfc4bd16fe1ad466d4cf787aa0f648254ca5806e175c21f93e28f3710e43cd4c3ba01e21747d049d793ae32e2179cc3b05e60bd47ee483f80b233dc6524405838a3f2a002c48329be00143da8613107e10124bdc43b12f505360a6814b02863e7a6a8ce5d1cb61c1a5cbcf7d20c6416481f8b971f511ba67e58eff0dd2416a69fc05101052e5e11d8b9699ef034406e8f2c994b3b0475b8efd1df63b3c06b8ca499bb40fc1e7905299b73fa47f68f9d194b110c42e46c182a205147a446bfa52e3c7c79646318d8218c435f4c7d8b5a419263ac2bd05722caa452c8a509e93176323865909352c9615e82b91649) (ReplayFast.packedGroup 6 0x420c84683d10da64132702d2d30e85375684390130b5240426ccc1f7003535c6385938a80c718ac0314cf99ffa16a47fd4cdd8c3e56a266dd091199316ac7ff4cc79a9a322e2b58b0e98bb18e446546c5abba57ac63c45458d8a151262acc550ade15cc64c4c55998e15b46914bcd8002329400b8e22977f15dc2af8d5697672e142b48b56971b33042b48d4c96ff302c5ab93711895291e2af85751965291666484bf19f1272e33d865d04d233dc24e84e521f5121e00084870902363a365c2d717a5151eaef8c328a8b1b2c32f4217842e0cea07cc5970a8e173c41f93a9000e28f43bd9351018a1a3c39186f701f231dc5c88d4928222c2a07cc0f9107e4ea40039649139503e641f93a90a8e15149ff8dbf0b3e03e251bcd5d07fa32f250bc73b277d0ef63bd83bc939b0eec16449cb9a1a157c57345478dee151a4dac70f182d242e0ed8ade8a8f151c9d4890a934f1d2c391920923250a7e3c38679053d242e485810c93370f0419b497f875a597a1a7c34f010525861d5813f26b9151e2cb80070a8e2c2c428d5f71a2d1e6e2b8866e8a8f001c21485470cdf157c6864547800e15c4214cae70ab22c0220ec3af07622eca14fd6790db613944a4428f8f362fba081c66f051d02ee46981032d99018e31292c71291001e003841d10a215142a3897f2a7a1ac416485cd0b9e433c9d6937f0a2a258439c8063053e280a031c00107ea17342e785d10852018c51b89d10f5e062c9ec92d5017635fa031c00107ea511c01c8ea31cce363c7058e9704760544243808f00c525fe00083f51b7d2586753800107ea17342e786f50d6215142a387a5219e280c5d18a36929f0c741d4441d8b3e107249fc3b1075a2ada20ec83f0d62001c28a88510a461d4417f90ad0a8a0b24140841d0e2e3fd439c851f127e253c7488c5c929f4eb40ea95e50675107638b93ad0f4a4124a9e899f13a2107249fc705136911ae235849a8f4b013470241138f4a044c2638c8c92171b3c1d248ada0fa0f3c84b446b88d6559a428c6b1000e11542cf8f328f4b132c0894287a0720a1c1458f28883b3e644e5890b1f69106e21a841a8193032482183cf20ad106645684190fb1018e02587a500c61fe442883e726121072408c10128251e6e6b68c7918664f6c6b2475d8d1220423a3c74d2b751cae21b8a168d7f19e44b0464f8cce266a314c3b10c5117a60a193368bcf03b47364411848e25fa1fcc04d129d0c864ec85e886131a3491942eb8e3a48ba01dc45500750ba601a922a83fb1a441fc414d81b207f208ac755127d044e67984c1198103e6275931b01f1016e553805b155902be04990fa800f001c61c8113015e04549399049107d044e39c8006815f001c05795ff0556044a057c115015e001c0a685970e761ce46d1810d25d61d444d3414d800e1cec39c8da30b2e336c08687510642269a08ac0af000e044e2cb87390e76043471090490e5503067458bd317ae15745e840af800e1ac42cb810d0e72412417440078b2e04340578751147a0bfc06093030e8e02bc35880c10a8a41245c692730b3e4834ae18a2f13a22f348088c7d000d02be2cb810d0182044c0578a471ba22552057c0c105d649cc175811301824c0c3a387350a3e1d743af8cdb022a02c4057807906120094ae18205173226d418e41158e8e1b042a385450a46148428f859f018214540a68b7f04561b0470b8114829b1d4488484110e0e179ca559214822b1afc4e6814d0f360f645df864f1f0a3f3c83d907708722cf42ac81148f373ea47be905d0f36418a327c3d9177e3f3c95c8f3085d70304a1a874702260304981851f0ea21d746e8870719b60b741754363a796364a175c3630741044e35880c108aa167c98d40c18226165c5da8c55148a0bac06087350226193c3a385970d62291ca0f8d990b9a173c9e993e127961564ae64a45948a315651e80c1148f1d4417f4a458ea2030452291cf02ae01e49f582fe948b1d1c327859f01821cd43a8811305fe507c6cc89d11baa394a327c6b102260ba62cf84ea8227030408980f902c649f409381091ce1044e3a882ff01f34f4440e40c18b3e20fc174811301f21d1c2a380c101ce079a060ce21092e165c32780c118a903e607c883f8b2e043207cc7470b2e044c17480f92742388424b81bf1c7103e607c864e8e572914713464f9b5239f2174c1130b3e165c74a41138b3e044c17482eb81ce473a174c13f0226473c033807919ba1ac4645864f0e6a1cac3a38e330b423fd43c7875f1c5e0b741d0921505d20bac2f395172b862744523883f1c8e3df2523c2bd057235c41e68a469ae335c479b4cdd837e044a645c45507d703d4279411382261d1c2d0859f03a61ac4749872b0f1e193c3af8735191637441f58ff49917322c66e43eb809a4ca49878d78822738f43af87510d621d1c66d872b1b52167c28f85450e6a044c64584eb0612104470e8dd51ca626d47fa43098ea217344da897282271514291851f0ea239846e8849709363fd41f5836302260c241d04e618ea21ac427980671c66249c4dac363136938f635885a10f1d336e29181d48e8f07242cb859f1d361514a66874719b606c4981810d274238f471ccf1918ab31548328e6113a1336e74d87470396336ca6680f91d05048e0918e3920ad3a7e0e5935c9d371d1c74ac6b109d6)) (q (ReplayFast.packedGroup 6 0x395ca6690f31c6638e487d8a4486b70ebc1ad91749c734b2c7638ceb075e0102719d4cd0f1e38dc9ae83a49c4f2f94b778b84906320c44af420f841e5912711c7731a8934a6694856b1a6d2eae5d58f08936f158c4db4e2182c617820e0caef161e1c94568920111be46b489784130381379e35190849bbf1e1c086431b966e02c446a818b0635228e45189b7a7522c32451c3af1145083e86a89b68383285420b8b0881d303bc10740cd812e03a40e08de7019933e67b380828ca3192432886d4998f2c2c65ccd690afa345a651cfd11f0e06347824c7387622fb2636ca030b4931461259512950700041fa8a828aaf24bc2ab4c4d80fe01dc27943fb9d8a0fec7774c4baa4233d4126c24d0e85311e044808d1d75309e30f84cc984b39243a04c0d8c161e3a1e5d6eb20a20f2c82b43d5981a3f1c1ea8fc4981b0f5c7e647e592f21f9494a405f810e017a082c70f0d2e4e2a048c09102093006b1c876c97f7331c6b64bf99dc206547dd4bb3972633c465f96cf17dd2eae0d08ffe850b0a1466046158c2a32fcb0a8d1896b33e34285850d1f112d2e07b8b4a96af03c45a5d347243e4bca5a0c5170831284ea588a1329010e1e5598b1d070e29aa519c1a31465291634095be938f3f9c7f485a91fd50e0e6008a9d163a0e0c55947cf81e24b2a3b4c113148919b638d92e286ff2d643f341158d4204520c0c1810dea19143b4810d030209ae0bb919084173abc2d58e1083030604105866d0c161a045a0826b0732182c340864b1e4a2cdc1bf89c70f9e00b40148509103d0dfe5a58689057a53440b5950d06fd2d2e6a48cbd0ac2345a1bfc37f16962bbc2b48ca086ff35146118cad15f607ec1bf8dde969713f431c91511002237423b85510c7e117c65c8c0b0716479a135c60b07321a041358b419a9a346c2b08cc0966f2e145b7856116ad09ae1358bb3166e06545a0839102de220c6a44b3784d62ecc59b8b4198d615a46254b37875e489c8d388e52d5234d44188d48966b1a24b1885508cdb11d43364991857a17021b1c363161519b610581811e4a182c1cc86490d0219b42ab85071d1209ac6f68955024e36ac4cb90ad13be377c5ab82bd19791ca68878e748cdb19b40c08f2504160e64305868104d654344e9871382ae07ba336c18104160e6430586810c9209ac33685571bda141c095466da83a54344e9426b955a2c3c5858ac10c9e2992105c181041609ac3054555a9d22a42135c64b2261082e0c0826b0aaa082c639855918c1082e2aa820b0cda1c6c3b486810ab2156c622466d8aaa3c9430583990d022d02105cc6318b214c4105871b0ed20e64340899084173c946368bfb168e07ec1c590211ffa082c89a8e268aab15543368559169619b6688856d118a32da2aac8c50aaa0e6433687130e5215845b5864f1a011ca62ac8c8e8e270ebc392855b0ee2238444a87130ab22cdc64c47138ab22d42336cc0d0cda15b45b6864f1a1919b61d78c9116aa32cc2988379057a420cacf904c8aab3c9433685550ab60ebc1cc8c248aab0ebc39284fd0ab61dc446f88dd21a615544c58baa8cdb1ca43368399181919b61d787250ee223748698b3507322fe4389866d0c9e309a389c3af05aa5b8c389863d16d92fe61bb83790cd91ca66488c0916aa32bc64f853106ee1ca47fe48bb85aa0ddc45d4bab8ab230125a0c9911682156c6234b419322156c6268b4118a22fe4b17952b11c22ac42d2880712c653b45d5499198de318c6248b470d1258bc265914d132130965a98ca7194653c46034c0d9a5a327c3278b7a966f56bc6c9498b8e9e262a2aac55518192cd66128555adc626c2135c26b166a2314135967f0732155259acc610ae22ada135c8c504d60e642aa8b350ada15c45514b35968a0e44553426b84d62316340860a84d73c941cc855506f60de4530837906ee0ebc392877111be46b433694fd04d60db2336cb370ada2cd22aac59909d633e2135c12f03df0b741a4962d247d0606086847504d607bc3c7810d030236b47ff8df70aaa0ebc33688dd118a2bbc70bc57d19fd231639285992c724522336d0d30f3a23140c58b0b15c21c34336418198f235b458683af030242147ff818b03963f526d6c1812be1336e332868925552d3e0898d6a84d7043423a81ef0f1e09aa396cb7706f2317a0f7c10d08ea07ba361c66b271507ce33992aa83df07cc0f786c289cb1c349c541ef89ca07cc08681ef0e5a37da451c8a314c91cb61d78599169e15f45328ad10ce61cb25a7cb6f269a3344396c69514151b365ab857f14c907be69b8d6d03de1b2e2cc8cf083df2e4c12b83af0eaa1a54b6896451866238446e90d30dda0d64aa282d3197e11b492981ef2b511b0e63c8555955a15f462d4545a69a1b2a272c1f325390d3e1a8834e89bf36b471d41f3821a11d40f9432389ca137c04141f383e609ae5a78cda83e704342cc8b4f19f21b340f9826b09ca438c26f89192b4909ae7108cf904d61d54889426b80fe598a0f9ccf90da61d540e5817b0aa607242aa8e171c4615147f183cd1fe21cb438381f304d60c8c15341ef8e6e1b0c36486250632197c0f791869c5f072c0e2935c9c4f16ac8374b4faaa638ec1c88577169d33e667c85ab0b5a423223ac17d08e9388e66d8e171ff138866f6847315d215cc55d4e1d8472461270bc5ab0b5a) (q (ReplayFast.packedGroup 6 0x2fc42fa95af2a7517d645888b921a6200c41e880a88eb346c2bd8cc0836f06dc9d4820e836f083c00881b708ea1c5c2fa8d351942193c5be4475836e083c008871708ea17d62368a810742178e1e082dd2b524d7409c89e502ae268c4df85e30c4d11d60db801108ea0ebc1e095a925f2181c10682232db2358c5c7864f197511d630a962b08ea0b5438a83af0c7911d66058c310c9e2cea139c4f908e906de10780110226579c38b81b71a6a2f7415c837b04b64ad43b783db115e0cfc3a186071b262df20dbc7252bce044c10781b72292238446e88e5100e434c41e85f50e4a044caf3914911ca20f446e90d311c244a41bd868104b61bc4af382730692580cb578e7484e7579c13982b9225a0f6c106833f1ce9185668b8c930c9e2dba0dbc7252bce044c8a488e111ba239440390d3107a06dc2facbed10162cb20dbc7250226579c8a4825b0592580c464820d0bea0b741a492f92db60ce40db815717e917d612d88dd21a62384403962b16fe22d4aa58b3a8a8f26b48c992011562258c629454583161542196c16f10610a3e0b7954085070e844ea420f841e0a0c008828f1a6e35b468c84f90e4a0cb41e0880f1aca1a3c1d7914911c223748d28475186656a44c492f8865b1c945f783b324e22374869832d2b52181c30f8d650aca254c3658d4a865b1b142a3428f9bee0cb41c483c1051d0e6e3b9875b0ce626c2196c28300220cb497c95a90c4a0e9c4de432d85060cb4407831b075e0d741c4839b0afa4d321cdd34b141a0b543478c2e865b0e24147c57d0a890a0e0088283051e31ec1e08d6b1ada19941d58bf1249a177c61a428f841e580414183ab051e35a469b872522962374869801107820eac2ef8546851f0a3c1c48283078234d400885df04e50a3e1c482830cca0b5c1e0936085073854008832d06360a0c63b8c6518f22ac4344962f11c223748d2879d07360a3c5fe4283998e0cb418d80110d121db447091a50c2a3594141828f8e36263c97c86072ae10a0e19686151aca34dc18d86890eda238443a80110d8a30cc14782d50d86357c38c82830c0e263a141c76d11ba434c47091a512a617d4678820d0b3252046a5825105051b0e4ce8b928c2b0c6c344876d11ba1e7447091a500220e6c2be8c170d1256a497c8607041a17d468a432d80220cb463b8c6518f258bc46e879d0736177c5fe432d80220cb469a8d690e4a0e2430a95a925f218741118d5d022619ac6b846158e4a28a461882730e1e3e9c4b18d5d2c721b0a196c011065a177e3c79252865b1a24362832d1a6e30cc392876d2dca2e4a196c6890cca0b5c2ef8fa7065a0ebc3ae45df97522f74387963e8b4713e43d6435d8e1a26d2196c70f0e1630b2139cd6b18ee2fb41398c30802300441fb85a30b360d743bd871726f222dc5858d3519de35245f6846309fa177c1df832d0ef1177e63b85df02de096c24bc3ad13290d7600896a10022166c1fb8b0b038335242b58d68802307049d48010815b24ec9ce401180222bbc57084f903822c3c39280ad0a5e2c2c344876d11be46b428d812f14ca0d7455683b722da49b4325873927410d7615e87250d121db4472883d11ba434c46f91ad04ae0ebcae3864f11060d744f591f307bd11d638a88ba838300442978b0d15c200a42b181c10b322bea014cb0d15c21c345878aef0e4a245c58586890cca158c9c58afb06ea11d46d6401180524ea4056801121e64c644c08da912ca4adc24b861493032604879916f21f5260601493a9021a00a49d480ad002246443aa82ff074e37b22f8d4451c0112367c78fff030a3f5218dc7250e4634ca014c981005202b4008831b136e4c6487985a505a24504b018bf4863743cc4dd4029945e1d444c085a5263243cc056801105a200a4340831b2092182c6d48bf50e721cd41d0921f10a254fc35680af091a2e6218dd31921e625940b192b70bc25742014d31921e60b443a880b11b523b6c4b28163024e1ce417f85f10052081418d4a2fa1e602b400889bb8f1e28bc7108eda9303260423685991cae1d5487980ad002226ec38b91390d0246448718a45092a1cd417f84511ac215349a4815d17ea50d40ea83c12c0526ee3c7919121c61bf451749b782c649f4093839f021249fa4c0c011015a43cc05887551b52464417f48a3a3aa3fba2efc37b18ed0bf64058b7d2ad22e12177c8dd0ad61e7471141138d124982056c0ad02260bbc556817d15f626dc57042ef822602b4587816b11462b82089c0ad161e2bbc39281cb16161a24089817d0b4a2bec879931915c253342b18b0d05a21db42b0914111ba2b0453f8f2b20920ae41d88a970e7240f47bc8e4b0e2a0bbca8a4113815a2ab4587868915de1c940e281cb02d626049ae8a96815b00440e590f3015a53340e291ff275226ec4e940ad815a044c79f417b8aca3532089c0ad0b4a533498c90f30396004408991ff05a23b1c8a082012a7e31ca089d4cd21e607140e5801123fe3a3c4e940ada99a43cc30081c50392072c0b580110eaa16640be817b02ee02b49d482fd022637da17ec0a91bad044e089820f98b615f463c4113ac0220ac1d78d3719e2083c5f740ada99a43cc2978e571c6634e46b58d1b19e631ec27c80ad07ea48441bd811326ba30d2089c2d50e2a046c78b8f150a260f3c17e40ad815a177c0898cea9c67) (ReplayFast.packedGroup 6 0x442c3802917ee350c67d8d5b051e22148d3965d2aed00a6082802902de0e8c6708be308c60d841bd806487471c941d184c9851e21f447183af2c890e8e8758bca805300446978be90e4a00a4673878d06f61c944ac88dd21a6237c8d688e1234a1c6c1d9965f0dde26e44ad86071182354a18dc58706350a160088105050a161c1d1858709920e243c687251ca21a541d78683229215ac2be88dd182a1e744dc87730c4a34222bfc6071371147620b915e820b00442c98105002214742c3857e8a3b04140088587099315ac262c57d19f90aa620b86910e4e172c27e8463051e220443f8859234a46b425684a70992230428c851d0d661314307932f10361d1c3e0825f016d033610e82a9019a0ac22efd25305fe4922272c72509ca2f422bfcd2f0aaf159468144f184a2466a082c011020a0f5467d8c851aee1a2c2c38d5b02de118c1478881110a469c3fd8ba4894743b41d686ed2c650f562c383a38ad60c6e2be8d10820b0044082831a86c731c41aec56518bd0c6e18d8c5f0aca161c638431b8b0e0ebc66a964511c22374472880708ee434c41e828f1aae202c5c442ef89e20a3a148c3af112a44a412d82b92b8259342518290820b004408282858b0e05ee2b5857d18b1041600883890e4a0ebc2b58587020a15f468641058cca1a245068a0b0e1a2db2014cc2907022fa2008c029020a00443bd811d877e1de432193a0802300a408280110ef6494c1414113ab5a44da082cdcd005304149d48028820b044c0148105161e2bbc392801116161a2408e839f29f229fc3b688e114ca2254ad7954e823b04140148b0b161e1a240898aef0e4a004454b82fd15f61db4470889514ca0e2c814893b0c0e2b8438b939d0e86158419f8ac1118629fc10992f70a1255ac1b1411380524ea40828aad020a2c3c57795c70e4a2c2c1d7914b11ca20f446e90d314ca0af4441864f244e56c41ed4029820a4a940148113023a0b7c0828b0d161e2bbc392951f2bfa29fc53286972c0e0ec415a82530ce6238450688070e1609dc6cc8b0680530414014411d820a2c345328673155a245c58783af14162864347869514fe2c244b18ad082270474ad98112823b04145868a97161e2bbc0b5811302fa2bec5328c5d21ad044e0828b0d152e2c3c5778683155904160bd8105023a0f540894105820a05ec089811d050a3cfc518846d0aae1c5c9d483bb139a2cc41ae4285820a05ec0be8f3e823b04140bd811d17f603145188757076e24bc336411d820a05ecafd8bfa822704140bd8b8d05fa0a12082c11302f604142bf867b25ea1b14089857f0022041418d817b05be1d5cafe811d129a098c10983bb109e45e4932922108b611bc1d1816b05de34dc30a8d4a85df34a42b58ce324020bbc3128492823b04742ef86cb1a962fbc27e825307620ad4b03863391c22374472880708ee20f41ef85450c665bb2365c56b1c4d1b162bf81050e3605ec362839f15011b160bd810505be547c008811306361b2c3628bef0afa2f4a365cb930afa2dba362c8bf041a1b0e1db92f88aff044c082817b274a05ec08981050afe2ed22efcd3716fa5bbc5ee457f80220c6c16f951f274a15fa18dccdd063515fe2cc8bc711c2201c36185df2dde15fc5de46c38d9a2e4a30ac4fd0aa221f447192012326536c676410582264ea4089817b002257641d495fb023a18543618d290e4a04145168bef03020ad41d8960703ae437a361c94d04260eec8bc93b5074623aa30ac17b2bf62ed22efccbf2b6a2fba1cbc8dd08ee565c2a841058ce615ac611810517c906de0979280823b2e4c2b58b84822705ec0db8397023a34d4392839f29f2044c3b688e1100e0e7ca7c8bed0e362a0465e95b5172104760bd81b7072e04741eac68125e904760bd8397036e0e7ca7c9603059211f46e38b3707223bdc08e80a10e4a2ef41d895ef2d3e411419f818703960f5223ec39f26f911d6a99833c872f06dc0bd839705fa11d21cbc47d072e21422a3c46914490e5e23e81b702f618542a386890bbe1b148a888e1100e1b2c1cb86c3072e49ec8b6960304a20654a8c46cb8aca2dba362cd07170a046c15e83b705c649ec09c82c917ca47f41d88f788a8f151c30acc170aca308a2a3c16b0c2a05d439285df072e1b0c508894b0a8d1b0e334868909fa454431c88dd0aca200445784770aa20af431f84630d7a546466884bd013e37622a3c717273a14241f8956b0a8e3514857952b1a8d18565b785651709177e2ef85650ad2324a2efd5cb1a0d151e5c28be51a8a581cb0994ec88fb05ec17e81b686bb05f43ab81bf232244645fa42fd876e24ec9ce827d8a7224ba107c8f72b3106de0db80110bbd06de0db8e171a6d06de65c95d902f600440868725036e30cc68c84f90e2a1c943a585991802238446f8807112a205c107951f05a61e9c61e94f7067e357c6b2861d2b1d083e5c98bef176609f4aa7847d03ee181c96d8d5e836f1a241ae8665271505ee10793a902f6083c63b8c6500222d240db866918f60af439295a90c0e364c72088af2bce42ec2a341b78e2e0e8454089ce82f70bf468d81b702f50bf610793a905f9178e1bd89ee85fb06dc1d788512d520ebc47088dd11ca201c23b90d3107a0bf223ad5f519fd06de10793a9036e083c38b80111ad611d42368a81172a0e842f186692bce)))) (q (q (ReplayFast.packedGroup 6 0x230c1ef9057067e480c19d8f0d038a061c7eb41b78b0e34bc673828f1ab61c9490088e111be46948d6927b05c60eec94f81b71aa60714ad59136851f161c3ab83b712760b8c6ad8be9076230a409c94c11f2a343a05bc011016e161c43d8d1084bb138433d849a83eb105c42c91a5095a58a489b40b7802200a40d781f50b0e02dc12e857d19fa2db4392920124365bbc46f86e317a246b41dd832c84bb234c46591a5217648041db893b0eae4be44dc925305fe083416586070c3a216c69541f583ea0c6c00841f5805200442c384c503ea161c900857d053230520fac3a926fa0a3a0d7c029002209740d781f519860d842ab846305be13f490088dd11ca159423b883d0aa215140b5819724ca2ddc5eb8273876242ca10fc39109fa590c5e591510762094c15a863283eb15ac0d7c25d005200440d78cc305be161c6738d2f171207d44a68213077649940bc920111c2225434a8a210f1a09cc6ab8cb50cd20af44c386070926353c9c28d530d4e17f440f821f07e200ba0fad20111ca20f44708b8907222fa41d882b507be1e345f488071712355c0d09698835f00440d7950f0b0e34420d7c0110052097405b82a9035d033635082df24ca53e41dd821304c625348bc893d11d607d418580cc835f161c0d78cfc85531a541ca82df24021c9447088dd112a1e743b9857d0b0e34245b689f10ce65bbc272919f042649943c681791a1a546c249425d8052004412e82a919860ea42518c21072e3042251c38d07520d841cb8b83076e43345f183b1056a41143c682c8872f13f4900846311ba11dc8be855086c7153c0d78d0286c3153c73142ef89fa4804231839685530044014856b04bb161c12e850121b109761d4858704ba356c3c68b891aae0af41db90cd17d20b241d8904484bb161c30b828f0d2a097459c8c1d0ce61c949c5870d18290a6638788dd0f3a486c2be8b6c84bb1e3414c90cd04b90a66387921b25f62e1a147ccd916c61c94b7790cd178909ce22e920111c2225442c878d1aae199c26082990dce5704b2884131aa62fa4303921684bb232c85d9201183a34b45ed870f07621d7205bc5871ca1028664480a116c500a60088591005101964dc83a0805301940148011293602dc2b48565188902dea4d858718b215ec62440658022164c014875100220d84251858700ca097431195e3016e548c3a78d111a0a2de464e828f08c6105412b8675110255bc690425d8e361d4405b825d2d0a05ea12ecd111402341415484151a4105eea91817b1a2102de674856519ad01961b084a30b0e02dc139825d05de15943c480651a590bbe2b282ee865b494c9ae852f2b910bbe27c86950f12526c38d82ed06f60ebcb2288e111ba434c376851d2a8a01945c3425d8d2a1e24a4d83af04ba59141778b6d192234341bd83af04ae19d435086bf255e172c68542738f12019419640b78b0e0d841408789293627541ba80b70aca15ec1d78b5511060654aaf40b78d1209cc2f18363016e32422f1cb6b0c9e323a264c3c12af109ce5b0864f190d097e34a836283cb1c941d781e52c8909761b18cfc83cb09cc46e416d8b96269a05bc37b0cce0ebcb05825d04be130422e86890e4a48043ba88e1008a214c0f280b702da0b6c1ad44a38f120a0a196cce519be2d9c1d7832c86c705bc1b14497a6d21af404f845b2ce1105685794db07e2288a05bd20111c2225442c872509820a648c08775082a0b048c780b686c3178c2c383610c1e125c2b28be717b62f141bd83af0f161c9434a964511c2237486982730dda2e9caf18bbb2a8a2caa24bcbc317a213245e743618b0e178c1b086412cd2188c24b86812bc6128c34c85651ab234c43418c2a8947159467444978c8218541bd84970ac20dec2518b8a8d070eb412d874f05aa1c54a50882f105a44a4a7b91df1aa9185630a8c8c8c83335c6828d111a4a0a3c3c5888510fa469c320949b19391906688816f19ae1a6412d874f0c82347487c83752ae50d86a4d85870bc61e24906868306c215942bd8cb3193e19e4392876107021c6c60443618766096c348816f08c60d841bd89948d230ecc6488cfd1a12593cb2246838d06321c2b48cce8d0715942bd8c88894756d433a84a31001147646f91ad0e4a32cc604895b0692147465846238f1647722f1d49b0bc5183e5f5856517b1178e2c387890bc60dec30784972a4615a4688461599d2158466b45e39096178c307c60f0ad215ec5e8460f977615945db45e3875e1ac414182c913aa0dd412d860f05724ad493b85e28c1f0ae41bd86b10ea20b2472d925305ba0bfc73285ff82d60ae41d69573105e43b48948837225a25bc1ed45e3aaba3bfa24bc25b191a32dc655816f09fa118c24b43a384b60ecc958434f8e360d3a10cc2190c4617fa1a7c34f0e810c26352830886bb264c8bf402980520a162c8801082f715a464e410597fe258a014c0110b2604140088587005205ec1428d4319f6356c642828f10fe13f41ae41b7a15e06dc92c435d94a61a843c6880f00ca35d44a38c410e4e262c6b94285850a0d74142816f0bc6338434a836388c60dec94d96c906b50a166388d2f19ce0dec1d7964511ba434c1e08b89074e489484285bd03163fe20bdc58702f615ac18d83c107121e341d3918a80cb0f049ae89b902ae18944df40298022161c1428363050a) (ReplayFast.packedGroup 6 0x1e3c251c717094503761348ceb0402147426286b501ba1cdc0cf8da9079a072c763426984d215ec6f68023825647f4011807721f509a628e811b014e1e3c38b84a30a3a15ec13487370d8213163cd885084d315ec6de80a104d215c42af859f098a333a134c51d0af609a45fa83cd0bc60e841dd96028bc7359c2d4cfbd03223d8a2bdc51d023615142abc78f181a1a04a86454581421bdc1d0451d8b1a0282255c4ab1f6d13de30186ae831b3f4c7c5818d1e0d12ae0c78f5c89474f948fe927d27ae4462249c5af0359120e3b48b4e882b0dec59943bf889213ca1c6c48320d5046e2d080a18142166c050811b06350cb66c685e88237046c20a431b8b260042177c2ef1fa90b369b782490cfe393a08dc0a1146a02841c687530b2600440ed82cd0d3a372c51f83bf0396046c1d28e011bda53040b081630e8a2f7c36891f0859b02842c988b7071a1d4c1e293bb0c9a0b3452181b3260a49541d2908520a23f541e690712626059407694c105df2f247c742cd8142164c00881db071a046c1d48ffe8237412408d411d8a2e3e8208dc11b01421dec08e8282823702842cd8619016d04561db813919f1028605080b70aee04540508d27016d045605080b7022a15dc2b88c18822b0c6c05080b7094602841d4937d014202dc2d3811b0f1e16640ed838d075215dc2b882cd022a124a166c0a1016e15c42bb83a9071a076c3928115014202dc2b88577065a2f5a08ac3c1022a06cc1778ff8822b19ec23689ff0229046e05083a9071a02dc0ed8fff03660b3408d44a38b4e0432249cc6917c6590c251431b81420c6c05b4397837e421208dc0a1074a0e3405b81db1ffe50847c7811b03b63ffc0df8577210a0bbe1d78c5e81430bbc050435b80ce362a1a0c3a107310bbe9d4834106b60bba1a0c35b068210521b1c6810a8d0d061a0835b09250d062b8834106c50e061d88273217a49c21b1c35b0cdd0d061ad886d0e4a58bc46f88e5107a46b44708895112e1a241c6857106c6157c1a081750d020d6c305836703b6169c7468b6d129a1c5c86d82bd0cd213dc1f983e30d7a206419f839686c70d6c1a088970ae2157c93d8bd086b70bf41a0c36309560d042af8d30868312ac1b183410abe34b21a0c4ab06c60e0425583630682157c6314341871a1a24255836303b60b541d787ab06820d6c5048bdb16f6258c15e90991a550d6e0b7835a8683076c3d583af05aa0e34344835b22ea05bc47088dd11ca281c5028cd921a620f44d983dd06820f7a28dc99725c912ae255836308dd12ae1b184ab0ae23412255c363095615c460944ab86c612ac272c57118ad12ae340860b06ea076c2b88d010f561a241d782d52d520d6c47088dd11ca434c41e859913660f741ef8ccd13da27a41a0c6350c7e0d0425544ad8e4e21da174c98505d10bbe2af82ee82271c1427b84170e4e46b489e8112872f16a4263851b178604bc4cd436386c60e8425688c5072e0e342ba855f148e31245aa868911060b540ca835a895b166425683638e2e0e845408362898b131c68644ad87421c5c54084ad0aea15c464344ad86c2480447088070ae215d47928c99188a2d443e58c9489470b541d944938abe15c467e446f8aea15c464744158abe15c460a43ef8f0e1a6c35f420f82fa083a1d9c3b3183e597a1cbc5750abe32da1c0c55f18390d8e2b8857518090c6e2bb831a86c315c42ba8c9c865b15c42bb8c190702317a18dc5710aea326a177c5711a210b2e3a092070a990aa63318862850b11642a6417b89fa2cd2050c0b7059600a40088285147a48342c387570e2e526c9d493a12232192c0bd80a10aca15a464c8b51057a5a1c4cf81b322d90286050831b055259bc2bd811b196632bc15e82ee8553343467e82a919210c6e5aa857b16d90bbe6d791351f0102866078b6319ca0284667811b057a3e04a9e8ecc859700443c480b68533484424a846f07de01ec87d428f851e06840c58ed2851f3edc0ca8edc84d309a40ce818b1e9d09a67dc81911ebd067e76f819d03423b0a0c9c1930312067c769421f876e3caa0fac97516b506de15a8b80835f152449a41a78bca48744b941799e12069c7c740b7802216440088593016e05e410f8179016e0d8c05b8029035e13f40db8463271e49ea0d7c179016e06bc0148011043e0a3c2b28d030ad207d414c8bc104d20bba14cc56903ea118c39284fd2c0e23744728477107a15442a2816b032e0c6c14c426989c2194c13482ca863713848b7916d0ca60b2e99492032ce50a661398b5c851f0a3c5f18d4107620ae41db8298851f13f40fa846323f60b241478bf3165e19a41c8920120a2396446e88e5119e11dc41e82510aa215140b583df075637c2147c4fd0e4a07d48fd84630762581c46e88e508ee20f42a88545032e0f7a10fc54f0f7907d610f8b68836f153c72841798ad602da066c2b504a609da05bc1af00521d5c00880b70b0e339c6978a21036e0b7c147894d04c6084c1dd926502f22e240fa80cd0e36356c3928a211aae480447088df234a22548d68d930c0e124c6a796a71aa61a9c83c84f7103d07d65c48d5b19ce34bc65a845d05961a8467386951a5e10546a981f52da50b2e6ad8d570553313c900428f8b0e356c6978725051e2fa214cc2c920ad0a3eb0388e5107a0ec41db916f17120e4415a88bf041a)) (q (ReplayFast.packedGroup 6 0x12ac0c791ed0f1a1e2405085a728e208121c1ce0d1b66509c6f04205840a195c3818371008200041fa85cd0b9e0c7c1c18da7153218243d7835d9a7a3ab20c7c64d0b9a19142e7873706ba030c97486db031e48121aec5a70e6e38440008b5f1d5d08160008e011cf236eca148de8818b395459f8db6814302843c6835d018a13447a192d5014200041fa86550c8a081424c851d8f1236c2118c65b0bba08c470c4453800210ec21e8ea088635194a36435d81421e24062861509a1081600083f51b7e02843c4943b0c820e9a062c0a10e6e56a4050878912760e92050c6f50e82031442380a0834b0004757843d008200047578ea71b92002c6ca40c5a4a603142d3937f034907e600083f519890696020800100720fd42e68eaf055a38447168dc9087a053c548890715c6023c0fc91ca818b494c37a874127ca193432286db0189068649d83a0818b1bd439e9405173e0104062863500020fd4156868714bd03161ba800107ea19342e685cf074a495c06282ad1c22396c5728ae315d20f446e1418fa41610c4020800107ea3abc1568e9d1b9227e46ee40418082063c15581a1031e01042de87030b9a174c0d287390046179418c41a1831e16f40d082c7031e01042de80f9040a069632280410b7a063c9d6864d0dea1b6c126873f173e473a0d0c0410b7a03e40c781a5034208168798e6e834b063c15580408343063c02085bd275a193438185cd0c8a173c37a86db004609341ae873e831f06840c78041299a114c6d041a18082063c0b181a108aa16f407c854c831f08140d281a12a62063a102c0410b7a068422a80f9143a4c6438185cd0ba6081418e8022834301042de800107ea191430781a101f253346df860b1add070661c873e8343070401181a10aae3a7a0e0c0410c1e5334322864d0a8a010430786190db216f42f1851d07ee166c3bd81c08a3b1c04a1a851d18d918660b180ef0bc1183e02080230e0617342f187390e520c722f1c023137215162a280410e6a16f42f1861901f2183c6d24619808215140b184590b7a15322f1c04102c61cd422c873b0b7a193438185cd0c8a173c37a85e3003e153401e80f90db60c64124917e8bc749f4020454580821cd439d864d0e06173432285cf0046264c18e917f26fe1b6a020c24d09a201040ab854481430c341d44041814206cc05085bd00821c0438186fb0dea06e42f14041814216f438185cd0ba61bd4aff874109a2010417dc993040a0c72126c3490045028617d84ab0c320bec2de80010dea4644251850b2752093426280a1057a26a45b7465b8bba390a319d3fd1b45186632d8e0c8c2b1c0c2e685d3230e253a2dec5bd0c3218cc30a81a08c67186430b800107ea191431985b3274219ba319c5bd0c3218cc2de86230c33185c2de87890f1a16d42dc867505f618640d0467580020fd4337cdbf287619060bf919e8be3494c9f2418f8be251146f0818f1b6518d6a4d80b08c6719149d091910c9a17342e786f50e7a171c3a084570f264814b39919e8c4719342e685cf0dea1cf42e3874108ae1e4c3e79673240906860d087be8c334b54a218f4309a1185e2d3858d0051185617d860f8dea5334a2187408b7b16ec2db85bd00020fd46df8a3d239236c2093c06d00ce13d200fc01f00d2049a0cbcdeb1bc6065c70145f997461a1c4d845e5862608122f1c35b037a249a2abc15705f506860c581a11afd151638193eb04860ce228ed0e30129146e99c930d102513360ab81d4895700041fa950d2a6236fa251d1910219064e0c99536834b50cc6c08e01034a36ca23ac475066d12365198baa85f74f6417d448381ea4402177c48d0946120c7b641a9886610f474c419ba28a458c101802d0811061625983ea804b009410140dd81ba12ac0c4819b1e9903767f18f77030a3f1a003c00707ed02866db8dfd030a3792011c0a10dee03741d08023036604940d4402381421bdc0118041099a0e8417740238142163406e95ff01421bdc0208022899b4f9406ec4cd0142010428180dc899b133405042ef882a0bba281c541248913de38b876701f21d02266c04101ba1c5c3a080f913a9008e1d08415004612321b5ca5106d506ae507811a8353010471b417982f206ac0d48ecc894b12940cb81a91eb112967ea81911f1d128e703818f1f85120e0c48f5883832efc0e04287828e34ea094c12920c906767c0819d1fdd09a6143905720660a34797418da07614b2094d05f1e5e416c2528fca81bb02842c6883e808302842cb80410f1a037208dc5f9099903766ef8040815f08d465240a78eae575a020c0410b2e0282020c0a7284202842cf811b0a3a1e3c2a280a7181a1a0493b851b01421bdc20a80af031a120c02083af037e328a057c1b3014f028406e82690a3a02bc053857b24fa03c487a859f2202313409485030a59029e07c90f50586167c62680a7298102be28e8269014237b407c82691b5250d428e80dd04d236a46f6811b0142167c3c7875f0e2e029c078860d077e1d0c09f82c303aa0f0419384f7015d09a606e811b0a3a1e3c3a887170a8a30342ab86450d02274c4cb91b081bb046c28e854501ba37b43c78751094503762a280dd0a3a046c3c78c0d0aae1d4438b864513a642b48d8424d94e6093444740dd84d203744e9941d0af736ac6e08bf881bb037428e811b014e) (q (ReplayFast.packedGroup 6 0x3e39b92530341002e00a801f0e06003c005937f0631002e00590f5002a007c439400b8016007c00a800f00821c0c322937f063a397c3058a9f00772a442b78a968017002c2da801f001e320a00fc657001e1c0c005801f299a0dc4a1c86450dea1ce43b1873b008200041fa85cd1cfe2e8c047401f8692003c322800b0e7200541258169008200041fa8655255200ec9d88dbf08aa007c47c403b802a4aa4007800b0e721ceca9e80010b9a39fc7598d9504e238b200fce7f1b920bdc7164015801e51340058739001e384437a87010e0639fc1eb8d50801f002c00083f50caa1914007803b02c6005440e93b10bc1005601d800b001e00540618db521e64c6407c4015801616d400a8645274200ec6da800a802b00ec37a81c1001600ec0b186f5001e15243d2801f299a195c32a809d002a1cec439403b801e002c061800107ea195432286f50076374440e93b10f2600f439f86d30b7e031698c82d0807b115450e84e114e500ee00580c3001e00ec39c803d21e64c6430080f926fe031207cd3a905a10316381831d074a05fc086403d807616d4005403b801e002c06180410c8a1bd49d0803d0c0203e439f81690076031207cc03d0c8a4e8400780410f2603160d2953d08e6121c55d403d8016003c2a4854b0c8a4e849bf80410c9a1c0c37a80a1007600f41d486d50e760c7201ec0410079028600085cd035100f600085cd0b9e433c75980f91b91007e2a4854b0dea00f400e9546801f002c06180c5003e11549ab80a1001603140618601001e1e1c135810c801f002c06180c5003e11542a6815d02824c6487980a10e6a1ce42e785d12912528c23c940f001e00041fa85cd0ba6550c5cc820904562f342888e6b1b650286005801f08aa031406186f50142287439f40a1942e002a00fc127018a002c06180a10e72007c0b195430c8a193436c800107ea511c6df85cf0ba252242e685d321e64c64a6688d5246e08c42f084871b0605542d6899903ba292c6c741558b9a173c4eb8cbc803f049c00580a10e72550c322815b00020fd46df80c50b9e174406194890b9a174c98c8155090e136c91b8d83003e39ac28889c51799055600580c3018a43cc050800107ea36fc9659191176a1dec9398c6c8143191432681270db200041fa8dbf018a4e846d18c550142345a093c0c50016030c326864508b21cd436d8f430a99031600585b5001616cc06240f98a224f82062c64500161524020800107ea193436d8dbf0c6600042e68ae716220ff456240c38a8203e2050c0010b9a28da00fc14b02a236e2006c00107ea17342fc400b8186031400684d10016010400083f50caa191496a801f00fa498c07d84990141030e093800d09a201049f780fb049205540614127818a003400584d100020fd4322812701f60c0422b80792a622292093c04100020fd46df81a4818b002c00684d103fa03ec180800107ea191403c8457114a01f406285e1001a13440fe80fb0492090c113879300820004381831d02aa38346d98de11bfe4f046fc8dfd1bf610f410882bb024d055626887930b5639a41ec8e54818b00041fa864503fa002c006830109a203ec03c8457114a01f42f0800b001a13440fe80fb06024c2c12187930cae0ab406296472c05049e7068db31bc207e417440c38e060c740fc93dc81434fbc0d2408f96260df4557400da8f20104000843103fa023c0508737024e38346d981f91c1e10f40aa80c306560fe46c08dfb1b3650dc11780d1001905560008e0d087a01041618dcf02aa27e4704412781421cdc04781fd0016049c0bb818f0e6e173437a81611afa1b4c62541618e6e0f5c0b0417783fa54c404741278e6e010400083f50caa19140f89531093a1fbc9d481270b9a069410593e1110e05dc2ac8afc83e31c0437d85cd0dea091c18581f0841716ac75640a18016082c0504161800217346c48e1b04de39ea047c00b0c8a4644047860b0219023e0b0820b0e6e07f4218804100020fd42e685d307061e1c2088cf5011e38346d98de103f2383c6fe87af087a03fc7ec89f713620aeca31408f808200041fa85cd011e16ac2078dc51be63ab4714851101fe387c2eb835c8707002c251435d93ee59da0b0d1910016043451e87870e6e0582062c0c500010ab60208383000107f69f781fc840b142ca0541fd80020fd46df800b0082069600085cd233a2b820c7c00107ea19142e98247246d05860058041000217342e78ae127960d740fc415b811e382c0718dfc8143010400083f5055a2b82005c0a100161bd42dc8740814302840b092d5031d028600585b9001600041fa818f008219542e686450b9e1bd439e91d1034a188c9d08793240a056c1a8849d075213643e28205014239cc73c8dbb1ba62d644fc41a5897a01042e686450b9e1bd439e91d10c0e1e4c127920509b2138427389211806243c48188ff0e4e105c22e81fc831f1bd40d2818f0e8106a648d890907fa23fa0d2c00b0b9a19142e786f5031e1cf48e8920509c24e846d8418f8b72002a050c1a90001002e37a800b0e8213440508e3f2899002e0c78737001656a49f2418f8be2002e0c781a528e247b43c485a70142002c00083f50caa191424c80410e060c7c102c0010b9a14042aa8b1307fa2b1a0d2c5a7031e1cdc0d2400b88a601040008e791cee36240058dba831f) (ReplayFast.packedGroup 6 0xcc0479430833315041fb418d895e40ba087c5a1002103ee07d810f18b505b616f951e81f7063468b816d182e0b7407d860703320f141a495a9227e0fda0ccc18d1a2e03ec30383311a26182468a92f717a60ae412d816d182e26e43c787512b52346c1d7868905ba2dbc16480e706f2027c2ff92b507be2b8414b81988663063407d860702da305c4dc878f1a2e346c344934d228a07dc5b7825706f20af4a4f91cc81f705b460b82dd069203ecae7801081f705b460b8349031a345c9a68d1b075e0cc41ba8357130e390445886eb0e4a434c4bf8cff01f62f4a1abc18d1a2e0af45b743319a3605b460b8349031a345c19882b917a60f043f94331831a345c344934d130e22bca4f8b6e86170a5c88642eb8c9e114a0c6c2eb1a361e040c682eb85d62b841c4934d05ae2f4c4078d150d1e07cc5b742eb82da305c68c86790f0e1d9c00882098186494a0c6d3791a3505b617684a2821f1bdc008400d8b3e16340c68597001a08240878cef04be2c2a087c3af2c72043c5839639075e043cb5488e10b9205b438884992c9629920b6c6630b9258e456883af2d5223843a784631036228412883af2d52237423b88e1112a2b849c984fb0aa20d5c0b6919b161108262c6859704120632006c00d041335241d796a911c2237447290d3107a201c57d8d49075e202c5c2400dac7208244b0800d021f45d446e90d312be097c5b2400d821e2c2cb1c8353075e5aa4470920d1e4a00341988a648413008c5858a97075e5aa446e90d329422b8404282d509f61c540b68fa7161106362c685a1031a1272102c669057a201c44a82ea831b16342d08597027e35349ae834905ba0f0471a8bf1041a06346458d6c831b4d741d582dd06921c6c3a8830b04120814ad2818d0c0e1e1c6b588c71729128e0118ae0862f186c51594b1062d12760118b0e8933118c668446f8dee1042229c6890cd20de412b80e7057a489c3a483db0d7a0f7c119844302a2053220aca1329620914b0244118862114c6548789082a10442298ca908de1984603448785da008a20ac415086111be176846e88232af42088023194e2ee42298ca916a60adc2188abd0b4e0b241c89051073e00a2208c4310b4e10442298ca9248e11be0118abc88b31e3444f897323d20fb4aab44538eb210c42d380b7157910c6650846f157910562d3841180522af2142c2dd24a626e409c8284881f172c39385a3118102165438a7f27224e4c53e86df08062a241d78a8714fe490447988ef08220bb438d82ad14f61c943b888df11ba239443391ad21a620f42078a7508da1a04540837526ce0d6437782d905b627ac53c836d21e214c496881310a261f641fa83e7092a12743cc80f1010a43ea207ca87081d1046538939314fa100c54486df14f249041d7837705aa18f42cb8a7a881f4e6453f44038b364e521fec3af196d0fe60ed83df107220dc86990bb0c750f660df83d287670ecc1ebc1bf00460f4e0dc935c87670ecca8689551bd90ece0118e2f0af50e8e2a982fe8707008c01482dd1c690dc6392915109fa42fa198c807112a19a415e825705d71d240fb82ea82ff05fc1984365a5f2205491f41a7834e4eca1aecc752b0907d64ba8b2303e90d6e15c8a26865f1c7433b4321855a008a166c6f71549000600082cc814f0004053431d8002177a188c00116950c2e000871e860300045ab42ff800219b217dc0011af10bde00089ae85d3000419042c3800245e215dc0010df90ab600086ce852f000417f40038002000a04cc001013109c6000881e81270004049426f80020a5a135c0012981092600092e68487000418842318002100a115c001222508660009340842300041b240a9800202a2105c001224908260009102840b00047fa41fd8002197a0fcc0010e0d07c6332965083bb19ec9d341c18eda464c3928af283770ec41d786de8353169c2c680b6834b0b7419c41a18b4e02da0c7c0011c090616ad4802282ff000419741778002436a0b0d50f15d5056e34b83a282ab1a5c1d941278b760612050c0a109ed04460c392be80bf034402f410b86fa20aa07dc13f26ed03e620a850e817b051c05e40158d1a0052073c379110502863c48502813b1a9c10c408f808a299a002c43b000901060a985ea807b0acc1e9401f8ce6282a00ac3ad2259003e64a8dc3192d003653283791559002e07b845512690006006800b008200041fa800f0b7636fc050400f801a0d6c005400d801e0034322860b0079003e00785bb0015003e00083f51b7e002c00686450c16195438082a3233d0036005800d0556003a006c00f003e003400586f50e7e170c9818a830b9e17440619489008219343228e6f275a0c4c07386d9296e280c2438ac3158a2744718400d803e003c39c81f10016005498193ad0019007e00787350c8a4e8400083f51b7e002c32a8701002a0a8c5da40158b6e002a007c00b0dea003c07a80150e8647b40b28110802b002c00786f50b161d0408580fa801f1bd400787431872003c37a874323da0054020800107ea36fc00f403d8376002a00ac00107ea002c6df80ed2bfe4b2c28e400f801600041fa86550b9a173c37a800f0e8236fc00a8843187e4c44189862f0f0e467a00ac015001e1c0c2e685d305f50056005942100020fd46df8041002a007e2438abb040a000200ad2770015))))) (q (q (q (ReplayFast.packedGroup 6 0x114077848f20b600e40f180b11e5e034c4c680c902a2005c1138005002250c428a843d167a419c2928faa81df02c47978017000a03bc83280050b5e419c290931881df00440f1851501a62cf40a740b1a86a0226064833f0162022407740b1822e3cbc4c68eff008a11e400b80c9044e01e40028151022247cc0a684a1098641941df867b0b1e448c82d843f087a41a43999066808b005c06480790102001408d8f2f0112011425784ec808b3fbc0a8816b044e01e4832814701623fbc77f88a30089053e2958faa828f10ec193411b80fa01e4002811b03ce3fba08dc017000a12c483292731dfe089c0e78fab035e0b8200bc017022f02247f7401782363f2c00b905f01920cfc113807d00f201ac04081d7028e3bfc8ea814f1e5e0564832843505c2045c7d54159810201ac03c807d044e032482f801702363f2c0a38eff23aa053c79780052525053e06c803302a200140ac906509da053c25094ef20d1056621a8044829f00144a484f4828f005c03c80b08237046c0d98fee8237072c0eb804b81920cfc0914017a0be032419f80170372012c7e581c30245012e0dc8fef03c603240a88479067e089c08d804b0b5631f4a5c9066809706e47f791f303c23bfc3f38c370096416c07490650a860502025c04b007210cca18411b83723fbc0698f2f022f07340914017a0be0224064833f08f23eac0a38fef03c602bc7e580171e5e03be0e98122802f3eac113800501a603bc408945325722cf43ea84a118fa156475a8017036a416c4fe8efe81df3eac00285150a2e4c6483340ed81862f7a06dc1bd14750326821807900d6020448c40b583923f2a044c313000b001405a9067029e02247c040b5800a16dc7f7814b1f02397414b40af81923fba002c0af1fde049406d90670b6602bc7f781e301b6419c0028fab0b4e41940708e850a461f9c3f487ed186e1fe442680ed094207440e790571e5e28eca3f94d324220a04146802d07ca416c8198481016a10ec200811b09a6184c83440ed815e3fbc0f190651d0a1f9c61b80e1000a3eac94a814081b700147d580db02ae3e0206dc0051f56169c08b850d015e3fbc0ce8159223a03fc20240af800a06e47d5408984ba001600280ee804b0dfc0f040058b76419400281bd1b3900162d385bb036616dc83380251f0241947e5800520be02bc06d8eff032a022405287b519961caa06dc15f01da1782057c479090a179c77f40058b4e16ec0d985b720ce00947c08005015e416c832844707d2419c2208fcb0b4e1634a72948d084e11e479784a12b2102be83284411f960404285911a800b419422081491f96145428b905f015e3bfc06d81950112121405287b10f7630dc4328331099e134c82d84a10a1625ec00283e529aa41a2057c51720be3f2c07681bd1e5e3674057847909020c9a057c51720be1454220814902be011cac884a12422416c28580ab11b241a4057901d032208ec821830f284106460238149007211048e540ab8102089c21383e516e1009617a81b31f9606440a181010b7641942d3811f0f8e1f3461b87b70b6e419c22091b70a2a145c82f833120b612044be8eff01da06f46ce802501550cc6a4192111e5e36749604327a9ca416a17ac50d0b6e419a077c2f51fde078c2d380ef1e5e034c06494951f9503be2d990671fde07247e580ef286a3bfa17acfef024a3fbc0f1906501c2169ca4a412581923f2a077c1530b56078c06c81e10fd2049482d87e70fa600cc04491f308f203bc7d58101167a4bb428a905f095e4842077c0ef02a607843f38c370fd6074482b81cf131a3cbca1894b320660cac821932b14724a848344125887a142ca5640c9838a3eac71781cb019204947c0946b1f02052c06481e30faa1f4c3e487e7020e3a14286906520ce05a422a85b30a9a030c1e5425d82ae3eaa0f1c1d7033a062c7e581a320a252ec064c1cb019107761939032835f110421a843b20ce417c82d84b90a4248420acc0d30283073c79740ef887a10dc82d905f07d24b3a074c0f1091e02c2012c0250b764192012c07d02b2059c0af8165028203b48338f810a1a11046ce90431f5603a480e8d8d0bd20bb401290fa81d303f497882f52d1102ae0a180fd10ba047c11387d1173621e48de905a81531c9445f9559117901a6602838f001d018e1c8838b0a022a7a01fc063007e18ac31284e10cf611aa031c0630f1a13842e380690b020144010804f007e1894303878d09c20774a4d85410e764f3c19c96c305a60b8c8f581a11256243c490891b1212240c385840e80d300fc3c684e100c618b448e85c70e5e03bcb39862501561cec82a870905fe05dc1d08bde80c700fc315862d03c61e3401f8069015203a4b3980ed09c2018c82a40a981da1e3405580a881d316dc3c680e91dc61d02096c9130ac62422074c03f0c5618b43c6872f0e62078c0278051184900fe270878d007e194412e80e90f1a00fc270865104ba03bc0d786f9066226e4096949b075219ec36a86a10d0a194c15981bf06d6185c0dc8a8700aa0cf41d6820d227620348698a851f0e3ec445a92d0835f1cf40d7873e81d301a4035806d01d10cc601f878d09c2194412e85c70a961524198806b01d10cc601f84e10f1a171c2a4865104ba19ec24a80ef122a091496c840d004e480a047c6ab0ef10116043804501b2) (ReplayFast.packedGroup 6 0x95ca4f837901ce22bc24b406f812601ba03ac075002101e6164800480eb4ea400686f7155901ce10688be80af1a241d782eb2051012e8fd800480730b3c0024037818643ca019c0492369005e05887b4800b00dc7f7812500963cbc03a906501d600dc7f780391dfe0364019807d1d6a005c83380b31f56051402380050202061c0da84790962417c21b92ed0fb246140e984b525260f2cb1a844f20d2416c02b8073045e3e0480e8089206501d601c807d1d6a005c83380b31f56012c79780371fde02bc7e586e90926145428b948320bd00e600b9067006e3fbc01c90650b5e01e201cc04b1e5e00e428a801720ce02cc7d5851720be520c82d807d0ff20014258813d08f20f94285807480f3001403c803980721f7443c801720ce00dc7f780b31f5605140578fcb09264194074905b087a16ac29e407d8faa00e601b8fef01663eac0258f2f007202d200bc07d006e3fbc63e803700963cbc00b895102d2048c02581d31e5d01f60598fab00963cbc00b807d20ca25440b181691f0251ac7c09043006e3fbc3ea87d30f921f9c05c80d91dfe03a405f8fcb1bea4c9a05fc04b1e5e00dc0e38122817302cc7d5804b1e5e00dc7f783cf25ae415c0e38fca80fb02cc7d5807d006e3fbc070804b1e5e07247e58e65292901f601b8fef01c202cc7d5804b1e5e00140e481d31f96415c1e7904300fa01e459e40b380960502057c037015d012e01b8fef0096049203cc5150021012e05c80bf1f56040403c82ed0166012c03e901d208608cc79e40b3817e3eac01b8fef016602c43f140b3817e3eac080808d02e201e405980b90192410c186905106f20c3c80e82ed1f5600dc7f780390fb61fdc94381dc819301e417680bf1f56040401b80b9067e2f7c18a8a391e7901e600280371fde02cc05f8fab004601e40a280d3078a00e415787d509421f842d2854f12f101e60118037017e3eac0808fef028a02cc1d580b900f2023406985150b42204459e945325721f543f08171019e04242318699006e3fbc72e80db019208c407640db90aa46ac86989570ab2528460d40cf825602e2064d067095216bc39040b3817205ac0598037099902e605c8fab017f01e40e8803720ae048c146832b206502e601b8fef01721f9c3e9803881733e0407f80371fde052c0b58e65011a034c0f080b90fc605cc05f87d50f92156499340bf806e00e47f740b9806e3fbc058c7d7007101e601b8fef10e21f043eb807900723eaa044c315296101f601b8fef00460624186905080f301e401b807d0656048a03ec33300f302cc03c83c1054d01e681980371fde21c43e087fd04524074042804b82d600dc7f780231bde062418a90508073051494c403783723eac0d981bd037e3f2c7979057020200dc81982a7051a00e43e087d70ffa2274a35822920863e0480e830f008b008c042403983723eac0de81b31f9606fc82b8039006e40cc022906702ce3cbc14682a7011a005c002947f105202fc0678d9d1dfe1284420906520be115427984172a061a4c4bb40459e5e0a3428a81490a2e4a6482f87db0fb21ffc3e1947f00b2367410a90650bde4a8a01bc045006e01f48334037808a00dc01c851503723eac0d98fcb020206f40a4851720be088c098842d0fb21f0c0254045806e0a0401c81b91f5606cc7e58101037a3cbc02290670292145c82f844920ca3674a84404580f600148e74037837a3cbc0d98fcb002e01148338037044a17bc03e845508a2112c03c407d8072145400289f2806f011483380390a2a06e47d581b31f9604040de8f2f008e001401681e903da407401b82212912417c4f9808d08aa1144832905b0a860f9c8c74079a0be419482d83e7083501160d98fcb03723eac080814925de00e428a81b91f56145c82f814903663f2c0de8f2f002e001472e87c300964c4408081bf008a089445581310faa1f8421385a507e2153c511802312f1012e79784a1095e4a546ce9064808b00b4110842a807306cc7e581bd1e5e02340dc8fab020206fc82b804520ce01c43ec87c3007241946ce8543296651fc05c905f20660a04250804b00f206ac0d98fcb03723eac080804520ce01c43ec87c3037a3cbc01c90650a86417c6ce81bf20ae0234a59903328fe0a0402585270b4206b405c84c71cba41a436e9497203a205437b8a23083a008c58f4079889a107c8348815292e4072025c1b31f9606e47d58101008a419c03887d5000a00e483281ad037a3cbc3ec87c3011a367405c84bf0942150c82f87f906624c4482d90671cba109c1f283f100ea0bfca10968a807306cc7e580450072419a022c1b91f5606cc7e58101037e415c0de8f2f03ae005c0028e5d0a5e059c0258045097a03d40418d3f20660a9c146897112d2076409a85b10b2e147c3e389d922d61bdc17f87db111225b419f82d3093e008c4ae87ff102e15641aa810704520be2022c167002e001402288410a4243ca022c1bd20ca36740dc8fab03663f2c0808f2f000a397482f812901b610d402284190fb23e0444e83072085012e22a8451089604a2022c7c3108a53642a183c91dfe4194074905a807306e47d5810100e21f543e48005058e4a347c04017800a01e403e81e70096005c7e581b1015d005e08b8089008a005c03c8081000a03bc24880390b56419c25791010a42163c21640398112)) (q (ReplayFast.packedGroup 6 0xec40818c9b0d121e2407d812911c244a444a886b1b2602cc1068607190e52f464b85ed025a3252094c0bb193a04445db83b12d52003a088c103193601a46228661025101a600780bb193a01a40108b50820702ec64e8103188a2aec37b8759028d02ee05d8c9b0ef622dc00786b1176e033e15c807881771d6405d80fb0aba166c02e40bb8b42068455d400f9932003c34e80bb0b364eec3be8bb48177164c007c129193a04c464d8103188a0b7c5a880bb019e2edc64e813102220ec464d8103188a1d5c64c839308b2003a088c11101f504c664c8751019e2edc64e83b101760e643c38375026230141cf8c4516a22aec15a834924a60a5c4d1881507f20e0a098c2ed0251033e0948c99019e31140988c9b020632741e18dca82634ea464c40cf82da033c02e8c99274a0502067cc99188a04c464e80cf2752326a098cc9902625b5464d413199321e143ac8bb48223326c2bb8aba817732640888c9d0b26044464e878107de326c50a94e5113e32540988c45027a301433589c526b602ec5a8413d942a187c38d8d850e7e148498c90f306a22102098c11128d23272088cb51101e2edc0888c450d2608342378725117d04461f78c9b02070ebc08188dd22ce325c0888c990262053c64a4111875e040c46e9167192e22c41be80690d12199482788db09e22eda081c3af21a61e7409e40218d120082034c3af138a044464b872300d232648a588e111ba2394403889521a620f40c0406996a20444098815519361e1c64a80690c0e0ebc4dc8103180905561d7837d001d04460b98c95022232641f78c9b029f19ac26b814e822305cc64a86070cc604440b88c9a822305cc64a86110cc6184c30381550572096c34483af138227140888c0513721e245a880fb06f2039c95a83df07b6056c06c808b2172054495d41738c0e0ebc4e28131193205cc64d916329ca4bdc3018bb7041a005440691290f42434c401883b117206062298b5082e704c464c866502e3135c0aad2f7176d01a638b871b180a04c464a83af193601a433588f1029f203c5db4141993615ac55d4131826223741d79167285e325a098c3af21a61e740988c9b027b1b945a84131865e325c1d7916711ba434c55d837b075e27149d48c990d122d4412b85f51b26527c95a880108a504b62f9812980462aea064c3c10676075419b86ff054a0322092c13f2ae9033e02e855d01f6033c0928b75016a164466941258ad6336c52f40cf80ba157407d803f0541017602e80fb0012049202ec58d0b4e0504004c00900ba169c2c6812c80bb03ec0988d110012316456f81db00462db402e8c910c9e4ea4686405d82522db40988d11001231641d7837500ba34341f78d0b0e4642641c082b317a21a841e082dd0272033a02ec13100ba3442098c9e7270e04f2094cb6d0252343c0988d1102931dec4ea41318252343c0048c5902623434327804d192104c609483991a1d04a60048c5902622db42c98d11143204a40f9405d8d12002462c83af06f2095c15e92b512160f7a004cadf02aa2f440a781490732343415c802316da0b2412983910cd2017400481f704ee201c41d8391000a1dec3c48d1101f6076c139414f95be053c011415986ba01e20aacadf004653e40a7c39f0293343c37b81478aee02da094c12917a1050605b8ade827b34345e882b90ef601e209ac5a702631d6408641258b4e0492096c02915bd04a634786951a1604146674125ad8e343a08dd2f70109045e1d786f7154d04560fb874882230b541bb815482174d94924401d803a083a005c01d0015041e00e834e820300742c540ef803a2e5a076c01d022903a600e818081b7007419140cf803a0a7a064c01d05f5026e00e809a8187007420340bf803a250a05cc01d2949029e00e862681070074491406d803a2462035c01d1209019e00e88a880a70074238402f803a00ba028c01d0105010e00e93970ea61ddc138867b125e16843be871b0d3a010c88b805106dd010e00e827105be1c6c133826313960fb4284820b04320d1c1a284750646010c03d96e92baa1032028c0a704920fca021d21f2651007600e80430045013e3448dda809b1a0403e40398e464d2a010d49f115e364a00ec039009a24ac1cc89250e2e019c00e802100d601b43058f250eca1a043c488ed21f60b4447f840b09ea264201cc0390172249201cc05311f600e41e0808504b60f14499869706ea0eac028804f05724ad41ed833f06720b4c0aa4053876e00e2021c051009e0d240d24039809a24ac38b805311f6010c9d4892500721dec49983af2d52238446e88e5100e2254869883d00ae23b201cc04d12561d8401c89c911e902e602693a91255014e026892b0e2e14e40bb404d809a05ac02988fb02fa04b2029c0b9021624ca026c0b91266014c49286890cca0144026804f017e23ec1be83af09ae23d41e09565054e0cfc44840bf817224cc1db927b2c6e02140eb862911d9014e02985870259014e48b80c3120602fc02940c38b02166447f855b1225014e4878917017224cc02989212326237c8d68723082e43c448440bf8b2e02fa029c05300a21a6c30240bf8aba244a05cc593122e15bc48440398d62019c0358281057200e205ac69503e502ce345965481630b245988004815f0ad45354093836e2f82044c2b9010901f63448669057a) (q (ReplayFast.packedGroup 6 0x237c8d683b12d3e27aca18406380c6169c39281470c0e19a415e82130b0e45bc97b90cd24f60dd40b580650cc2045c31c804f1002030a08bc60715fe526c3c487170c121cf48938afd0a920d2c0cd40c38cd205ec31f847b08ce118ca8c96b710bd019630392f70e4a2c0c58c83a902f61824ad489b90992013c23d8b130b7e030c563406380c6238446e88072252469444a90d300ca013415e8689010a04b41d8829300ae1e2455a4065809a051c30392f700ca045c02b40658c0e2ad49ef878900ca43e2031c725028e181c34491492c0e0ebc0428ab525ee1e2490693de809b1a2441b90bb22a21a2441d8895106e42ec02a8669009a2bdc0ba80750eda061c4b582632335015602a81470c0e018c47088dd11ca201c44a90d3107a04fc212890100ae0b3209fc13f00c6239441e88dd21a6238444a8807123e015c0d6413f80c6239441e88e1112a23748698807234a17dc02b8055036d018e02a96a9075e06da02ac055010a018c09686b1028e181c3b581af0b1a1e3a031c669057a02cc8a696aa80ab051c3038669057a1a2497b86f700aa06bc26380b3009e22bc391949f1561015637b83c1027e4d7407c81470c0e19a415e86b10ed60154a2d833f03760f6c03181ab098e1c8c02741bb8d1220e441b879d293e2ad486b8a8a80c71bdc1ed83af0b1a2ab202ad35d01f20af434480550fea0ebc12b92b5067e0d2403183da835f162403a41478cd20af44c388b108ee22bc85d81af037607043ce88b31092008437b813f07824d7454592fb249e2ad4557858d1f4e01d40a38ab083834804344804d04c649ecacc816b15da1db423196e0837706bc33482bd130e22bc85d8021036e06ecb178acc83771a2408281c0836f167c16641b180ea2c320d7c669057a261c45790bb2d5602120d6c6f71561060645790bb010a581c3928895030205d457741aba5ee13a20d3ca2325ee42bc092810507e253520cec0e11b3d046608c8b0482b7067457b815b15f2164c577859b034b1574576419d82b62be43bd819d116e068635880cf010906760ad8af9270e2bd20cac9e70805056e0268af52752056a0c4c18915d9056e57b804d15ea065401f815b15dd065657b8411033a02140ca8af10e1619c40268af515520ebc1be90e1101e2bca0cec67109ae2aa20cac6711552065426b8084832b2aa40ca81f314c106560268af50d1e56e45794191875e095c1bc96188313158c56e41878f1204b4530418191c2234c5308085025a581c370921b0f122bda026c04d15ee2aa466d8a60809b2aa4530864f009a10420b8c17511c20604042817102b62bda0c0c17511c2225489488070d12060455483b714c219a415b965301660ec48d1886b257e0834b4c92f907162a4a0c0c17511ca20f446e90d311c22254403890d00ae29820bad6a903761a241e081c1119a041497b82230dc22b34303861d25f2131c5788a93055207ec53041738d1223840ba808502e607020bac8e12d5505ce3a8810525ee42bc53094db0c0e0fc451180ad1f4e2a4c554821b15e105c60b98af3112a1a240c386070c122bc48b18d9702e210445308175030246520c3c895234a1a249b987a90822104c530866902ea1adc0c0cacd097a11a44f041758d12131c8ca4173912a298433481730b322b34b3592f682e721643448aed020a42bc5668413273505c644a868909964654530415b8ade2b7208dcb0f0ab22baa08cc1190236008c44c41198232526c08d856300462c820aac3cd04ed053e2b08aea82832bac2b08ac88233046c2b080231591045e2fb891e82070ad453740bb843e00c601893a900462b9a018c031077a1dec0aa4031820602ec018802315c500c60048117020600c40118a5f15220b8c93d83b70dee4e4c0548adc806319f40818751023203ec3c4949b21f20da41b38175015a069c0168030823319f438b810300121d4408c80692ad6182c1b480ad049200c208cc5a70281045e08d81038012053c1cf860b0d02050403440bb801202ec081811b0e360e7c5408c9d0ad22baa081c10301f61dfc45b877f02a9040e35881170ef60ef40814117801202ec2ea8b79057a056c5ec868d04a6045c64e8119073e05b60f78157249104665bc82530d1a0af42ea86b10e9a1d447b98c1b071653b408c88051012118c42488b919ae432c8ca862107ea12f467b415b8176198408dc02315d5045e33185c90e9a117ca8396528177002405d85d502b6182408b88e1100e181c331855f02da0e7c52f8a9115ca53b408d416da19a05b41d88a7882db22541ad80b3010a297c5728acb04a60c2208bc7512d5258bc1d5811700460e7c16f82f71386000a0adc66302b622cc457884921762334b54962f0dc2176c0fb816d0046045a0b6c751073e0b7c001415b8d124dcc35c966100d21a041ad82bd0a8e2d8205dc0fb00121e24a4d814f017601a422f81550baa001489a802314be2a441da927b03f605ac812817b022f045c56e41558d62040a0a7c789073e506a0a3c4c70e4649a20a0c55b0ac203ea094c1290282169c0148084828302145d6856506422eba09ec2ff004502863c3867906920282098c1db07225552094c129176104b635882bd00f104a65d68571010904467a985a882070d6c03c40bb857a008c52f4069801e04445db82b90176327435882c9000a2d443348069188a) (ReplayFast.packedGroup 6 0x34c0208f091e6a135493940419d02037c06c80d320a23c2479a927301ca122c248826e806706e47ff80c3006616ac8484033839e07147ea8fff02923cd4020908b01d23e3c01a814b028a0ca484283d120a2002c84784350a861f0439d832b212600cc81b404182ba030c2d3804108961532061cfff027e05140e283291faa42140e78f350186052c7c7834921e9030e1b9828d018503a67408296812b41c411980e9204501060a281471f1e148c848852b211610dc7ff8515029204fc0e281d11faa421402080ff07a247c482880952bd214ea0a4c0d3039e3cd20a3c5291d020bfc87a414583a2379a09fc157038a0bba096c3cd0009045e06994351e6903a6838822d047640dc4fd9092818f031c2d9908f08861cec84940c782d21534290873b211610e484940c3865640da05fc437087a422c1f49088816717141f5406b848a01aa04ac24b089e03dc00c4075847e01aa032c06300ea0432031c597002101662b18a5e80ab0164032800708f2467c02a85790ada161c0d84055800e0154574804d11c2225404a806326a6021204ac5670b2e2b7a032c0070129018e02a845d0d1601944708859112a129c0f885790826181c0314095964215e45754059800e11e402c8ae9012a11cc0d84095800e11e42c2919e80b3164c2bc857315c100260018a5e800f015400387950eb206c43458059009a238442c889514ee4d4c9b98413010a181c004856d00c7485c52640098eb206c42cb855b0ada002202cc0070f2a1c5c3b0877b0eb206c401ec56d15d5001e003803d0b66001c2c987170f1219f4321805508ba1a2c032866700b2000c15e8b150e7a181c35d88b31092176457540598d1629bc02688e110b2225425396510826016201ec0070f12018c01e40598c0e17f40c1403d800e00f42c3809e807b053c001856114bd001e3ac805500ca11e435884eb0362001c02c80bf01661d7c3ac81b1000e1ac401e859701d21ce4179959f187500f63af87590362001c33e87170ea2199c23c803d01d213fc04a89df04fe14b49b5818e807b14bc39c85b1007a222a05fc4790d6213ac3249311062649dc63f80b3054606fc90e85c1011206f478c40b38ab6027e5318003160901663ac81b108f21ac4275867d0c92156c02c831324ee31fc52080051d120af41518a6280b31d640d884790d6213ac032856d0cfa192c321875100aa11743338dd52022027c02c82971f31027e7548ea50d161ac484b88ad07a202cc83288b1059254f462888a7050254bc7888f41205609b4419405983a23892003c77b148605240038dd480ab015456c805915b61dec358809f014b0a04067409f80aa2b6402c819515b5013e02792fa80cb130402a84c108f2274425e8ad900ca016456d40658f12018e52181990b8d01660018a5c80ab15e4565404f919642ec026c04d05c61a24b5596a90eda02141d596e712d50136344804d075e45d2026c00314b101263538223215e04941588423018e02fa001c00311ba0132001c049000658ba026c68922a20122001c0030f3a486c3718393100612243b992fb028e012439286070cd20af434488e111be23948d28895235a20f48ca804d07620214027805500b246cc1f14059857a19a40a380030726012439288030f3a4bec3b9848911ca20f434488e1112a465430391a5009a0ec4042804f00aa237c8d6921b0dc6278a02ac05500b208d411d827704ea0f8c12c8485014a1ecc7424055888606741f183431042209441387f1230a13bcb5b827504aa07fa027c5f725ee247a026c3db07be08ec0a888231d09012602a800302e200442c38188800701540018af7009222540b9404980aa000c57b8689232a0124008949b082213042c88acc809301540b88003809a0124b1788e111ba201c44a90d30006013c49480571569013e02a80110cd20af4392804f099658bc4708807112a23748698065098e018c25e80c30d021d44234866906ea376404f827b2d32094404286ad03f9030e02a80110cd20af4392804f099658bc4708807112a237486988c500cb2a8c47e80568007015402480112c5e238489488070cd20af4392804f0996131c34486b10ed61d5c0018085025a0ec412991a30f1e4afc38b827b04f20dd41c581f7118a2a3416e8319063e0d44121400380aa01240088669057a1c9402784cb098e12f40a386070d621dac00180cb06be450411f90ad111e447c032878f0b5a3a1a032c7170cc21ac48a0835f047e0b4403d86ad0196084c1dd8757082a21a417192f723f203ba001c00300aa0124008962f0cd20af4392804f098e23840a386070d12274456c87170d021d84305837525ee49ec56a816b0c1205ec569863f0409000e02a8049002258bc46e90d311c2225489488070cd20af4392804f0996131c0268003010a01941dd80c30b3205f413e90e313a1030e5818abf06c62b3a032c0630b322aac488805680c7240402b8aa48007015400884cb098e19a415e86890d621dac14083b104a6468c09692bf0f1e09ec13c871706ea0e2c0fb80630ea22a5416e800280c7166454089d08093013402a81470d12169c0318085025a06048ca80490b0e1e2458140498d120ec4392960711c244a48d180d7100e215c46f91ad088622fc1178049057a13f4032838b01860f848d99450818750c40a981452305019627e87252c0e)))) (q (q (ReplayFast.packedGroup 6 0xf7c1ed844301c208ecac940bf875e45ecb7140bd873e008c00140af843e008a038c07104160ba4132802e80ff137c03f40ab809a0a0a051c68b23290276396837d07262d1204ccbd5056a2dd204ac71b060607e2049c7390615001e0038ad6811b2afc02a8b008113090411e8318810f0ebc52c407f874e000203bc89b162901060208125215e098413282e7127101c6172962480df008c01d403f807e4ea4b5a40498f1a47a401f801b0c4a1e342a485b329ae09144dc8048802f0dd4540801680d72c040018a62807701bc01d806b152900ee01d806f953e01bc55093a9153a000c52b403b8b0e00ea037ca9100de1daca8780650ef615bc54f406f951e01bc2c9806480df4de454e85a11526131c1e2859b235e2a5454d853f0a622a42035c5631521012e164804a809b0134035941b073e185a026c71b0ec219e4af1806d00e2013452d8003116e2b22026c07700d601c4003920d009a01bc2c18b04809b013400188e11362297c43a857f0bb101de38d87610cf201d645b806c80e31c6c3b0867900da506c1cf95e30ea22b145358071116e2c0422f8ab3163e0ebc8618035162d01c6a0d839f0e361d8433c8ab314d6578c562806b0b0a2c7c0c8858315ad01beaf181410b2601aa036c2c900ce0012035c06b0e361d8433c806d07820b2400280670aea580a036c06b0e361d8433c95e307820b240fa800480d748343a8805080cf021404480ae80c3355cac0805c80a3494c14b89be8093080c89a802d0812227a023cb290125005e00b838680830f04024403585ba069a019c09900dd009617180ec802f005c1c483851741005e5a6839d19010006000801701863ffa00bc0011d0206f479a80d701a203548478f0920a216ec00b83012622049a00bc6c70621000601a90710082005c84880250a6200048f8806d1e6a169c0198fb300ee3e3c07e8e2b000a06cc0df80711faa42143ec808d0516583a01ac077002e0094af48041212214c4000908f088200cc7d98f8f01fa00d419f8095050d00960198fb300ee3e3c07e814300ea01aa000c0331f6601dc7c78025000238dc09b40018082169c030802500ce422c2248017212200cc7d980771f1e03f40a180471d0203d424184ed08f201fc28a85332422109c951910b21120f9434d80ab16e20ffc028883502ca1f44838812104760bb47588001212501fe01280331f6601dc7c78b730366021a033c017212200cc7d980771f1e03f40a18047086e145c0128067013a03d403f908901460ecc23c84870a35028e00b909100663ecc28b843700ee27d47c7409d80ee3e3c0198fb31c6e2dca030c06d1e6a005c84880331f6601dc7c784a100c212bc5a0908a80c3010400b909100ee3e3c01980611f6501fe227807e80c314cc29b806116e501fe113809502ca0142036c041002e42440de8cc88083010403f801700da14540208077002216ec8e484a480db010400b909100663ecc03b8f8f01fa0184012911a80c3005c84880331f6601dc7c780fd02860184220843d088a02fc8479089212638dc080907102661f6c413806d1d620d0a036cb9d02f101060198fb300ee3e3c09b8025802e424403b850d1f1d005e00b806d1ffe01042d380331f6601dc7c78143004a01b403fc0771c6d01d60198fb300ee36347c7406d8b6e005e00b80771f1e00cc7d9806d00ee3e3c0198fb3002e04da036c02305da0cb2035c11f090e0482033c03528c6461401187cd0609005e03b8f8f002e114406f4017802e423c0198fb300ee3e3c07e8143006a011c03689f30a2a04cc3ed87d9104e019c838806b017a40dc03a800501c608dc8c2843529ea422a033c0331f6601dc7c78143006a011c033873b000a424c07184431c3901ae17680331f6601dc7c78143006a011c8388eb100d600140718237230a138c221908913b6424a036c0771c6e005c8478fff0b5a019200bc45500fe021c7ea80331f6601dc7c7806d1ffe0194061809d20e20f3c00b908503a63cd404680a30a2215642b690890fca540406984a127923c22051c07f010e01dc0198fb3026e3e3a04ec06d1ffe115403f808700ee01940618fd500663ecc7c780fd028605a400580050e76424c11c809d01e203ac7848c471e6a028c063811f0f8e0ad461b8870818f00cc7d980771f1e050c023856d018e0532051c0fd149215643ef409d847200cc7d980771f1e03f40a18035008e239c0289037048e0f44811908503d6074c79a808d26c60a243e0808525fe1e5c04e908b07ca0632036c07f010e0e5c22a80f502ce014403680331f6601dc7c7907125a23ac4122812c810f01dc252407f80ee01fc1558e3680ff43dc03f851500ee3e3c0198fb316e6021c0518f09091e037a051c47900663ecc03b8f8f01fa050c09987d51d6a081c072408780fe14540198fb300ee3e3c07e814302661f643e187d51d6a3ffc4ea845501463c2406c808701cb072479a40a3a79216545da4087810e536441480a309420ad4b3a80f720a101fe22a81b30396421450e86a280ef01dc740933102120bfca10407780663ecc7ff807700fe3f5407285a700825252072c07701d23ffc84885ab00c901fea2181cb1bcd01de07292d500ee01fca0e80e9020d03967ff818b1fa9037e288908880830384020908e81a73ffc23c848f1e1212346c840c381b2045c784404181b2) (q (ReplayFast.packedGroup 6 0xc401e87510e2e465c164800700565a54124802f04ca025c2d280410d5a5204019842b047e54842fd403d85921d4417190cd015a098c93d875f007a071419e403d853a087404181fc804b1dec005c0170756002c0128779001600c41648017075614543a88037007a54848cc809b048a1a042a3914500a2013201ec00b0592145401b8017004a00f41d580cb09761974a40821d01de04ec109935d009900f601b82c9075612dc0358421007a017c03481c524f60132035d1970592041421540698ea20fc417f405f806e0b240828d970ea2085c19d888f052a07f43408a41008d00f60038031215a447c164824b05a201ec21583f1007a2774056802a807b1d440e2832524ca0bfc0264037800e00c42d2402580620b2428a80070d561ab42d2400b8a2a001c018800b0d3e1a742d2400b8cf2009436a87170e7a002c89340258c0e005c1d58dcb0c56189401b8a55007600f404282c5004900f61d8807714dd00de1d5803d0099009638b8024802f001c01b801701a500de3bd8017000e017c01b808f02b1017e01b8892802f017c3bd801680cf156c0234017802e4ea400780d680c700c4059405fa75200c4032805500be14c406b8aea80bf00dc9d48055006201b428a800700ca16940658f3900ce017c53782bd000a018c06391990996425a031c6ad09421d4423c8681257e00cc446405f80ce00dc9d48055006201b428a800700ca16940658f390d5a12843a8868900060dc402f855b08263c3403180c680cf00dc9d48055006201b428a800700ca16940658f390d5a128427e8751163e1c944ab886f0ab6146495f8ac508263c34031c3011af501569d48074807b1e1c3a889b90c4a014201bc03d006201942ac80372752035a023c0c7158900f628a80370e4a0f04003806b07320dd43c387170062298c04282b51186001419f9549059500de0038037078a2c1201bc3c5002f00c408d4015800e0462007c0310ab20192003c01500460ab400a802308fa00540078007007a00dc00b868109ca01f42b88b6a802f005401e8007006215d42184015801e001c01e80370b2e05c2007c00f00460ab401b8015075e003c1bd8023007a001c9d485990ea2337c8b883f911ba434c5c08047244a05ac17f83c10a0e0f5c0704015801e008c38d803d03b6001c9d48031002a319c1cf8a811b8e0f5c5c090b508610056190800f800e4ea42cb8af4800f4ea401e803700621d443928007002a0bf40078a6b15660ebc90096d111be2a741a482dd235a2b9c29884ad06da4d440978035067201cc042400f800e00f49d4857116ea00f401b800f002a0bf49d480070e2e005c3a881db0e4a0e0490088df004615c45ea803507820bfc0898d1e801f001c007803c802b00f49d48599000e025456b4007806e1c9401e85150b3200c434488cd11c2239444a883d002a001c340846d00aa018c5528023168646548148131097a181c1d5849505ba56a409c94e080c7015438b8007150200dc2cc839f017a008c52e4055800e141401e84c7006e1c9446688e1112a028c00a8a590ae22d12003c055000e005401e859900c6001c01193a90b3205f4330839f1b8e0b24592806680ab00dc3b5859901be166401b803d0e4a2334471879f00aa131c0ed85b10a6201a202ac57500a9019e1eb8192802b005401b876b0b32037c00a803d275216642b88066800f4ea42cc80071571019e03485750155005605c8015007a166452e857116c1005638b8a8106a60e8400a803701720ebc01e84c70e2e2a041ba8725119a239441e88e30f3e0bb452f89451282076c1fc83dd0b620b0415f85350a66514200ac03701720ebc01e84c70e2e2a041ba8725119a239441e88e30f3e237c8d688e1112a44a49d484f90a6212b487881e513d616c42b8806f03be23a453480c5010a019c95680152c4218c2062c751006902e6340807d006d018e2ba8c42801f15d42b8800e807b00c403140378062018c01b859b017200f456440b98a0a00dc2cd859915b64ea458f84c70d02182c2cb8af9126224b43a88ab714de0e8407180a307560eb445982ff010a044c01a8b1a816743cc06240378b3600da04ac57119a500de01b80230e362a041b0403780461664018836108da578c9d4803726220c4c0df82a301661c145228139017100de1b093a90b3200c43a88037148a31346c38095045636a204ac0230396154c96a8ec704020f3404a819e806f4ea40118599006200dc98d845708aa56a201bc02306c24ea4af1859708da1a0438d859900621d4424a829901ca1ce414b8037263211448ff921f05a215345fa815d01922cc2072c1db01ca03ac806900901d215c40ab811d1a0903ae263925e81d3008c1d18dbc81cb15c466b40e384ae0de43a7868b098e0af48ca8669116222e486988032c2e20f491383592a321174230846507be0b6c16c879103690386088815726ba04aa045c2bd0cd21a2412b80e70042193c95a936929e2022c309813107b61ee41ef4041820a01042d240d58ab202ea055cae700aa01a2018c593006101361d080f9000100c601880e12936031c9d48ac4806300c42b080d48063013406a854f0f1200c405540e1809a008a06fc055018d035e0048ae681ab161c026802301a74ea4068c09f160101363c4804c818f2b240018a5a81870af434488e111ca225441e91951b26) (ReplayFast.packedGroup 6 0x9c2b1858700c10046032801100b6008a013c0270172012a013c02709fe1d5409e804a804f009c034804b0ae200ba013c5a7012e012a002c5a10ef21aa40478dcb0b2600b400292fd004e02ac6ea831a805b00b46e585a100d600dc2c98d350b361574696406b805a16840478593057201ac5ee859b0aba2f6a016cdcb011e02340678027017a02ec04685a10ef21aa40478dcb005a026404090a9082e02fa04cc55d0abe012a040c0bb0a6202f43bc86a91b96020420b8cd2810302ec2988027011a16843bc86a9011e372c2c9802d0132001405592fd201616bc853402da35e5244217842d005a02049998e4d04d102fe2cd8ce4804f02ec2d08dcb07ee166c0139255038a4d740118428804f02fc2d08593050a009a05fc08f235e0d9402640bda35e372c2d080bd07ee347c05d40bd817602343bc86a9011e372c8d78593017a001405592fd1ba902f615c8d1e8177168418d408d8b26023c2cd808c808f04d40368559008d02e603085650ad600ba05bc099000902d6b7780c28167169c01182ad012d028e37b809680b30054000405587260e5402a805881430edc085405580aa0dd49be4055872a004a01cc2ad0509004e050800d0072004c05080650b36019c2ac8054814301f400640878006010203ec0130f0601043c6804b0007000c031405d95d6158c2c38b0480631e0c0b04013802628d40064013801a00c403a805d0b0e01d4009859100fa2b5c05a8b1e80fb336c03e405d801a00c403a858700b100e603a8031802600343c6878100ca00940378039010a02cc1d682ed116a469c46b80ad0082018c3d180bf0062014c38c83168073003403780250f1a1e04009880f016e017401d82d50e1e028400d81f7014629bc53480870071028e86b88d311a2232c403881721da028c9b840a18e1e00941cd88d311a2232c403881721da009400980a114de26c453480871b850286b7180a1162902de407804100c6014c05f80b380760176924871324920d2444f80a712ca016e156807e8027016c032805d0b0e004a02dc5a700b5004e0098aaa815f1bdc02f405994c60164031409986b60262056d0d70ade297a03ec07d15d502ae0799314814f1c6431287428147095c339838f02aa0d32050c1fb071e095c9b8834d079a479a03cc07700f1001e003945a80c3001c030409d800e42aa04dc0070351025e00380b6812b001c661405b800e016a046c0070181022e00383348107001c6fb407f800e043203ec00710f501ee0038bb480ef001c8fd4075800e1e3a039c007143d01c60038a1a80df001c1d3406d800e2fa2035c00717c501a60038d6880cf001c5814063800e29b202fc00715ed01760038ab480ab001c5744053800e2c62025c0071639011e0038bd68083001c590403d800e321201bc0071a8100ce0038b888063001c589402f800e348a015c00716ed009e00383a4804b001c26f4019800e0de45c4401785ca55fa00ac0070751003e003809c801b001c03f400b800e1e3c0254007800e02bc0054007800e0f6400b4007800e38bc00b4007801a4ea40038017001636a4a6189a2801b001c9d490ad002e1c6c3a88242800f005c38d800b00621d440078005002a0a3c5fa830d0032001c4e380f1060212cc3068742800f4ea40058007006203ec008800d2bf10056007800b03260374305868112a9003e00793a90016001c01884c4801f003c15e800b2752001c01281db1f86009c00a835d00561dec5c5402b875e0f047de402780160af40138024801f0af4012802b000e002c0b7800e8057002c013c55f004d00960038031170a2d240878024804f4ea40038b47057a31ba012c031001600445ca825f0b3e2d9200cc751052d005e011800a802b157c005400f8ae20172005c00b000e298c01880651356002e007801515d6002c2d08adc802b003c0058add01ae0284007800701760d0406b400f801e1e1c3bd8014801f003c34087170ec6002c00b83a10412056a007d3a9001e001c580800f002e006400580250ada001c01884311892167412b8379196e0ff43448021293e022c3038801195e04548a24025801e001c0464019800e00c46568c6b1a92193c0878d4c802f003c9d48017077a001c3bd8158802f4ea400ac00f000e0342005c0170a2a001c018800b002a009c00c806d000a009401582bd005d006633c8027002a002c00b83ab0a2a001c018800507a200cc04286a10db61b5c01b845702461cec12785a509ba12bc00c4037800a0f341d58515000e00c49888313126e0aac080907f13063eba019c3b10205009e00a8054803300647d240158ef6005c01880650a2a001c3c38027005600bc04f8003006e019c49f80850d5a1c5c1d587510d0211a400a82dd05fe0d2409c807104560fb405389be805f2c7c1d78ab28057021c53740278ef600c40138017010a0ec4032800701aa2c12013c77b0a2a00c4003800b004b45042d2400b80161e1c28a80250016005c0188717232e0b241d580070ea2009c16e803526ba4be426491f9027608fc14d829d2a4203bc2d2402780620eac856911f007a1c5c16480070ea209ac1d080f900562774017813b006200ec856911f232e0b241d580070ea2169402081cf0d5a1054434805313c2365c21591f9004e0fc4192817f24060f1c1fd82f108fe0f3c1c68046805f1c5c0318c4a8057))) (q (ReplayFast.packedGroup 5 0x1e0098009000e007403340078012003c0208007010a0ec434b80632d562384894886b041a1b0c005400780220024007804100160b7c3ab800724ca05ac37b803500be014c8c988dd011611dc035845b275500463ab800b076e001c02680108017002405780150076002c004800f0082018c17183b70151002600d80130012007403280190349002600d807f0012001c2cc801f119642ec8c992012d562b540348084803f004c00d8065015a00bc01d401b800e00fa004c01b0012004c003801f0b36010c03d401f8106006e2c9805c802300440284009800e026400a803b001200c4016400994de19cc02a8013000e019405688d3100e002458a801b03ee0334005400991a6201c00994ed0015001e00983b7002600140438013000a001c131915302fa0022003c1a1000e003e0028012800f001c009800f005e00260048563013d006637b8012801f003c0094007803200ec0278007000a00c402c4019800e003e002808680030164000400d808e00e2005d0cd006d001e011801280070eac1e2800700060f0400c85a7076e04a40068021001626840078b45134a007c37080b52c0d0086005870d004a007e1d5875c80130024575401980b20edc006c08f0251002e0468c6080070f041e28007001a002c2d38019012e000a00cc58d0015003601e83bb0032002a003c3c506a6003400f8049003e0f1400383c10033009c04040078056169c00f83c507561c6c01980190d12095c3348353293e00843278379106e22bc30383df07b64da435e8151067e118c22186f3000e00a200cc68904ae19a41d5807100e60064a4f80210c9e039c31b92b507be0f6c40088af01b2054402b86bd0782293c417844300da218414884ce80670d4c030402b803e0d4c019801f06a600ac1e080790aca01f2019c03300c302cc009404987820182006c0590019007e1e2801f06a6003400983d500b1007e34483ab003e0f043328353004a0b5c024857d010901261a9800f05ae2c9a005c6b100150046024801081335a840084095814e004203cc6b100f1023e35880a4807f00fc00840078d62001a046c6b10139020635880b08087010c0084077984e004203ac0db0021006e00d801080d70b0c0084069901e0042030c6b100ed016e44f801080b31ac403a404d8f1a0042025c6c90021011e34d8010808b19ec00840398db2004201bc0370146021201bc047008a00be3ab83b704fa0bfa002ca3507720012016c50100b1009e3c180948023009c0088ae6804f009c2b58061002200b42cd8d24805b00443b5802f00ea00b41e080392b360132017c0110166035a016c2c9016d0046013856f0022) (q (ReplayFast.packedGroup 3 0x8c142800900020164002806e8013000c37b83b700461d5c16e871b069200740bb813904163914121805b137d000e03780018046492404d8023000600241a4800100b20f143f94001a4a60aec14b82111c26068c000400980460284001800900460b7400586590eaa0d2491f83b31cea02240f6800d02c601d40cb80910935003691f83490e361d0c04a91868017008c1a48297012a05b2004c0450765000e01182dd0006191c004831d0126012c0c240098006191c011800900b20f141e94009863a008a001c15f058e09340ab80230012000c88a40098046259c88f80170046259c16e911507820ce440a80770019) (ReplayFast.packedGroup 0 0xe026c00186f7076e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35747 : (runProg 6 (evenMask 217) (s35747,get4 s35747 0) p35747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h91 h96 h106 h111 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35747 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,Z7455,(R u1 Z5 1)⟩,⟨Z899,(R Z4585 u106 106),Z899,Z899⟩,⟨Z1735,Z5336,Z1735,Z1735⟩,⟨Z2662,Z6310,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z173 68),Z3738,Z7735,(R u68 Z173 68)⟩,⟨Z1129,(R Z4778 u78 78),Z1129,Z1129⟩,⟨(R u46 Z1935 46),Z5582,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2787 117),(R Z6568 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4007 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1314,(R Z4879 u78 78),Z1314,Z1314⟩,⟨(R u121 Z2123 121),(R Z5757 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z6829,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z645,Z4266,Z645,Z645⟩,⟨Z1506,(R Z5161 u86 86),Z1506,Z1506⟩,⟨(R u111 Z2428 111),Z5970,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u124 Z3295 124),(R Z7117 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,Z7526,(R u65 Z27 65)⟩,⟨(R u91 Z958 91),Z4644,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1803,Z5388,Z1803,Z1803⟩,⟨Z2699,Z6370,Z2699,Z2699⟩⟩,⟨⟨Z248,Z3799,(R Z7807 u64 64),Z248⟩,⟨Z1165,(R Z4798 u78 78),Z1165,Z1165⟩,⟨Z1977,Z5673,Z1977,Z1977⟩,⟨(R u117 Z2836 117),Z6654,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z464,(R Z4032 u78 78),Z464,Z464⟩,⟨(R u91 Z1368 91),(R Z4903 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2220 111),(R Z5782 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2981 121),Z6940,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4381 u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5188 u86 86),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6054,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3339,Z7196,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,Z7641,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4702,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5417,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R Z6448 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3841,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u32 Z1202 32),(R Z4842 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2033,Z5692,Z2033,Z2033⟩,⟨(R Z2885 u64 64),Z6736,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4149 u86 86) u106 106),Z546,Z546⟩,⟨(R u32 Z1406 32),(R Z5103 u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 Z2274 124),Z5812,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7026 u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4473 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5256,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2498,Z6145,Z2498,Z2498⟩,⟨Z3385,Z7305,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3691,Z7673,(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R (R Z4759 u78 78) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1883 53),(R Z5550 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2753,Z6502,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),Z3884,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R Z4861 u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2070,Z5723,Z2070,Z2070⟩,⟨(R u57 Z2914 57),Z6783,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4206,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,(R (R Z5138 u86 86) u106 106),Z1473,Z1473⟩,⟨(R u46 Z2353 46),Z5842,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3205 u110 110),Z7072,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z780 u15 15),Z4538,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5281,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2601,Z6234,Z2601,Z2601⟩,⟨Z3443,Z7423,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3534,Z7468,(R u1 Z11 1)⟩,⟨(R Z915 u86 86),Z4592,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1760 u106 106),Z5355,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2667,Z6322,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z180 1),Z3760,(R Z7747 u64 64),(R u1 Z180 1)⟩,⟨Z1135,(R Z4783 u78 78),Z1135,Z1135⟩,⟨Z1947,Z5655,Z1947,Z1947⟩,⟨(R u53 Z2808 53),(R Z6600 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4012 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1319,(R Z4884 u78 78),Z1319,Z1319⟩,⟨(R Z2131 u106 106),(R Z5762 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2946,(R Z6847 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z655,Z4286,Z655,Z655⟩,⟨Z1510,(R Z5170 u86 86),Z1510,Z1510⟩,⟨(R u111 Z2432 111),Z5990,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u124 Z3302 124),Z7129,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7541,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4660,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,Z5395,Z1814,Z1814⟩,⟨(R u124 Z2707 124),Z6382,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3806,(R Z7826 u64 64),(R (R Z275 u78 78) u86 86)⟩,⟨Z1177,(R Z4817 u78 78),Z1177,Z1177⟩,⟨Z2000,Z5678,Z2000,Z2000⟩,⟨(R u117 Z2846 117),(R Z6671 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4043 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1373 91),(R Z5064 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2228 111),Z5789,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 Z3089 124),(R Z6970 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u46 Z671 46),Z4388,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5201,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u46 Z2465 46),Z6078,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3353,Z7232,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,Z7645,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4714,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z5524,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z6456,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z323,Z3868,Z323,Z323⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z4848 u78 78),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2040,Z5704,Z2040,Z2040⟩,⟨Z2896,Z6742,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z555 4),(R Z4158 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5108 u86 86),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u124 Z2285 124),Z5819,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7042,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4482,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 Z1608 32),Z5264,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6166 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,Z7337,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,(R Z7687 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R (R Z4763 u78 78) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z5557,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),Z6514,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3977 u78 78) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R (R Z4866 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z5731,Z2076,Z2076⟩,⟨(R u57 Z2921 57),Z6791,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4220,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,(R Z5146 u86 86),Z1481,Z1481⟩,⟨(R u46 Z2357 46),Z5848,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R Z3209 u110 110),Z7076,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z811,(R Z4553 u106 106),Z811,Z811⟩,⟨(R u65 Z1689 65),Z5290,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z6254,Z2609,Z2609⟩,⟨Z3470,Z7428,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3543,(R Z7478 u64 64),(R u1 Z16 1)⟩,⟨Z940,Z4624,Z940,Z940⟩,⟨(R Z1764 u106 106),Z5371,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2678,(R Z6346 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z206 65),Z3775,(R Z7762 u64 64),(R u65 Z206 65)⟩,⟨Z1153,(R (R Z4789 u78 78) u106 106),Z1153,Z1153⟩,⟨Z1966,(R Z5664 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2818 53),Z6622,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4019 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,(R Z4890 u78 78),Z1329,Z1329⟩,⟨(R u46 Z2154 46),(R Z5767 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2954 57),(R Z6873 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 Z659 46),Z4298,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1514 32),(R Z5174 u86 86),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6010,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3317,Z7138,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7576,Z35⟩,⟨(R u4 Z982 4),Z4672,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5399,Z1818,Z1818⟩,⟨(R u53 Z2721 53),Z6402,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3827,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1181,(R Z4821 u78 78),Z1181,Z1181⟩,⟨Z2010,Z5682,Z2010,Z2010⟩,⟨Z2859,(R Z6688 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4047 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1381 91),(R Z5072 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2243,Z5795,Z2243,Z2243⟩,⟨(R u124 Z3093 124),Z6986,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 Z734 79),Z4400,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1562 32),Z5228,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6106,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3372,Z7248,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,(R Z7651 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4731,Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z5528,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z6466,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z4852 u78 78),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2055,(R Z5710 u106 106),Z2055,Z2055⟩,⟨Z2904,Z6764,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z563 4),(R Z4174 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1436 124),(R (R Z5128 u86 86) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2321 u47 47),Z5827,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7058,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4498,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1614 32),(R Z5269 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6186,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,Z7353,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3725,(R Z7696 u64 64),(R u68 Z165 68)⟩,⟨Z1093,(R Z4768 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1909 117),Z5564,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),Z6538,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3982 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,(R Z4870 u78 78),Z1299,Z1299⟩,⟨Z2080,Z5736,Z2080,Z2080⟩,⟨(R u57 Z2929 57),Z6800,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4228,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1498,(R (R Z5151 u86 86) u106 106),Z1498,Z1498⟩,⟨(R u46 Z2361 46),Z5859,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7085,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4560 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5297,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6270,Z2623,Z2623⟩,⟨Z3489,Z7434,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,Z7504,(R u65 Z22 65)⟩,⟨Z950,Z4634,Z950,Z950⟩,⟨Z1787,(R Z5380 u106 106),Z1787,Z1787⟩,⟨(R Z2692 u60 60),Z6358,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z218 65),Z3783,(R Z7790 u64 64),(R u65 Z218 65)⟩,⟨Z1160,(R Z4793 u78 78),Z1160,Z1160⟩,⟨Z1973,(R Z5668 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2822 53),Z6634,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z450,(R Z4026 u78 78),Z450,Z450⟩,⟨Z1336,(R Z4896 u78 78),Z1336,Z1336⟩,⟨(R Z2210 u47 47),(R Z5772 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6900 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z663,Z4312,Z663,Z663⟩,⟨Z1518,(R Z5182 u86 86),Z1518,Z1518⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6034,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3323,(R Z7162 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3615,(R Z7604 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z4686,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5407,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z6425,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3832,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1191 32),(R Z4838 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2021 111),Z5687,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2881 u64 64),Z6725,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4134 u86 86),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5080 u86 86),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2264,Z5801,Z2264,Z2264⟩,⟨(R u124 Z3097 124),(R Z7008 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4414,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u91 Z1592 91),Z5249,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u111 Z2488 111),Z6126,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3378,Z7296,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3684,Z7661,(R u4 Z153 4)⟩,⟨(R u53 Z1033 53),(R (R Z4754 u78 78) u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1864 68),(R Z5543 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R Z6489 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3880,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1253 57),(R Z4857 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2064,Z5717,Z2064,Z2064⟩,⟨Z2908,Z6777,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z577 68),(R Z4186 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,(R Z5132 u86 86),Z1469,Z1469⟩,⟨(R u46 Z2349 46),Z5834,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3158,(R Z7067 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u32 Z772 32),Z4520,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1623 32),(R Z5276 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2581,Z6210,Z2581,Z2581⟩,⟨Z3427,Z7399,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3732,(R Z7717 u64 64),(R u68 Z169 68)⟩,⟨Z1099,(R (R Z4774 u78 78) u106 106),Z1099,Z1099⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨(R u117 Z2781 117),Z6550,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z384,(R Z3988 u78 78),Z384,Z384⟩,⟨Z1309,(R Z4875 u78 78),Z1309,Z1309⟩,⟨(R u57 Z2086 57),Z5749,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),Z6821,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4238,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1502 32),(R (R Z5156 u86 86) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2365 46),Z5954,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3259 u123 123),Z7109,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z879,(R Z4570 u106 106),Z879,Z879⟩,⟨Z1724,Z5328,Z1724,Z1724⟩,⟨Z2649,Z6294,Z2649,Z2649⟩,⟨Z3498,Z7444,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R Z7460 u64 64),(R u1 Z7 1)⟩,⟨(R Z911 u86 86),(R Z4586 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1736,Z5338,Z1736,Z1736⟩,⟨(R Z2663 u123 123),Z6312,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u68 Z174 68),Z3739,Z7736,(R u68 Z174 68)⟩,⟨Z1130,(R Z4779 u78 78),Z1130,Z1130⟩,⟨Z1937,Z5583,Z1937,Z1937⟩,⟨(R Z2805 u86 86),Z6570,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4008 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1315,(R Z4881 u78 78),Z1315,Z1315⟩,⟨(R u121 Z2125 121),(R Z5759 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z6833,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4274 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1507,(R Z5163 u86 86),Z1507,Z1507⟩,⟨(R u111 Z2429 111),Z5974,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u124 Z3296 124),Z7119,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3583,(R Z7530 u64 64),(R u65 Z28 65)⟩,⟨(R u91 Z961 91),Z4646,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,Z5390,Z1805,Z1805⟩,⟨(R u124 Z2701 124),Z6374,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z249,Z3800,(R Z7817 u64 64),Z249⟩,⟨Z1172,(R Z4814 u78 78),Z1172,Z1172⟩,⟨Z1981,Z5674,Z1981,Z1981⟩,⟨(R u117 Z2843 117),Z6666,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z466,(R Z4034 u78 78),Z466,Z466⟩,⟨(R u91 Z1369 91),(R Z5061 u86 86),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u111 Z2222 111),(R Z5784 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3010 57),(R Z6945 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4382 u106 106),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5189 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6070,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3341,Z7200,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z7642 u64 64),Z88⟩,⟨(R u68 Z1006 68),Z4704,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5521,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),Z6450,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3854,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1205,(R Z4844 u78 78),Z1205,Z1205⟩,⟨Z2035,Z5697,Z2035,Z2035⟩,⟨Z2890,Z6737,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4150 u86 86) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5104 u86 86),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2275,Z5816,Z2275,Z2275⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7030 u64 64),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4474 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u91 Z1597 91),(R Z5258 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2499,Z6146,Z2499,Z2499⟩,⟨Z3386,(R Z7306 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3692,Z7676,(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R (R Z4760 u78 78) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z5551,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),Z6506,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3885,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4862 u78 78) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2071,Z5725,Z2071,Z2071⟩,⟨(R u57 Z2917 57),Z6784,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4210,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,(R Z5140 u86 86),Z1474,Z1474⟩,⟨(R u46 Z2354 46),Z5843,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3206,Z7073,Z3206,Z3206⟩⟩,⟨⟨(R u79 Z791 79),Z4546,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5283,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2602,Z6236,Z2602,Z2602⟩,⟨Z3445,Z7424,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R Z7473 u64 64),(R u1 Z12 1)⟩,⟨(R Z916 u86 86),Z4614,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1761,Z5356,Z1761,Z1761⟩,⟨Z2669,Z6326,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z182 1),Z3761,(R Z7753 u64 64),(R u1 Z182 1)⟩,⟨Z1137,(R Z4785 u78 78),Z1137,Z1137⟩,⟨Z1954,Z5657,Z1954,Z1954⟩,⟨(R u53 Z2809 53),Z6602,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4013 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z4885 u78 78),Z1325,Z1325⟩,⟨(R u46 Z2147 46),(R Z5763 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2951 57),Z6850,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z656 46),Z4290,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u32 Z1511 32),(R Z5171 u86 86),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2433 111),Z5998,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3304,Z7131,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7556 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4666,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,Z5396,Z1815,Z1815⟩,⟨(R u124 Z2709 124),Z6394,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3808,(R Z7836 u64 64),(R Z276 u78 78)⟩,⟨Z1178,(R Z4818 u78 78),Z1178,Z1178⟩,⟨(R Z2001 u47 47),Z5679,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2847 117),(R Z6672 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4044 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1375 91),(R Z5065 u86 86),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 Z2233 111),Z5791,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 Z3090 124),Z6972,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u46 Z672 46),Z4392,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1553,Z5223,Z1553,Z1553⟩,⟨(R u46 Z2467 46),Z6094,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3355,(R Z7237 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,Z7646,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z4718,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5525,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z6457,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3873,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1231 u86 86),(R (R Z4849 u78 78) u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2044,Z5707,Z2044,Z2044⟩,⟨Z2899,Z6746,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z557 4),(R Z4162 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5109 u86 86),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u124 Z2287 124),Z5821,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7053,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4486,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 Z1609 32),Z5266,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6168 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R Z7342 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3719,Z7689,(R u68 Z162 68)⟩,⟨(R Z1070 u86 86),(R (R Z4764 u78 78) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1903 117),Z5559,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z6526,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3978 u78 78) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R (R Z4867 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2077,Z5732,Z2077,Z2077⟩,⟨(R u57 Z2922 57),(R Z6792 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z599,Z4222,Z599,Z599⟩,⟨Z1495,(R (R Z5148 u86 86) u106 106),Z1495,Z1495⟩,⟨(R u46 Z2358 46),Z5849,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3211,Z7080,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),(R Z4554 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5291,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6256,Z2610,Z2610⟩,⟨Z3471,Z7429,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R Z7482 u64 64),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),Z4626,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1765,(R Z5373 u106 106),Z1765,Z1765⟩,⟨Z2679,(R Z6348 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z207 65),Z3776,(R Z7768 u64 64),(R u65 Z207 65)⟩,⟨Z1154,(R Z4790 u78 78),Z1154,Z1154⟩,⟨Z1969,(R Z5665 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2819 53),(R Z6626 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4020 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,(R Z4892 u78 78),Z1330,Z1330⟩,⟨Z2160,(R Z5768 u106 106),Z2160,Z2160⟩,⟨(R u57 Z2955 57),(R Z6883 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z660,Z4306,Z660,Z660⟩,⟨(R u32 Z1515 32),(R Z5176 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6022,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3318,Z7139,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3596,(R Z7577 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z4674,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z5401,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z6406,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3828,Z281,Z281⟩,⟨Z1182,(R Z4822 u78 78),Z1182,Z1182⟩,⟨(R u111 Z2011 111),Z5683,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2871,(R Z6710 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z515 u15 15),(R Z4048 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1384 91),(R Z5074 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2247,Z5797,Z2247,Z2247⟩,⟨(R u124 Z3094 124),(R Z6991 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4404,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1568,Z5231,Z1568,Z1568⟩,⟨(R u111 Z2485 111),Z6110,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3373,(R Z7256 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,Z7654,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z4732,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),Z5535,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z6470,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R Z4853 u78 78),Z1235,Z1235⟩,⟨Z2056,(R Z5713 u106 106),Z2056,Z2056⟩,⟨Z2905,Z6767,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z564 4),(R Z4175 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,(R Z5129 u86 86),Z1447,Z1447⟩,⟨(R u111 Z2334 111),Z5830,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7059,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4506,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1617 32),(R Z5270 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6194,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z7356,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3726,Z7699,(R u68 Z166 68)⟩,⟨Z1095,(R Z4770 u78 78),Z1095,Z1095⟩,⟨(R u117 Z1913 117),Z5565,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),Z6542,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3983 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1300,(R Z4871 u78 78),Z1300,Z1300⟩,⟨Z2081,Z5737,Z2081,Z2081⟩,⟨(R u121 Z2931 121),(R Z6805 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4230,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1499,(R (R Z5152 u86 86) u106 106),Z1499,Z1499⟩,⟨(R u46 Z2362 46),Z5862,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7094 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4562 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z5308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6274,Z2634,Z2634⟩,⟨Z3491,Z7438,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7510,(R u65 Z23 65)⟩,⟨(R u91 Z952 91),Z4641,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1788,(R Z5381 u106 106),Z1788,Z1788⟩,⟨Z2693,Z6362,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z219 65),Z3784,(R Z7796 u64 64),(R u65 Z219 65)⟩,⟨Z1161,(R Z4794 u78 78),Z1161,Z1161⟩,⟨(R Z1974 u110 110),(R Z5670 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2833 117),Z6646,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z459,(R Z4028 u78 78),Z459,Z459⟩,⟨Z1337,(R Z4897 u78 78),Z1337,Z1337⟩,⟨(R Z2212 u47 47),(R Z5773 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6910,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z664,Z4374,Z664,Z664⟩,⟨Z1519,(R Z5183 u86 86),Z1519,Z1519⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6042,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3327,(R Z7172 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3617,Z7633,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z4690,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z5410,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z6426,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,Z3835,Z304,Z304⟩,⟨(R u32 Z1196 32),(R (R Z4839 u78 78) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2026,Z5688,Z2026,Z2026⟩,⟨Z2882,(R Z6730 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4136 u86 86),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5081 u86 86),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2266 u60 60),Z5802,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3098 124),Z7010,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z739 79),Z4416,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u79 Z1593 79),Z5250,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 Z2489 111),Z6130,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3380,Z7297,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3686,(R Z7666 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z4756 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R Z5544 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R Z6490 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3881,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1254 57),(R Z4858 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2065,Z5719,Z2065,Z2065⟩,⟨Z2909,(R Z6778 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z580 68),Z4190,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,(R Z5134 u86 86),Z1470,Z1470⟩,⟨(R u46 Z2350 46),Z5837,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3180 u64 64),Z7068,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u32 Z774 32),Z4522,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5277,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2582,Z6226,Z2582,Z2582⟩,⟨Z3428,Z7400,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3733,Z7721,(R u68 Z170 68)⟩,⟨Z1100,(R Z4775 u78 78),Z1100,Z1100⟩,⟨(R u46 Z1926 46),Z5571,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2782 117),Z6562,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,(R Z3996 u78 78),Z387,Z387⟩,⟨Z1310,(R Z4876 u78 78),Z1310,Z1310⟩,⟨(R u57 Z2089 57),Z5752,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2939 121),Z6823,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4246,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1503 32),(R Z5157 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u46 Z2366 46),Z5958,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u124 Z3291 124),Z7110,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z882,(R Z4574 u106 106),Z882,Z882⟩,⟨Z1726,Z5332,Z1726,Z1726⟩,⟨Z2658,Z6298,Z2658,Z2658⟩,⟨Z3500,Z7447,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3530,Z7462,(R u1 Z8 1)⟩,⟨(R Z913 u86 86),Z4589,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1738,(R Z5353 u106 106),Z1738,Z1738⟩,⟨(R Z2665 u123 123),Z6314,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z175,Z3741,(R Z7740 u64 64),Z175⟩,⟨Z1132,(R Z4780 u78 78),Z1132,Z1132⟩,⟨(R u46 Z1939 46),Z5586,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2806,Z6577,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4010 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R Z4882 u78 78),Z1316,Z1316⟩,⟨(R u121 Z2126 121),(R Z5760 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),Z6839,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z653,(R Z4275 u106 106),Z653,Z653⟩,⟨Z1508,(R Z5165 u86 86),Z1508,Z1508⟩,⟨(R u111 Z2430 111),Z5978,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3298,Z7122,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R Z7538 u64 64),(R u65 Z29 65)⟩,⟨Z966,Z4650,Z966,Z966⟩,⟨Z1808,Z5391,Z1808,Z1808⟩,⟨(R u124 Z2703 124),Z6377,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z250,Z3801,Z7821,Z250⟩,⟨Z1174,(R Z4815 u78 78),Z1174,Z1174⟩,⟨Z1984,Z5675,Z1984,Z1984⟩,⟨(R u117 Z2844 117),(R Z6669 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4036 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1370 91),(R Z5062 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2224,(R Z5785 u106 106),Z2224,Z2224⟩,⟨(R u57 Z3011 57),(R Z6958 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z669,(R Z4383 u106 106),Z669,Z669⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5192 u86 86),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2448 111),Z6074,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3351,(R Z7201 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,Z7643,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z4707,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z5522 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z6453,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z317,Z3861,Z317,Z317⟩,⟨Z1218,(R Z4845 u78 78),Z1218,Z1218⟩,⟨Z2036,Z5701,Z2036,Z2036⟩,⟨Z2893,Z6738,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4151 u86 86) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1422 91),(R (R Z5105 u86 86) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u124 Z2276 124),Z5817,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7036 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4475 u106 106),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5260,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2500,Z6150,Z2500,Z2500⟩,⟨Z3390,Z7332,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3696,(R Z7677 u64 64),(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),(R (R Z4761 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1887 53),Z5552,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2755 53),Z6509,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3886,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4863 u78 78) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2072,Z5728,Z2072,Z2072⟩,⟨(R u57 Z2918 57),Z6785,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4214 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,(R Z5141 u86 86),Z1476,Z1476⟩,⟨(R u46 Z2355 46),Z5845,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R Z3207 u110 110),Z7074,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 Z793 79),Z4548,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1659,Z5285,Z1659,Z1659⟩,⟨Z2607,Z6246,Z2607,Z2607⟩,⟨Z3446,Z7426,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3538,Z7474,(R u1 Z14 1)⟩,⟨Z917,Z4616,Z917,Z917⟩,⟨(R Z1762 u106 106),Z5357,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2670,Z6330,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z186 1),Z3762,Z7754,(R u1 Z186 1)⟩,⟨Z1146,(R Z4787 u78 78),Z1146,Z1146⟩,⟨Z1957,Z5662,Z1957,Z1957⟩,⟨(R u53 Z2810 53),Z6606,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4015 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,(R Z4887 u78 78),Z1326,Z1326⟩,⟨(R u46 Z2149 46),(R Z5764 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2952 57),(R Z6855 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z657,Z4291,Z657,Z657⟩,⟨(R u32 Z1512 32),(R Z5172 u86 86),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6002,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u124 Z3307 124),Z7132,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,Z7567,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),Z4668,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,Z5397,Z1816,Z1816⟩,⟨(R u124 Z2710 124),(R Z6398 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R Z277 u86 86),Z3823,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1179,(R Z4819 u78 78),Z1179,Z1179⟩,⟨(R Z2003 u47 47),Z5680,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2848 117),Z6682,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4045 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1378 91),(R Z5066 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2239 u123 123),Z5792,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 Z3091 124),Z6976,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4396,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1555 32),(R Z5225 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2469 46),(R Z6098 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3647,Z7647,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z4729,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z5526,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z6458,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z330,Z3874,Z330,Z330⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z4850 u78 78),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2046,(R Z5708 u106 106),Z2046,Z2046⟩,⟨Z2902,(R Z6747 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z560 4),(R Z4166 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5111 u86 86),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R Z2290 u106 106),Z5822,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7056,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4490,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1611 32),Z5267,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6170,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,Z7343,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3721,Z7691,(R u68 Z163 68)⟩,⟨Z1082,(R (R Z4766 u78 78) u86 86),Z1082,Z1082⟩,⟨(R u117 Z1905 117),Z5560,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),(R Z6530 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3980 u78 78) u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,(R Z4868 u78 78),Z1288,Z1288⟩,⟨Z2078,Z5733,Z2078,Z2078⟩,⟨(R u57 Z2927 57),Z6794,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z605,Z4224,Z605,Z605⟩,⟨Z1496,(R (R Z5149 u86 86) u106 106),Z1496,Z1496⟩,⟨(R u46 Z2359 46),Z5852,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7081 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4555 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6262,Z2611,Z2611⟩,⟨Z3472,Z7432,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7501,(R u65 Z20 65)⟩,⟨(R Z942 u27 27),Z4628,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1776,(R Z5374 u106 106),Z1776,Z1776⟩,⟨(R Z2688 u60 60),Z6350,(R Z2688 u60 60),(R Z2688 u60 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3778,(R Z7775 u64 64),(R u65 Z208 65)⟩,⟨Z1156,(R Z4791 u78 78),Z1156,Z1156⟩,⟨(R Z1971 u110 110),(R Z5666 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2820 53),(R Z6628 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,(R Z4022 u78 78),Z436,Z436⟩,⟨Z1331,(R Z4893 u78 78),Z1331,Z1331⟩,⟨Z2189,(R Z5769 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2956 57),Z6886,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4308,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 Z1516 32),(R Z5177 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 Z2438 111),(R Z6026 u64 64),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3319,(R Z7144 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,Z7586,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z4676,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5402,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6412,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,⟨(R u32 Z1184 32),(R Z4824 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2012 111),Z5685,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2878,(R Z6712 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4122 u86 86),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5076 u86 86),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2249,Z5798,Z2249,Z2249⟩,⟨(R u124 Z3095 124),(R Z7000 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 Z736 79),Z4406,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u91 Z1590 91),Z5233,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 Z2486 111),Z6114,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3375,(R Z7282 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3682,Z7655,(R u4 Z144 4)⟩,⟨(R u53 Z1030 53),(R (R Z4751 u78 78) u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1862 68),Z5538,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),Z6474,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3878,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z4854 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,(R Z5715 u106 106),Z2058,Z2058⟩,⟨Z2906,Z6769,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z566 4),(R Z4182 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,(R Z5130 u86 86),Z1450,Z1450⟩,⟨(R u111 Z2336 111),Z5831,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7062,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4510,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1618 32),(R Z5273 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2560,Z6202,Z2560,Z2560⟩,⟨Z3424,(R Z7361 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3727,(R Z7704 u64 64),(R u68 Z167 68)⟩,⟨Z1097,(R Z4772 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1914 117),Z5567,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),Z6544,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3984 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,(R Z4872 u78 78),Z1302,Z1302⟩,⟨Z2082,Z5742,Z2082,Z2082⟩,⟨(R u121 Z2932 121),Z6812,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4234,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1500,(R (R Z5153 u86 86) u106 106),Z1500,Z1500⟩,⟨(R u46 Z2363 46),Z5868,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R Z3237 u47 47),Z7107,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z859,(R Z4566 u106 106),Z859,Z859⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨Z2635,Z6286,Z2635,Z2635⟩,⟨Z3493,Z7442,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R Z7511 u64 64),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),Z4642,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,Z5382,Z1789,Z1789⟩,⟨(R u124 Z2694 124),Z6364,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z225,Z3787,Z7797,Z225⟩,⟨Z1162,(R Z4795 u78 78),Z1162,Z1162⟩,⟨(R Z1975 u110 110),(R Z5671 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2834 117),(R Z6650 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z461,(R Z4030 u78 78),Z461,Z461⟩,⟨Z1338,(R Z4899 u78 78),Z1338,Z1338⟩,⟨(R Z2215 u47 47),(R Z5778 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2977 121),(R Z6916 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u46 Z665 46),Z4376,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1520,(R Z5185 u86 86),Z1520,Z1520⟩,⟨(R u111 Z2444 111),Z6046,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3331,Z7190,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3619,Z7634,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z4692,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5413,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z6442,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3837,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1197 32),(R Z4840 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2030,Z5689,Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z6732,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4142 u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5086 u86 86),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2267 u60 60),Z5806,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7015 u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4418,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1594,Z5251,Z1594,Z1594⟩,⟨(R u111 Z2490 111),Z6138,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3382,Z7298,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3689,Z7667,(R u4 Z155 4)⟩,⟨(R u53 Z1041 53),(R (R Z4757 u78 78) u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),(R Z5546 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R Z6492 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3882,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4859 u78 78) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2066,Z5720,Z2066,Z2066⟩,⟨Z2910,Z6781,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z581 68),Z4192,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,(R Z5136 u86 86),Z1471,Z1471⟩,⟨(R u46 Z2351 46),Z5839,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3197,Z7070,Z3197,Z3197⟩⟩,⟨⟨(R u32 Z777 32),Z4526,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5278,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2585,(R Z6230 u64 64),Z2585,Z2585⟩,⟨Z3430,Z7401,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3735,(R Z7722 u64 64),(R u68 Z171 68)⟩,⟨Z1101,(R Z4776 u78 78),Z1101,Z1101⟩,⟨Z1928,Z5575,Z1928,Z1928⟩,⟨(R u117 Z2784 117),Z6564,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4003 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1311,(R Z4877 u78 78),Z1311,Z1311⟩,⟨(R u57 Z2095 57),(R Z5753 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),Z6827,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4250,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1504 32),(R Z5158 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2367 46),Z5962,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3292,Z7112,Z3292,Z3292⟩⟩,⟨⟨Z885,(R Z4582 u106 106),Z885,Z885⟩,⟨Z1729,Z5333,Z1729,Z1729⟩,⟨(R Z2660 u123 123),Z6302,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3501,Z7448,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,Z7466,(R u1 Z9 1)⟩,⟨Z914,Z4591,Z914,Z914⟩,⟨Z1744,Z5354,Z1744,Z1744⟩,⟨Z2666,Z6318,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3756,Z7743,(R u1 Z176 1)⟩,⟨Z1134,(R Z4782 u78 78),Z1134,Z1134⟩,⟨(R u46 Z1942 46),(R Z5653 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2807 53),Z6594,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4011 u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R Z4883 u78 78),Z1317,Z1317⟩,⟨(R u121 Z2128 121),(R Z5761 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6842,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z654,Z4282,Z654,Z654⟩,⟨Z1509,(R Z5168 u86 86),Z1509,Z1509⟩,⟨(R u111 (R u79 Z2431 79) 111),Z5982,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R u124 Z3301 124),Z7128,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,Z7540,(R u65 Z30 65)⟩,⟨Z970,Z4658,Z970,Z970⟩,⟨Z1813,Z5393,Z1813,Z1813⟩,⟨(R u124 Z2706 124),Z6378,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z254,Z3803,(R Z7822 u64 64),Z254⟩,⟨Z1176,(R (R Z4816 u78 78) u106 106),Z1176,Z1176⟩,⟨(R Z1998 u47 47),Z5676,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2845 117),(R Z6670 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4042 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1372 91),(R (R Z5063 u86 86) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2226 111),(R Z5788 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3013 57),Z6965,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4384 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5200,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2454,Z6077,Z2454,Z2454⟩,⟨Z3352,Z7228,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3637,Z7644,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4708,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5523,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),Z6454,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3866,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4847 u78 78),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2038,Z5703,Z2038,Z2038⟩,⟨Z2895,Z6739,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z554 4),(R Z4154 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1423 91),(R Z5107 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u124 Z2278 124),Z5818,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3105,Z7038,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z745 79),Z4478,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1607 32),Z5261,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2506 u110 110),Z6162,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3412,Z7333,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3710,(R Z7681 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R Z4762 u78 78) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),Z5555,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),Z6510,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3907,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4864 u78 78) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2073,Z5730,Z2073,Z2073⟩,⟨(R u57 Z2920 57),Z6787,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4218,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1479,(R Z5144 u86 86),Z1479,Z1479⟩,⟨(R u46 Z2356 46),Z5846,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3208 u110 110),Z7075,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4550,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u1 Z1663 1),Z5288,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z6250,Z2608,Z2608⟩,⟨Z3469,Z7427,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,Z7477,(R u1 Z15 1)⟩,⟨(R Z938 u27 27),Z4622,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1763 u106 106),Z5365,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2673,Z6342,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z202 65),Z3763,(R Z7758 u64 64),(R u65 Z202 65)⟩,⟨Z1151,(R Z4788 u78 78),Z1151,Z1151⟩,⟨Z1963,(R Z5663 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z6610,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4016 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R Z4888 u78 78),Z1328,Z1328⟩,⟨Z2151,(R Z5766 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R Z6862 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z658,Z4294,Z658,Z658⟩,⟨(R u32 Z1513 32),(R Z5173 u86 86),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 Z2435 111),Z6006,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3314 u96 96),(R Z7136 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7568,(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z4670,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,Z5398,Z1817,Z1817⟩,⟨Z2715,(R Z6400 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3826,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1180,(R Z4820 u78 78),Z1180,Z1180⟩,⟨(R u111 Z2008 111),Z5681,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2857,(R Z6686 u64 64),Z2857,Z2857⟩⟩,⟨⟨Z493,(R Z4046 u78 78),Z493,Z493⟩,⟨(R u91 Z1379 91),(R Z5071 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2242,Z5794,Z2242,Z2242⟩,⟨(R u124 Z3092 124),(R Z6981 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4398,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1557 32),Z5227,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2472,(R Z6100 u64 64),Z2472,Z2472⟩,⟨Z3359,(R Z7247 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3649,Z7650,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z4730,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z5527,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),Z6462,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨(R Z1233 u96 96),(R Z4851 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2052,(R Z5709 u106 106),Z2052,Z2052⟩,⟨Z2903,Z6752,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z561 4),(R Z4170 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1435 124),(R Z5113 u86 86),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7057,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4494,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1612 32),(R Z5268 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6174,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,Z7347,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3722,Z7692,(R u68 Z164 68)⟩,⟨Z1088,(R (R Z4767 u78 78) u86 86),Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z5562,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),(R Z6532 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3981 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1291,(R Z4869 u78 78),Z1291,Z1291⟩,⟨Z2079,Z5734,Z2079,Z2079⟩,⟨(R u57 Z2928 57),Z6796,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z609,Z4226,Z609,Z609⟩,⟨Z1497,(R (R Z5150 u86 86) u106 106),Z1497,Z1497⟩,⟨(R u46 Z2360 46),Z5856,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3233 u64 64),Z7083,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4558 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6266,Z2613,Z2613⟩,⟨Z3475,(R Z7433 u64 64),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7502,(R u65 Z21 65)⟩,⟨(R u91 Z948 91),Z4630,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1782,(R Z5375 u106 106),Z1782,Z1782⟩,⟨(R Z2691 u60 60),Z6354,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z212 65),Z3780,(R Z7786 u64 64),(R u65 Z212 65)⟩,⟨Z1158,(R Z4792 u78 78),Z1158,Z1158⟩,⟨(R Z1972 u110 110),(R Z5667 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2821 53),Z6630,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z440,(R Z4024 u78 78),Z440,Z440⟩,⟨Z1334,(R Z4894 u78 78),Z1334,Z1334⟩,⟨Z2198,(R Z5770 u106 106),Z2198,Z2198⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6892,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u46 Z662 46),Z4310,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1517,(R Z5181 u86 86),Z1517,Z1517⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6028 u64 64),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3321,Z7146,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3614,(R Z7596 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z4678,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5406,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z6418,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3830,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1186,(R Z4825 u78 78),Z1186,Z1186⟩,⟨(R u111 Z2014 111),Z5686,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2880 u64 64),Z6719,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4126 u86 86),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5078 u86 86) u106 106),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2253,Z5800,Z2253,Z2253⟩,⟨(R u124 Z3096 124),Z7003,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z737 79),Z4408,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5248 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u111 Z2487 111),Z6122,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3376,Z7295,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3683,(R Z7659 u64 64),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R (R Z4752 u78 78) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z5542 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),Z6486,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1245 57),(R Z4855 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2059,(R Z5716 u106 106),Z2059,Z2059⟩,⟨Z2907,Z6773,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z574 68),(R Z4184 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1464,(R Z5131 u86 86),Z1464,Z1464⟩,⟨(R Z2346 u110 110),Z5833,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7066,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,(R Z4514 u106 106),Z758,Z758⟩,⟨(R u32 Z1620 32),(R Z5275 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2576,Z6206,Z2576,Z2576⟩,⟨Z3425,(R Z7369 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,Z7712,(R u68 Z168 68)⟩,⟨Z1098,(R Z4773 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z5568,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2780 117),Z6546,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3986 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,(R Z4874 u78 78),Z1305,Z1305⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z6819,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4236,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1501 32),(R (R Z5155 u86 86) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2364 46),Z5871,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u111 Z3247 111),Z7108,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z864,(R Z4567 u106 106),Z864,Z864⟩,⟨Z1720,Z5312,Z1720,Z1720⟩,⟨Z2639,(R Z6290 u64 64),Z2639,Z2639⟩,⟨Z3495,(R Z7443 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,Z7520,(R u65 Z25 65)⟩,⟨Z956,Z4643,Z956,Z956⟩,⟨Z1799,Z5384,Z1799,Z1799⟩,⟨(R u124 Z2697 124),Z6366,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z228,Z3789,Z7806,Z228⟩,⟨Z1163,(R Z4797 u78 78),Z1163,Z1163⟩,⟨(R Z1976 u110 110),Z5672,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2835 117),(R Z6652 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z462,(R Z4031 u78 78),Z462,Z462⟩,⟨Z1339,(R Z4900 u78 78),Z1339,Z1339⟩,⟨(R u111 Z2216 111),(R Z5779 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2979 121),Z6934,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z666,Z4380,Z666,Z666⟩,⟨Z1533,(R Z5186 u86 86),Z1533,Z1533⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6050,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3337,Z7191,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,Z7637,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4694,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z5414,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R Z6446 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3839,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u32 Z1200 32),(R Z4841 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2032,Z5691,Z2032,Z2032⟩,⟨(R Z2884 u64 64),Z6733,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4146 u86 86),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1394,(R Z5087 u86 86),Z1394,Z1394⟩,⟨(R Z2268 u60 60),Z5809,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7021 u64 64),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4470,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u79 Z1595 79),Z5254,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2497,Z6142,Z2497,Z2497⟩,⟨Z3384,Z7301,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3690,(R Z7672 u64 64),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),(R Z5549 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z6494,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3883,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),(R (R Z4860 u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,Z5721,Z2068,Z2068⟩,⟨Z2911,Z6782,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z583 68),Z4198,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,(R Z5137 u86 86),Z1472,Z1472⟩,⟨(R u46 Z2352 46),Z5841,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3199,Z7071,Z3199,Z3199⟩⟩,⟨⟨(R u32 Z778 32),Z4530,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5280,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2600,(R Z6232 u64 64),Z2600,Z2600⟩,⟨Z3441,(R Z7410 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3737,(R Z7726 u64 64),(R u68 Z172 68)⟩,⟨Z1102,(R Z4777 u78 78),Z1102,Z1102⟩,⟨Z1931,Z5579,Z1931,Z1931⟩,⟨(R u117 Z2785 117),(R Z6566 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4004 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,(R Z4878 u78 78),Z1313,Z1313⟩,⟨(R u121 Z2121 121),(R Z5754 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),(R Z6828 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z644,Z4258,Z644,Z644⟩,⟨Z1505,(R Z5160 u86 86),Z1505,Z1505⟩,⟨(R u46 Z2368 46),Z5966,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3293,Z7113,Z3293,Z3293⟩⟩,⟨⟨Z888,(R Z4584 u106 106),Z888,Z888⟩,⟨Z1734,Z5334,Z1734,Z1734⟩,⟨(R Z2661 u123 123),Z6306,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3505,(R Z7452 u64 64),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35747 ok35747)
