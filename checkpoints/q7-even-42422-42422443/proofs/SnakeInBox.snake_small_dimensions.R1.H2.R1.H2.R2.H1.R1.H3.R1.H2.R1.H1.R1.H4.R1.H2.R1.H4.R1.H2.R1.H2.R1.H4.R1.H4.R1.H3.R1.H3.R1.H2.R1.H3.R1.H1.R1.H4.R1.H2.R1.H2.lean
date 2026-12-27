import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s26306 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 98967589650476) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 137998641659924) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 855787287454646304) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646737) (lf 3391859) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 11677581358) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1130524467245318232) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 7969840213335401267248) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 963865986695086126) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 837769594302578742) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 7674593210272011567118) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 8117540284307098763344) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14832607387) (lf 119855827861582) (lf 14832607387) (lf 14832607387)) (node (lf 34638710399003) (lf 14630469710) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 855766396733489174) (lf 16980353229) (lf 16980353229)) (lf 3211535))) (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 9371783753541599313964) (lf 3825606697) (lf 3825606697)) (node (lf 13758963909) (lf 138000520839200) (lf 13758963909) (lf 13758963909)) (node (lf 892971) (lf 990906273405468704) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 9298122879135705120814) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 738667307118886924) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145169) (lf 8117414170323392626744) (lf 16175145169) (lf 16175145169))) (node (node (lf 12282175639) (lf 1080962874132037639) (lf 12282175639) (lf 12282175639)) (node (lf 103915996995733) (lf 8486466144289054965814) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 7969930266636251168782) (lf 118211661586583) (lf 118211661586583)) (lf 2056411)) (node (node (lf 14966841499) (lf 14362402902) (lf 14966841499) (lf 14966841499)) (node (lf 68723570860085) (lf 1080990361923141710) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587351) (lf 8191201127926667378710) (lf 17114587351) (lf 17114587351)) (lf 3326231))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 139649520484396) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 936838890701586468) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 8117414159328276348964) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723237347941498886) (lf 783720896249823239) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 7896044232040197341236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 8191183108030599725068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056437) (lf 7674728343549600366652) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 1135007170716205110) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 1080966172667134010) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564376776) (lf 999880487445200916) (lf 14564376776) (lf 14564376776)) (lf 14093884496544902398014)) (node (node (lf 12013838499) (lf 17046741118) (lf 12013838499) (lf 12013838499)) (node (lf 12685058221) (lf 138553095848026) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 7969786158045244817434) (lf 843875) (lf 843875)) (lf 3260711))) (node (node (node (lf 335889) (lf 3211625) (lf 335889) (lf 335889)) (node (lf 59927477755949) (lf 8855247898978539700270) (lf 59927477755949) (lf 59927477755949)) (node (lf 14564270277) (lf 882808887701962812) (lf 14564270277) (lf 14564270277)) (node (lf 16980484301) (lf 7674692302657953431590) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219409) (lf 94566926450732) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 131953475846196) (lf 11879686289) (lf 11879686289)) (node (lf 114912656949392) (lf 8560280119092047478796) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007221) (lf 7969930293024530235454) (lf 2007221) (lf 2007221))) (node (node (lf 1794203) (lf 1144016568389681159) (lf 1794203) (lf 1794203)) (node (lf 9076653869361651826838) (lf 9371927876426256826426) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 8117414150532183326740) (lf 122610379350219) (lf 122610379350219)) (lf 3293443)) (node (node (lf 11611218085) (lf 1144040758250029158) (lf 11611218085) (lf 11611218085)) (node (lf 17114325167) (lf 9372026971011221946454) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 846767993437601824) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522871)))) (node (node (node (node (lf 286727) (lf 3195205) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 9371756731943835041836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 1130525562193559572) (lf 14161584323) (lf 14161584323)) (node (lf 108807751488355205487591464) (lf 990895278289027104) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7379454317793767374980) (lf 3375481) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 1080959575597367342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 639588115048153100) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 8191246178216592326704) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1080959575597105159) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 918834387595395126) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151174) (lf 7969786151448175050766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 8560280156475442823248) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832607373) (lf 131950321729614) (lf 14832607373) (lf 14832607373)) (node (lf 94905178124558541550665754) (lf 16912449614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087631) (lf 8191093041535610290198) (lf 6376087631) (lf 6376087631)) (lf 3326223))) (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 9371864818334892130348) (lf 11879653543) (lf 11879653543)) (node (lf 56630687948871) (lf 138001460477984) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 999917870841004064) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 9298194936729743179822) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 999876089398689804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8892402629997261095088) (lf 8117423177522647384120) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429905047) (lf 918834388467810358) (lf 14429905047) (lf 14429905047)) (node (lf 134702591025317) (lf 1035927977907241014) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 8191327224318187470862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68726792364093)) (node (node (lf 14966841487) (lf 15436128358) (lf 14966841487) (lf 14966841487)) (node (lf 12685107381) (lf 1144046255204073550) (lf 12685107381) (lf 12685107381)) (node (lf 6376103969) (lf 8191237156723686408214) (lf 6376103969) (lf 6376103969)) (lf 3211553))) (node (node (node (lf 188423) (lf 3539291) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 981879284820557868) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 972868785621631014) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 7674728330355460833316) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745222795) (lf 837764092583575559) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 918833285265195060) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434573) (lf 7969849200743446724620) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 8560181066288524214332) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 102263507501114) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855638) (lf 117660227125306) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311374549144) (lf 8117306064141126238228) (lf 119311374549144) (lf 119311374549144)) (lf 17114718431)) (node (node (lf 801734203301724323) (lf 1080981567373705302) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 34638576148527) (lf 138553901154406) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906709669) (lf 8191210137324945391642) (lf 15906709669) (lf 15906709669)) (lf 3457325))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 100067235512366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 972880880249536572) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 7305766428382346068006) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 1144008871808172039) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 8043744285419708792884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080978823225868432) (lf 747675606019473422) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147447) (lf 8191327250706466537534) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 13691297868) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136297) (lf 13690847308) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 8117423157731438084116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3383707)) (node (node (lf 30239724216359) (lf 138547391594616) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325103) (lf 9298194960918998990938) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 999890383049900064) (lf 131407143297191) (lf 131407143297191)) (lf 3277113)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 9297978762848117375020) (lf 1384489) (lf 1384489)) (node (lf 945866985711370435) (lf 1130525562327777302) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15638257833) (lf 972881979022753824) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033271307) (lf 3473785) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 666609712812425228) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510795824) (lf 8117540266714912718896) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243022086067363844) (lf 1135002772669693998) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 64324987297813) (lf 100063611830326) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 7969822180245194080270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872496543862660726840) (lf 8560289170271767347292) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120958896783500) (lf 8053702663) (lf 120958896783500) (lf 120958896783500)) (node (lf 105015911211163) (lf 1080981565829988430) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523604047) (lf 7969786155846221561878) (lf 8523604047) (lf 8523604047)) (lf 3277077))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 1035922479140945964) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497987) (lf 138003205521440) (lf 118210990497987) (lf 118210990497987)) (node (lf 109412288176133264657432618) (lf 1044957166320730144) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11611021453) (lf 3506559) (lf 11611021453) (lf 11611021453)) (node (lf 131403519221927) (lf 6863008549512073887796) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 7969741114352389636108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 7969930289725995352120) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 12214919222) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 9372080996614564446262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 7969669061156398088212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050138345532)) (node (node (lf 122058542629006) (lf 16107233392) (lf 122058542629006) (lf 122058542629006)) (node (lf 12685107381) (lf 126458199326806) (lf 12685107381) (lf 12685107381)) (node (lf 6241853521) (lf 8117540252421261557782) (lf 6241853521) (lf 6241853521)) (lf 3178789))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 9298239971626505338924) (lf 12550758563) (lf 12550758563)) (node (lf 5973352521) (lf 1130525564072607792) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 8191327236412815376420) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731791) (lf 94567060324396) (lf 2214731791) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 981883680853704756) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5436448841) (lf 8560172032700990390284) (lf 5436448841) (lf 5436448841)) (node (lf 1728691) (lf 8560226102284798001212) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 12483231802) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398212635) (lf 7674638249566820237332) (lf 51133398212635) (lf 51133398212635)) (lf 2089213)) (node (node (lf 88253503491431971867082756) (lf 1080983764853276679) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1432213954964668462) (lf 139654083887216) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 134156258181284) (lf 8191327230915257237530) (lf 134156258181284) (lf 134156258181284)) (lf 3178801))) (node (node (node (lf 1384583) (lf 3375473) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307602444) (lf 9297978763947629002798) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107537483) (lf 1130525564877914172) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 8191210143922015158310) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 819750793317302279) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 9371927873127721943092) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 891790796242812942) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 7674737355146901635140) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627467) (lf 112159112495180) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 126457528238156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956382669815962) (lf 8191246162823429537812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260681)) (node (node (lf 88858040197222780681601030) (lf 6862972516317008347180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325175) (lf 138001326563388) (lf 17114325175) (lf 17114325175)) (node (lf 1071984270166769830) (lf 972874282441244704) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 7896044227642150830124) (lf 7046766631) (lf 7046766631)) (node (lf 1459208065542299652) (lf 1130517866014703642) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1080992019110232232) (lf 936857579513495584) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 11677925422) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 7674512144379207122956) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194289) (lf 8560289146082511536176) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 837768495663366196) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 131953610063926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 7674701296663068655630) (lf 122610110881943) (lf 122610110881943)) (lf 1007707)) (node (node (lf 12819062935) (lf 139646903238734) (lf 12819062935) (lf 12819062935)) (node (lf 9224218816401005428890) (lf 1080983764853276750) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418639) (lf 7969822184643240591382) (lf 69825364418639) (lf 69825364418639)) (lf 3211543))) (node (node (node (lf 303109) (lf 3473751) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 126455380754476) (lf 15637881001) (lf 15637881001)) (node (lf 1035937878814244998) (lf 127550328954912) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 7674674287159932289060) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 131950321729543) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 9371765743541136310324) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104501263) (lf 7674638245168773726220) (lf 52232104501263) (lf 52232104501263)) (node (lf 811091) (lf 8191327247407931654200) (lf 811091) (lf 811091))) (node (node (lf 3825410069) (lf 100064484589622) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 918836586618650682) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 828743699054985236) (lf 5973401625) (lf 5973401625)) (lf 9335178535360133824700)) (node (node (lf 2617548835) (lf 16912449541) (lf 2617548835) (lf 2617548835)) (node (lf 1548469) (lf 139652339056726) (lf 1548469) (lf 1548469)) (node (lf 1585318752055656528) (lf 972862187813208090) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3309861))) (node (node (node (lf 139271) (lf 3408231) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 6862999539014284247086) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 1130517868027969592) (lf 14027399367) (lf 14027399367)) (node (lf 16175177901) (lf 7674674288259443916838) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 963864887183458348) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 1144013269854961716) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 8191291194421656813580) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121131061) (lf 8191345264005464424508) (lf 8121131061) (lf 8121131061))) (node (node (lf 1270064574753816586) (lf 1080966172666970119) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 135801968320663) (lf 9298122885732774887482) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 8117396136133673811988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162371)) (node (node (lf 99517413499043) (lf 1144034161180262490) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819292335) (lf 8855419057754612645974) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 846766893925957664) (lf 1892455) (lf 1892455)) (lf 3309873))) (node (node (node (lf 1384581) (lf 3482023) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 9297996778346138517550) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 1130525565549002822) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 8191327237512327004198) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570256915) (lf 95662746484743) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 9372080995515052818484) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 7674584203072756809742) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 8191345268403510935620) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684845205) (lf 1089614) (lf 12684845205) (lf 12684845205)) (node (lf 12416622761) (lf 139651667968076) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605901) (lf 8191345242015231868948) (lf 68725718605901) (lf 68725718605901)) (lf 3195149)) (node (node (lf 100617059377319) (lf 6715425585324827770924) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548473) (lf 1130517865075179532) (lf 1548473) (lf 1548473)) (node (lf 66528037642343) (lf 855785088431357984) (lf 66528037642343) (lf 66528037642343)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 7896017206044386557996) (lf 127005875298467) (lf 127005875298467)) (node (lf 97322144410151951708749891) (lf 846758100450377748) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66528037642281) (lf 891816085010481184) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1384601) (lf 3424627) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 963865983540903982) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921869) (lf 1130525566756962392) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 8191201142220318539824) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 963865983540641799) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 9297996782744185028662) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 7969741115451901263886) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528306077785) (lf 8191327260602071187536) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12684796045) (lf 126452763508814) (lf 12684796045) (lf 12684796045)) (node (lf 33539064422427) (lf 15435874382) (lf 33539064422427) (lf 33539064422427)) (node (lf 138553297944780) (lf 972859988789952534) (lf 138553297944780) (lf 138553297944780)) (lf 3244303))) (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 112161729380396) (lf 7046832169) (lf 7046832169)) (node (lf 918844288368394372) (lf 138001057775648) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 999913472794427424) (lf 909411) (lf 909411))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 9371909855430677545006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 792710503452639244) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145137) (lf 8191201146618365050936) (lf 16175145137) (lf 16175145137))) (node (node (lf 14429659287) (lf 1135006070465789957) (lf 14429659287) (lf 14429659287)) (node (lf 99517816152213) (lf 9298122883533751631926) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 8117504219226196017166) (lf 122609976533143) (lf 122609976533143)) (lf 2056379)) (node (node (lf 12819030159) (lf 14630821978) (lf 12819030159) (lf 12819030159)) (node (lf 68723570860077) (lf 126451891093582) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943790294) (lf 7674701301061115166742) (lf 139652943790294) (lf 139652943790294)) (lf 3162395))) (node (node (node (lf 1613957) (lf 3440987) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 8043744281021662281772) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 1130504672680280102) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 7674701308757696561188) (lf 1663147) (lf 1663147))) (node (node (lf 9961593105863934074886) (lf 783720902222528556) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1450033) (lf 8043618184630142189620) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 7969840193544191967244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007251) (lf 8560172059089269456956) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 1144014369366392839) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 102262635085882) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374549144) (lf 1044916484389994516) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544365527102)) (node (node (lf 11476983971) (lf 17046683655) (lf 11476983971) (lf 11476983971)) (node (lf 16980091061) (lf 139652607492186) (lf 16980091061) (lf 16980091061)) (node (lf 811075) (lf 8191147086930162090010) (lf 811075) (lf 811075)) (lf 3309863))) (node (node (node (lf 598033) (lf 3228009) (lf 598033) (lf 598033)) (node (lf 59926672416781) (lf 9297969756748374245422) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012101) (lf 891816086956720188) (lf 15638012101) (lf 15638012101)) (node (lf 16980484269) (lf 7969840207837843128358) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956877) (lf 94566053412871) (lf 9731956877) (lf 9731956877)) (node (lf 16174686381) (lf 12080578612) (lf 16174686381) (lf 16174686381)) (node (lf 1080978823225868432) (lf 8560289126291302236172) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523817079) (lf 8117504245614475083838) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 1144016568994218042) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 1135009369001230394) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 8191201126827155750932) (lf 122610379350171) (lf 122610379350171)) (lf 3416479)) (node (node (lf 12148121765) (lf 1135039056419192944) (lf 12148121765) (lf 12148121765)) (node (lf 2089151) (lf 1135024762164019286) (lf 2089151) (lf 2089151)) (node (lf 131407277777095) (lf 855775192826560544) (lf 131407277777095) (lf 131407277777095)) (lf 3178809)))) (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 8486322021408760414342) (lf 6863008545114027376684) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624729795) (lf 137998775877654) (lf 13624729795) (lf 13624729795)) (node (lf 13282196226605859799080) (lf 999902477677985824) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 95665565319214) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140365) (lf 6493893502061884063756) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 7969930285327948841008) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 95666572296238) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 12214452278) (lf 33538930286613) (lf 33538930286613)) (node (lf 103366625961301253300994070) (lf 8117360104038119899150) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13872496543863466164312) (lf 8191345279398627213400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103364428988556) (lf 131948912164871) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178124558541550600218) (lf 17046683726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523604059) (lf 7674593214670058078230) (lf 8523604059) (lf 8523604059)) (lf 3178773))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 11543363628) (lf 12416524455) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 138001863180320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 1044953867785797664) (lf 811083) (lf 811083))) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318524510375) (lf 1135002771931463726) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 6493992581253686394892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 8191210153817619808312) (lf 974965) (lf 974965))) (node (node (lf 7896026202252887867526) (lf 100064484245558) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 9371981917422762115126) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 8560262105793049591822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050675347548)) (node (node (lf 104463940632718) (lf 16107044869) (lf 104463940632718) (lf 104463940632718)) (node (lf 12685107373) (lf 138546787582030) (lf 12685107373) (lf 12685107373)) (node (lf 6376071249) (lf 8191246163922941165590) (lf 6376071249) (lf 6376071249)) (lf 3244321))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 9298140892434703007788) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 846773493613166640) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 8191246171619522560036) (lf 7584194637) (lf 7584194637))) (node (node (lf 783705509597364358) (lf 918828890909671468) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672361) (lf 112162266251316) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465225) (lf 8191210129628363997196) (lf 5436465225) (lf 5436465225)) (node (lf 2023603) (lf 7969930291925018607676) (lf 2023603) (lf 2023603))) (node (node (lf 14563877013) (lf 102259816349703) (lf 14563877013) (lf 14563877013)) (node (lf 93696104703966975552176150) (lf 119859250413626) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564262040) (lf 8191093040436098662420) (lf 14564262040) (lf 14564262040)) (lf 17114718399)) (node (node (lf 1351717) (lf 117655797940229) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 139653412798566) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443580581) (lf 8191246166121964421146) (lf 16443580581) (lf 16443580581)) (lf 3522861))) (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 90673421184014633310388236) (lf 7896026214343152943150) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663051) (lf 1130522266342981692) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 7674701309857208188966) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 810743599364210734) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 9298122882434240004148) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 792711602964267022) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 8560262132181328658494) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698373275) (lf 13690830855) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136281) (lf 1080976068271784012) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 8191210134026410508308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761)) (node (node (lf 30239724199971) (lf 138547525812344) (lf 30239724199971) (lf 30239724199971)) (node (lf 17114325179) (lf 9372026973210245202010) (lf 17114325179) (lf 17114325179)) (node (lf 135805189808295) (lf 828759092217905184) (lf 135805189808295) (lf 135805189808295)) (lf 3309881)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 9371765739143089799212) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 137999044313114) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 990896377800671264) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3506553) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349415) (lf 119858445107246) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 6051198665889813790732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194345) (lf 8191327243009885143088) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147925139) (lf 1144009971790233646) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 1135007169977630774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 7674692289463813898254) (lf 119311441748119) (lf 119311441748119)) (lf 13872496542763149099064)) (node (node (lf 990895282450497676) (lf 9060679758) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227824150620029098) (lf 117655797940302) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 8191147084731138834454) (lf 52232909938767) (lf 52232909938767)) (lf 3293461))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 94566053691436) (lf 15637749925) (lf 15637749925)) (node (lf 127008023060679) (lf 138003473989664) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 6789194542823244169252) (lf 1958125) (lf 1958125))) (node (node (lf 13758505101) (lf 3539327) (lf 13758505101) (lf 13758505101)) (node (lf 96218744414351) (lf 100067638165556) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784583) (lf 8117315066942334484492) (lf 52232238784583) (lf 52232238784583)) (node (lf 974947) (lf 8117504242315940200504) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 981884783385329718) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 918836583800078394) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 8191029990041315360788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852565098911132447113276)) (node (node (lf 122058542596238) (lf 983045) (lf 122058542596238) (lf 122058542596238)) (node (lf 12685107373) (lf 131955757547606) (lf 12685107373) (lf 12685107373)) (node (lf 6241853473) (lf 8191327228716233981974) (lf 6241853473) (lf 6241853473)) (lf 3195173))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 1135001672419835948) (lf 12550758539) (lf 12550758539)) (node (lf 7047094345) (lf 846777891659677752) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 6789194543922755797030) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473615) (lf 11543085061) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 1035926877187457076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7583965261) (lf 8117459182130410602508) (lf 7583965261) (lf 7583965261)) (node (lf 1126035163149123762) (lf 8117540273311982485564) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 50031738707987) (lf 963872580610506757) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 138550948364346) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 8191147083631627206676) (lf 52232909905947) (lf 52232909905947)) (lf 2089201)) (node (node (lf 10773096719422698307588) (lf 1080983766396960858) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819325111) (lf 16912449656) (lf 12819325111) (lf 12819325111)) (node (lf 129757942939812) (lf 8560289133987883630618) (lf 129757942939812) (lf 129757942939812)) (lf 3211569))) (node (node (node (lf 1646727) (lf 3408241) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 837765193437495342) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 1044938474623098940) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 7969930279830390702118) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 837765197128482862) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 1035926878395613236) (lf 12282405043) (lf 12282405043)) (node (lf 12470404365078690807826) (lf 936826793187606542) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798647) (lf 7969930296323065118788) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 1135019265209892940) (lf 14698111115) (lf 14698111115)) (node (lf 12416639157) (lf 131955086458956) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 7969930269934786052116) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 88859811084653856798556166) (lf 95669054717996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564861) (lf 137998104789004) (lf 1564861) (lf 1564861)) (node (lf 1108013067185733798) (lf 990888681219162144) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 8043618180232095678508) (lf 3288670245) (lf 3288670245)) (node (lf 112713432342723) (lf 1130525562596212762) (lf 112713432342723) (lf 112713432342723)) (node (lf 909421) (lf 972886377069330464) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 138550143057966) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301381) (lf 8191020978444014092300) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057856689) (lf 7305757431078695960632) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256632912558071889926) (lf 12080021509) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740197) (lf 12214796342) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 7969849201842958352398) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 14966546583) (lf 139647037456462) (lf 14966546583) (lf 14966546583)) (node (lf 9224227823600260169882) (lf 119854821228622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612375) (lf 8117396137233185439766) (lf 140202699612375) (lf 140202699612375)) (lf 3227927))) (node (node (node (lf 565253) (lf 3490135) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 138004279394336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 8117396144929766834212) (lf 2056431) (lf 2056431))) (node (node (lf 43433863553039) (lf 9060679685) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 7527109350565335220276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 8117360102938608271372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 8191345261806441168952) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 100063611633671) (lf 5972893717) (lf 5972893717)) (node (lf 1499191) (lf 12482887738) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 846758097832902676) (lf 8120901705) (lf 8120901705)) (lf 2089087)) (node (node (lf 87650737709102135901454371) (lf 16912523388) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16980091061) (lf 126458467762266) (lf 16980091061) (lf 16980091061)) (node (lf 1585318752055656480) (lf 999883785980084250) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3162407))) (node (node (node (lf 204807) (lf 3424615) (lf 204807) (lf 204807)) (node (lf 33538393350181) (lf 810743595673223214) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 999900278990553144) (lf 14564270279) (lf 14564270279)) (node (lf 2072813) (lf 7969822193439333613606) (lf 2072813) (lf 2072813))) (node (node (lf 5435957261) (lf 1035922479140667399) (lf 5435957261) (lf 5435957261)) (node (lf 11879702673) (lf 117659824472116) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579145) (lf 8117540246923703418892) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566517) (lf 8560289152679581302844) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269907) (lf 102262634921991) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 9371909862027747311674) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 8560117993903508357140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195139)) (node (node (lf 11611185315) (lf 1080990361923141639) (lf 11611185315) (lf 11611185315)) (node (lf 1564855) (lf 981902374564741206) (lf 1564855) (lf 1564855)) (node (lf 57731273252903) (lf 936838887815544864) (lf 57731273252903) (lf 57731273252903)) (lf 3326257))) (node (node (node (lf 1646725) (lf 3506545) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 918829986730311726) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 1130522267685158992) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 8191183127821809025072) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 95666571952174) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 837769591484006454) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 6936723447322287325198) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 8117504250012521594950) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328853) (lf 1105998) (lf 14832328853) (lf 14832328853)) (node (lf 12416622745) (lf 9298239989218691383372) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 8191048005539336503318) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 127005338443943) (lf 6862999537914772619308) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548465) (lf 1130525561656688652) (lf 1548465) (lf 1548465)) (node (lf 62129454243881) (lf 936849882931986464) (lf 62129454243881) (lf 62129454243881)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3391811) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 8043591158634331406380) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277955) (lf 936830092997951508) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960348811304) (lf 936852081955274784) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1646745) (lf 3473779) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 981880382318821422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 1130525567025397852) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 8191210149419573297200) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 981880385338818606) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 9371783759039157452854) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 8117315068041846112270) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528306077753) (lf 8560262142076933308496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14832279693) (lf 126450682937351) (lf 14832279693) (lf 14832279693)) (node (lf 34638576115739) (lf 16107044942) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 990874387567869974) (lf 1826911) (lf 1826911)) (lf 3260687))) (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 8043699245025388494892) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 103360737280032) (lf 1630279) (lf 1630279)) (node (lf 1007727) (lf 1044949469739221024) (lf 1007727) (lf 1007727))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 8486484154289517969454) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 828739301008474124) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789224625) (lf 7674701319752812838968) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 837769595174993974) (lf 12282159251) (lf 12282159251)) (node (lf 103916265447589) (lf 9371909859828724056118) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 8191291195521168441358) (lf 135804653068439) (lf 135804653068439)) (lf 2072701)) (node (node (lf 14966513807) (lf 14630838362) (lf 14966513807) (lf 14966513807)) (node (lf 68723570810925) (lf 1135033558256894030) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376104025) (lf 8117423158830949711894) (lf 6376104025) (lf 6376104025)) (lf 3195163))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 9298122878036193493036) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 846767996055027750) (lf 5436416071) (lf 5436416071)) (node (lf 1126030764565676202) (lf 8117423166527531106340) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 96216999387275) (lf 810742499852582956) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688749) (lf 9297996781644673400884) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 8191201122429109239820) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 7674737350748855124028) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 1144014369970962486) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 1135009369000886330) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564376728) (lf 7231862348601457147924) (lf 14564376728) (lf 14564376728)) (lf 115457101795695841518534718)) (node (node (lf 12013854883) (lf 17046757502) (lf 12013854883) (lf 12013854883)) (node (lf 16980091053) (lf 131956831289446) (lf 16980091053) (lf 16980091053)) (node (lf 811043) (lf 8191183115727181119514) (lf 811043) (lf 811043)) (lf 3326247))) (node (node (node (lf 335897) (lf 3309929) (lf 335897) (lf 335897)) (node (lf 33538124849165) (lf 9371756733043346669614) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564335817) (lf 936852083230507068) (lf 14564335817) (lf 14564335817)) (node (lf 15906480301) (lf 8191201136722760400934) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456911) (lf 1135001673023848492) (lf 11879456911) (lf 11879456911)) (node (lf 16174686377) (lf 138550545711156) (lf 16174686377) (lf 16174686377)) (node (lf 131955422757008) (lf 7674512145478718750734) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147495) (lf 8191291221909447508030) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 112159112151116) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 1144016568390189114) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 7674701299961603538964) (lf 122610245066955) (lf 122610245066955)) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 1144046255673950320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309487) (lf 9372081014206750490710) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777063) (lf 936839987327189024) (lf 131407277777063) (lf 131407277777063)) (lf 3211577)))) (node (node (node (node (lf 155659) (lf 3293509) (lf 155659) (lf 155659)) (node (lf 8486322024707362447494) (lf 100067101294636) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161600707) (lf 846759199962005526) (lf 14161600707) (lf 14161600707)) (node (lf 16175145191) (lf 1044938474622779424) (lf 16175145191) (lf 16175145191))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1135002771931119662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 7674485122781442850828) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992464) (lf 8117504237917893689392) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243006692703223812) (lf 1135002772535476270) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339638464533) (lf 981884780365332534) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 6936804512115580141582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466164280) (lf 8560280160873489334360) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120956615032972) (lf 131950455947342) (lf 120956615032972) (lf 120956615032972)) (node (lf 94905178115550791936065562) (lf 981902372551442510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376054863) (lf 8117315072439892623382) (lf 6376054863) (lf 6376054863)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 963864884029276204) (lf 15637749927) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 114355853721632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 999920069864292384) (lf 811051) (lf 811051))) (node (node (lf 11610988683) (lf 3441023) (lf 11610988683) (lf 11610988683)) (node (lf 97318524510351) (lf 1144009971320422446) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 7674584201973245181964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 7674728341350577111096) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 100060793061383) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 1135007169977974838) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 8191345238716696985614) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347516)) (node (node (lf 122056126677134) (lf 16107217008) (lf 122056126677134) (lf 122056126677134)) (node (lf 1548475) (lf 1144052852273938510) (lf 1548475) (lf 1548475)) (node (lf 6376071201) (lf 8117504223624242528278) (lf 6376071201) (lf 6376071201)) (lf 3277089))) (node (node (node (lf 581639) (lf 3375457) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 9371927868729675431980) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 936845486160740400) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 7969930278730879074340) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 918828887084204039) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 9298077846437966217268) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583965263) (lf 7674728317161321299980) (lf 7583965263) (lf 7583965263)) (node (lf 2056403) (lf 8117504244514963456060) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 102263641718842) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 126456320278586) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 8191102047635353419796) (lf 1794139) (lf 1794139)) (lf 17114587327)) (node (node (lf 24741763391523) (lf 1135024762768031830) (lf 24741763391523) (lf 24741763391523)) (node (lf 69823216705583) (lf 16107110512) (lf 69823216705583) (lf 69823216705583)) (node (lf 15637979301) (lf 7969930273233320935450) (lf 15637979301) (lf 15637979301)) (lf 3457327))) (node (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 8043600166933097791534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 990895278759051324) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 7969849215037097885734) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 810743599498428462) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 9371909858729212428340) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 846754799298019342) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 8191345265104976052286) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627475) (lf 13691314252) (lf 12550627475) (lf 12550627475)) (node (lf 11511025036863824265240) (lf 117661435084876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029609626) (lf 7674728321559367811092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 56628540137507) (lf 1144052852743716988) (lf 56628540137507) (lf 56628540137507)) (node (lf 12819292335) (lf 9372081016405773746266) (lf 12819292335) (lf 12819292335)) (node (lf 1108016365787996358) (lf 846773490995822624) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3326265)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 7527109346167288709164) (lf 3288670247) (lf 3288670247)) (node (lf 11953832472922519257092) (lf 1130494776270176282) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175145161) (lf 999903577189629984) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 126455514972206) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114897932) (lf 6493920523659648335884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192074417) (lf 8191345257408394657840) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147957909) (lf 1144009971319816199) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 117659958689846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 7969840194643703595022) (lf 122610110881991) (lf 122610110881991)) (lf 1024123)) (node (node (lf 120958896734348) (lf 138547391594574) (lf 120958896734348) (lf 120958896734348)) (node (lf 9224227824150620029082) (lf 1135024762163740750) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 6936804516513626652694) (lf 69825364451415) (lf 69825364451415)) (lf 3326229))) (node (node (node (lf 106501) (lf 3408215) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 117659287601196) (lf 12416589993) (lf 12416589993)) (node (lf 127008023044291) (lf 122052435230752) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 7674638258362913259556) (lf 2056429) (lf 2056429))) (node (node (lf 13758734477) (lf 8926117895) (lf 13758734477) (lf 13758734477)) (node (lf 105015105872015) (lf 8043600170231632674868) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 6789194529629104635916) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 8191291218610912624696) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 1080963975053443126) (lf 5972893719) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 112162668904506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 738671705165398036) (lf 1777753) (lf 1777753)) (lf 16980549821)) (node (node (lf 999903581216882830) (lf 1089656) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 16980091067) (lf 14362280022) (lf 16980091067) (lf 16980091067)) (node (lf 6241787937) (lf 8191345243114743496726) (lf 6241787937) (lf 6241787937)) (lf 3227941))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 1144008871808794668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047159881) (lf 1130506872911527992) (lf 7047159881) (lf 7047159881)) (node (lf 1974509) (lf 8117360117232259432486) (lf 1974509) (lf 1974509))) (node (node (lf 5435957263) (lf 11543814188) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 1080962874132250676) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 7583965257) (lf 8191246158425383026700) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 8191327249606954909756) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707979) (lf 981886982408585274) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717107859607) (lf 139650460008506) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 7674674278363839266836) (lf 50033349713947) (lf 50033349713947)) (lf 2072817)) (node (node (lf 10773132748219717271556) (lf 119855828107354) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819325103) (lf 17046683768) (lf 12819325103) (lf 12819325103)) (node (lf 134155989450916) (lf 792723697592205344) (lf 134155989450916) (lf 134155989450916)) (lf 3244337))) (node (node (node (lf 1187973) (lf 3441009) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 102266258800686) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107521091) (lf 936853182742134846) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 8117504232420335550502) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 837765192095219719) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 9298194940028278063156) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 972855590743441422) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 8191291225207982391364) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698373275) (lf 1144026464464650316) (lf 14698373275) (lf 14698373275)) (node (lf 12416639145) (lf 13691191372) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 8191291198819703324692) (lf 6241869901) (lf 6241869901)) (lf 3326217)) (node (node (lf 88859811120682653817520134) (lf 9297942734051098345516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564857) (lf 846753702403866636) (lf 1564857) (lf 1564857)) (node (lf 1108016365720617126) (lf 999895880608120864) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 837764096744439852) (lf 3825541157) (lf 3825541157)) (node (lf 13490495683) (lf 137999715434528) (lf 13490495683) (lf 13490495683)) (node (lf 893027) (lf 999907975236206624) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 61027123601455) (lf 139649654702126) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724033677) (lf 8191029985643268849676) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177937) (lf 7674692312553558081592) (lf 16175177937) (lf 16175177937))) (node (node (lf 10256777027746147745798) (lf 12080685108) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 138550679928886) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 8117423154432903200782) (lf 135804250415255) (lf 135804250415255)) (lf 2072827)) (node (node (lf 12819062927) (lf 14362001413) (lf 12819062927) (lf 12819062927)) (node (lf 1548349) (lf 1135026961187029070) (lf 1548349) (lf 1548349)) (node (lf 14967070935) (lf 8191183113528157863958) (lf 14967070935) (lf 14967070935)) (lf 3277079))) (node (node (node (lf 1155205) (lf 3277145) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 11543707692) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789254) (lf 846766896543399972) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958091) (lf 8560118002699601379364) (lf 1958091) (lf 1958091))) (node (node (lf 9961448974183116652550) (lf 139646903238663) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 837768491972378676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100948774286038799349235726) (lf 8191147079233580695564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111830139851395718072385586) (lf 7674701321951836094524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 100064618807350) (lf 3825475609) (lf 3825475609)) (node (lf 31339772796951) (lf 963872580610670650) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901657) (lf 936830091722489876) (lf 8120901657) (lf 8120901657)) (lf 14093884496544902529118)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (node (lf 1548461) (lf 131956025983066) (lf 1548461) (lf 1548461)) (node (lf 1585318752055590944) (lf 8191093043734633545754) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3211559))) (node (node (node (lf 335879) (lf 3457383) (lf 335879) (lf 335879)) (node (lf 26941055082509) (lf 98967723868206) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 1130525564609478712) (lf 15638012103) (lf 15638012103)) (node (lf 1941709) (lf 8117396146029278461990) (lf 1941709) (lf 1941709))) (node (node (lf 3288604689) (lf 1080958477495304236) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 119858847760436) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 8191327223218675843084) (lf 132505178579089) (lf 132505178579089)) (node (lf 2072821) (lf 8191237178713918963774) (lf 2072821) (lf 2072821))) (node (node (lf 1269899) (lf 1135009369000722439) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 981886981401952314) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 7674692292762348781588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227907)) (node (node (lf 12148056227) (lf 126452897874022) (lf 12148056227) (lf 12148056227)) (node (lf 17114325175) (lf 9298140915524447191126) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798918) (lf 999889283538255904) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3539313) (lf 1253521) (lf 1253521)) (node (lf 130304812916909) (lf 112161863598126) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504387) (lf 1130524466708447312) (lf 14698504387) (lf 14698504387)) (node (lf 16175194343) (lf 8560118009296671146032) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 11678031918) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 102266795671606) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7010510423617259749390) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 8191327255104513048646) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684845197) (lf 117656670355534) (lf 12684845197) (lf 12684845197)) (node (lf 833265998702641304) (lf 9372026965513663807564) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832853197) (lf 747680004065984534) (lf 14832853197) (lf 14832853197)) (lf 3293453)) (node (node (lf 127005875314855) (lf 7527082324569524437036) (lf 127005875314855) (lf 127005875314855)) (node (lf 1515697) (lf 846754801915494414) (lf 1515697) (lf 1515697)) (node (lf 66527500755017) (lf 972878680487821344) (lf 66527500755017) (lf 66527500755017)) (lf 3309885))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 6715398561535624495238) (lf 9297969755648862617644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624713411) (lf 1130517865612050452) (lf 13624713411) (lf 13624713411)) (node (lf 13282196222757367775272) (lf 972880879511109664) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1646761) (lf 3252619) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 1035923578652573742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140421) (lf 1130531064717836382) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718383) (lf 7674728336952530599984) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 1080959577006932014) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 7674638246268285353998) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528305946681) (lf 8191345275000580702288) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14832607381) (lf 126452897726542) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124558541550665770) (lf 983118) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087639) (lf 999881586956828694) (lf 6376087639) (lf 6376087639)) (lf 3293455))) (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 918828890037256236) (lf 11342766245) (lf 11342766245)) (node (lf 47834058006599) (lf 138001326243872) (lf 47834058006599) (lf 47834058006599)) (node (lf 909387) (lf 990910671452045344) (lf 909387) (lf 909387))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122169870) (lf 9298140893534214635566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 990868890009731084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16174948529) (lf 7969849224932702535736) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429642899) (lf 837769590141796359) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 981884782378696758) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 8117540248023215046670) (lf 135804116066455) (lf 135804116066455)) (lf 68727329366109)) (node (node (lf 14966841495) (lf 15435874309) (lf 14966841495) (lf 14966841495)) (node (lf 1423205656064065580) (lf 1135039055815114830) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 6376104017) (lf 8191210135125922136086) (lf 6376104017) (lf 6376104017)) (lf 3178785))) (node (node (node (lf 122887) (lf 3490139) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 9371909854331165917228) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 936839988602601510) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 8191210142822503530532) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 837764097616855084) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 9371783757939645825076) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465229) (lf 7674701295563557027852) (lf 5436465229) (lf 5436465229)) (node (lf 2056439) (lf 8191246184813662093372) (lf 2056439) (lf 2056439))) (node (node (lf 14563877015) (lf 918836587491065914) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 1144016568389845050) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311374549144) (lf 7674584206371291693076) (lf 119311374549144) (lf 119311374549144)) (lf 17114783983)) (node (node (lf 12013887651) (lf 1035945571099918422) (lf 12013887651) (lf 12013887651)) (node (lf 1564735) (lf 15436021862) (lf 1564735) (lf 1564735)) (node (lf 15906709701) (lf 7969840201240773361690) (lf 15906709701) (lf 15906709701)) (lf 3440941))) (node (node (node (lf 598057) (lf 3342697) (lf 598057) (lf 598057)) (node (lf 90671650296583557193433100) (lf 819750794927980590) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638077641) (lf 1130517868296405052) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 8560136018197622521894) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 1144008872278605868) (lf 14026940559) (lf 14026940559)) (node (lf 16174686353) (lf 139650057355316) (lf 16174686353) (lf 16174686353)) (node (lf 131955422724240) (lf 8191029986742780477454) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121147479) (lf 8117540274411494113342) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 13690830853) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136309) (lf 9372080998813587701818) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 7969849205141493235732) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 1368103) (lf 1144046255204073479) (lf 1368103) (lf 1368103)) (node (lf 12819325111) (lf 1035947769116541018) (lf 12819325111) (lf 12819325111)) (node (lf 128108608413863) (lf 972868784883023904) (lf 128108608413863) (lf 128108608413863)) (lf 3227961)))) (node (node (node (node (lf 286731) (lf 3342661) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 8043600165833586163756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161633475) (lf 1130517865746268182) (lf 14161633475) (lf 14161633475)) (node (lf 15638257865) (lf 936853181466918944) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812045835) (lf 3449251) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 1144009971320078382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 7969633027961332547596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992432) (lf 8191291214212866113584) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 1135002771930857479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 1035927976699084854) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511405016791359471638) (lf 7674674275065304383502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466033208) (lf 8560289168072744091736) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 120958896783508) (lf 8926462030) (lf 120958896783508) (lf 120958896783508)) (node (lf 94905178124557991190806554) (lf 1035945568885194830) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604055) (lf 8191102048734865047574) (lf 8523604055) (lf 8523604055)) (lf 3227925))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 981879282807193644) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 138002668584992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 1044956066809085984) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 3473791) (lf 13758472331) (lf 13758472331)) (node (lf 97318524477583) (lf 9372080992216517935150) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 7674593209172499939340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 8191246182614638837816) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 12214902838) (lf 1677910037) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 1144014369366933558) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 675621310113693716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675216444)) (node (node (lf 122058542629014) (lf 16107044871) (lf 122058542629014) (lf 122058542629014)) (node (lf 16980091067) (lf 119861129461846) (lf 16980091067) (lf 16980091067)) (node (lf 6376005665) (lf 8191291199919214952470) (lf 6376005665) (lf 6376005665)) (lf 3391779))) (node (node (node (lf 1171591) (lf 3408225) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 9298194935630231552044) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 936845487771353136) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 8191291207615796346916) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 94566926106668) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 12080234548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 8191237151226128269324) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056371) (lf 8191291220809935880252) (lf 2056371) (lf 2056371))) (node (node (lf 972878684850667668) (lf 12483338298) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107957927) (lf 131953878499386) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 6789194534027151147028) (lf 51133398278171) (lf 51133398278171)) (lf 9408965512754617893054)) (node (node (lf 29140078370853) (lf 1035947770123173978) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216672815) (lf 138554572243056) (lf 69823216672815) (lf 69823216672815)) (node (lf 134156258181316) (lf 8117540254620284813338) (lf 134156258181316) (lf 134156258181316)) (lf 3522863))) (node (node (node (lf 1253511) (lf 3285391) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 819750797746552878) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996995) (lf 999902478013808700) (lf 5167996995) (lf 5167996995)) (node (lf 7584210991) (lf 8117423167627042734118) (lf 7584210991) (lf 7584210991))) (node (node (lf 936845489248256140) (lf 819750798618968110) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3959857203) (lf 9298140896832749518900) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 855761998686978062) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 8560289153779092930622) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698111123) (lf 1080976068271767559) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289750265880) (lf 119860458373196) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224362949183415074970) (lf 8191237155624174780436) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227913)) (node (node (lf 56628540203047) (lf 6715398563727063498796) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551833775) (lf 1135033558257041510) (lf 140200551833775) (lf 140200551833775)) (node (lf 1108016365787996326) (lf 936845484885409824) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 102266124582956) (lf 3825541159) (lf 3825541159)) (node (lf 1459205866317692932) (lf 846761398985261082) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16175145129) (lf 999906875724562464) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 131953073193006) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 6936642381429482881036) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194321) (lf 8560280138883256778800) (lf 16175194321) (lf 16175194321))) (node (node (lf 810731505810817156) (lf 1144009971924451374) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568007182266614972436) (lf 119858981978166) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804653084887) (lf 8191201123528620867598) (lf 135804653084887) (lf 135804653084887)) (lf 1040507)) (node (node (lf 10403111055) (lf 138547525812302) (lf 10403111055) (lf 10403111055)) (node (lf 9224227824150619963546) (lf 1144031961552699470) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 7674674279463350894614) (lf 69825364451407) (lf 69825364451407)) (lf 3162391))) (node (node (node (lf 172037) (lf 3424599) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 119858310889516) (lf 15637815465) (lf 15637815465)) (node (lf 963880284776317062) (lf 138003608223776) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941707) (lf 8560081973902582349860) (lf 1941707) (lf 1941707))) (node (node (lf 7527046280383705464964) (lf 131950455947269) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 9297978767246163886132) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784527) (lf 7231916387398939181068) (lf 52232238784527) (lf 52232238784527)) (node (lf 974899) (lf 8117540271112959230008) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 1080963973643681799) (lf 2214797333) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 8855355991966666555450) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901719) (lf 792714901499150356) (lf 8120901719) (lf 8120901719)) (lf 16980353213)) (node (node (lf 158331889188880) (lf 1106040) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685058221) (lf 138552827412566) (lf 12685058221) (lf 12685058221)) (node (lf 5973352481) (lf 8560289131788860375062) (lf 5973352481) (lf 5973352481)) (lf 3260709))) (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 9372080991117006307372) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 936849884207251512) (lf 13490512069) (lf 13490512069)) (node (lf 16175177933) (lf 8560081975002093977638) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 11543830572) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1135006070466002996) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 7969930265536739541004) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 8560262131081817030716) (lf 8389599349) (lf 8389599349))) (node (node (lf 1270046982567772170) (lf 1080966174076698682) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 100617327796375) (lf 8043744288718243676218) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 7969822183543728963604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17047716080)) (node (node (lf 10773132750418941878276) (lf 1135026961925505114) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564859) (lf 139654889193596) (lf 1564859) (lf 1564859)) (node (lf 134156257886372) (lf 828752495148040224) (lf 134156257886372) (lf 134156257886372)) (lf 3260721))) (node (node (node (lf 1253509) (lf 3457393) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 837765196256067630) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 1130522266477199422) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 8117540261217354580006) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812127763) (lf 95666437734446) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1135006070466347060) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 990869989521358862) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 8191327254005001420868) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094669) (lf 638981) (lf 10403094669) (lf 10403094669)) (node (lf 12416639129) (lf 138552156323916) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 8191327227616722354196) (lf 8389369947) (lf 8389369947)) (lf 3178765)) (node (node (lf 88859811120685952352403462) (lf 9371729710346070769708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564849) (lf 1130506869958737932) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 846777889042399264) (lf 1908841) (lf 1908841)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 9297996777246626889772) (lf 7046766629) (lf 7046766629)) (node (lf 13758931139) (lf 137999849668640) (lf 13758931139) (lf 13758931139)) (node (lf 893003) (lf 972891874627551264) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 8043744282121173909550) (lf 34637770743823) (lf 34637770743823)) (node (lf 121510062301325) (lf 8191048000041778364428) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177905) (lf 7969840217733447778360) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256777044238889312262) (lf 12080701492) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103915996995749) (lf 139650191573046) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631447) (lf 8117459183229922230286) (lf 122609976631447) (lf 122609976631447)) (lf 2089211)) (node (node (lf 14966546575) (lf 14362386518) (lf 14966546575) (lf 14966546575)) (node (lf 33539064504365) (lf 1144034160575987790) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587355) (lf 7969840199041750106134) (lf 17114587355) (lf 17114587355)) (lf 3293463))) (node (node (node (lf 1220741) (lf 3359067) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 138550008840236) (lf 3959791659) (lf 3959791659)) (node (lf 1035945575395639430) (lf 936838889090973732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 7674692301558441803812) (lf 1958059) (lf 1958059))) (node (node (lf 9961593089371192508422) (lf 783720902088310828) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715618958) (lf 102266661453876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364581849158054887438) (lf 7674674273965792755724) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023669) (lf 8191210156016643063868) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 1135007170581987382) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930791) (lf 981886979388588090) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691900403601495359512) (lf 972858889278324756) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 14093884496544902529086)) (node (node (lf 11476967587) (lf 17046683653) (lf 11476967587) (lf 11476967587)) (node (lf 2072765) (lf 14630715482) (lf 2072765) (lf 2072765)) (node (lf 1585318751787155488) (lf 8191102050933888303130) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3227943))) (node (node (node (lf 598023) (lf 3539303) (lf 598023) (lf 598023)) (node (lf 33538393350157) (lf 7896017207143898185774) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 855787289937690684) (lf 14027399365) (lf 14027399365)) (node (lf 1941677) (lf 8560118003799113007142) (lf 1941677) (lf 1941677))) (node (node (lf 5436088337) (lf 1080958476085460999) (lf 5436088337) (lf 5436088337)) (node (lf 11879686313) (lf 126455917625396) (lf 11879686313) (lf 11879686313)) (node (lf 131955422757064) (lf 8191345237617185357836) (lf 131955422757064) (lf 131955422757064)) (node (lf 16980549813) (lf 8191246185913173721150) (lf 16980549813) (lf 16980549813))) (node (node (lf 1532059) (lf 1135009369739460666) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651925142) (lf 9298140900131284402234) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350227) (lf 7969840197942238478356) (lf 122610379350227) (lf 122610379350227)) (lf 3260675)) (node (node (lf 99517413531813) (lf 1135033558256893959) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564847) (lf 9371927891819419615318) (lf 1564847) (lf 1564847)) (node (lf 108203214782563847118798886) (lf 828753594659684384) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567))) (node (node (node (lf 1384593) (lf 3359091) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 8855355985369596788782) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504331) (lf 1130525566220091472) (lf 14698504331) (lf 14698504331)) (node (lf 17114734831) (lf 7674692308155511570480) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 11678048302) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8043618185729653817398) (lf 12282388627) (lf 12282388627)) (node (lf 981902380672499858) (lf 7305658328797149446158) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 8191345269503022563398) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832328845) (lf 117656804573262) (lf 14832328845) (lf 14832328845)) (node (lf 1531963) (lf 14362001486) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 828744798566613014) (lf 16980353243) (lf 16980353243)) (lf 3162383)) (node (node (lf 100617059360931) (lf 810742496161595436) (lf 100617059360931) (lf 100617059360931)) (node (lf 104466222612656) (lf 936826794463068174) (lf 104466222612656) (lf 104466222612656)) (node (lf 66527500754985) (lf 999900278654697504) (lf 66527500754985) (lf 66527500754985)) (lf 3162431))))))
set_option maxRecDepth 524288 in
private def p26306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cbe38a872e9e5b0904796473f8e5a3e4c39f482b90f220aa3f7c5950e791da63b487eea08b0c1436950438e3609041e48386a08300f402082d904860a2281fc7cd0fe940de81b8068a07b19f42f7483f907e22a442685b890b7216c44788288bbb19c42ee476f910e1dbc0344831906201a281dc145011140e628a851b03651e5e44a87969103227444086bc9ec315dc7e747718ee201a25f2cbe50f351e3644b878c8ef31de47b082d4941328241d08a20a06f40b43b64bdf81e604725cfc71f173e2e5e2c385890b162e5a5cfc7210e3e2e365c68bdf0b1a2e7a5c6c58f0b222e3281acbc10aea2dda819c2d306de409e3f387d49f0f06dc598cf870ef129e61e78a78918b2c0c4628b308fbf223c3ef4883911e220c35e477f912a1dfa5f2c8870f552eb68138bed175a164c5f2503190ba1fd2817c3c9166140b644b8778a04f40b42ca9026a05b2f742cc8b9c94e30f2c462c3cd14e11e461d183a111891dc63b8810d10de1e42418c76f110e20c23dac8870f6940ae0738088a053053404450278b2e2e52812c2e705ca022280ac7210ada15ac31e9014a04715bc32284fd09f60924810c24500653d060af8f40a03f0c0c1808fc490d71c6c1e58852906f223c41b46318cda1324318886b097540760768088a037200c3fc501985ae0aea42ec87910b93e7e0b081ae914f1c6c1e58f9e8e7f229c3f787170e7e1adc1c350179e96226280ac6c90e9d404e31a863307e23c4a808c4ed0b0e155a807c89d109d40361d6816b1fe5209645488249f4b17047d2500b8dd619c439e5009885217727dec8411f79401e39182fb07a60e6a7e4c46301113c7633e86449e371c8c78d83991e3a0c041818fc88f4722543d150058f5a3e2e7c580689e371c8c321825104a63c6a801c7ab0fcf221c3f35001875a3fc27d1c2fb1f453ffe1d68ffd82be3fca435c86b113a209a3f5c84b0fd53fee276850c9ff319ac39e486d90da18c27fbc68105753f1e39186d106020c0c7e385708ec71d8c44d4ff589921a427d8c71908e2193c7d847698ed222643964ff38e4609341ea83969fe3057c7ea4fdb9fb620da7f6c6651fd93fbe12383b31fdb02d41454feb915220fa7dec7190ab615643138fbc8e871c5c3a14fe9909e16f27f3c6770e85214e377874090831c5445388ab0ed21d8c44c88411fcd1d963b288529fcf156c2ac861f0d5e1caa7f2c66b0dde1cf27f1c36505860ffa7eac72305f60f9c1ca45458ca23f5439e45418a8202142a24fe18e460fac3a74fdf8e4605d47dd45318dfe04a41b1452b8a621b242954fdd8cf21c5c37783cf0e7d3f6e44788ac9fb31c5c39587cf1faf1c5c37586710e7d17862e085e09fab1f3c3984fd3845a089c2e848698ed221a43184fd18e6618c444c88a910d1211e3b288469f9f165c38b8fcd0e5622643b4883f114e3cda7e6c59708e619dc38b86ab0d5e1cf427285569f9722744204fc988fe3f1e23e80329f8b11ec23b803289cb13944204fc3899a1a427e0c4cd0d193efe7d488ac9f7b1ad439e4fbb89ea16742b84fb98dda166439e482190f220827dbc68f1f6b226c44e88729f673c844384f678cca3d9a7d8c8ab0ec621044538769113215e439586af0aad3ebe3358fad8e2e1cfa7d5c6ff02520d7a3e7cf93114d1d9e3b387ce9f53223c42d4fa7847a0b141514f239e4618c27d2c4290bc13e3e3a28f8f05453e8e31f863b07a60e4a7d0c0b505193e7e17883869f3b18843178691052a13027cdc24105e20e3a7ccc4f50dfe167409485328e7b1c5c39e4f9788c2152a7cac83f1f2722a444c47cd90f21f327c8c71704820f3415487451f1f1f3443c88ae9f1b03ec08b4f8b90de1dc22f2c2ff0da6041c1af4339880a10e2158c0530bca0ac4104432f865e1b1419c4f898f1a3e1e44b87a89f0b13d42b54f8381ae06da07fc10101fe1b4a7c0c005000e055a7bfc2f507253df6179835e9e2f1bf478b4f7b88b2138a7bcc13d028233d27bbc6cb0da214a27bac03f029202227b9c5e708ba3d7a7b8c5e90c893dbe0de81e51edb1b84199438987460e227b5c229044e0a1a7b4c1c304a93d9e39182470c893d7e0298f5e9ecb014c11580889ec711e43224f61912e1f4a7afc20b006210ea7aec45909cd3d6e02a845d01111ece44b87b29eb3089c02981bd04153d5e02982290419204644a88109eab1c543f787f70ed21d9444c88470ab2156c357861f0e653d4e23380889ea305d47a7c3d71e8505ce03e854282df05bc0b980329e9b13d4390857108fa10e27a5c8a90fdd3d2638b82f10dde0e3c799873e9e8f3cd42dc44e58ec622aa26fc4df010213927a2c4c708da124a78ccf190ae13d0e3918f41848e0eac1cb4f3f85ea0cda79ec79b110e1e0a79dc72108f215ba79cc129035d3cde38b867708e61cf435a85569e6b3c844264f2f883e00ca3f8c6db0ca20e94396438b8e2e0e2a1c4c7171e5e1da444c83890fe21d8c455838b8e821d0c355861b0e590e261c486b107153cce4558f31913a1fc2797c7170fde229c1c486b70e813cb617783869e57131c2dc438b871618843964f2988c61862793c717107e21043b48763113222ac395861b0e793c9631888ab1e4722744354f219152229a78fc76511613c762b786d107313c6e2b78f1989f613f40194f178d0a08142fa4f15881610fa789c6f90e9d) (q (ReplayFast.packedGroup 6 0x1d1287cc7dd062932961868ca4a1ef1b5c397453f9f1614fa41ec6e30e8114fe41e853ea1eb2ecc29b8bcca1e708141b150f18c9e1cc2877c6b50c4e155a876c2ed06912d0645888a30e861d0430d86ab0e552cde5a084c7166d43ae17d86d2913b19e444e50e985f60f4c1c950e7874221da84cc3ab2131439617e8208a1c718841c650c3a1860e32870c2430515431e12182bc8157035c05543b18762431a86fc4e50ab5437639587cf0e81436e37d86d2a1b3197486bc6e10b9d43563158556a1931b6c32890c8a1a71a1c8514f7f8ca21caa1eac3d51efd434636d90cf9e4e3ef2866c1e30ba1432e7df904aa1930e9439950c785ea0e52862c8410e81430e317855a9e3319ec78c50c184a60e5a85fc5f70bdd13ce279875e9eff09347bf50bd8db61cba85dc0b50cca42e612182d7051542de30e872aa16b1dcc44c50b38a6a14ba858c0df200b40140db50af810e020c2a550ad8dae3e9a5b5c47308e22daa855c643051542a62768bb2a14f08ac10650a58c461cf2833d0670e9d41ae1d9906aa1470f843a750a183c6197c2eb509f80fa152a84ec4792115426e11f82ef071942661238392a12f11e42be856e9063114c11284d99062136284ac6e30dae4222849c8ab0ec61caa848c5810e71423e0ec82869eff0ea47bf508d8812108a845c665016a12b2844cf270aae187c313872b0f9e1cf2843c84f109a1d8c79090858e56186c39e50839e42155c313873ca10317dc83fc4250bd941f62f685f30c661a1483ccfd320f2081a83dc7cf0e593c6e0e081e482d705ac1d68f1aa0f306f42e85077880a10da7cec57b1f4e131c7ce88a2818b093c06282bca0eb08b410350739f96155a425c88f0e16212c44444218cba10842e75071910222aa811c65b204541be3b1888aa0db05342a5506b848e0e62834c3b10731419e31f8396a0cb09341c947d98eda1f6416950498eb61e02811c6dd0b9d40462ba847110c93e6e2ba8f9aa0130bbc1c74fa78af63e86327872a9f3b1d942dc4f9b88e2155a7c9c82b20ad3e4623985569f1f0b8416f80889edf1db43ec82d49e9b193c2bd8fd89e9314dc3854f3784820e3a796c2370c3120a64148f1f906e142278cc23d10652166791885897bf1c84811463188da18c2454c67b1f39227638b8f8e8a8b1c542a248978e423c6244ac0411edd223e3789008911b19e47c8488780aa3d32442c5971e6d21fe1e58f4890f3170478f48778e363cb2437c04917bd17762e085dc90db196482448678cb23e4a432c7192021218e3378fa690af19947d0485587923e6a429c71710a5074e01c81d283ab00e40ea41d18072074220ac03b0829105e01d8416814f00d405340a9806a02a2055c03501550476024811c823f012408f411b8092046a087c037021d02f602380bc8183011c06040bf808e02fa061c047018507ce02581f283eb012c0fa41f1809607c20fbc04b03ed044601b8110883300ec20c41d78072075a086c037021910b6026842c885f0134217442b809a10aa3a0c7170e81177e2e085de8807227420141bb913a06ea3b9c8a90ee5212e4548856802b21bc00a47c190de1f023dbc86f0f6d1f5e43787d68f0b21bc3c2481790de205a3aec8870eb9205644388629017221c40547bf910e1efa3cdc8870f351e3e443878e9007221c40a47e190061f823e5c8030f9520ee42a883a90472154411483390f221b240dc87910ed203e447888c8fbb223c3ee48019002203a404c80110cd2016400881a8fff212c43247fd90961ff23ecc84b0fb11f0e42587c28f73212c3dc475b912e1d6a3ddc89710111e9644b87a489e722542794759912a1d623d7c8950ffd1dd644a87ba8d7b221435e477390fe1af2279c83309e5100e402840283771ebc0dd40698eea01a23b6c77300d11dae3b680688ebf1dac03440158ebe00523b0c76100291d763ae80148eb71d6c00a47f98ff2200c45987449fcf1c5c7f343878e360e1a1c7c71b071d0e3638d838c8e571c5439547338e2a1cca398c7150e611d1638b87448ab71c642ad455d8e3215722abc7190aad156638c8558a0b7015482d4fef8cca3fba7a0c7231e810ac611482b09f1b00fc7c6433980aa0ce27dcc6771f713eee3908fba9f0b1c847c24f7f8e463dfa7b9c22d1ee5081e02982068413014c104420b80a6082a107c053041d10ee02a843a887f015421f443980aa10e221bc055086d10f602a843c9e2b015478a474f8e3e1d3a789c71f1e250836029820c8adb1c842b6456b8e4215aa1cdc723073515c639085708ad31c842b4456f8e4215ba065c04f019504ae028812a816f00f405b4117807e045a0f2c04103c9108e021842287271c8c1c943958e460e521cbc723072d0e6639183988fe31c543f847398e3a1ce25f6c71517d9410632c90408eb31d6400a506381421912830c43b081a1b4a82fc25304a21b4c27cc4f709f200ca82ec195031e025c05b4f1f8ce2177a416c7170cee13043a28f1f1059416e205843897db1c6438b8beca0b30154295505788da131c26050558b22163c5ca50538cf219c455450518b22162c5ce504f88b61184208504d9bba35041868dfe8ed31c543b4504b8b8219d4379904aa08f0904807c3cd208d226e807889aa09707bc2ef504985c60a3a823c6790e7f1c5439f472d8e2a1cb27c9c2e3048e0a223e4c8790f91) (ReplayFast.packedGroup 6 0x497e075925e9ea708dc7a9527f893a490a93ec2f7006549ee202921aa4f3039c27052778c9e11c42bc848ea4eb160436f527388da123a15fcfb50d210ae615f863f05710a9e33782a6a4e31a1c3418a868e73196c39c509991661d0a1e9c2fb07a642620e4c1db0391419617d9064a4df13d42cd8568a4db0dcc7be526b8d8a0d7a934c6492321499e36b91d4a4cb090443f514381e6450a931c12f229d4986816923ca4bf127405b525d8f06486292dc08d019e02a292cc65d0ba109de13b8644a42312cc908525788b6022292ac6850c8948d60989234a4a7120491e5251900a01a291fc68909bd40de0179250851f023c06d9037247d0a161428639051d494628d8436a49f179c105524d8bce117421c524b88b210da924d1eb03c9491e0a684690a8d491622e8436a2e345c40db5237a46e043a921c40508ae108a920c49d09c148fe06d8489015148f604780a8a42311142155143825e450c908523b811a033c05f5003836e400c1b75239821a48de3c6915b8f5206da182c04d22b507060e083048653005c00f808886370ca418d86d2a2f345e4088523580924012919c4650a2a10da195c117063a0cac369409b826e451a04cc09901361912918c4b7017d48be15080bca3cb089c8f2522d8f5606da894c07f010e02dc01584228ee300dc3b844a1894244a2915c6d70e5940d691590350af62dba915c5772069125e0758497013602da907c0f5061a043a138c217241d099e133862104e148a622e85e720b51fae3f5836ca44f10f421f8081244b00ac0654173810205ca911c21303720752910c239046217428a0c12f2281487e27384e10cae12ba156c09f055a032a83bc45720ed3d4e0768f52a43b0abc10480290195486e22f849b0845486604980bca42f1a9c26f5215861604e40875213825e4846079811aa41f0cfc1b6520d808200f4146520b81ae482604780a6a40f052c2a55205812a032a901c14d08b6152a900d1f70f5147fe41987f5071945c68b887a6a3fb04c408e51fb8b0e47e62768558a3ef40b405351f581d61382871c8a11132206c7a590e30d191a9623386a501da139a8f9c3c50e731b7439c51f18cd61b8c7d650cd8dc243328f7c58f16ad47b68f291eb8cbe173a8f4c1470a3604aa8f3c1470a36116c2a34f8d82863e328f2c1bd03c94486276912087270c041288392a0eb17d483a85ec8467175c11985ce94f7134c2668a7aa3c7197420f85d6a3c3199414651df8d4e0ffa8eec051009e06d28edc1751f8e05d48ed839a9f8f1b447e351db8c8609441298896a3b31bbc7d65193a32622228ebc4790ad1474637684ed23a1475683d873ca3a713b48e751d18aee4222447c5c1111d473e2bb8f958e563e547c851cd8dce15dc29b91cb8e564726837870aa38f166c3a7484b8cda17042fc884aa38b228440d868c9f8f15c423f8fc68fdf1bb43f751c388da12ea7efcfdf02ea190c1cd51c182ea0e52875c72321d546fe80d88b31f591f4e37081e3076e0cc2168c0a70fa60b428dec0d9059e029c3e9d02d0fa546ee7d68629070d46e640788748d7b20cc35e51b7a11a108c2028528a36b0bb43b951b388523ee42cc88af105612ea8d8c413091d46be2bb8f91108e228c39851ad9f2a15628d5c2f30da546a633591a78c96134c34651a5847e0e1a8d1c1bd040d46863658330a33f078c32f8286a33b1a342d8870aa3373c847d651998f9621f2199c2f902260cca8cbc1151f1d4656147828b03b2092401951939e421cf28c8c6db07421cb28c7cfb30e79463627a9096a19b197c866518ba09607bc42f87e10699462651b8577147d461e06881b6a30b04ac082c107020a1b4a3c4c8050f11460e125820123031a1415d517fa2e21d7a258c6330c7a12aa254c4b10c6e12a2252c4a5093219128bec30104a20e628bdc10f06da45e63f58792a2ef110c200810d153e10528bac65f0ba145ce0a2822b06aa0df28b8c797023545be01a80db0ebd178e2f18438a2db035c01a804901e61dc28b5c327022d45a637085d69b5701340248daa91eb1a0c3a748f1922a23d41e588f0a2cf03b4274516581d6139a8b1c11b002607c28b0c57d2139457e319863d0959457651e853714692a7e4008794950b2a7c2c3858d15092a7e54f858915053ede3248fb6a2b711243b751598dfa1a1410285eea2af18dc3218286a2ab0de41ff46df8dbe1ce21b0c497094219121adc3610d960d6a8a9c9790b2e268a8a8c0e32251453e079810c81ff172c07f514d864e0ffa8a5c51b20ed45263da877b014d451e07a810ca28b148c21b51438f321e34086514181e644fe086878b0f2e21ba89ec1d50f6307d43ba87b0a2771ee43c95139a05a1e0289bc07d09c143f608790fd023944d62028422a2671a84273513182a206ba897c1590f461dda896cfad22573ccc1c34fb79f6e1caa862c5770b1643127e4c0431f9144a604a80b6a24f15dc5dd48939076224a892c5952129448e2768bc0a2431b9c29b85870a11447e76a8ecb0b5e381a88ec61b1f59446e37486e71645446635b8386a22f03dc08d511581a603446f7511381be03546755111806e00ec01c8d44a21f03443b687ff0c1544362768bc2a2172f5436c8ae6a21341bc39751078dd63f5c7df85dca20b1b442965103901e22b2880c043007a12aa87fc10f21fb1e343cc50fb8cf2))) (q (q (ReplayFast.packedGroup 6 0xeb496c500f874608fc328900ea7371d8c8c85399875a3f529cbc52d240614ca9cacf8d03153f8e2fc93211fc61a3a9c9c1b1243a0ffa959c3a1256542d617790b523214b8612182d723014b760f292dd25c14876114921ca7231bfc27a81290b3a14b217fc2fd05fd4e2e9c591c69f0b05847c2538b82c24e2a9c7c45f0d514836321847d08fe4834019538d8dba17429c5c63d27094e2637b86d29f0b16747c25065a602419218fc31f0da54e1e2c290dca70b13d42cd8570a707010401f8336a38f1bdc8e352ad8cfa183495685cea70307bc2f0537f91063f2c86a537d876a3fc29bdc6791f594c7698e856ea337466c44c44e589ca3e423f9c7f3115a46ea154c0b905514de60d981af26ef027406552b3a56621da962c681258913de296852b09ee10e29bac4790afa49ba9b9c59f26d14bde2cf83eb02ea4bda9b8c60d0d513f8637b85a11fc14dbe2cf936d82c24aba9b5c479212e4c7627d84fd263a1912880c07b008600f403a921f22014da61f88f12a6cf0fc42d08f12a6cb06ac3a681aca1ff03cc09790fea6c704642865361a60e12ba8dac6e923694d7e34185eca6bb005408e50a38dee1a1c851535b8b421d3a851c5a121454c0602180410bad41968329300a6b30fac99f53578dee14a29aac3eb1e814d4e1428185065d4d461f881290b4206ca9a7c7091c194d360de8288a69711e425653498292045a9a3c821091d4d162e0867308e620ca9a1d15103154d063069158a67f057c1d8533da03e1b4a3bbc7590eed4cee32e84aaa67300f401f818ca0d30bd4834533788a61dba99ac5f70826173a999c46d10654cc633d8832a02b058480a532f80a601542fa47c18c860a223cec1f10f821e72996c08704114cae0de8208a65319a42fc86e50bbd4c9e32f85d2a64b00ec01a8494a64719742e750ffa1fe046a990c5f90dca1c3298fc65d0ba54116017803120894c76127824b0065076623f847d203e00cc0ec8330a6370fb487951e38dc2478a98cc0b3262f031c0774015802a1e7298ac4f50da54c4e3398868a62300c420f92d285ff0bfc01952758cc249d285fc7f50f9a206c151868f03ce42fa987c1e706ca0d723b0c7b90ec14c3634186f50bdd4c2e07e8116a613118421153078c6e190c1465305808200f414243ef8d0e0fbc789448389061a42980d16926021742981d0a1219a4c0623184229ec7195c7b152ff8df640f297ec0e9016d4bee3298832a5f307641464ff58cda3fd2797c6e11e5d4bde1cd863f0c861d3c3648570a5eb19bc34752f3832a03a482e4f2f8cba173c79785d0a0cb077401943e587ca4192978d2d325ba108a203c40708454bbe2e885d508ae101432e8422a5db052c08b52eb80aa10d401952e9810e151a973c63d0ae14b9626284a8a30308148c050f38dfa43ca971c051009e06ca119d2430b9e1174119440f881e13fa970c6190ba14b7e2118233846618642e752dda5a6021c23192dc9fa73f4c10452dd83ca174296dc15f072d4b660af8394a5af193413652d5895212b40218fc49e53174479485d6a00f057c8034f2f83ba3cba969c5d7046607921f4c6e30dda2ed2126c24d07d20e6a839c7ef09da165483988aaa3431afc8d0508f848a423a968c5f70d1d4b3e05a8190a59b18a47d6456d8dc61bbc58d416fa59a05bc2b5856d09fa11fc01952cd89f611f42b452cb88f202d433284aea593057c17a906aa58f11f423f816f0066044c0c751ff8e3647fa962c2430cb21912961cf17248a4562960c1610ae14afe1e792b5220647c295ec7cb114941ee83d8faca577464480b90e6a34b0bbc1cf91a4a56b0d9c374870c9e4b1c5c79250938c92424a94cc64925690cae0a4832aa35f16248d7517b827245ea425c6f11095417e391905ea0c3015483046318c9618c28dfc6ef237d215e1e08856a4cf050494c51ef8dc6499a8d9c58b23dd45b6098916ca30f04f48c3518b8cee46ca379c6f3231522561138894a3b30bc48ec411182720442907c139241d48c606a9230a43b039490e52b9826e043295bc2390c3106ee2e281ba8807170c20150218cba4082953c6f5254d4a860a392a0a4eb0f0c93a44a181c61282927c22d249d47ce32d91f2a2d705248b545e388ba178a447c673111d451622c9144a22b035488a511381c2444a85dc3bd217521e6375887890df04bc43745dd8dd6177242ac71b10a9468e11391a2855b0394156520581c6481247ac6f511e9428637090a0a4fb116482d433988ae0ce28dfc3cb237e229a8ecc23f07960e1a792c5c11e4a3f5a849d09323b1407e17c927c87333f1480f816307314ad683d91d8a04316048f94165816a11e45ef84af0c8a05940b4841f20414ace80d88a50e5d478e30a842090af1b840f1885723c60924122803305f2044c19b52b18afe1ce2957c4790afa15b2956d2430bd94aae2ad84e50e894aa630d862122591f4e17983730fa54a9e2d088f4a54b11a42a55029846a40a2951c22f03c94a8628e812aa53f4964211529d88a203843af529b88b210f294cc70906dd4a5e37d85f2a52b021c0428207005a04aa86bd0d703c94a4e0dc81d2a0c7039406582ad20c5030600880c0a523093c15b9062a51f1964354528d80161052945c00100060562944cb311f0504461868110a50f40b492d52858c6618fc14352838fae1eb2940c0e70195) (ReplayFast.packedGroup 6 0x4f343068aa491db05943c986e9213a23b48ce90a1279a4c0c204847d279208ec120919f05c629fa8cec8ed284229861d08aca91db42740b2942107421e4c05a92cb008623b40f1885710da26c2476c8ed24ca05449f648eda596010c85d87210cbe2984476939ca13b0594a1083a10f2642745b7865f016a2b7437081e3260221b44e98856a13b0594a1083a10f260f2c37490c50b16054443588af10ba4b3c5658b73219a4f3430685f714fa412c5b8488da50606da431c59116d11dde7d68151278d02ee43588af10ba1f341e586e903de412c2fe888d054602ec7b7476185c60f7ca1293f107fd0a9e2c5857721b90596a1083a10dae1e4c1e586e90cd647c43249093115e22b42b985770af6206c407919d0bee19ac866891d15ba2b2c48f8721213a199426281650d2218fc1618fec84d70b1443182a70ec209ac01a877724b51d8601c876124450d36025804906994cce346933509211ff6178871b27ba499445787fd11594b363279332a4130f2ca078fac8ffb220c2aa87fc8aa715e486e8fa12336154c44c8f211e964b324d7c2410ffa1df623593c889cb0e8ca104495879626bc8f888b10eca22b440787df0efa1e4c178858b0dba196c39c84950cc215cc4b5896709aa14dc5b684e5144648247e68b68a41325b498086e90676465c5658367256a4c842fb93db16e1139617886e9079647c44558f31255622bc335942b09ca2da24d7c77d0f260f2c37482f10dba196c39c93010eaa19842b9858b10d626c44d789ab16e622b445584710fbe203c7e588650aae156c5d986af09e213bc0aa92091476465c5708367256a0d1c1a4870f26ba17dc0f38135023a2a5ca098799178a07b43ad5197a19a078c85085f708c61c341b2832f232e4d4a904d1bf17091ff638d8679048220ca3bed2b1285e1e4c36e866116de12563c987390ae6196c36e83cb23e222ac79888ad0fbe1f74457881b104219ac39286e905e2192c269868d0d2217dc9c685cf0396104c24784950c5e03641c788a704be48243bd877d0f1e1ff41d383670db20c5c1a4812f228d50c633b8b80a85f4ac43aa8bbca8131b6495a535d8dd20d1c1a4870f03d604d49ae44d78796502226ac6e90b7616e426b84d5285a0d1c1a48711043248d2a16c36b06d24012a15c6b90aaa50a638d823f0c9a20ca564c4d31591505e2c88fe6a37f19dca0b84e5237e22ba272d4170b2e1392955c38f0c5218bc95551bf8d724f2a503c2f1071e215411f89f48fe7090c1434793a37e0e741e582f10dd21fcc40787df0fba50841df8a0706ce1b6495a831506260d241a3821903a61e4c93141d38372074aa13c5370b7146fe1ce9421077e46fa503c3b9077a281aa12c2430d020b6415d51bf847e46fca11c6771711508637486d727ed507e2c58f9a83a71ee40e9541d8ce22e0a795c5911e55506e8f88fad0cee2e9aa0cc591099a16e256ad1f11f5a19dc56a54178cee165c3a254158cee16643a2540f8cf2503a9fcc3df035d4fde17883cb25521cb49fb93f8a8271bec34285eea82301fc03e837c84e709cc13d8644a81f19dc54652cda59a0e3aa06c0fd25d9502e33e85f0829f048c08a837b029d184e30986fb0cfa10cc2f654099f5a19dc5cc5407835a06bc1ef9204a7e30d949f852658cf24992a02c15b024e06baa01c0af02ba0642084c65d0dc2173c20f85d103ba3cbc27c901f0226056c0938108895b02bc23d84aca7fb19747e293fd00653f8e3348fe2a65301f4994540182c2063a9ffc14302554ff620f84a6a1db0d9c87653fb8caa41963709064a7f34aa483d53f7913218a47a588a6a7eb09049e153db8df64f6a9f9c67d0df618342f65091804242429e1c387202e1cca9a9c1e326a5466e9e1861d0c46466c39553f183ce0d1a9f7c65722014fb62be92ce8beb4bac2fa53eb8afe05aa7f0c3970c7e3f829f4c6490e55424603781168cc3198484853e780fa0ba29f2c2e31fdd106e26d841b094d4f8e3068f2ea7c30d0475d53df80a2013c0d550f9a1f2227a9eec3cf26f54f3616b93cca7b7173c921907ca5630efc95853b1a76247c286dc4f521b54f261e582f10ad215bc2c2815127921d02994c12326f13ea62fc86e91f52203c994833f0e194f6623690818d1a420425d50d5913e22644418feb21a940c62fc88552062412a9ebc3a520f5424e3359092a7ab15f47c253d384824eba9e8cf5905754f3e3408f62a79b090c8cf52db90d64dfc456862311050ed61da92daa7971c6c11f92fb88da4bea9e4cf33071d4f1e314838e9fbf07bc9944fc782ea16747e38fdea78b15cc7c253c38e2a220444188ab113e44729dcc1290dfe1b0c36293b8a78319dc39e53bf8dc63fe29dec66b0fdd4dfe38c873d115a4dfc45553bb85de0c62896c3cd0cf2090489653b9a72e3eaa9dbc15103211b7e1ed8faa87870f0c36f53b59106210c2ab53b385e60dcc1ae50158b3e4052937d1c70c7a49ba127c24f05814ec64558f3123494ebe33d846d10d14dae34087210cae4daa998c47326610ae616e82b897cb2f9408f4f1f9e3e22b29d6c0df2757089480253a98c7e0a2a8ebc57d23ad4e9e32a85cea74b16142b853a38da20bfc23e8570a23b447439553a1a40a06c29cfc41f082105a60b4847f0ae13ce62ce81611e714c4e2e09312a73b0594171863f1fd9178633885e0a5b3)) (q (ReplayFast.packedGroup 6 0x139432a93c90d5211f422f8422874f03e416e8681002a12541d38b7689cb118c32a938f21190e9e0b285f70796005424a83a703b307644558f31115e208451f84630ca646c2237c0d72009118e51f8655234a173c3708ae4874f131432a86a883b311b45c440f98bee0a440b28015092a074c07c8bcf0bf2180c5bb866b0ae60bc41e588ab1e620e3c0a888a7115a20dc457881b02ca005424a86e90676134c3258691147e2f2423193b115ca1b841d381d90d9213d483e8bb7084a163c29b850883b3192c335881b104207642b7863726650e9e38d84eb0d72076441940f985e20f2c4558f31092a00540b2829103a60e3c45386e90e3603e40f68b770c0619ac0a888b10eca22bc40d8821115a134c325869108c6124c3158883074e1c0c27a90550b71118e047825f23790e9e4588765115a22bc44188330e0611ac9d285b883db125400a8bce81f30bc41e588ab1e620e3c0a884950dd222b43ef834d11621d944578165002a1c6c07c81ed0cd618043018b770d7213ac40d88210a9a134c3258691264a20cc235846f0ae216142de85b901ba14dc29e84f283db1ae45288b7b174e075e33b92fa83a708fc51f416582ca1b6436a8015092a1e4c374865f260207b490488af10ba206c5728a9b219a074c33c85f716ee412c5e4860d234e2f3a0b2c015092a1ba40eb816524110766317877c82cb075c0b28015092a1e4c37488ad101e0e9c27290cd21421b842fb846300861c341b28a9b137a074c1998241232e42340ec93c889cb005424a8ae4874f22b440787df115e20ac00a849507961ba41788367256a0d1c38785f703ce14dc54d8bb70cf249940f784f502a22f2484b929716ee2e242128591037507b69e68ae483af005424a83cb0dd2154ca118fac82cb005424a81650daa1abc36c8bc10b1621ac4558fcb1f36197c9808ae516ee074e4de885682cb005424a8165178106ee26391c282cb1ba424a80150ad607b44558f31115a203c3ef87dd09ca059412b879307960bc438d858b25564b6c0aa815309d613bc27681d3037643340f190a10bee118c021870b0e1a14d41b2832f234204544de8bb724863e3c8db852f034e0ffa0ddc2f10dd20f2c1a68015092a298c4918241225a4d741d383690ff61ed43ae81d7037515ae00a8495054e154e3c9849507961cec17888ad0fbe154a0ddc1eb0375074e3748367256a0d241a3870f026a047410c879f0f321e3408681d3062d15a600a84951781154e37487610ead13960b2849520690a9e828886a82cb005424a86e9217607b445688ab0fbe203c798816517820bc437483cb069a42ec00a84950e36162c95592db137a26e44dd8a9b02aa054c27784ed10ae4d741b38ae482cb42ec05a8573002a12543c98165153507b643593dd0b162a9a0b2d3b724c900560b294210742139436b83cb0dd20bc41538573002a15f43bb88ed0dc215a431b847f08fa4c044684015854e125400a8582817719f49b8401589ca059415386e90dae15cc2b5864728420e8450086e126020f2c8498a3b23c60bc430d8fad115a1f7c1a688b10eca188443f8553233628dc46b88d302aa162c8e884ef146a1ca429a814f204a28ac36b85730dd20f2c2a98fad11621d9417888ad0fbe0d340b284e511a61ca429e919b10fe03e4849836b147202ec1a48347023a07b400a40bb82ca139446982f10dd20f2c7d688ad0fbe0d343c9836506d20ffc05d83df13e51ca6374870b09ae1c3a1b5c67d0c1a173c24d86a8854f0594a1083a109ca1b5c1e586e90e520a9c3bb86e1135e0dac31b847f08fa4c0447688d18e4243747ec85910b1e2344518901f21b628b24d7c4e502ca1ca42bd8a228eef27f4327857b21ba16444ff42a78e52059427286d707961ba43bb82a711db193c51142a7854e43742c88a2e8eef15dc2bd8a248e530594a1083a109ca1b5c24a83cb0dd21ddc23c836b0e522804370891b11da235c32e930108f20cec31685c10c4621fc9e48a3902a21b24306936b20f240f248dc73b0ead0dae1e582f106d523b64768fad0cee28aa476c4790e420bc438d88af115a220c27593c9135e08ec9e789f28eef05942728a3702ca1ddc37486d709ca1e4c1e584952312424c51d91e30ad6186c310887f02a2197437093010b16474446b8a352806063c0c88109022a02cc30b80888ad70f2c153872b11323c842b54777a8420e842728a008ad70f2c7d68677145d15a68cd84eb21ba1cac2c288990ae23c847a5877689af1c242dd85b901be114ca16436ba33613ac9e485690c424e1a0b2c16528420e8436b879307961ba417884d70ae6154c2b5836b0c9e3e9c86e889f113216443ef8f2127ba2b543b08a5a8ad7197c86686e10bee4c04386919706ca4d4c17189b086d7135ca1083a106d615f45654553911622243b18f2122390dae26b9421074212542c190bb14ba2b7417886e907964f7445687df069a203c457885d0dae135c2b9919b24ca03e405a90bb02ca50841d08793067605542c591d109de2b8448d8adb26ba21b41b583692346154c2fb860d20962b7a2a9d4210742246c57082f10dd20f2c9ee88ad0fbe0d34120867909ca4bfc56f80bb159d135e0b2942107421b5c3c983cb0dd20bc4476864f0aa615ec7d38f4d2336437444c84eb0b0a16447908f4b1f5a4f74314838f02a215ac56884d7219a) (ReplayFast.packedGroup 6 0x5458a5197a15a2da28b1c015161d448e5a780151631447633b867914e544663358679152d442633c873ca1fb0f7c1ff50db87464fda53bc3cd0e8529be53783cb14ed427e3a187410c5244623dbc7b70fd1427616b8284a0f315ec5ba50438cd61d0a81ec0f51feb04dc91b4fed8dde4fda7e0c6c31ec74dcc2cf92e69d2f13b42c991ce9893227c40788a110ba1b9436a86c50d7e177c987870c973b0ea45ce4c39a1e6479c78b469b8d3619125f4c04d009617825cec3d723812e5634082dd0d512dee28c854096831b9432485f923952b561b986de95a319dc2cb873c954b11cc5524aa9877a0b8c7f64aa78fb20884111870c905f15d47d88b410e82211c35a941e8fc31f844174aa58cee41ca550c58f0dda3fe253fc4cd0c9216e444d872a94cb04841bb835e94c71b8c39e4a5b8d5e1caa52bc22903860aac1034a518f361efc8b14a39811a02f251ac3b31ff928c6015802925e1185e30b8fc890b321648254a2f89da164c7c84a2d889a114493b47f590361fd23b8c0f30ee1106e23b841a945719749884a25844a499a503c58b23a102ee32a80ba935f0edc9e649238dda505248dc72121b523b61ec92e08bc31bac2f048d787ae4b62469c469256d1fce16b87f291a3207c40792b5264217dc9ed8bca914f04dc3b8487f95422aa42148a8c8ffb4de407281b28ff7119427047938dea4d7a3bec1fb282518b642188491106406c316838c8eef0534974837c8ec30e7c52b4729a3464bba383c3e311e91c160b090968e073f2c432456b809a012428745698cb64c022a9c3e32715154630685d289e7020484f44e5903611d226bc3bd03b6455a26ac84f0b71125680b834888eb19b47e044198cd21a32201c3c914c90e9e1f192a686d7104c2fb9022869b4424387434985e2410a153c161035909ae07990fc83d709041c341d38c963fd20b2c57f1f09054e16c928e821314dc5d740f98a6e2eda00ac495002a03e415384e5092a00542798a9b079622ac79881d3234a2b942c58165115a20dc07c86e905e20cec32e86e1021215045db85372242448c7fd842502a61ab40f58bcf04d60e9c5e4426b915a1f7c457885d0dd2412c0f78705068d054e40786e905e21c6c19d870b0e1e220c2fb83430ba2468c624410989e6005424a84e5153619e41e581d311563cc48d28ae502ca1204457885d0f2609ac356815303d62f3c08485f70c1a412c5e44109937a26ec08494030ae63f345c441eb89ca125400a84f3153619e44dc83cb05e2074c11f88ab1e62162c1c786e9115a1f7c1a688b10eca203c45784d50aa250a20a9c6ad0d5e14044dc82f111563cc411f838f02a6055437488ad0fbe0d34457885d0a7614f4381870720960d241a38bc9023a07ac3cc87bb0eb6106423a8403285210949f98bce84d713cc00a849507960bc40e988ab1e62469457289b9137a26ec2c581650dd222b43ef834d11621d94407879304d61c2c39485f70ae6500c084426b8a020f2c4558f3103a6469424a801509e62b9437081650cba139454d867905e208fc4dc89bd13760e3c0a981550b16476437488ad0fbe0d344588765101e22bc3e6871b0a6a053c135861d0c9a09844418bcf054613bc2a791e303de4d7426b902517920dac3068e9684d713cc00a849507960bc40e9823f11563cc42728a9b13720e3c0a981550b16059424091a50dd222b43ef834d101e22bc3e687c90e361ff42e086b90b8617145e492db26ba09ac2d98709179e183461c44f381f215a2272c3cb11563cc40e991a5002a12543c9873b02ca26ec4de8ae50eae0f7c16e91e307fe45541bd808909ba4c620b2c015092a2ddc4558fcb01f2005424a8165178240445db4165892a03e481a83cb03a600543748165237e2e220b2c23f0e36414448d81651739118e35c8f9a82cb194c4558fcb115e20ac33b81d7098e11b479286b909763e6c21293f317d103e600a84950dd203e40b29208874f183483c940a82cb0f2c4558f310f26125400a8165115a0e9c07c8a0702a2425c27a8a3f234a15f4957858509fa13ac41b86e928064ce42318bb70a6e14245c48429137a2b949f18bc888c7125448d43a783a608fc00a849501f222bc38d940f12360e9c5bb859110560cec0eb84c708da170425d8425179219f432a860d0bda17c48d186bf0ba10e9e00a8495171107b6269864b0d2103e60b28015092a1e4c1e586e901f23eb44358fd70cee16142c7941b05ba1c840b083df03620ffc9579151174a2e540c586fb09ea501419541d9a80a4baa0e9c165002a125451f40f982ca005424a86e901f207640e984790afa22ac79888af10ba0f2c178838f2792054427a83a7176e223c5c441d982ca005424a81d301f207b416e8681115e059400a84950e362ddc51f81d90c1a2f242e0867125f62e220ecc015092a19545bb83cb11563cc40b286e908c61aa42b984c503b107b6457881b002a12545bb91a9179d03e64558f310e420f2c17880f90afa11e40f686570d024fbc2728151071e08ec7b144e58e424c74028804f07be06aa0f6c0f908f21c840b28015092a07b411d823f14a217e432e9255149d07b624a801501f215f44558f3107960bc41c7815103da17e41d3c4790e4226ec4de8bc90cba1a1498e40f98bee22ac7988165002a125437480f90d020b741d38573147e08fc231c3cb08c6)))) (q (q (ReplayFast.packedGroup 6 0x19748a8424d808e339c0258d8f055e364c148805900b601749c74057808e339c0258d8f056a369c1578d930522015c003800500b2016c02f805d049a3d646c4827d04ae0b446d08285059e1ed43e8830f0f4634cc0bb8d7b0702055a168c3bd04fb012c6c7824d1eb236240238ce7055e364c0ec827d04ba096c64e8da1051312840c48daf1b6a16d46c3427d84fa09340238ce70096363c15a81d90c6636ac46d88df051223a43a786f711c63dcc2fc8db68513012c026931c84fb012c6c7824d1eb236240238ce7055e364c14881d90c6e001402c805d18221a24962865722a2327412e82d0849b076432a8dab0096363c2f38db7008e339c15a88f50bb2369c1578d9303b209343458daf04f7039c22c865d09c50936148805900be017402380450096013449b89e711720f2c37782d312b21f541ea91db102a262c49089d10c1219dc176847306ce130c3f0834a83b3011c67381d9018e011c67381d901ce36bc0718c9d01ca364c03f804b1b1e36ac1268207041a468c0e185e90bce36241448db70d52097400488de849b0f6c6d3804719ce07640738daf01ca01fc040804b1b1e36ac1f382090bd2179c47a8db70d52002448489e7079a40044ac41d9808e339c0258d8f1b5630440ec8200801300243458d928403032c0158029013e02847b8932d087107660238ce70096363c6d58c1105660abc15a82b72522364c6d3864508d648a42058db704f609f435484c508b249f421b820122b223d412688bd03b109366d5885b125a22d41e592eb049a252a42dc047009a12f433b882b115e1cf453186ef127509f66d5840b08d6011445c898b04fa216c78a92c3040223d449b803313ce0f2c4ac824d82da0c0c126485b808e012c02684332146276c4f3867310b509f645c840b2452416c21b820122b223d4975893713ce0f2c0d7816d12b109ee6d586890d163d746d740098096363c0238ce7182236ac89d86890096363c0238ce7055e08a407282e900120ff46ce400984fe32740238ce704ae001402c805d229200220e8c0e708b2489421c40098096363c6d58009182244ec12b827d04f636846c4830903a144ee157921d0bd2418a3ffd13b241d1df619c877d20ed1ee600a8abe83731e5c08e40618372018c03087c30f721ffc0fa922306ce181a9e7c40108551e763ce811aa79b11147c553c988923e2a930d2610ed54f1e11c8fc8a78708e47ba426b825e09aa3b8c12f0ee11e1e3e187868e670e8c39949ff957a2b5c1d189fea27344e40535287a50e1ea2893d127179145c609880f722e1459e3539166a763069429753a588ca481a9d1c88b0e1504463d4878d02210c161118304821f03d4087539d819e28e2087c137021d07c610b834303e14e4e06e938f911a0b3a9c6c03720094e2e3478fb520e94e1e0689385817a28263bf87a7036d1d865048b670ec22be24f0c94513c207bc48b440388062b1a504ca09074a0e8c5635371845a08229b0c3db07fd4d7e11080dd05a94d762bd8b78a67b0c348bd431385de0e841894e4186160c34720533985da0d1a99ac4f308ca139a999c0d7264b04dc0db532188ca152a815c46520554c768058fbf0bc10f9e018820308710bee0af83e705f604a41268075002e032c0d54cc7998e37a2892c4ed22494c667838d2d096a3bfa98ac04f00a20a9a5a0c6d7168115e62c484c70aee13547e587631f361abc2bc4a638cee298a988c06f00e6152a81bc6830dea4cba663ce310bb6387265fc45b206e47a2657ccaf198e32fc1a8822b040d2e7617a8b9ca61f163c2c58bd8931b26344c48032a093412405f530382c23eea97bc5ab1c1d4a9e0ba92f70d961b4495352f1868607d292bc05524ad4406321863922014bbea0883fea38f163426384df1e0540ce9c2863d238d10b61109032818301a43b788050f06030421642a38cea0a8a974c3a3047e0f34973c6790e7d3c96338823f0ca63c92970cfeb0d723e4296dc65127ad15e62bc8fa094cb1b2436883db14c9246e443891b1f7611fc9d152d985de1b6c9e152cf8d621cb27d2c6f11f494b2e370872108fe4cf28cfc8990e611da63b4838ca257467c44c473f8e7e4b2c358912aa5973eb4355873ea3770b0c87e50758c921cb281fc6ef23750a8e1e4834903de40fc1515019848640621cdd17d072a0e5c36286cb060618e431f825325a641d4202803286030c04128839a8e8b107c25745598ab6156431386b50e893e963398fa4a11313b42ca86ed211140663439018a56f0f5c7a052b58e424c523fcc6bb0d6a0f343fc8f3690b7178442d84c2866b1b84020803f066941a60af906895ab0bcc56a52af86e64ecc0b083b927254aae2d78ee0a0fb11c479147298c1a41f439485ee8a1f405c0f5433d8dce1c3c385833d0a1d3dae7b5820c8f6b086c16787d50f6a1dbc00481d0a54f4b9c3a75297a17628da93bc66526c1139627288a0a4cf03ac7ae52558cda2e2a91bcb5524130e8c5204f498dce3d228e8c67d20e9473e38d93d2a38706fc12a51c1894e062425551bf87ba23d2287c50f236f17dc2128792910f4e447cc845b110d46c62c8858f16792c365868015167d30e61f68c38a35316448d3c58b167d467e7908fdca33b09bc06c82688fd71fac2de80dd01ae09b23f5c0e101b609b23cfc7eb0f3d466e5a280151625420e7f59082962b) (q (ReplayFast.packedGroup 6 0xda400c83a90aa21e4480782c5075624923c8c551075201ac1b4805711e60f94477455180ae23f41d4892f00d60da400c866b007a01041e783ab25320b0c1ce8285118e005447043698daa0da21d5c06b00321924335803d00863f741e788af2126206c2b992e50d210ea61d6803f007a057c0c54325807a010412383ab23c109f61e688cc80d70064335832500d60064324805711fa253c7ee83cd119a24bc95d839d04fa2472192c6490082010c45788ab10361d8c4b484d31f4e1a3436a832480d7006402b8aa100d6240417d88ef1fca164447b406b9fba40044974019935a0ea432780570082010c43c8019117a19542e98551123a26d447e88d50bae17dc4d483a50fe21b8c33c907b078e0f3c624892e803b1e448234019875212040358019002e00749fd48cb8dc61c3a43cc03d00820ef443648678dda163c8ea43a991960ea44d688d510f2015c01e804111fa0f34433894e90f321e402b80410086247447e85d30aa217dc4d48fd7115e22ac42e8f31209622d449783d3129d0ea6465804100860ea443c9168919b090497343a991960a0c1d4893491972334465473f87461cfa466c6e106d225a2465c8cb00ae24743f888991e423f7447e48cb917a015c48e87f111323c8447e892f201e253c4bc82fb1f72267a45ec6db123922e64a383d3119522d61e690e68aa30104021855090f3195c32c88ca87531b8401f803d008221e400a83a91e7e231c436895687530edc1d488c690f300f40208bcd11c20edc436485b9ff21f3c9f447719a8235d42db8d768d1f04a41ad452d8a36150a1f2c6ef21b50da602080430cba175a15ac66b0d1d064e024877080ef23647dc88ce80af0ad41b488991e42227c40787df00ee015c0c987e1136a1b5c020804307ca17542e986bf0d8618cc32a86e3125e26a448e89ad0bde0d9c17693bf03ce1c3c2c2834b0a6a0464282852d133d0f9615a8369113e203c02b89b50bee24bca04891c856b0da4450881b00ae1f8415a8651032626d402080430dc20f548b485d50caa19742fb83e512ae251c335868d099225221f2c015125d0da63f082b50ca226d436b83e480ef1f8415a8651032626d436b86e3007e010403b88ad1156203c3b187f10e5a0e741b4870d06ca0cbc48e40778fc20ad432889b50dae01dc1f2c72d07460f941ea894e87cb1f844da86d7056a1944396839d1ffa1f4203bc9b506d2064c80580570b2201da1b4c041008617dc2fc85d30caa26b203bc89f101e228442e81930fc226d47eb86d70dc61c3443c833f1255015e0c9807700ea01e403d805707ca2264790900b00f201dc03a807b00ae26d40c983e511323c8453183692682260a1f2c7e1056a19444da86d70e5a0e741f2827d0fa10da603c807700ea01ec02b8193136a4efc5318988856b26d43f0819300ee01d403c807b11aa410415a8369135a0e744a7866b0c9200548f78057125d1f8614489ba8fa31fc439683a312311d362cc87cf215917a67958f3514c5172635a8ff88b33164453145698b2219dc8ea45678caa175a250c5370dce1c3a1f3c4ed235d0da61d582b4866b375c1878df6865b04f46ab419393823ffc0c98151136a253c4bc832d07de24bc17883e10ea21d4c47a89bb135a26a436b83350cda13342fc90e320e90cb64bc89b500ee01d401e804300f60cb42cd85630ace152c4cf921f0a6e12a44b484c71e02335c2468ef2865b1d342c28979136a054403b803f007a007403d89a3214611cc2a3899f086e1b9c27685370aba210c41b880f0a1a1424213842913523c5c3c9892f0bee1c441a083691ace33248b68e1083273ffc03b807b136a1d443a9854b137626b436b86490326228444f889910363d2c19683e70bee17e48ac89a887cf11d44bc432d929e26ec19a83e1125e0cb41f383bd11a90f9e17886490dae08fc1c38fa9214626a44cf88f50b0a167c4bc91d313450cb649782f1066a1b5c03b8019056a235411f8387214604ac4cf8537065a0d046cf4335807a01041ce83a3213a23520c9c649007e00f439693e9073a15cc0c9432d8dd2203c38785372146267a192c5f70ba90b4636b91cc859f023406791391471015e02b808905a2454c02b8089003a0c94094804100863e6421c931b0d8a0b3c981432585a2015c04489790b32267a168c057011216141f789c0859f18dc2eb42c18dfe1b8417992b4856b0b5c98242898dba15a2141c2f306e60cd213ec6e105e64e0a126c05300a21b44364836283b3014c02786430c7a0b0202bc04f00a216141f681b28013076432e81d90caa011c6738dab001236bc0738f7a8013093464e8dab00ae36dc004896f056a0a0a02bc27d049a327402b81d9008e339c0258d8f045a171c2e48da91b121224466825d1b2603941744283849a32746d5896f091244d46d4427d8cbe0762126c057008e4814673405780ae0a0c64e405784fa095c12680570676011c673804b1b1e0abc6c9800700ba09746c491e5060e0c941968d9d22f634ca141c27d04ae09340238ce70512076213ec24d03b2011c67382cf193a038c04a828304fa02da167c04719ce012c6c782af1b260a44002805d23790ad622c84571b5e12246d4424d9b4209346c3427d8096363c02b820507de0764026866511d24c7446d424d8096363c0238ce7055e364c12681d9008e339c12b825f193a) (ReplayFast.packedGroup 6 0x1b6c95948c78c6e483245fc719266122f632a92ac91731b648da48798bce418213cc01704f2025c97e817f27f921d606f93cc902f122414146218ec63cc417791910c420e1a3f0d12b1f411f0616b90fc8f2326942bb89bc8f0b03cc09791768c8f1afc361852e89cb04fc09e870e89c716c47114003827a024c068918707021e9c80287a30006055a258c461229510ae01a926080231e1440b80bf002210aa242c139061a0db21d4c4010886105a1a8c035019e1d7a192c14b1f2d0c4637f81290a5d0bee1ad90e506bd0afe36b8bbe85271b5c36d8ae2851311948b3428381ae48f20e9c66d103620ac26493d880f70a6c14c8e6e80f3342c68282971a3901de26990110b0e3fac426942680eb193411e82c504d1015e09a81331d6d010e37082f9066d010609a811c807f005c028903a807b035425a80c2803b0d04909401b8c6618fc14640178752253c00b80432142005c020804322d2235401e87e10746007400b8283007e21cc02b80750692406c452801b0e5901d632a893480af005c370866f058a01da01fc7e11e621d8c1a4872d0dae24e201ec0170082010c323916880370104021801722d219543f086d71799006636d83a127e9005e15f89ad003601d403d82bf09ce005c48e8289007a010c00c89e912e21b6c32484a9064a00fa00cc01712d2015c192801880af0a2432489ba8033006c00b891d051200644b9847510ea21cc407876328121fc493488b91251006648e86d9003601d403d82bf0032139c144803d008612a4258803f08ea21d44078f49281227349b3893e807f15cc272872a803701d403d82bf0032139c00b891d051200f40218995131225944c786db0c9212a425885730e56227c40783251e9250244be93671255005e48e82bf0512015c0208043002e265447b89890db6193c33784d31f4e00fc45088cf1036006c346403f80ae005c47b82bf131219bc14489950c9e247436d871500ea01ec24084e3007a010c03c8257047a0e9416282e919723a1c626848d090a3f4200bc01700ae0afc483866d123a0a2448684c9007e22fc327871508da01d403d848109c601043f888a10af6208440d84930d22096412e8c3f106500fe02b82bf002e241c264866d05122434327807500f61204271891d007e0a4c450881b03a61a3201fc043123a0104724803f1ada0c34756830f07f23b02149c64f0db61cb4395848d05f5074e0208043003717dc99340178526131c03a82bf00ae01e40e982e900f6120427180170196247401e8311058a0d4412e801b19190c46329823d00ea0afc02b807903a60ba433d846d00f61204271891d051200fc0208c4f1aa238d46268311061e3c8c97d887311421a4439689e28527074c15f828911ba0a4c472401b80ae00fc01e801b008232646568cb9061a0a6c14c8cae83a7131c15f81d3123a01d403d848109c6005c02b80cb007e0d443c88ce5061e0c3468983f91a1d1e460e98351057e0a244f1864f123a1b6c38a807500f61204271879105360a7c3e093af11323e9a3e0c91d007e3014626830f07f631923c8c2bf0512278c3278019123a4aec9aa895686a30afc14489e30c9e247436d87150cf601d403d848109c6006400b8057019600f40208043187e392467c8cad091a3e844508899259a473c14f895707d6390a0e9c07500f60afc24084e30032005c02b80cb008213241a88c3f188233e40e983e31c85074e325829b053e074c9d7887086a3005c03a80570196247401f803d00820d446728791050a35741fe83091aa91e461f983fb1aca0a6c6a84351923a0c3c1868351077a3a721a8c03d00820ef41fe828485271324325807500f60afc24084e3123a00fc02080430e2a1b6c149872d0e560bec2468e49061e35b217dc03f007a010464c830f19590a4e264864b0cf611b403a807b057e12042718019002e015c065891d003601e445088991056206c348868d0bee0bec25f8bff084a4ebc3c982930412340217dc4c90c96015c01f801b008201e414d829505324ebc6238c75180a30fc1038351061a315a00cc91d057e0a2400c807500f627b44f289990db6192427384cd0f2225d47d388a110360bec23a4791851200644f6864900ae244c337803d0082010c254857327d2228440d869105860b1447386650f81175632184aa85f7006402b89130082010c2fb82fb0ba625d432f81d3058a239a2a8c6cb11ad0eae1868dd4857f1d4c15f42a384820a8a1b4c66f217d0afe4e080198512006203bc04100864c042ea864725a1006600c89ba80d70bbc896401d80ae23f200cc05711fa00741d5806b06d200643358077058a0afc2b98fb7064b17dc17dc04100864c7a15fc649007a010c2549101098a1a44439876320ea0e748744077803201ac00e83ab06d201dc455876327d241d42b9839d220243a203bc06b003a0c9403b801d05f60eaa00ec3ab00d60da400c86490aa21e4414182bf003a231a15fc01900d60da433583bd0cca192401e804100860a1498382c3095e12ac2b984c5057e4fa23e8c3a104f91e4602b83ab0f220a0c47547c18f8212aa3c8c057003223cc93488a1103601ac2a888bf0cca1924335803d0082010c3c882c30d22131425583bd260d1e461de93048aa3015c47e83ab00d60da400c86490cd6010402182c505061f44450881b0cba4b442e943ab80d6))) (q (q (ReplayFast.packedGroup 6 0xa3e225828e986330dc2d58c309ad3036c3af876f0efe1dec91d84c70151359e37083230da533a6025804719d135966b28d670446085472f4d679aca394c10c8e7c9acb085c11282211cad2a7e54f83a89aaf051c4a74d45844a4cda52fc19b0a51081e1578229040d1e7e5608aed079a297a00ec12f06821e7c00e43b5a18200ca1cdccdd195216dc66c42478736091c1da439b87ae0e6a1d7cb8316162e1c7ef8a8087371b741d787550cb60e4c0af8fd50736351496e4d518df614ba6a2d22107fe4a8c11b85d082e305c40194d338b16437c4e6439b872a0e5c1cd86cb0c7e4cba1cdcff31e860e6a41fcf17258641dc01892d2801b0a6400647cf8b1214dc41f8a2e8d5f335c5a6467b8ca208f438a84730cf61f3c419884511423e443578f7e8f9f1ae43568f948b3316643e78f7e89d3117c2744d1d81a2344a687c4e52009075e2c886770c9e0e8c11f85450e621acc0eb88a09a0b0e8c11f8651259e0e1a1b5c64b10362084247836b0d1933e637086fd2355339e36d8f4c8e7f08fc39f4ce59e963c8417883cb207d0c7e370831e99c319449744cd7a1963f72231c71909a611c434888731f96118c7914017809e005a0dfc1bf03c9334e09d813f028234e265cc0eb08be4902659c467226532be1579062995b03cc8fe4c9d8e2a42d264cd4191e6a1662646c08327cd31d67228ea9061a35a24f8c563035527be4f789f098af07141054c4f99e6379414c8dee989b393c1868eb495730bbc1788ab8948731342c5858f148531365268587148d2c8637786eb0dda2c824f8c9f11441312616282a2988f2d6c2c38b60988303940444c3f80a2014c1ad4a69879a29a2602c053045a02225cbc12905f52cde337866d0cd22a1a574c58b0b1e2ba2578caf10b0e2bb2599cb3709a613345994a69879629a24fbcec70702372a4f8c9f1079e282a4f7c9ef13ed2e365cb8b8c97ff06b49fc80ca97bf2b0c1768afe94272c141768ac693ef284c1e489f693df0f341e589ee8e4f187c35787270aad2e3e36d83a11fd92ce690281aa96030f344664ad38c4222aa4abc47d12ad226e2de889b0e6123464b288d10ea22b9a0b6c30302da0e52550c675270123461eb88d094df3a7475e833f1cc1251e1b386e90e1d23461d787510e7215cc36e87550cb6251c2c08bc326fa3d04183910b07264b4c2098b7908e2290458f8bd517a2194c1b3807709a62ee4468848e876b0f5c1da4a598ea22f52528c75517a128e62c48b8a928f1d444e289468833192c269841880330f2400c4a05940a0e8c5614a2b87462ce24f6c131036d072612281c893d3097490541018ade040408b440388060f2c1e78a5893cb08d4118828493c703d499e443384520d5401f8f5708664a524edc5e7045a03941578907024208324e8c79d06620bdc10344838c96206c2418832939b1b8c2c5873c8bd316442f446318b8210a4318462187421882418c0df0e1e1c2c27288309383189c31193b49377162c4cc87410e86211c877479d85e60cc2007c037026e03743af400d842a29443c180bd001a003c3ce450581ee141408e49b5879a43ea4d6c22f066126662c588b10e86162c4589043133219dc5c249a988b249e228ac5150b4526663aa858b116220f44cc87430cee2eaa4ccc58b116220f445185771fce1d043a186ab0c361cac5d549958b0a26648df8585133216242c3875307ba26543a88ba3171e2e845d28ad50c92400409485770dae1cac5698b4d11320bbc1d082411e9644c41c649a383ba3f4a4cfc227265526662c4858b17150fb604c80b6849f0fb40948f17040a1a14879843505fe03241274995a4e23c4a4c7c2c525e9108607686a50842139a4c4c0b5260e422a4c1c34322e125f632e87230c8a3d9c1298a2b006525e601a8039007600dc6a48c93094635124b4c6db12d125d66698cb30bb63382133c2671141223e4478fbf1f7125ce07482e892e30f6c957496f8c161f6e40487da91e70f3c4794969807200dc1d093ba84cf1f24133496585ea235a46ec29b11b925661a190fe905303748b84439841a083c043803108711bc637884290ce6164c23984ed105212ea00bc01720550e6e00b839a92af005c965494f802e495a48dc017123517d600b85f49297005c9fe4949802e476a4a3c01727d50bfe00b82fe927f005c7e3493b802e4daa49cc01725d524de00b8f2e926b005c979416f802e05ba497c017258d0e6600b839890af005c42b492d802e407a495c017205105ae00b816a9253005c7a94925802e465227cc01709f1248e00b905e9243005c82e491d802e3e3a48cc01717bd244e00b9024921b005c7e24897802e225a484c0171ec9241e00b8f5a8067005c0194089802e0222479c1ef11e5240610a82211cb123f653783cf079a2c0245cc8b9111123de38f938887d7057c1f58fe091e73e947df892291df005c232901c91d704cc08d41e1893a078489448e78902471a472c0e525dd1ca633e872890eb013443a401985de0062471c3a125b120be2c5882e80ef15d403b43138db60c4a399c6510e650b6e16d93168ff319e43fc48878b3a221a470c0f52429237e22193ce91bb034490c48db87d64a9a1f0c3e12031106e32b841a86671b8419943318dc20cc219bc6e1066d0026024800891b31c6486a48d58db24afa0ebc71703ad233e1e09352919b) (ReplayFast.packedGroup 6 0x23f45568b6507922cba556c8fd155912361b98c94856b3ebc7d982b48917122c667848719b1122e245848d1de935663198639057535568f28f1b06b9353e7188df50d16388a6a4cd4901be03747474d499bea03847114d479d063b6c3458ece982704f40988d9a86530ca46968e9519be3aec716813d18251446376873d1fb6144217bd1a3041e0bdc19843099ac235641848d489a871cd43ab4d39a31e1a4268ecd1d1df534de2348f2c9a6b037465046c189360652194c3290d81347625c8d22895311942544cb5877a065227fc40909fd0ca606e83288d9b199414546198d9a186263ac2171ccd2b266918e8d01a6347253dc221200901ee902818c80f329ec564807b00f232d463a4d31860e479268ecdad1d6639d46918d078266003267fc097016d175631c85d48ac7158c2c140a388f6028a675c10521d604aa666cccd1c190ed61c9816d076932d61508e54995724b47b64c9581f64ffa006c34300191d2e343874b26f1304601d8035182130660a38188981f3254655830d1969087e6078c191c66087c73e4c239846388213fc23711c101ee03d807884eb09d413f864499a30f8c0d74ccd9bda1a2c7024cb78c6e42aa656c6332751313e36c88812745116e22d843c8e2723d434383ef27a11c4638886ab0e250a0611f91fe84ef0a0413b4c2f87de0fc46174a1d94a60e8450e4c01806e04dc8024bfb889e112477845db826e04f45fd4295826e04f46aa40c198fe30047128c4f1bf638646798ca30c32379401b81390892176c060425984b20a5416741c586ae07141074335866a34d469c83091a7532869928f89013532166508c851aba0c3471f4ca582524112645cc8b1a790eae69b83ab1bd5328e7118cf309723862650cc8506160c246a34c938b5e16d476c4c8b9bf60c346ed4c898db641d2643c13d2005321671c8d55061e3a7263fc04d0096011c67f4c7b877a0ffa564c4cd15913176108820d1ac9303e60c8c0e9823304465b4c59806e00e401a8c9298af315c7528da3068639aa62bcc571b2e0cfc6c54c5786820d1472c4c4186820d1472e4c3b86820d146ef4c31806e00ec6b64c2f8df20bea615c093017d30a637c878a984737cc3458e2e8d9b03743664c2181be3472600cc011a79307619f8d7c8c3318643664be582622f940db461981c2186260cc223043608846058e3c982702347c193850f520b148fb4c1199a21a2c6664c0f980e302e10891ed1ac9301e10e82251c6d300669b868b1a852fee6a7868b1ab50dc6110830b06e12fe63d981d497e7014c1148088973f32946504335866a0c2c1868dd895e3140483b4ae98b5e16dc7494a5f94be14ba196ccd306590f861f092049413023491849598896105a470c04f18811b063608ceb019e328a3f4c5db150d1e6e02780e301111e2e86992048d9b44548898d0683e3117c0f846c181ae0344645463b8c921b5c9c541f181d607c2097c137025d0dc609c917906e118660698cf28a67186481b808888af015422b8088821f14cc087454398ae3d6419b45338f1a1ea406e93248a5b14b42da85b71e1914b678485b31e0910ae0a2835502550ca606980d9191104be09d812f1b0502fe50480be84d704c409f8d3083e30ca492f41b9809a4f220c4c1030255042e01d83710fca1fa43dd928d1f15004e00981f0803b1c8438e842b003a042c0c485ad0b5e14cc63d8c07030a05ec22d814b0b06150c5fc8c190902140428d8283181e1dec07b879b23f90626085801d085631fc60485b71906116c903410b803a10ac085818918fe16dc9018c82831316b42d7920318f5042e00e810b18ba16bc62c410b803a06e413585af0a66042c0c481810a59042e08587210e3e1b3c6338f6d06160a3a296c5af17f2035c39085330e3a30642968bfb247914b609b8f8684d706e400e8c7f0b6e150464141b9803a10ac28081b918fe16dc641851b182203cc09b913e83731404390871d0b5a16bc2998c7b0a36303c656826b0f320c2c8168c67031206045fc8c190b06035c929401d88561c8438f86cf185e30dc61885a7186606e400e80db01c22fcc610817f030a06241fe8c131802309c7b68c2311c20c2c3c58797051e140428d886f18150a3e5748af08373116c09681b90a5a302a0dcc12f240e300200ecc37003a302c28d8b9e803b1b0422d8c2f003a06e422992a5187506e6024828f180206140bd854317e6304c280916f01ee06e2147c049006e1d7c3cb85430a0221ba00ec6c1029a052c6118c01009230bc38f863b0c6a1c743ab801d0d520a3c13590ff12b2140419d8f73183d0a3e01b830d06163074613818903022fcc60985cd051e30aa00ec3f707f630a400e8c268d83116c38f871d0a9605346118221044a30843608c3a8b9f051c2a445338b5e16a463e442b9af61b1c36687210e3e10ac5c68533028e173c2a54c1ba34e2d1a5fdc4810b0510ae2e78d7b0e3e1c7461b8c7f18f216d406f804d088a321421583fd18ba04f43608c87044a401401b8035181206145fd46c18d461d5a215cc7f18a210ac8368c5c885731e4222804d01be1c8438e8221027a160c24086c1181205ec0c28c1b08562fea360c13d0442037c9c645cf9af611a423086c10c6a173a6bdc6cd0d8e14a45cf8c3718fe16dc6414b0d961a2e6a00ec30b003935d65b08589168d29b61e583cd14d9)) (q (ReplayFast.packedGroup 6 0x2dc00683f5035612347c640b78d32176a006c161032203fc8a8816f09c6063c6d387550c3243f41ff83c707b6069c05b8333092213ec8d18323001a195405d91a30dc245442c287210e021b4c2b285670cce0262006cd0526ba3adc73b8d271b623a4402b800c8acf1d0c45587630ace368483c8ac9098e28ac5134567a15a285451144fb8662468436889570add12462c28bd717c622bc410849108fe11f49fd44918dc21c842b786d1066219545eb80a501321a4c9d38413147e2f4c8cd8b770ca611b426384908133191404c91c2816f138c2c28da70ec202dc27d829313fa02ec56644fb8c6e18f435485f708d602ec5f188ab1e6227d45278adf234a21fc3578b02816f15bc08086c3010a020c03e908d016e00a40f2856681ff05bc0b08191031e196417180b101fe052427d86d5123113ee31e928f0c2a4f0a07fc161032202b4171816f031e0ffc1ed84fb0c7a4a3c8ab80bb0e421c0407f81db118d13ee32c856f123213f427d928503b600ca414cdaf1dc216d470845db85ce36aa0b7c16103221c842ed816f0d391b569428327020105be0c882e30cb247d42338459010e32e46eb84c5031e1d5434b83f5123211ac8ab892f22d63e341be802d23d60cec0b786bf0daa16140d585ed017220f44c18d0526ba373c7138db110523a424c1c98307d2421c2dc8abb178e14dc5d84abba01619c445788ab10561d8c2608fa716d1260e2bd8b7116d2462c5b6483d97ae2edc5c4918b1791176e0b081910e421a748ef83c7032247d42338459010e32e46eb84c5031e1d5432c82e30d2e24642359157125e045c7c68abb005a05bc924858503521afc87e83db0bda082441e8d0526ba373c75b8e271b6239dc2ed8982907b2c843a0883d15a6339a497d08f125d2aee1e3818f022e00b40b792490b0a1afc87e83db0bda2f5c5f188af1056414c5e9919b097621fc479cbb7163a23cc5e44a1587462cd24fecabb1e9a3f644fe865114292a1e39e900b0cee19e45434af386ee0dd40444adfa20e2f22566cb4d07422b7a41ec293159a20f48058af2959b22ac3b18fa71595293e56b8aeb159a2bd4263918a93eb27d45088cd7149d36be7738ee30b6e384a5f1c741107a1bb45f14abb8af627f455d83a5142927f61d083a313f936a637191930e19138e2718da89b4f369c6d74da39b4636da6c2ce151dd216cc7764d05977214dc5ea4c139e621d8c68240579826015c6c24db79da638242d68ed89b5f3b4c70485b71d9936a66d48daf0b5a16bc7804da99c4e38b42d58e2089c736dc2714da39b52368a6ecc4dd09b602226ebc085226d1a7634b869c9b4f369c2d985b51d95375612280329b5f3c1c2db8f0a89c736bc2718e289b6f16942d485a71c3d36be2d985b51e0530ae0688c2a9b571a7c1f6469d8d3a03ac1f649999332211c2ae4da98b4a16a47034da79c0e16c47024da39c1616cc76a4d8f8d2e363a25fc4c7097d36865198a8b19c22d0a6cec01517a12d9e2d785b51dd92abe557902f16cd30be2d0936702521a0c617489d8dc622725d4c6fb23a12df65be84c71751365e32e92d29b272efc2ba8b74892f125c6c7c69d0c892236446935e9b1b194411f8768997732ec6f980d9194d32ee06e80d71975362e2329278895311842544d898db22b9246fd25111bd226e80d90988e63193c2bd84c711351c9e39887270e5d35f62bb8d7c9b0f1c5c37590712015360e34080c7218d2a365a28b1324ca2a326becfcd0e5e22647f58f21110935ee841884c956b0bc41778ab49adb3ccc4da4ce7966a2afc6738b4c9ac3162c2bb85b89ab715dc5de447b88f6032a6a1c4b7096633c203cc3fb00f1342e79e939c994b3eec23f80ca993720442174079999e326c03c86890e6e1d5c2c183f3030240ca64dc0790d121cdc3ab83f30dee326c28c81470e9e18cc31e8f972381326e34480790e6e1d5c2d0868900f21cdc3ab86f707e61d3c279874a98bb03dc8fe4c2385fe0d7a48dc59d12350bde85382f6865b04dc1964ab98e324d12509cab91425141609f8504931f19344c747c1877a1f02608c64908e90d460238350890b08742424aad813e2ab25fdc45317f5301e1108c0684d704dc1354c0b84264a4a3dac477273d1d1e2cf88da867b1aec19e473580721ed22fac6fb0be90e6632183988a3b352c12e8c9a80f30fe403c451783664b8c0818032843f2a6c2bb8a92831b48140e24079877e01e4344818d043e145c3ab87470f1506361df86890a3901e603c83bf031a1a241f9873511ef0ee47c64735835e14762d08756843f01e410f45178eae1bdc2d083f30e9d0a5637b935a843f0fcc0e2418d80f206320e2c1ab0a3206c203cc079013a067c0e286f721a613cc06541c58d12342a0e0c34117c901e60bc816107e601e20becc0b043d01e603c80c18a2e14740d94079a072333c30c868900f21b146a187351f56168486988f50e9e18cc31e93290a964a94043844108c2317410684a702fa31fc81a8c11052a308a03cd039199e1a240ad817d02be0ee4685871f0b42434c9a888f503661d3c0918513194a457c47b854b254a4c240e081c50882317460880c100f20efc81a40c198fe18640608295852a4012685c3bf0ead333e344933496cb1e9c992433f86820cfc6c64b2f88a6181a2edc0d101ba342a14ac5db05292ab61598f6891fb) (ReplayFast.packedGroup 6 0x2c5609491051f5504ee58a8d3b0276381a590c04b008e33ea58ac13f026e357a57bcc1d1afd2bd65cf8c9095bf33b470082a11bc113de9bc808109e613da569c5ad0b563812566cb09098e2c4239bce210e6e3812564c68104860b641454abf847e1c6c9894abb8b1a1334a1349478a6e251a55ac5f927d23ed46084703899a1f3a30fcecf0b6e382a168cf4905a2222c30f8702955b46dc7a44aab8b721c2c26285f717292a3e2398d3293eb2d344fa911c913702e482b41eb879a226c0f54a7196c6294c5e68aab165a31245f748d989da161c46c4a658db2251a42dc6e30dae216a26cc44509b113ee5e884fb148105d61eb817485171994257828a887700c421d4a4f8dae4fa2515c6511e310af634282bc944f0b849774a15977e005458b49fd8c9a0b1411e826c93eb456457d49a98b82361a4c1ca71155d06260d98189036125d636b870a92df05148c249498dae2d42497cab7002a2bda480cbd3002a2c72479d19b1755229e00a8b0a911b2a3c545801514cd21fe1778c4e90ef458c5d1483d962a2ed2316d30d03ce0d2a23fc62d0ab9076623f847d03b200ca0bac17523ba25220e9c64b03a518b638d862c8bbb17e431d45038c921b5c335907523aa228444f885d101e17e42ee85030e1520a636d8c9c8f1f1b5c8e490f68f0b13b48d6476987ae0ec23a1c3cd1ada21da349c9b51e661a4a069c0d31a0d1ca661f8c228a8708ac2a1837c8e0309ac0978d3e81f303e45e946d5806e00d464b46cf970e14dc5bf4497892e2db216ac08505a913a635384e88d8f2d4429b8b488d5f356c5e7467d966a15ec5a9461995b614dc57146178436088448091e51c710566002800702b117c622f908c8bdf18dc31e86a88bb70bcc7b644fd9d06345c14c8e64895f127c00e84a4894f32b494744978a6e2dd2248c04d008e33c2156c7210ac20ab4322427581d209d41f6443d836206b41ed8c9488132ad45ef4391991a0ffa1b8c69f07fd0d7e36d82ef0ed10ca626f84e285ab01f4273400d8e72003204ac135028235fa006c6d509c600341fb83fd0651003604a800d031e32541ed83ff06e63e3202bc0571a4d02ce61980b318f9025600681910daa138c07582d5012a2ffa16ac00d0daa06b20cec0df22e102ce2db8c8081571b1c367835e80af348c2db8cf6801b003416a805709021b546d184e3033a02ac1c88e2d1e1604fc05981770e02065c7c192871a5902ce0ca819901660dc21c8cbad1486057c1d181c7a366311a055c4e3038e05dc38087291b4612042ed825f171a38b4785813f0155071e2718195016612740e384a7171a32cc6bc8ef900123c2c6da844d0922450c1fe93e0838f138c0ca80b31b460fd41fb8b8d1966185c204419d833a1b542718da305aa00345c686192312097c3948e930b6637d20cec6d509c6015c059819d038e0dc63ab91df09b605145798188838f1b542718057016632cc0068b8d033a0b540bb81b30eae057c0e384e3093a120434b84db092e2ab41b8843d0bde1afc991437189fa17c42574329a3be1d5a0cec6d509c6015c24e80b3012e05dc6d1848105aa00341fa83f703322e34659819d08b210dc21e9165006219f40e38497072243f412a41c7990616cc61b419d833a13f46a08dff1bea38c43848370833b16a42d984fc80af057c36a82d509c6071c35787011b46003402b819d032e26a4253832904be485c2edce951d2216b46f94329948638b47858db51dfe035c2838a4714320f2c5f240578daa0b5427181c70d5e1c040ca8da3001a015c0cc8c950652097c2ed87298d4e1d5a2edc3ff1d2a0dcc2ed4329948638b47858d2d01ae04fc0469201036d015e38081b307ea0fdc02b832904be2e3474a470199be336c2d68ca6865332ec5218e2d1d763a54194888c8d5f003481a4619995216cc66e42d585aa1d5a055d289015512be89385b3198d124674a8e2d1e2235e46da80dd044603cc45344099d2a3aec1b88d7885ab003430c82e30cb20b5405a8aa9032a32dc124824501fa12bc019907708121ed216ac2e3001a1abc36a8491206a32e416a4491832a03f424842d58d420b8c344825702ee2e347888e951c5a3c2c77c8d79044604fc06e845500760b547b787d5000e1e3c08646d5801a168a357c15f001a477c0d08da30d4240d4171868904ae43342ed86171d763c4474a8e2d1e164d7c110845512dd176e5d685db051e0e846234693879a3cda30cc5a309c5185e75d8f110e123c2a2edd1b3175a0e8414745a59f062cc490544a7894e3612210c42109bd003639c800d0ead15be36d8ae68acf20a46d785b10b66383a2b2c6e1235514b62968e251c5e16c471544fd9aee36cc77b87851df902fe06880be89f70b1454e44a7894e16b42d28e12894f3b9c2d48e10892306548b58284891b00d44ba89a686474d745eb41c781d633fa0b7ca990a6e2a42006c16b001904068e18255038e0cc207fc3a100d5003600684790cae05bc9a584a7095a02cc07f81611e76063c27e81150c2e24da07fc16f09c6161400684790cae4d2c6d391610eaa1d840b0893b1e76063c36186c91f1a040490281ab14ca0f1c3948b210e8222b44078323052602dc07f4323971223cc54d416f801a05840c8849d1e761b0c350932281ff45745068a3d128e280205bc3a3074a2afa006c1610322063c39080ff22a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc423855880e327143a98070835b231400f407194f2007a037c99b00de0ae447d406f879a15744a64025879a15744af4021a0163f9c4c3401f936e108c39281ad00de01b40228021003e008c012807100e609343ab90370a66167c2d08885116e26344e987cf1391221603780730a9222142b985770a5a17e44e748858dae4fa44518765110a271c55a897e910b14dc55d8b41130d093621181ad11fe0ae43a9858500de0154027805100e606ac0a8816102be168c442824d0a960c42442c6d700aa008c5d489c1122e22142bb8904922f0154029804f12c6245c4a289e113360f2467e8e69096a39aa482c9551266499448248859e4e433c48f8955110a24ca15cc053009e0ae248fc9171f7a241247fc3db07ae1d4c3234423936e108c4de465f82c2316a211c7550845164e4ec8955079a2412211c7510b2626c40128073077e108c39c9023256215cc2fb865f02a227144d2896d0cd611c4699465fa7be197c1ef83db138a247c49888d511fd197e4b293df07b6191e66f89c48b2706b43a883bf00de015402880730b0249d4330854b2122191ca0085a28abb0f5c0af93de835b06b41f192e2835b013c028897b19b611cc2ae8593035a27122aec9a100de01cc2a5865e835b3ee427688ab1f9615740a881ac99bf254400a893099b74c544d24cd3936e14dc4d04a8f8cee2a3a62dc3db27bd2a7e3368fc2925b16247c844b7896e4c6246cc191281a065245cc3b91919217e7518e9d0b5e37da3b3c5370b0e13b45328c5b117104d62d78134892b125439746f38dc224b436944c98aee2362154d19120de29920dac2f10792090433790310bf23f7c0f781510de6217c08c8767055206d2167c66d08da1324260429f8c9e19dc38a857b0b223e9c4508899104220ac7908f4520ae3f9c39e82cf053e1acc9d748658b961b4a3e7c57708e621947f5884d1086203c41b859309da1b5c37385370f9e3d2428685bb0e1e037c2658131275527e64fc83a3156d221617886ef0d2517262c58845115e17242ab4859908a22bc442450f8a1e1cb233ac67510b1292e07d812b2542292a086ca9f02191e963d2915a96bf0c843694aef868604c488b443b88ba30742f3843a9497144c195446788ce3012515d12f01511ed695085130da512ae11c890686173ae41858d76883f16dc75c43998b5e16b4758416782ce0ecc0af917c82cf3fbc1d980b50cca28ac1cc8f4f27ca0b840b38033083e12ac52586c31eba1ed2525c41f0cca10842554a2b8606058c835434581ee0d1408d46b1811a00d43584a0585364e1a4e8c22913a11cce3998a05074a0e8450d473396be292c1cf8aee8d7b1c5451542698ca232ec95e82688cbf014482c42818ce61704239871b0ca208fc1408abf0d7a22642a7873286270ef43e082d70486197c1b2828703960c4a61cc0d101be13024b8c91b2722221c3628c3892af13d44ab8fba91d71d445bc483b96da20ec4758b750a6e163c1df833b0dda3fe445892b10e722dbc2b9819c90772db45838b75107623ae3aa8b72907714dc00a86ed0b1e3fe4456880f14ca2cd44b28aca8fc71a0c4b843418aee3ef2138d2a919ca467a0cec8470eca20ec8fd85bb0b7206747fd41338c923a5a009c341026609c415087e30f2e1dd400988ea93a3468c4e84cc78db61fc41d290f88f0f1e1c9ce4cbb8ca21cb2653c6ed0fde16542768f1e994719b44344c9d84923752008c0d5096a004264bc6d7239502de05b8a170742280257dd395035d10f60bd843c8fc31f8457d4c3f877a32b25d1c6e921d92c4e50a8b4a951730fc5e6409d813a4a02514cb11174607bc54548598b82090442c48978ca2193c51447f58fea263a200c401085d1ede36b8bd482a71a040a9447d805600c423e8896890b1edc2424171872605c256bcb1305822b5a61fcb191b3a2d3a611c29327d1176e1b985da975b30fc6114b2b8b0a2eb21afc3a106bd07ae33c81ea897f11b425f44e981da13a216cc2d91b0527063718b2a8e971b5c6c446b1808e35a219ec6b10679118e32584628c4b18949bf45178a2e06c2312c62513811d263a4874a83af15ec0eb473f8ca21cfa4f1c21d13c529e6036807309cd24ae07684651255260e0a68016918b01cc03684e084ef23144c18a78813309dc04c44d981aa1362648c5410019268e1b986550dc21e74936835b0dfa268a646c3730f39082e04486130415320637f85650a3e3df226cc4b509b12ad636b8ab48d37012c0238ce91a0216dc68146958d2a1a6a533c2a114cd31f62928c9498eb24045a94a5784420b4c813836c855719041148a570556070c67c8208989f37e41a18de2810f0214043837c80f301e42a04c498b9a0a120b8c1710769311e94182d298671b4427c8c330a612cae3748b2a98471bfc6114a7394d229d2446c88d14e531061128c749867070c9a64c1d8bce4dc219fcc41067e366a5f2c6e30dde2f92595c6e516552ffe2e685d495a71bfc17d461f88aa1134761426ba23e2b4c30f412f84d604ba5f2c6eb16512f8e9d88528896f347425984b71a3d2eb66a18ca28e03039c7ae41358b5637c2097c12f0e0204d4697432d865a334c5d64bdf867211ec255808120b52ec6107820d005201fc0654095827e025258ac6ff162911ee23d84aa975b37f409c813d1a7d2e7e74982231e1d2d2601b803b1add) (q (ReplayFast.packedGroup 6 0x1b641778015160e1b8c32d86dd10764ac41df86ff02121d5439c858b16e615cc9df8625115622c42758fcb1e621d941ed812906260f3453e824f16d208cc85994188627162c189855b02a206ac5b480b9099a20b2189c62f0aaa402215fcb75002a2c1c56a883a855315d423884d306d509f650680151479058e094931a8213059c1dc825102c62d2c13e8bc305522c5c3a98bbd177e059c03c83dd07f204242d08b1484a30efc0b3c251178212545e183b3162e1d4c5de816316962efc15f8167146e0e8c65d88a110362e043248a9f062630420b3cbbf092a2f0c3a98bbd04a22f040b38109074e2e0455a8bba876712545e182511782058c1548753177e0afc5de85dd0c92058c5a582f1079219bc28783a3146e0ecc0b38b6f27d2134c450881b0d1a18b62fb90cc892b09440b1827d1695094639c82510c762ef2128c62d17862efc12888c5277d094624a862d178616045b784d30cd615cc457825106d50c4e18982c5152518ee3aa84948c5b1d4424a45dd8bba2a4a24ac163169609f45e18583178215cc3a98bbf057e2ef49f483b31142228c51b87c90eca0e8c45d8a93092a01d44fe8b170396029464688c28bbb428c084416382c6174e4b2824684a311b45c04163a56e2f041d68fff152628dc11e8651177e0afc3838bbd0cde0b144b28add074a1fc431d82690bba22842fb86030c02072c5dd87c910364b5c34880db0c5a2c5c80393991f461bf431c825304a2058c2f685d3080a00ca316c7f111323c8444f87df1ffe2a4c37482ed06ce3f746638bc3032618b2383cbc1146e1c1c4b28adc8e0f3ffc54987f111323c848008b171fba1d4c5e1410982121d4c383410997761d44084875317821b5c5d78bbd10962e02383c707177a04242c28b81118e17dc3c9930d20ee408c5e086d71f3a29fc5b7865d21b2174c0b391e4918f2e045de8109175e1b9c3a88bc112ea46e460848b58b1e3d24881900a876742ec1de90211782192445a80b5076615cc395827d11462f0c3b2839911872f04549824106fe192456e82a906be2c5c1ed815117022bec55d85a1175d0ece8108bc121762a4c12083bd0c9202d41cc88c315b9059e3929035016a059c85d83bd16962a4c1d982410ae61924461d3b706bd22ee5df82bf0c921cac451876521462e0455d8bae916b1b6c1d9c39915b90c4e2fb85f922b22eea154cb4b055209f45e142a997822b7415483131526439c80d88a524d21d4c5de43138db62efc37483670c42222c38790a302110aa656e86db07922a4c8518bbf175e04245c0858d1f3a0aa45b78651252d09f61bf827d07b62c4a13ecbc107662a4c45a831304f922d65e083b31526338451b8a150e760e741d08add06e60ffc1718756876728545e083b307460e8451b8add06e61f021d9ca1517820c4c1d988b50dd62eea189cbc10ca20c4c51b48b597820afca1888c523a90ecea1886fd040a093c9d98baf15ba1b6c4334313917622647908f4b113e1f745e088c315ba0ecc5a588b506262a4a462c59117010ece51a83b315263fc47ee8b16918722ec44c92c9169633943e98b16917722ec1cc8add02ce2d2c1778b810b2207ac85d8a9291772f0481a90f116dd0eae36c86e325b5036606c80d701ba303a06cc3ab01b22bd245bc1470b2522ce33c8a768de70e7c3a1438785e20e1a168c5770dae0b4200fc01f0de5093e00f824e82cf007c0b34885803e25c242bc01f12ad211e00f8c9c88fb007c23e4171803e05c23fcc01f12551fde00f8c908417007c10547cf803e30ca006c01f00191e4600f8dd88d6f007c579467f803e4b5232fc01f19550ed600f83b48c8f007c9e345b1803e25f22c9c01f11dd09e600f82788abb007c9e14559803e246a299c01f129514c600f93fa85ff007c17f452b803e419227cc01f118d139e00f893e895f007c49d441f803e24da1ccc01f10ad05ae00f816a871f007c4944389803e24921a0c01f1f910ae600f84f8849b007c491423b803e24720dcc01f123106b600f89128343007c4864135803e3dd2019c01f0065022600f8088812b16cc2d88cf280e712bc1b084e280e32ba4745406f80de30ec627406f95ee3602036cae91d1d01561cc841f1d69014e0298ee90b6e3b92029c5ad255501467718b671c25013e6fa81351bdd01168e2922a804b19fc32240238cd634e2010c1b90f59007e0108071003e13146698023008a1bb42c789a509da00942b98791077e1ce2022c021134100966bd85b8804701c439d855d0cbe191c4db402180aa014401093110a55008600f806d00e6139c3aa81ad004205442c280710e76008c0b081a1008a01bc0af8981129a00942bb824c808b01c433b8021035a1d5401181510b0a1cec0d082b902be01142c9847312a20f342bb8d33121501160388fe711563f2c798802506822552012c2b900e20e24012838f1e6e08ec55488c2804b014c17586b70a624314482402382a21614038899702c206840af89d70572257c2398911004a1fe44cc4021809e01440d5859d0aba0f7c1ed801f00da01cc27387550d1201540118ba9078e161403884c500a6011402883f707ea32cc0108d6517ca22bc458885d0eca14cc2ac88bb13aa264c4ee890b127a15dc6b0847319ae2a842de8095105a1124887455999be01c2299c94112be00544f544239e8e1cf2126d01b1166) (ReplayFast.packedGroup 6 0x9ce13984f9081d0eae1c7838998ca16dc612436b98a6491c639434f8a36318c026806505fe1124928434781be03746328c4b0452164a18bcbf1042e089410e8c4518e630f41ab835910c90c4e1fe8c4a8617451c60b42ff8b861704280851b18c61124217412d82521502032c5c50b8201946128137027a04c46018c53181a04b419d83551f1a31143d882fe825b30940988c0d026e300c09e8c53027e31a40968bf114950bfe2e28307064e075461e40a38baa028a17ac0752332263a167c5910af6108c3558f9c858f11b4336864b058e3c8c9c38827059d0966236866d0c962084415881b1066124c82b8259153d058e67c91591e2e058c206924482e305b40b842df953e21c4164c71908e6328a04ac0951a4216d467a40238b16134c01142bd8cd60bd2146c6d70a6e16347ce42878aee1c9a121c6bf24d5010e12181e30486428433182430786010c0c283c5050a0454089828d108e107411d4245848a4be2021c243078a010c0f1832e8087090c0f18042815b00ac01380ad0711010e12183c5066e1b44021866307fa0dec142828722ae02c442390cd0c8e12ac2084243a56e03be0778193a5620422077c75103262d5488582df17aa03bc33189c3137e0f142ba8243153a19bc12082a910a228e416342438aea134c238864b04860b5c87080a50926207c40e8823101e209443d83df1fc62e2c5e5866d0b12130405c82bc858f19bc26984630b7216f416482c70a7a14ec80242fd8d6a155a0c9c19301de19ac08482df05eb11c42ba82a90b910b7e81080fe83271cec0c942bf9dca2d9c70a42b586163b52123c9e5050a089c1ad405580aa37f46fd85ab1bfd08ce37f856481df1d543a880ee8413131c33b842281df064c0778209261e2fac2c38be0841347cc2c080ef21ea15040c98573256e2a2c1ed8bcd078a137c08485a31daa3c0c7748b7d16660e0415a40ef832647cc2b992b715160f6c2c0824702a205740ad817f01de1f0463d82330b0a0824084423382521ff2077c15b02ba04a437f82bf272e067c0778232857f0f6c33183fd0f9d08ce37f871d0dba1b4a077c4df078a198c36286d105fa0bfc1a783fd187e32dc07785f50d6e08cc827831084134adc54583db179a1b7c3e0868f18f61b4417e82df041224e41888b6b0a6a156c7f5884d0b722df415aca8f1709091e0c991f30ae64adc545812907b616040d781ab0b0a02e40848bd101fe2e1433b8f9310b1064e1e2857f1f0a1fda07fc0ff16f2064c5b6824d0ea22dd45bb83e3074e2da45b88ab50ae649bc81a419381fe2de45b4819316ee093428085410d12137c266858d16ea125c36b8f030266167c084419391d603fe5ba80ff14fa064c1ea8b35002a2c1c1ec824727661bf45b88ad516da0dcc371824d0f8220ec5118b770746140a123c19316ea03fc53e83d5166a00545838ad516da09341028b710bf2223c5b4419396ea2b2c36c86e301fe29f4126866b03260424123850f16e217042fc8fff166a2da456884730b2e22bca148da914460d943e04247849a19ac5b6883b277a16545bb88ab0c921d8c8f79269073a3ff459a419381fe29f45ba824d201a058459a801516d22c1c4428b6d10763ee45bb88ab0c924e6a07fcb75048e2ddc07f85f7032643345118ce112ca2cd20c9c0ff049a091c5bb86d70c02180c37186490bee0bd43358acb06260eac3e891f114462cd445788ad07a6206c3ee87df160e2e8c1768367068e079c0c99175264e1afc92185f2832709340e5831703262da416484cf0d21091e15a8247057d0ad607f85f7049a2dd432d86dd05ea0f0c2b982bf26fa4f6c24b8c9916d103fe07f836b160e0ad459a83cd049a2dd48f888af1036263c3e98a2286d70ad459a801516e90ad64b280ff849a2b2c07f8b0711aa2dd207fcb75049a2b2c18982b5166a0dac51182f50dc603fc15f8b7686d71fd48d242b5849a0f4c511864d058a0ad43718b7486270f3c1e68313160d0bd65b882f5166a0dac66b9001160d0dae5b8824d0bf22dd217ac24d05ea2ddc324866b079a1f4439f8acb144618b412682f516ee2dc41e6866b0e7e288c32487d11596335c3e98b0685eb2dc41268b750bf2335c58382f526fa2cd217ac37f057d09365b9875516ee2dd436b824d16e21b945b9875316f219c417a8b6d092e163c45a900b0bfa17fc45688ab1162203c3b1876506d615cc3fb839d077a32ec511436b8dae259c4b584230b76037c68742f5849a2dc43388b770dae1b9417a8109206a162c4e690cf1e4e22ac0a887630e4e3dfc5118f4f166a0ecc53042f5849a16740ba8b35002a2c1c0b08886849b2dcc1268b75092a2de437182f51596143c53e85dd2002218c59a874307420daa2eecb750a1e2c1c00a8b3502be0f5c1d683b522fa10d45d4450f849e2c1c00a8fff166912561d382f585ea2dd441d8b7716da1b9c56586d9092e281c0848495144603fc58380151ea22cd207fc3d311da2cd407f8a7c892b1b6432883a50fe2219c44f8679101e29f47a48a650bee4564583424d96e609341b5c75516ed09365ba836b049a0bd63a98b78849b0ecc59a86fb0dc20bd412690688767005456a8b0686d72dd43a98b7906d61b845ce8b35002a2c1c37e88bc86d72db4370810906d62de437a88bc86d72dd436b8a068627400459a42bf966a0afc59a8acb16ea))) (q (q (ReplayFast.packedGroup 6 0x201c3dd87c30efe1ea4612800f0882019c031844d0896113c2218c6918ca31cc631803b18964c94601803f01ce03ac5fe8bf5273a0a4414c8c45249a00c460e403f800230342e285c1029615746028c5325e2311201dc00f089e31cc22586a518c9003e61288070f2e0004606800f18d200fc601814b00c2037406f83470076312c6328c45182e1fe45778c5280c330943dd87a9000227b4606403f90021e540008c0d00ca453a01ec22104460daa007cc2510021e540008c0d001e300c07992b88077035c0bb8bf4801f00ec4038801184a003c60b8c2502f616cc636400f8f2e0004606804900ca17142e18c5d01ee1414280850702361d646378c630676022c049808f17fa2fd407180cb0352317c1a28c45055e3dcc6258c7301ba088c03440018002318401d85c50b86309401e8c03001e31bc0d2819b17fa305c02380d1012603d43ac8b64801f003c61285af0b5a319463484650b9d003e01e8c03184a0004630812d0b8617042808127024600fc63785af0b5a319463491e918c601342218401102620443dd841509020a249528c4b18e6088c007403f807a300c0008c6100ca066c2918c1718c603d4086403d984a0004630812d17e2170407d8c950a0200f46378519034a069c0cd8c7d0a3e148c6348bfd18be305c631844d01a2024c20088030f06486446e922f0522312c6228f8d0656274201ec12d192a14040a180fb184a0004630803b00ca2fc42e085af0b5a16a46328c6918da11948f492a10a26318c1958f8d254a061402684430802314c6b38bf51022018460380d70ebd000601e8c6900020e2201ec00118ca04b4612803d182e02f46018c950a3203a201ec00118ca00fc625812d0b86066c08181991832065c63791e918be14045fe8c63053648443c4803c817b00dc6128461028e00fc625800118ca038403280bd000a024c0478bfd17ea1e6c1089005088a12c463140bd984a000463280bd17fa0694074c5af18dd02f60008c65007e312c03285af140a31bc0d38c5e8003000463481471f2d000622f80e9000200dc01a8c0317ea050c0758088800300046398455007e312c1118c2503ee02f2000cc25007e312c0968bf101da000462281c318c607d40fb821b03a907de02680dd025a01942e185c11f161d7c3d68811085e140464a9325180507d601c81d58b9a30f20e1c4050bc6171c0e14001842a0002076c0ed1849070e92785e7038649f432240e9807e312c612807f010608440748c7308ce311400080ed888e02f66318405228a02f2074c21101ba019422a8001188a08ac6298317102a48b2000c0dd00ca00045fe81a5017b16b46374001809617142e0829903e61dd43df875f0f06000405e403f984a03a401f8c53025a07d464a8c0301da31a445b8c19042208bc60b81d5187903b607680e883eb03a401f8c5308be018463480ed8b6631b424d84e880c303b40a388b7071e2fcc108822f18e631140308c3c807f08d401f40e9984a319407485b718d107c683b8c6281d330941fe8c5318ca051c23081f118e608dc13f834117fa03a45fa85470b86140428c851b18de318c5048789242107c60a380df025a01942e285c3044a114c0f88c3d045e022447080e917fa2fd4023803522de02341a7875901e204aa0f8c225025a00e41a78c19192a305c60181d58ffe0752030c0390b820bfc1a78061103104b60968c6904e6311410b814503e2086410a8c730756312a0f8c213180600dc0fb8c61042e09cc622804b025a31a419d80650b8a17040fa87c303e208c41588c4b007e319422883b30ed900fe22f80ed007d0ac610b81f104620cec2e285c104e631140fa87750f4e084c601803703ee3184025812d18d2019494e8c6508be00fc61280eb26662fd20f8c33b0b8a17041398c4503ea1ef43d981f718c2085c0a2812d18d230f460582570562114422a8c6518e60e3c11c8c4b03e209745fa42b1867617142e08273188a07d43de87b3187a302c10b82130f8a20243e18c03006e07dc6308145009601943b680cd0c8e31cc30282cd0625084e10b8273188a0cec2e285c101f63e348b58307187a084c89e41f7842e09cc62281f7180603ec1e1821322d630f20fbc12d18d2113410b835318be09cc622833b00ca17142e082b1101a20043e1879503ee0a845fe81970615085e1398c45025a31a419d85c50b82314c10b81f50f7a1eec1e2836f18c10f166298273188a085c19d85c50b8207d43de87b3078a300c0ea8c3d025a31a43e28809062e173463941d58b8a0c340ea43c5825a31a4629833b0b8a17041398c45042e07d43e28809062e31cc1e18c611f1a17343ce43c3867617142e08273188a07d43de87bb025a31a41b7c5c306af113420b43178b821c2411284550c0d09ce1aa8c53025a31a419d80650b8209cc6398709044a115430388090fda0dba158c5c3082d09ce094827306aa314c1ac835706762fc42e282b10da615942e58f8d187a300c186848503a90ac61ac835717e21b0c18b82b118c6117443c4317862e31941d9c0df18490c5e066812108cd0ac60968c69088e0134139835518a601942e282b118c217343ce8c3d1f1a00e4601876b061a2fe2158c12d18d2111c02680650b8600ec0348801082d09ce1aa8c5306ae04b46348bf1062e08741108107187a312c0de82b1025209cc44a81430755) (ReplayFast.packedGroup 6 0x1d54021871d021203fc2ba847115aa2ecc8398671223203a45e24213a562042410981f103ee03fa109c1650086174c3aa912283ef0af402141c3914e2cea0b3ca9f060a11d2062ca6914e60f3c57e404380861d44520816511a2070c3a883bf02ce134c95887390ae6192c34480c509022d544e189bf15ce094438d823f05de0e7c238800103ee14f451c84df17161cdc33682c923fe21340aa82c683ef2d5451c871b09a616e442882591715059e3a88a50818b1d543a88bd10ea223445aa81c30ea20eec958816700861d540628a41047e2e2c2c4866d042a46ec23140c582ca23440e187510776134c10985db2562010c0fb8bcb09021b8432d8167042e4f6c30785f70df611c439c85730c961c741b2837b07ea0ff40d092a504322a743429183018a0ae4369831b003e0bac17c9169086a17d4209852f163e079c24781190dd2207c3ef834a843311c438c84d30c9619bc120868d055221cc4488f230d5a1acc3864213838605943a892b10426094410bc0771771084e46887512562085c1098b54842f0eec0b3421382ca23440e187512562010c0fb871d0426265411984eb1f36211492a82a88427010c3a8816511a2070c3aa865b256207dc5e58a41047e0eec39c8185022a1b8424093db0c22183c0448213042a137c16d4215953a13ec337846284271d4451c41f78c9617042fc866908322d54520810910e61c6c11f907c83e72d3c570839f1475070e0f880fe82cb07cc0b281f30ea2070a0f9c1f3021107d655c88af201507ce1df81f303d307a407f41f38eaa2f3415e8a5883e30efc0f4c5810e7107862a08d051b8d076600a8a0e83af07647dd41d5857214a20e8caff0b162c120e1c57f077e1fda0ddc1d7053d06a626287710b5e16ac69f41a7915e20ac0dd41a186f60de4044419d8456089c1984199846a26b20b1d0cd0c8e42820a3c89f115a4212098c68905a904b67208e3b061e3a8208fc15f032104760bd800c8203052498540f3a69e381a068cecb0e123b42009c01302f60fdc0e2854080271a7c3a9869907ee0ff41fd8755029606b423482e50b260b9c4a782dd05c6150430981c51f0a05440bb930b02ba057c254830715aa27440809035091a004c00e84b700a219145c5888d161a23f42358d33079e0f34068401398fe40d429a858516f601bc0098acd01e6131c07f40f397162a340798b0e823731d45eb405180a20afc2d385a91c1d009638f8024821b195c23d40139dc6348c7598e75002636b2037c06f18ae16d4020405380a6384497b8e14812b02545cc8587172102562c6858917b1015e04a80568127024c09f938681fb227c40788a30b0e1b9c29b8a65033903de1e582f10dde09c2079d00b11621d942dd85b90dd6216c36b88ad1156203c3b190ad106103b613e8a1681d709dc55740d383a2034a068c67701a103a61798162815b0f0405640d58e3621fa069d20517bd034633889f4813706842d84003808e000a034c72319d5019e83181aa80cb019c3928065074a0e84505406794222c0c1cf8ab680cb27e45584041867e0102031c0b5050a262493b845f047501865ca875680930b5c8a687f2807b04c401e40419cde0cfc6d283431d5100462228010807f037453d403d81ee012406f917e8077068499d400f829a1522000c001181a00fc60180f3001e31a401d80410f320004606803f18061e34931400f807e019c01e8bfd0136003c63086c11b1500f62e185c50002303401f8c0301e601a4024809b17ea02343ad87990f021d640308c6300ce0194031886f24264e74280842706760a441a881e9188a468c61e803d043a312c3fc8c5280c70004606803f180603cc034804901362fd404680cf00c501860078c61080a019c9198c6f24f60184636409b801e318465c806680c316a4612403f807e052c9908066807f019c0078c6100023034634803b013631b493d8c63088e01844028c250f42317401f40bd81fa064204dc5b3184901a60078c6100ce00dc6018039187a00d45fa806918d203ac24e85c1134e117c0008c0d24fe07842f885cd18c604d46a88c730a0e314c38489ca80d303ac22f814b03c20222033cc65184a019c01b803518062fd40c2809a80cf319461280e900ce067c034406780d231940008c0d17fa02f460180f300ce02345fa817f18da30942da8c64817b3094632817b013716d46364069984a305c63280bd011e2fd4034878d0b6a309463681850136300a05ec001181a03dc02485c50b861d6c034c7a9184a00046068c6501be27b2033c0d5001e31840008c0d009201942e285c30eb6018c3cc84b5023a2bc463140638b8a170c824403b801e3184000803b181901862e185c10a0e10ba01dc5010a0e07c2007c03b18d2170c0078356807701846328465007641b4629403b8076300c0078001181a170c20b83a9228645042278c6306760d0c2808c731ee63112030c5c3001e256201dc00f0b86052c01d8c73089e10549908060807f05ec60b403b80764e94632403b8b86003c01d803f08290186632803f8912121c5fa818518d900ee033844b08863194631803b17fa039c659403b82960e3c62584690002303401d855d180a314c0698c44807717142e080eb17ea00ec62282990f0e07ca01dc0eb17ea000460680650bce493422d80310a02493c60e833b0522342c08f400f901a)) (q (ReplayFast.packedGroup 6 0xb2449383cd12850b2647883cf07922582156c3d702be0eb41cb82530c860ed446b86d10d961b143a98965256e3ffc16781b103560ab429184e708220b2416342ad8b460ab464a857d07fe4bf40c542cf91ca032a0f5c6e300d622cc0f583cd07aa22b435d82eb113a20dc7d581e7059e0d6c29b936288431bfc5cb4287850e042210dc21b14e900d601a846e8803048c0d743eb8dda1a4a15fc2bf14320e84501438b86360afc1cf82ce870f13f468b8ecf1d8e12d45444383874636321b4d21b093611f4163430b9092229414342f7a35235d217ac57702110bce2bb8fcb0ec6296c49642c99f1a062c251818e817f062c24f818e811b037c0db87a9205a023405f84c724b50a961d1827c85474824184426587560054032421580720eea107c2650b4907be2a685871836428c59e41ed889e182a0eec6ad216d073e7f58473125a16242ad86b907060b220cec62111560e8484f90170715036e2c5858f061502460008a3c80eb0f5c0af93a1023d0006000803b8d120d4201cc3a5073e0cc2000ca9900021be41f1871f04ae1a2401c839d00ea1b841b982f324da15949d9879d0bca06744cf81dd11ea3204221819b07fe13fc210897300760b1c0c8407595c60e7c1d280da807308f433782c500020f8c32680390bb202445718075039e0ac464488a10f921f3440d89fd131e1a440f685f7165e4c3443081e7205a496c152407587c6000401c809115c60b1432680750f921f2c450887d0fe22a7c19f409191ea1c7c1b98c81176a1be4936811911ea1c7c1b98c8119f202440e588b8812313ac47a8585058a193417a80750bee1f1c3e58793106e21f42128a9f0d9e142a01cc03901220b14000864d15c6036c64488a110362a7c8008b4281b74004198409180722b8c15882c50c9a49a4450881b153e2e1a01cc0010df20f8c9d9899f1171000654c80010072036c0f782c501222c6a0f7c23d058a19343418b1b07920da41c340db80020e8c158403980022a641f186f70dea150401c839d073e0e8c57182f905fe0bdc1e481ef01f239b201cc6f500020dfc54c823d058a095c3268689080200e4048c2a3178d00e637b8bb50dea1b245948b110e3616341f38631164e1c145844001889600e41d683eb000100e62258b4280030eb4000896515c500061f183930a822ed454c823d0cde0b14326833f0e2a1fc436d83a5114209a400087c9103600e40e78215106627f44c786910122036c05484530ef6205459785d9041e2644514876f0a72398a225ca99058a193454f88730ec62d444b28ae30fe20ac2222c3ad07d5110e37c93730b3e1f8a21acfcb0ec60a1a140c3a30501087e10f82c5078910be31c86370c6a456434a9180884f1c840b083ff06e206c416e841d8d32418a20cc4351aa10536234814d011110566778d190b6e346a156c7210b3a25ba13ac6990d3e09d208dc6990d3e0ab2011c02302350186011806080cb008c032441380461cca207c02311e5101e0118c74880b008c56b4401804629c21ecc02312010f56011892e81f3008c07c43d3804619f21e2c0230d5d03ae01180ea8647008c19143c380461d2a10fc023043d0efe01185628777008c50e43b3804627fa1d5c0230ec10ea6011940e871f008c81a4389804646221b7c02322350dae011905086af008c5f64353804641521a8c0230ead0d3e01189de8697008c487434780462c0a1a2c02316450d0e0118b448683008c529433f80462eaa198c02316c50c6e0118b58862f008c562431380462572185c02317b90c260118bd6860b008c54d42ff80462fba17cc02316590b6e0118ba485af008c5d342d580462be2167c02315d50b1e0118582857f008c52242bd8046287a158c02317a50aa60118b1c853f008c5e7429b80462f2214cc023176d0a260118ae4850b008c51f427f80462d4a13bc023171109ce01189b884e327c40d942599c0216dc75e4251968e16345ad42419a6e234c1ff40cf811a033c3bc80a6846f008c571823715ce1d2c5728241214629743a98553159e2b8410e8adc84832b6c0118ae315ca08dc5738acf0e960a3407f936f15ba04cc3a98ae0846f2b8c3dc8ab2825b04b4184423588e64324450889925c21af210ec57727d2228440d882b0c9216242668f9511521ae445f4071843a2e6c2c38b92809f013c02185ad00e108ce35682318a6e1b9c41c8891155a14220b3c4cd098212ec0b3925c845f16540fa42278336138a10ec58d0b122f6a10dc1ef169908662e885d70c2a101a10bc4c70cee0b3a10ac23d0f92120c4fe421385a61f6c30441f78b7e109c91a41f587964764799885283e71c5c79090a50ee507c6728830d1aed07660ec8a1a81e703cc6fb407b835e06c47c6807a8393076c0e486c522e907a61178d5481df03bc2db85af1a5101163248044832718347ac86150d6d05e6199841e81af037c06b8cd8823b03ec08e41658dc22d7a08ec7b5192903be69285ad1a4101b60bc811c808701b46fa40238ba60efc0f8802301fe1d540c981f7169d008e0c9802301de1d5410981e9008605942c586e30dba1ce4330857301fe0af45708a3b0db20bbc035823f0ca6189454b90a9049e2e140fa8bc483d303bc02181f3057a07a2011c213042a2b5493a80431076192c109816507764ac41b986e307b60ffc16180230211085610992b124ea) (ReplayFast.packedGroup 6 0x1a64351869f07da418c0b0842704e2062c2af856102863e3432281ad0556110434d803501123a9c7088ee11dd63324112813d0d6100d66888c8f19ea34ac1128f79006902261508cb11bce39cc02c8e5a80bb369c2b3806501d601744f7408385aa0f5418b4073833e064202fc3f70ff2477a02ec3a50805016e74f8cc31a2a016609e808c8097477c19a8c850b6a04b200bc0eb074627ba005c0170015010e64a818a80730f5c1ed8064802f00e4571400b87762b8a004c8470d99001e09e81411c510016221800900b201340cb81a3002e0014005800700860c1c370805b192a017465f85210a4e320c36981650095017600b8009000a013402c81970016110c0d1800700860c1c02d86e118f23bf408e832100970c74025405b80b632fc6e5903d1ae1016e6e8903d1aed010e0038043088600240d18017000a002c148819700b2016c02e81b72726095c8f2805f00e632fc6e88e511aee40f418781111daa0fe475c4073809a372c76f8d711c960bac08889f707f23aba02fcf8d0011001e00480071f1a005c021800b0522016c02e9393077200240028007192a0c1c02f85270a42110c00b80c90a6a03ec03980430346002c0cb808304b6391c6de838105d5020e00b800901f6110c0d18c710656012a02fc443002e032400285350012001c07d8c9500e6010c148805900b6017c0268e4b0e6a097412d8cd503063b1a039cf59037a1bec49c81d4800f110c00481a3002e0014064804d000e30246b880730dc202247ac81bd0bd6041449c80330106103418f804a81130c1c02180170522016402d805f1a961cd412d83b91ac501ce0038c090a6a010c221801700160adc159829100b601749c9825723ca14740398410810700241158145085600bc083843f0bd6007c1be4007800e002a025c2af07fd001e003805900b648e2021c4430012068c00b82af000a002c063819700b201347448c511b8632fc02180830a42149c1ff804b02ca3e32041cc95009732846a94043828a242422c8042801700240268e1d0886005c1578df5018e0a44005805900be0174025822b028a2424255845708b2385c6a782d30faa202c20b404b801200140268e1d197e38a42218017055e37d414881a3032e016402f805d1bfe012c042808308023d7c7b985d91c621c241098005001237fc0258083009a387422180850346065c2008f5f002e0acc61b843708163dc47b982af0d1209ec6a7404b801200140268e1d197e38a42218017055e37d4063829100b20174053846708b238c404487090efa385c02586890e01012e02c805d0095029e6fa8291021607ec1168339014d042e6fa890708ae029e7188d4f1c2e1c24025c2d30faa20540f64005802e031c22182af0522002402c805b009a0cec1aa8121025207e410280051c3a37d46ff8d57120e4a6c7148e311a9e012a002c0090886005c157835507de07e409080c7052200146ab89070676016402d805d036e1eb43eb80a71cf63a4c1da8e98814f016402e803b05a5001600280090886005c15781ff024a032415b82b30522013463c8e89082212941b08532800b00242218017055e0d5419d829100b2016c02e804d000a33547578e89036e4e4c3d5825704ba1f9c7258d3106d9001600481970346005c063833b08860d5409081f9055e042c1028129052241dc6ab89072536029c6e280051981029e19d805900ba029c0028dd3076a3742053c05900b6337466c8ce3197a1a2c025c70908590016002805900b6012c0268f830f4e1ea43d187af205a05641e88283014e4c74329848b130a3f3c1a7410b8012016402e804d1dbe3aac6ab8907190e3ba43848eee802f002400b8197034648140858443176223d48d1800500b2016c0db87a9205a055c64f8dc91b7a029c164825d0602081c6e1415780b2016c0db87a9205a1e9c3d18007000a055c1bf82c91996391c10789e91d7e0fec74240178216481400481970886016c0268129002e489c4cf921d1b9633547258e891f062cc44f44017801204a4090844306aa0cec08592050346065c02c805b00ba01340fe82011dbe37246658eab20ee10ec7c18c871dba3bbc3d48709205a3ba440b80171dc9080622181fd00120d641aa833b0216068c0cb804d0402372c17589f7077a0ee46aa8f8d06b5080600481a30886080c10080e711ea02ec1a842018012110c0d188f503fa04840448459003a080432a83508407068c47a812106aa03945f9845907f6007489d837106a1042e9028009032e110c02c804d1c3a36ec654810b045203944ed84330196355c7188dff005600a47148207067604840948a2508ae492c3f28e171c4640b4244923c82170024221804d1c3a068c70a92051952065c6fa810b0872468c47a8ddd059209747a188c111d20f3c506410b801237d4221804d1c3a068c70a9205195230d402c805b00be01741aa812907fe37fc83b843b244e0e741de8e1703fa23d410183ad058a0d2c53a890311f224544608fb90dda19dc13188af23aa47bc9e586db02150b166fa831311d209741628ddd13ce195486b43139bea0a741e683131192098c8f7895a8887012c00481a31ce237a40cb8dbf05d60e04732804b0012001c02c805b11ee48e46a6441180b601748a8825727250ed63848c8686b7372c7578d7113c6392a175c05900b61e947c042c991e2)))) (q (q (ReplayFast.packedGroup 6 0x108412180ab014e07a43688caf0c261064057815d253e028a001c6a30d4e0ff40088535000600941fd82dd07ee004c12c88fd01e616dc0688e9c8027007c001802505c602dc0088535004e00740a791e303590046013801707ee0b9c16e801d00060fec3538013038a05740a880c1207200443518025003e15f42b982e305ca0ff434c85ed084205e411b806508260eac00586e90b164342009d205019604340ae8325031500461fe80170d4e009c280801d00060fec2be865705ba1a64009885f1d3a31546fb85150a32037c8318e9b1b2a343400887ad13d9004e00e800307f60fdc34c80170d461a9c013865709020b7434480211c0a309c7069063044a071481c8ced002605fc2488e030daa34ec09c84d88043007400183fb07ee1a6400b86a30d4e009c32b82dd027a00ac6338ed120c608940e290391842004c0bf8ec5036e1b54010402b827a00741fd8699004e195c24082dd05ce037c0db87a9205a00ac90280cb20c6022c0548bf6805704f406f81b70f5a1eac00183fb07ee1a6435182dd05ca071481c80c1002605fc2f686d5084208346208b2110ea351476440178d4e000c012801d07f615cc32b82dd07fa1a64351801718d6381c7658ed71d3e418c06f8453044a04f402d8d15036e061424c8099008e1eb44bc8f8a802f1a9c1fe86990d4600ac013801f00060094171801715aa02da015c003004a007432b82dd07ee31dc7538e111dc23bac831813d01be114c1128d1b036e011c02c87ad1f16061425184990132444200bc6a307fa009c00f8003004a00741fd857d0ae60b8c16e88fd13de005c36b83a51efe0bdc11b889913a23c8497f89c1150e48da013c01f0006009400e857d05c60b742a085a3171a009c7148c83003a000c32b82dd07ee0ff4353869900aa3c0c831813d036203bc0bf808d19b9009e363816f1a0a33848ae401f8006009400e857d0ae6007c1b587530611007e171801f0ea609fc13b8309080e04241428aa5073e0a6456a8288803f007c07c8753004d007e3a983fb003e009e13f82e305ba0fdc16183fd0612101c1588285060a2b5411f81ea804b4004156401f8a82168c76a400387f6000c3a987f680070074a01802705c60b7417282e707ee1d4c0188003005606b2001c3f7003a00c41fe86a323be1d4c0129403004e0b7417284410c261084106804102a2064401a8f8d031a159c6d3852d09c623f41c081a50a3e149453a8b4d00ae007c15085ff183e000c621404185ca0fdc16e801d00620ff43098421041a477c3a980252806009c17180411f1a010c0bb818d0ace369c2718017034a147c2928a7500ae007c1508c14808712a4113819080830fdc16e801d006202143519403006a056c20f930a806b2ce40c84031803a0fdc0129403004e0b8c1618195014a00c402081ad02460ff43a991df175a08dc011804b03964794037803480830fdc3a982e305ba0b94161861309b60ff42108237041a012c0e58023006a01bc020851900b9010602889ef11fa0e941b3885e806b283403282670fe100c61fe865e804b0074a0180270cae0b8c16e82e505ce0fdc0178031083611dc12a81ad004a1fdc091802b031e06540208035029e0dec197805f04f100d617192a30069010637f86b701563c7417d403587ee08dc1fe804a8057048c09a814b022a477c053805c804f007432b82dd07ee1c8c1d6933f02be0e5c0c7863f1f1a019a00ec2e307ee0fec00e9001055a047c0b8802b25f900761fd82e305ce0104059801d1242062c16385610e4209d200ec0b300821a9c1fd82e305ce00742ce82c7071e064403986990085007601380b3003a1cec1fd83f7020a1fdc64a811b04e1009e059858500821a9c00e873b07f60b8c16e83f7004e004c0d5811902863e3409481ad06e604143fb83e908821a64351869f0e4215cc2af8561030a1914155869b006a19e4044841500b2457407c80c90a8901667088ee1199201647534089879a022201ac16f006a035c5408677084612d428840d7976a2db42f48a8281131a6c53a86c7011200d2013c0b307f60b7417383f700e6069416389a30e42032c013811702920dc420e40b380820fec17182dd05ce0fdc0d881af22a206440c58afb058e050c07d810b020e04aa020c6a7003a1cec1fd82e305ba0b9c1fb8cff02c20574163838f020a24d428083fd0d321a7c05980d700a2138c2c5801311b2065c56a89d114da01040e840b38e76041416382dd05ca0fdc0cf819b0026159c06280a78dfe1b7c56987290da21062021c0130d3e02ca00ec01d05ba1d4c54e401d85ba0b9c1fb80a70b0a0074021810b82c232940d8404387ee16141fd82e302c206c40d7915100862bec083c373084d0076053858507f61d4c00e8105858e1fda00ec75307f60b8c16e82e707ee0b1c49a83fd0d4e1a6434f9405003a138c1f6801325da064456a819713a201bc58f40a7814e14043a983fd0d4e1a6434f8105058e0fec171893506460b9c06b80730026369c0838191016702cc1f6410785c60b741fb815f03360eac4d189d1054601bc58240d787f60b8c49a82e707ee00747168eed1d76138c1f680d70382004c0c881971b6904161fe83fb07ee1674213407387f60b8c8a88072814f1d4c05340c9a2ba03e41d186c6814f15041fd82e305ba0b9c1fb87f71a0a0b1c39083fd0d4e) (q (ReplayFast.packedGroup 6 0x4fc2fd89b30a7d052603882b10c922ed42c38b8708e619b417984cd104e12ec2148bc680e31bd434183a7029204245da8d9300e22e1c276892d108a074c07f4149821205241d38bb5056219240158b871d2e0f9c4a483a3147905261cc82b1074e04242bb8bb509da01c432482931f2a2e1a013c3bd004d03c6149872e81430284940809f01e1050e421889f050d050637186e9160904e6149872a81430284940413783b614ca09ac4c50089005600a821a808b19a42fc8044825b05841634125941a0af400a83408247192454f887305e60422090d06f128d029e05390cc808f06fc8f2811080571a2402340278d12009a012c6890055006e344801a8023009400840038006004208fc42f00210476344821e8237054c008406780ce004208cc193002104467fb8010821f082c008410d95920042083cb950021040e555801081f7129c00840f38bde0042078cd8f002103be3c8801081cb1a7400840e385b20042070c6891e51035e5548010817702ec00840d5a5fe0042069d425002103462988010819312bc00840c1917a0042059c68925bd02be9478010815721b400840a78c1a0042052c6a10021028e34b801081371a0400840998cb2004204bc6570021025632a8010811b1374008408b8ea60042044c6a9002101d62bb89ba80e7057c039800307ae235c1d683b1004a0c0c0c7934907fd01ce023835080df16241798fe8808f4d64222804680d30dfc13240678caa0862031c3bd00c5017e38d867480bb08e40a6405b86ce1d9a024c3b7009101668cb827680971c5445688ab11061d8c30e872c806b0eb403a4011809601642d090a3006a153414f83c5152e2e142c4867b1476016c1ce83e30021016e14f8035170a428c54b854d078a162433d8a3b26aa2d3c2d0830b20360d2458c83f1077a004202cc04b006a0a7c5e8805b00b22d3c8008b190dde00d42c5805d15a22e1202ec39d053e0f5c1c9816d006a15341e288411f6205441268769072e0e5431f86c50135016601a858b053e016451d805d07422b8456a8b1910d63ec41cc824c80bb00d414f805b9afa2e1202cc035053e19447b08b8480af162c85e8435113222ac7f582fd0e79012e01a854d012a2f3414f80350aee012c5d98a2f1709012e14f803510863fac41b880f109a26ac5d986d70aee13b437382d10a6e4484250856b0b7616e4224813d2759011e2a883e30e3e40040af92b71ffe235c1d683970d8a1b4412982cf26ca01a44b78390806b0424025804721ea15045d98109006a0cec545859f170a239c9b7824c80971d1c1a8402787c6009a023c109006a16740ba804706762a2a023c3e32066054414f8bcd008e2d3c2cd86f721a62a5c42a901b114a42b49ba824c808f166c46d4035806a04242ce8b19008704a41ed8f9e806b00d408440418cee151201acbcd006a0a7c36b8351053e4dbc07f90f51f3a2e1201ac29f0b0a4db407f8bb3051a2e12019c7150ec607744404031828e1c540f9888311320772017c3db1e7100ae85185a102524d446689379013a01fc00d83f9185d009e2d0801080431b6427687190dce220406a88350bee41fc890401f8b0e13b4373836306ba04641b2850d1126128200dc01f0dee1d3c343801304d6006c767932900424ddc040854a8043344c81c84b91d89006e37b874f0d0e09ac00f801311ea4ca4120802b26a240e401083fd1eae217c5908c41004e006a010c01304d600ac01083fe80571bdc3a7868709e64dda010c01f099a09ac37b874f0d0e23d49a89039214e0e1c2d78b2a803f09ac47a86f70e9e1a1c12080132652007c1fe87fd10be065c8f381291eae2c846208021004e3af46898a6f14ce3982013c26b1926037c2d7817b1f2e358c76d8bfb180100867068e031bc22b7c3f4401f84d623d4120853500260ffc1b2801f0042382c66685a7179a2e8416b86e50dae0d32010cc9301be16bc0bd8d471ac63b6c741898b0446114c600401f8dee1d3c3438011265209ac47a8241002639fc7688e051d9e037411185a91d9a05ec7cb8d5d18623b0409b844f003e262c600401f8446037404885f9130a401200dcb2b1c15004600f8011002623d412086f70f16006c04b874f0d0e18f431f8633265206cc9a8854b02063dac82781c90065007e00980110dee1e2c00d935724ce05fc271401b836605fc05a851306510046008815d0025004600986f70e9e1a1c00840178ee206a46b985ad1a79004665682e126ee006c31e93290476076c28b82b90021004e47a8013052a18cc8518753036240cc90281af002e064416380d3024e048c08b86e10732007c1ff9155064e3ca200fc0e505d206648578f76803b0a6c18282a9036a09fa00bc0130362428c902818a802706c40d7801703161e2c90286bf0026063c00e92050d0e1c7c8a884a50946092c6cb40138a8206c4009801703164814343878b0d921b2c0718c29035e23d438f83071eda0cdc0a283fd0a861c4c0958d5907c2190c01780f107da15c421f818f093e09ac029804f0192007c6e68e1f021e35ca00fc0e103523fd47148db91c360e0425981ef167d00761f091730f81005e0d881af11ea32541f786f918522bec9d9899f1919004e2a890668023413c2188a5e80071d4c00e865705c60b7417283f7004e004429a83fd0d4e1a64351800302522b5437f86df0d1e) (ReplayFast.packedGroup 6 0x12f464d87a680eb162c03a84351155052e111846e803700ec8b080a30035052637186d701eb15dc867408b82a20584045838301e900762bd801d05e904de01d801102d504d627686270c5641c43f7413181c22ed411782f8822f2d7452483e5164d04560e59258810b05bc042814b213604d200cc07f00f2057400c80248227093c16d40eb80e603aa05ec87716990026004857b01fd018e0708305051209fc14c82ef07d5002605a83bd0ae6002405e8194801302d41de8573001206540018063022e04c43328989095a04da004c665016a15cc65b87450011018e0a48573071e0f0405a8665048a068c08a811300c619fc0ef803b01dd068e05a8cb4830b03fc0c283d30af60f620a4c3c10ae63e140c64001800205220a0c0010281048e0008122804f0004013411d80020472080c001020100ee000803a833f000491b40838002020a082c001020901a6000806880db000403640238002008a0cdc00103c1066600081c680c3000403041938002225a0c8c0010add063e00087b6831b00043fb40eb800203aa0c3c0011a090036000800c830b00041914183800223f20c0c0010f3d05ee00089ee82f3000414741778002284a0bac001171905c60008a4282df00041d5416d80020b220b3c00122190596000835682bf0004510415d80022c7a0adc0011385052e0008b5a826b000457641338002168a07ac00116c1038600083088167000456c409d80022b1a048c00114a9022e0008a4c810b0004523408180022f5203fc00115cd01ee0008a4080f300045aa407780022e2a038c0011771011600089be805700045e5402580022a72010d2a50ff6022200fc3bd217100769b680fe803715f403b40138c9e15ec64b4001811600ac00983b9003616142cf85a10002007c1e181330d8e0bd453f802480370f8c00d81b102c20004009818111ea01e407a802b003e04cc27181351699006e1f188f5002601e400d83b90056007402283ef21a60fe43648237004201c49b69015258248fc0c3864300aa005c3898c4d061a322c2d68e4c8043008417a8132808b0f8c47a8013008a1be49b483f900f61d2403f82fa80f700740228197010201fc37c8013077a0fe41dc83e31aaa404c47a80e11f8201ea040c197003a0114065808500f70f8c47a808100260ee4015807b003e04cc2b986c7029502168098013077a0ee49b68f630d8628c2040c013077a0242022c01d07c623d400983b90e3e0204668807b008a15cc3a780210c6618f49b6847d25821b0c8c280850165020600980790302027427140458d921afc00e83e311ea004c1dc807b0ae600849b692c102d211f431b80cb010202ca00dc3fb00270f8c0ad801b01ea00ac47a801302c2000413584c5003e2d34022813281fb0ff41be822b0575006e2a080f5199e03f41f1801a81fb16842a040f5803a056c1ce802b07c623d400981610002007c09986c701fa2d3200ec5530056056c37b90d3003e29d400080f50039056e2d0859f0b0a0004015801f0d8e04cc36b82f514fe2cea099c01f005609fa010c02b003e1b1c0008b4d16820424010813281eb1b5c07a40fd85ea2d02012c00100560bd40128c23167a2af407e8b3e803b00ac00e827e82af0e2c15f83a507462b020a9c57d01fd053e21284291e2e0a6a0a6c07314e9052e5a08b4c81eb042410e8b3a811f0c64137919d01ea023c515414986e60ee401d8148815f000c057414980064d82003c00300aa013c11080070fb104ce00f8342824746c412840898006022208ec58d0b222ee2080cb5b164a0f2455140e987d24f0203bc4790cca06e2038d36f0116134c07f404d901e251a01ecca10629009e5aa8abf1795007e0848025003a03e400f82770043133414c86f10535007e012801d01f2042400085d9003e009c4ca82770d061bd4239803d05320e3c276804d050a0e641e1828904620bbc010404d89da11cc34186f50099009e00f86830dea009400e80f90212000414c827709da161c03b84730e060aa407f82f1004e0e641c4804d8c9a08fc16f804d0465009e239858709da1a0c37a802b078608dc118802180421874026401f8d061bd4012801d01f2042400082c3003e0dbc14c807704ee1c0c13980ff0ae601c414283e3004d01c626684730b0e13b432682cb059a013441c8851224207dc286404d899a19b4415881b2101007e08486f5004a0074000871f07ba007c13b803d8e060a6200fc2c301f215cc1c782990cba009c142811d01d208141e1883f0d8a007a013c3bd073202d463d8191020232d2012c1090002007401286cf0aee293c451876511323fac44f880f106e2d0436b897716fe2e0c16886e709da161c8fc84c90a1a180c30085b90b760cf401e402580021b5c324801d08e619b40128291026615dc0a58589099a048c179899d149e01bc7ca853d104e21cc44c80dd0d763fac7a581cf02ce430a012c6d702660874548401d821200041d390a3003a15dc5278899009a0094013404d8aee1b5c55a821d1529009e52788a110ba0eba012c02707c615dc324802b15aa00941d081cf0765007685183a70b421bdc01583e3003a04a427b4001821201c415881492146000402680271465052e324857705e6162426684d4809b428c59b8bc708e61404324857705e616242668827109e21cc03784bb187216e423a804d088e))) (q (q (ReplayFast.packedGroup 6 0x5fc03680a50ae6000c04384e109362d2400c8e0b1d063b546628edb0c3e052a00cc1610026055c0b7800b082644940114017831205140d940158076004c006857300a609ac00a8003009e005c1bd8021004a00640bd92050746097c091839a804b004c0c4401980760a44009800d04d6000c02780210ae6014c00a80170032110406381a0804315cc00980e1021e0d4c20780e904c2097c45788211e8a03fc2be8109154a0a6200cc01916a20e8c50683cb0121006601d8003009e15cc00c83a3141a0f2c0cf401980761b5c1b28013000605040918d49000a0064445880f0ec6051c7bf815e803300ec009870f0e1a128429e822312a61f6200bc00b010601a41498016802b004c183821502ae05bc03286d9128e1b9c2c78889101e3c840a38fb9081d004e00a802f0025005e55e809d0b3227ea009c015026e00ec00b809b00ae009c00a8003004a03fc0c281610b3a4c0c1ef84010c6e190c0d8940503ae0444063918323ca0084011864f027222840098077005600ec41580b9002a4c0c07f84f50ce612fc2128be30d7e019a009c03b004a061401380ff00ae005c11b83df000600542ce940502c2075c8c181b122a206bc7c6818b073a008c32781391142217441082930802026c981864301fa18dc0638021065a04448f280d918b2079c2358f85002613d42808be50ad202f43388be90bc2177c21285f717c603cc35f84c506d205f446f848e802f00549ea803b002a1c8400b80a100ae009c07281610b3a0a9c0d88f8d07e6062a00bc03b00ae009c00980150006009407f818500be05842ce930308d603cc00c83c701d605ec0b681af0802042c38a864f02723e3495280cd282222640278017065a015430b80370fb200fc11e829d185a21a200cc18501fe01d40708193003101d601d8003080e193c09c88991e4202ec053405f846e03fc0c284c700ee2a042078b0105261f8202bc03b002a0ef4001930309ae015a013c03b002a000c1dc805f004e00541608075231a03fc981813710ae11ac37d8093012e043c19882f905fe0f2c7924097802a01d41608027231a215c37d8f850ae604dc07f8097014e22ac3b18fa721e225241d180ec814f3f5ca0b80bc812f00ec00a8075231a167423e84f502d20f1ca0280d08127101c3a681c280eb058400a402781c200540c7802501fe193c7d3889900ea0584981813710ae11ac03b86fb004e01ea03ac03b002a0ee4001805f8132423c02bc03b000605842ce9303196e13e40939406808b03840cf804381c2063c65d807a8027004c012d3d50029004e01d802501c2010c29d80ff215a227c40780450af6134445088210c9e1b5c01586fb00ee49cc22780130e221ba4060836502ba1b1436f40458dca17f44ba40438102009600a8137002a0094021853b27aa05847c2859d01fe15cc2f48045081d010e1588025804a0c1c00a829300864f542ce9303003a03fc2358fa109a2193c4508821091e113410b8b868087009418382930dc6004e29d801527aa1674981801d01fe11ac7d084d10c9e004c450844f268d0096012801509ea4f540b0859d260604dc23e81690c6e08dc1dc804307ea0ccc2954043802a13d40b4816108fa475c9818637280a14aa012c015004a1614021404587b64ee42ac4025802a4f1400a82c115c61b8c29d833b0786009422984cb0e16203c0a38404804b00541608ae30dc60cec21185b90cee421c20240158076009402b80af05ea01cc084856d0b16017c07683bd01c601140628293046e01d44178147074203fc3ef8afd16a201bc1b39339014a079c06a801480bf0094084858b00ae02bc3288f6100be0e8c0fa8b0a80bf042401280af1ec201cc59d404580e6038c062882f073203fa012c057015e01cc084804502ba01e40cf83a101c608dc012803b0732433405380ff0bee00ac327847100bd01160398079007602bc0c782f50e5e228c3b288991e963fac44f880f11421f244108057021214040ae8081008a056c374834905e20094071807700f616244968651070608fc14084f109de1fac0aa809301fe025c081853b0a7a2a9c136826901521dec3ae81cd0edd015e08480af05ea015a037c03b000603ea02bcad500e601bc03b8b3b170e2b3c2c58149212a2c041d085551502015c127941c80df00ec56a829307b6000c0898257077a31ec037837706ea03fc07780fb81ae02d407d8c490ba9044e2c4847315aa0a4c03980b71afa1cbc03f807b113208d43288027049e0092057c03b00e6038405781090b16049456a83db0252044c14282b104fe09dc14486e307862734239839f05de1bcc45788ad115622c4182882b101e3cc43b2824f2136025414d8151135206ac275854f0172040c2618535084a0c42092c0e100e6101a057c109256e0384057838f080e02bc07f812907b611c4070858b0226049441582b11a66054413b889b035502be01d83bd256e000c06b80b50c7e02ac01183db02524d84123837701de2ffc057411381c219dc33881130751049607088af10b2273419f410f824a0382083c0e10cee298c39e86ef05f101be23985890aee193c2bc84c71f4e01bc4508899027e20847f58f450b4a156a071c03b07be000c04c83bd18f642ec06980e30fe608ac0de810f0232375c08340938b1210d441384730aee15e426387311e8a28b409f80931f06) (ReplayFast.packedGroup 6 0x6dc3d587e706da25a40ad90b0801700148008078800f00ec00283db11461d9444c8f21113e203c149800d0032400400983e901d2402c39e8679000e29d45a6811f02062d0a003c03b0032004c1f488991e421cf433c86230c3618a43a080e9001a228c3b285bb0b72037c7a5889f101e1f741498541000a0cec001800f02c2002c09e81b70f4e1dfc0618007006220a41c28a571b81001e01d80df027a06dc3d687d70f4e1e8c002800306ca4d841ce81610a9a131400680190026150419d84eb0d76425c1c680ff22e24a2c0ac84d10022001c01f81a51a11002e14980052002232c571800b05de00f41af400f8026227c4078293001a003c1b288cb176a422408440118076000c6c88d9904420b4a007c03b001a0a4c00c88a30eca16e426288991e42402c00983e90e7a199c002800326c20e7401d801307d2000c04a80bb011217dc3c78bb521122f9a006c0190026061c00688991e4203a4367400d802603e400290010d8e000430c83a1052603c465d800922b9001600c8013001a061c00283f3002606340068125002215f407f818f1f3a01da006c00f007600141f98013031a0fd40068003119d004600283f3001a004c0828399000a0fcc0098073031a15cc007801d0212011444c8feb145e01da007c005024a01cc1f98013031a15cc1e383e90e8222ac3b1800f12923dfc50b400f800a0f1c609827c801b049400283f30026063400680ff0afa15cc1e38073001e0f7c013400f80e608dc00283c70026003c0c3819d0d8d003e01d800500e60f7c11b83f30026063400680ff0afa15041fa800f00de035c0998641056a028421e400f80e600141f98013031a003407f857d026608dc0098541000a0fd41f98ed51d7200e41b3800a801b01cc00283f3002606342b9812500522264790864f046e0034008808106ce0572006c00507e6004c0c68573078e0fa49bd8fad0c52238c1ef814c800b00ec0068005003a03840c783b900060ffc1b2800f11161284040400f801a25940028763002a0112002c03b001a25941dc80050b0a004c00183e9001e0ffc1b28017176a1b5c0c68573028e203c465883d0d8d005e01d800d0772004c0c6857300060ffc1b2800f12ca001400b86d712922c6c00a82a501ed005e2b9801307d216140a38a07101e0424250857d16a22e1c0dd80fe802b00ec1bd83b902c6078c05880aa801f00344b28406801b003c1fc80130eee00341b2800500e604cc009801107d215cc2c2857d01fe00540748209115603e43b182931f4d005600983e9046e103c5bf8293028e203c2508b11171e2d0a008c0e1032215cc0bb801d01021b9c250888b0ec600cc7d3815302cd003e01d801300060ffc63d83ad046e003c0228187113e203c0408a6502b9003e01d800307fe0eb411b839d18f600142c28013002e00541498b8f0d8e00440a1800f101e29945da401180762e3c14982ed00260fa41d6839d0b0a058400880ff0e0a03242758a7500963f7200ac0130029005e01d800307fe0eb4011803b000631ec506801307d20ffc1ce82930ca215a45854011875a0e740098011002b043c20781f5020e0c6c19888ad0db20132008c01307d20eb41ce82930af6193c5c781470ad22cf40268b42801f281c08b81d9128e41bc65d40058076004400283bd0026000c1ff8017001e26bc01d83bd240a078c055400f8076000c0088005077a0ffc0098017144e1ddc043800d001e03fc037810d0049003e01d8011000a0ef400183ff0026005c3bb800d06ca003c2b9801f0032021c513848109c20084075801500530a4c7d0402180760ef404c80d3023604643f9401f8076058457d81af240a45cc069401581d60a4c0c18013113e22644078f210942060408083e922120082007c03b0006004400283bd07fe004c00b800f002a289c3bb808700a6007c0124027802606645428179119a036c07040258076028c0088005077a000c16784e1013e0a2a00fd0bb09c1005601d800f0006004400283bd07fe004c00b809906f202b400a80532502007c024817f0032009200ac01302e601744c180610195003e01d8003002200141de83ff002600340288465001d004601d8fff002200d2002c005077200540a8802701c206440bb802902c2004c0cc838302e100a600283b9004e05dc0708191002a05441ce8013011615dc7aa80f10f0a0212013c005002a05441fc83b9073a05840098027052600a408b840903b20e0c65d8aff158604845ab402980260fa42c580f4804f004c1f487170106043c08480db004e0bbc0fa8131068a1b64276813508fd009e1a381650026020c084831b00b60cc2012c03b000638546e48e851a6a35aa010c01314ea0c140ce8b8f052629b45038a6a802b06bc0d880190029007600980708033004c08e80770b1e2dfa00ac0050772004c2a08c95073a00548f280210422009407c818722ba007400c40258076000c7148e931dd235dc73c80dd264a0a5c62340218076004c64a8015000a0ee4001804703ca00a4016812b00fa032a00ac005077208dc009854107f20e74826801501f2061c8ae85b300330fa402086ce802b07c475c40058076000c1ff80130a82004c00b8015000a32540cb80bf2685001601d80150026005c073800d035e0584036812f02ea001400c837906f603bc09640198076004c0b08175001a)) (q (ReplayFast.packedGroup 4 0xa22003c003000e03fc00480e1001a00140098109053209dc33b814f194d002601d800e800f000c0708019000a004c14c827701d219dc0a781a6800700ec00680190026000c1498007077a00240c680110afa002c07f83e9028e193c7d09087101e437444c85b9078e3c8426283ff0e7a0d94333867911962a6486380c70041004601d83bd04ae003400c80130a82000c082806f016a035c85d80a5011a04cc1248b9f01963a4c66e80cf1a51002e00c800d0526004c00383bd031a15f407f8f9d0022002c1d080b2802300ec0098007077a06340048293001a00642a080050676000c703872f1daa3a0445180dd0eca16e4262806f01fe0efc7ce819b22e2367c7c6813b1856069468a40078526003400290010026001c2b982f50af615dc07f80b7002201e403d807f010201c4021823f0ca20bbc1af86e71142227c0a887c90fba203c79d89750d8617dc08a808e8023004c0038005200202dc2bd80ff05ea0a4c00c83e9002219448ea85690cf200ec0b080c91501004601d801307d200148008007016e15ec07f82f51402285c03589f3001f05840644007800a400400380b701e1001e00c800d11461d942dc85bb113e203c3ee8013000e002c00780110dce01c2008c0070101003e149808101be0034002833b12ea1c3c272822508a6) (ReplayFast.packedGroup 2 0x140008003051200240038003002603841f4800d00320014800800f04fe018c182800b02a226d41de801b1156063407f87630ae6082402c400f80060ac2004c0070006004c07083e90032001480080110012002e070827f060a1bcc14240098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26306 : (runProg 6 (evenMask 217) (s26306,get4 s26306 0) p26306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h48 h64 h78 h79 h96 h103 h106 h114 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26306 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,(R (R Z5078 u42 42) u106 106),Z956,Z956⟩,⟨(R u1 Z1663 1),(R Z6112 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,(R Z7444 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z170 68),Z3835,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R (R (R Z5258 u42 42) u103 103) u106 106),Z1121,Z1121⟩,⟨Z1924,Z6676,Z1924,Z1924⟩,⟨(R u117 Z2836 117),Z7647,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4218,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5428 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6965,Z2189,Z2189⟩,⟨(R Z3050 u124 124),Z7833,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4524 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1450,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1450,Z1450⟩,⟨(R u78 Z2394 78),(R Z7193 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5114,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u114 Z1750 114),(R Z6304 u80 80),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2725 53),(R Z7475 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,Z5283,Z1146,Z1146⟩,⟨Z1966,(R Z6779 u80 80),Z1966,Z1966⟩,⟨(R u128 Z2902 128),Z7693,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u79 Z525 79),Z4299,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1320,Z5476,Z1320,Z1320⟩,⟨Z2230,Z7022,Z2230,Z2230⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z747 79),(R (R Z4556 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1507,(R Z5743 u103 103),Z1507,Z1507⟩,⟨(R u79 Z2446 79),Z7254,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5156 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,Z6379,Z1818,Z1818⟩,⟨(R u117 Z2750 117),Z7527,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z304,Z4123,Z304,Z304⟩,⟨Z1181,Z5331,Z1181,Z1181⟩,⟨Z2001,Z6836,Z2001,Z2001⟩,⟨(R u121 Z2931 121),Z7742,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4364,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,(R Z5538 u103 103),Z1347,Z1347⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z7079 u80 80),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z845 65),(R (R Z4586 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1543 78),(R (R Z5766 u42 42) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7338,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3794,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1091,Z5204,Z1091,Z1091⟩,⟨(R u68 Z1859 68),Z6537,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2787 117),Z7591,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4178 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1222 96),(R (R Z5378 u42 42) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6879,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7782,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4419,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1392,Z5565,Z1392,Z1392⟩,⟨Z2323,Z7133,Z2323,Z2323⟩,Z3325⟩,⟨⟨(R u114 Z903 114),Z4708,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u96 Z1588 96),Z5813,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2639,(R Z7413 u80 80),Z2639,Z2639⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z966,Z5087,Z966,Z966⟩,⟨(R u65 Z1694 65),Z6160,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2691,(R Z7449 u80 80),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z174 68),Z3858,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R Z5264 u103 103),Z1125,Z1125⟩,⟨Z1937,(R Z6716 u80 80),Z1937,Z1937⟩,⟨Z2859,Z7670,Z2859,Z2859⟩⟩,⟨⟨Z436,Z4239,Z436,Z436⟩,⟨Z1299,(R Z5451 u124 124),Z1299,Z1299⟩,⟨Z2210,Z6977,Z2210,Z2210⟩,⟨Z3072,Z7838,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z698 78),(R Z4538 u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1470,(R (R (R Z5715 u42 42) u103 103) u106 106),Z1470,Z1470⟩,⟨(R u48 Z2403 48),Z7212,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z5137,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1782,(R Z6316 u80 80),Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R Z7480 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3881,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1155,Z5305,Z1155,Z1155⟩,⟨Z1972,(R Z6790 u80 80),Z1972,Z1972⟩,⟨Z2908,Z7701,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z538 79),Z4322,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1329,(R Z5500 u124 124),Z1329,Z1329⟩,⟨Z2236,Z7028,Z2236,Z2236⟩,Z3178⟩,⟨⟨(R u79 Z751 79),(R (R Z4570 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1527 96),(R Z5749 u103 103),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u48 Z2458 48),Z7269,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5169 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),Z6429,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),Z7540,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4135,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1192,(R Z5352 u103 103),Z1192,Z1192⟩,⟨Z2033,Z6851,Z2033,Z2033⟩,⟨(R u121 Z2937 121),Z7752,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4378 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1364,(R (R Z5542 u42 42) u106 106),Z1364,Z1364⟩,⟨(R (R Z2293 u112 112) u124 124),Z7091,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z859 u113 113),Z4608,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1564,(R (R Z5781 u42 42) u106 106),Z1564,Z1564⟩,⟨(R u114 Z2599 114),Z7367,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,(R (R Z5212 u42 42) u106 106),Z1098,Z1098⟩,⟨(R u68 Z1864 68),Z6549,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),Z7598,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4187,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1231,Z5382,Z1231,Z1231⟩,⟨(R Z2082 u112 112),(R Z6933 u80 80),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3003 57),Z7788,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4474 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1403,(R (R (R Z5653 u42 42) u103 103) u106 106),Z1403,Z1403⟩,⟨Z2342,Z7141,Z2342,Z2342⟩,Z3341⟩,⟨⟨Z922,(R Z4722 u124 124),Z922,Z922⟩,⟨(R u79 Z1593 79),Z5830,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2658,(R Z7420 u80 80),Z2658,Z2658⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,Z5100,Z970,Z970⟩,⟨(R Z1706 u113 113),Z6224,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2696 114),(R Z7456 u80 80),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3862,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1129,(R (R Z5268 u42 42) u106 106),Z1129,Z1129⟩,⟨Z1947,(R Z6733 u80 80),Z1947,Z1947⟩,⟨(R Z2883 u64 64),Z7678,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4248,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1308,(R (R Z5461 u103 103) u124 124),Z1308,Z1308⟩,⟨Z2214,Z6987,Z2214,Z2214⟩,⟨(R Z3077 u64 64),Z7849,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z4543 u103 103) u124 124),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1487,(R Z5721 u103 103),Z1487,Z1487⟩,⟨(R u48 Z2409 48),Z7233,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z5143 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1793,(R Z6332 u80 80),Z1793,Z1793⟩,⟨(R u53 Z2736 53),(R Z7486 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3885,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1162,Z5313,Z1162,Z1162⟩,⟨Z1976,Z6813,Z1976,Z1976⟩,⟨(R u57 Z2918 57),Z7718,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4332 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1336,Z5508,Z1336,Z1336⟩,⟨Z2240,Z7048,Z2240,Z2240⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z4576 u42 42) u106 106),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u78 Z1532 78),(R (R Z5756 u42 42) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2465 48),Z7283,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3761,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z5188,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1836 4),Z6484,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z7558,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4148 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1205,(R Z5365 u103 103),Z1205,Z1205⟩,⟨(R u48 Z2041 48),Z6861,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2944 121),Z7757,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,(R (R Z4384 u42 42) u106 106),Z599,Z599⟩,⟨Z1372,(R (R (R Z5548 u42 42) u106 106) u124 124),Z1372,Z1372⟩,⟨Z2304,Z7112,Z2304,Z2304⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z885,Z4635,Z885,Z885⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5785 u42 42) u106 106),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7389,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1102,Z5220,Z1102,Z1102⟩,⟨(R u53 Z1879 53),Z6560,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),Z7602,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,Z4195,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5396,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),(R Z6939 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),Z7797,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4502 u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1420 u32 32),(R (R Z5667 u42 42) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2347,Z7155,Z2347,Z2347⟩,Z3355⟩,⟨⟨Z938,Z5059,Z938,Z938⟩,⟨(R u79 Z1598 79),Z5914,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2662 u113 113),(R Z7429 u80 80),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z5106,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1738 u42 42) u50 50),Z6272,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R Z2717 u124 124),(R Z7468 u80 80),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R (R (R Z5274 u42 42) u106 106) u124 124),Z1135,Z1135⟩,⟨Z1959,Z6742,Z1959,Z1959⟩,⟨(R u128 Z2894 128),Z7685,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z493,Z4258,Z493,Z493⟩,⟨Z1313,(R (R Z5469 u42 42) u106 106),Z1313,Z1313⟩,⟨Z2222,Z7003,Z2222,Z2222⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z743 79),(R Z4550 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1498,(R Z5728 u103 103),Z1498,Z1498⟩,⟨Z2418,Z7243,Z2418,Z2418⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5152 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1814 u103 103),(R Z6341 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2741 117),Z7516,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z3959,Z281,Z281⟩,⟨Z1176,Z5326,Z1176,Z1176⟩,⟨Z1995,Z6823,Z1995,Z1995⟩,⟨(R u57 Z2926 57),Z7724,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4358 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1340,(R Z5529 u124 124),Z1340,Z1340⟩,⟨(R u48 Z2249 48),(R Z7071 u80 80),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3209⟩,⟨⟨(R u1 Z814 1),(R (R Z4581 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5760 u42 42) u106 106),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7302 u80 80),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3786,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1079,Z5194,Z1079,Z1079⟩,⟨(R u68 Z1851 68),Z6512,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2783 117),Z7582,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4154,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,(R Z5372 u103 103),Z1212,Z1212⟩,⟨Z2053,Z6871,Z2053,Z2053⟩,⟨(R u57 Z2950 57),Z7763,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4407,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1387,Z5557,Z1387,Z1387⟩,⟨Z2318,Z7124,Z2318,Z2318⟩,Z3317⟩,⟨⟨Z895,Z4648,Z895,Z895⟩,⟨(R u96 Z1584 96),Z5792,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2613,(R Z7401 u80 80),Z2613,Z2613⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨(R u117 Z1905 117),Z6644,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2821 53),Z7624,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4211 u103 103),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),Z5417,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6953,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3038 121),Z7812,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1431 96),(R (R Z5671 u42 42) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2356,Z7167,Z2356,Z2356⟩,Z3373⟩,⟨⟨Z948,Z5073,Z948,Z948⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6008,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2671,(R Z7435 u80 80),Z2671,Z2671⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z5079,Z958,Z958⟩,⟨Z1680,Z6129,Z1680,Z1680⟩,⟨Z2684,(R Z7446 u80 80),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z171 68),Z3837,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,(R Z5259 u103 103),Z1122,Z1122⟩,⟨Z1928,Z6680,Z1928,Z1928⟩,⟨(R u117 Z2843 117),Z7649,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4219,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5429,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6966,Z2194,Z2194⟩,⟨Z3066,Z7834,Z3066,Z3066⟩⟩,⟨⟨(R u78 Z695 78),(R Z4534 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1455,(R (R (R Z5712 u42 42) u103 103) u106 106),Z1455,Z1455⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7197 u80 80),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R (R Z5128 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1760 u106 106),(R Z6308 u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2726 53),(R Z7476 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z225,Z3878,Z225,Z225⟩,⟨Z1151,Z5284,Z1151,Z1151⟩,⟨Z1968,(R Z6781 u80 80),Z1968,Z1968⟩,⟨(R u128 Z2903 128),Z7694,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u79 Z526 79),Z4305,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1322,Z5479,Z1322,Z1322⟩,⟨Z2233,Z7023,Z2233,Z2233⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z748 79),(R (R Z4558 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1509,(R (R Z5744 u103 103) u124 124),Z1509,Z1509⟩,⟨(R (R Z2448 u103 103) u112 112),Z7259,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),Z5157,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1822 4),Z6408,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),Z7533,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4124,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1182,Z5332,Z1182,Z1182⟩,⟨Z2003,Z6843,Z2003,Z2003⟩,⟨(R u121 Z2933 121),Z7746,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4367,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1349,(R (R Z5539 u103 103) u124 124),Z1349,Z1349⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7080 u80 80),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z849 65),(R (R Z4587 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1545 78),(R (R Z5767 u42 42) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7340,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3795,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1092,Z5206,Z1092,Z1092⟩,⟨(R u68 Z1860 68),Z6541,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2788 117),Z7592,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4179 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1223 96),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2079 u103 103),Z6881,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z3000 57),Z7783,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4420,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1393,(R Z5584 u124 124),Z1393,Z1393⟩,⟨Z2325,Z7134,Z2325,Z2325⟩,Z3331⟩,⟨⟨(R u114 Z908 114),Z4714,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5814 u124 124),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2645,(R Z7414 u80 80),Z2645,Z2645⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z967,Z5088,Z967,Z967⟩,⟨(R u65 Z1698 65),(R Z6176 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2692 u50 50),(R Z7450 u80 80),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨Z175,Z3859,Z175,Z175⟩,⟨Z1126,(R (R Z5265 u103 103) u124 124),Z1126,Z1126⟩,⟨Z1939,Z6719,Z1939,Z1939⟩,⟨Z2878,Z7673,Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4244 u124 124),Z440,Z440⟩,⟨Z1300,(R (R (R Z5454 u42 42) u103 103) u106 106),Z1300,Z1300⟩,⟨Z2211,Z6978,Z2211,Z2211⟩,⟨(R Z3073 u64 64),Z7843,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4539 u103 103),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1471,(R (R (R Z5716 u42 42) u103 103) u106 106),Z1471,Z1471⟩,⟨(R u48 Z2404 48),Z7221,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5138 u42 42) u103 103) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1787,(R Z6320 u80 80),Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R Z7481 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3882,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1156,(R Z5310 u124 124),Z1156,Z1156⟩,⟨Z1973,Z6794,Z1973,Z1973⟩,⟨(R u57 Z2914 57),Z7702,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z543,(R Z4326 u103 103),Z543,Z543⟩,⟨Z1330,Z5502,Z1330,Z1330⟩,⟨Z2237,Z7029,Z2237,Z2237⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z4573 u42 42) u106 106),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 Z1528 96),(R (R Z5750 u103 103) u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u48 Z2459 48),Z7275,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z5170,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),Z6453,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),Z7549,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4142,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1195,(R (R Z5353 u42 42) u106 106),Z1195,Z1195⟩,⟨(R u48 Z2035 48),Z6853,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2938 121),Z7754,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4379 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1365,(R (R Z5543 u42 42) u106 106),Z1365,Z1365⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7092,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,(R u128 Z3246 128)⟩,⟨⟨Z864,(R Z4609 u124 124),Z864,Z864⟩,⟨Z1566,(R (R Z5782 u42 42) u106 106),Z1566,Z1566⟩,⟨(R u114 Z2601 114),Z7380,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3803,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1099,Z5213,Z1099,Z1099⟩,⟨Z1871,Z6552,Z1871,Z1871⟩,⟨(R u53 Z2808 53),Z7599,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4190,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,Z5388,Z1235,Z1235⟩,⟨Z2083,(R Z6934 u80 80),Z2083,Z2083⟩,⟨(R u57 Z3010 57),Z7789,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4475 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1404,(R Z5659 u103 103),Z1404,Z1404⟩,⟨Z2344,Z7142,Z2344,Z2344⟩,Z3351⟩,⟨⟨Z928,(R Z4724 u124 124),Z928,Z928⟩,⟨(R u79 Z1595 79),Z5834,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2659,(R Z7423 u80 80),Z2659,Z2659⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z5101,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R Z6236 u80 80),Z1712,Z1712⟩,⟨Z2698,(R Z7457 u80 80),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z186 1),Z3863,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1130,(R (R Z5269 u42 42) u106 106),Z1130,Z1130⟩,⟨Z1948,Z6734,Z1948,Z1948⟩,⟨(R u128 Z2890 128),Z7679,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u78 Z472 78),Z4250,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1310,(R Z5462 u103 103),Z1310,Z1310⟩,⟨Z2219,Z6995,Z2219,Z2219⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z703 78),(R (R Z4544 u103 103) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1495,(R (R Z5722 u103 103) u124 124),Z1495,Z1495⟩,⟨Z2412,Z7235,Z2412,Z2412⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R Z5145 u103 103) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1799,(R Z6336 u80 80),Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z7501,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3886,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1167,(R (R Z5317 u42 42) u106 106),Z1167,Z1167⟩,⟨Z1982,Z6814,Z1982,Z1982⟩,⟨(R u57 Z2920 57),Z7719,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4340,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1337,(R Z5521 u103 103),Z1337,Z1337⟩,⟨Z2241,Z7050,Z2241,Z2241⟩,Z3183⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R (R Z4577 u42 42) u106 106) u124 124),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u78 Z1534 78),(R (R Z5757 u42 42) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2467 48),Z7284,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5190 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1837 4),Z6493,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z7567,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4149 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R Z5368 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2044 48),Z6865,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7759,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z618,Z4385,Z618,Z618⟩,⟨Z1373,(R (R Z5549 u42 42) u106 106),Z1373,Z1373⟩,⟨Z2308,Z7115,Z2308,Z2308⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R Z887 u50 50),Z4636,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1580 96),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7395,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,(R Z5224 u103 103),Z1103,Z1103⟩,⟨(R u53 Z1885 53),Z6561,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z7618,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4198,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z5409 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2105 u42 42),(R Z6940 u80 80),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z3014 57),Z7803,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4506,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1421 96),(R (R Z5668 u42 42) u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2348,Z7158,Z2348,Z2348⟩,Z3357⟩,⟨⟨Z940,(R (R Z5063 u42 42) u106 106),Z940,Z940⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5972 u80 80),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2663 u113 113),(R Z7430 u80 80),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5107,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1739,Z6284,Z1739,Z1739⟩,⟨(R u53 Z2721 53),(R Z7469 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,(R (R Z5275 u42 42) u106 106),Z1137,Z1137⟩,⟨Z1961,Z6745,Z1961,Z1961⟩,⟨Z2898,Z7690,Z2898,Z2898⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4273 u42 42) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1316,(R (R (R Z5470 u42 42) u106 106) u124 124),Z1316,Z1316⟩,⟨Z2224,Z7004,Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z744 79),(R Z4552 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1499,(R (R Z5729 u103 103) u124 124),Z1499,Z1499⟩,⟨Z2439,Z7244,Z2439,Z2439⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3722,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R Z5153 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1815,(R Z6344 u80 80),Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z7518,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z291,(R Z3962 u124 124),Z291,Z291⟩,⟨Z1177,Z5328,Z1177,Z1177⟩,⟨Z1998,Z6825,Z1998,Z1998⟩,⟨(R u57 Z2928 57),Z7727,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4359 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1341,(R (R (R Z5532 u42 42) u103 103) u106 106),Z1341,Z1341⟩,⟨(R u48 Z2259 48),(R Z7072 u80 80),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3211⟩,⟨⟨Z833,(R (R Z4582 u42 42) u106 106),Z833,Z833⟩,⟨(R u96 Z1539 96),(R (R Z5763 u42 42) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7304 u80 80),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3787,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1087,(R Z5197 u103 103),Z1087,Z1087⟩,⟨(R u68 Z1853 68),Z6521,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7583,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4171,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1216 96),(R (R Z5373 u42 42) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2068,Z6874,Z2068,Z2068⟩,⟨(R u57 Z2953 57),Z7766,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4411 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1388,Z5558,Z1388,Z1388⟩,⟨Z2319,Z7126,Z2319,Z2319⟩,Z3319⟩,⟨⟨(R u114 Z897 114),Z4695,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5793 u124 124),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2623,(R Z7405 u80 80),Z2623,Z2623⟩,Z3551⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3831,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,(R Z5247 u103 103),Z1115,Z1115⟩,⟨(R u117 Z1907 117),Z6656,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),Z7640,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4212 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z5420 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6961,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3039 121),Z7819,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1432 96),Z5703,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u48 Z2362 48),Z7185,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3375⟩,⟨⟨Z950,Z5074,Z950,Z950⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6020,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2673,(R Z7438 u80 80),Z2673,Z2673⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3623,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,Z5080,Z961,Z961⟩,⟨(R u65 Z1689 65),Z6145,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2689 u50 50),(R Z7447 u80 80),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u68 Z172 68),Z3839,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R Z5260 u103 103),Z1123,Z1123⟩,⟨Z1931,Z6692,Z1931,Z1931⟩,⟨(R u117 Z2845 117),Z7657,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4224,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,Z5430,Z1282,Z1282⟩,⟨Z2196,Z6967,Z2196,Z2196⟩,⟨Z3067,Z7835,Z3067,Z3067⟩⟩,⟨⟨(R u78 Z696 78),(R Z4535 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1459,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1459,Z1459⟩,⟨Z2401,(R Z7198 u80 80),Z2401,Z2401⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5130,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,(R Z6309 u80 80),Z1765,Z1765⟩,⟨(R u53 Z2727 53),(R Z7477 u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z228,Z3879,Z228,Z228⟩,⟨Z1152,Z5287,Z1152,Z1152⟩,⟨Z1970,(R Z6782 u80 80),Z1970,Z1970⟩,⟨Z2904,Z7699,Z2904,Z2904⟩⟩,⟨⟨(R u79 Z531 79),Z4314,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1325,Z5480,Z1325,Z1325⟩,⟨Z2234,Z7024,Z2234,Z2234⟩,Z3158⟩,⟨⟨(R u79 Z749 79),(R (R Z4560 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1518,(R Z5745 u103 103),Z1518,Z1518⟩,⟨(R u48 Z2455 48),Z7261,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3443⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨(R u117 Z1056 117),Z5163,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),Z6409,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7535,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z310,Z4126,Z310,Z310⟩,⟨Z1186,Z5338,Z1186,Z1186⟩,⟨Z2030,Z6845,Z2030,Z2030⟩,⟨(R u121 Z2934 121),Z7748,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4368,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,(R Z5540 u103 103),Z1358,Z1358⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7087,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3237⟩,⟨⟨(R u65 Z851 65),(R (R Z4588 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1546 78),(R (R Z5779 u42 42) u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7350,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1093,Z5207,Z1093,Z1093⟩,⟨(R u68 Z1862 68),Z6545,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2789 117),Z7594,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4182,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1226 96),(R (R Z5380 u42 42) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6895,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3001 57),Z7784,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4470 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1394,(R Z5585 u124 124),Z1394,Z1394⟩,⟨Z2332,Z7139,Z2332,Z2332⟩,Z3337⟩,⟨⟨Z911,Z4718,Z911,Z911⟩,⟨Z1590,Z5816,Z1590,Z1590⟩,⟨Z2646,(R Z7417 u80 80),Z2646,Z2646⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z968,(R (R Z5092 u42 42) u106 106),Z968,Z968⟩,⟨(R u65 Z1700 65),Z6193,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2693 114),(R Z7451 u80 80),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3860,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,(R Z5266 u103 103),Z1127,Z1127⟩,⟨Z1942,Z6725,Z1942,Z1942⟩,⟨(R Z2880 u64 64),Z7674,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4246,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1302,(R Z5456 u103 103),Z1302,Z1302⟩,⟨Z2212,Z6982,Z2212,Z2212⟩,⟨(R Z3074 u64 64),Z7844,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4540 u103 103),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1472,(R Z5717 u103 103),Z1472,Z1472⟩,⟨(R u48 Z2406 48),Z7223,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z5139 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1788,(R Z6325 u80 80),Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R Z7483 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3883,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1158,(R Z5311 u124 124),Z1158,Z1158⟩,⟨Z1974,Z6800,Z1974,Z1974⟩,⟨(R u57 Z2916 57),Z7706,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z546,(R Z4327 u103 103),Z546,Z546⟩,⟨Z1331,(R Z5506 u124 124),Z1331,Z1331⟩,⟨Z2238,Z7031,Z2238,Z2238⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z4574 u42 42) u106 106),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5752 u103 103),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u48 Z2461 48),Z7279,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z5171,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),Z6469,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),Z7552,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,Z4143,Z334,Z334⟩,⟨Z1198,Z5361,Z1198,Z1198⟩,⟨(R u48 Z2038 48),Z6857,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2940 121),Z7755,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4380 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1367,(R (R Z5546 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2295,Z7104,Z2295,Z2295⟩,(R u128 Z3247 128)⟩,⟨⟨Z865,Z4614,Z865,Z865⟩,⟨Z1568,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1568,Z1568⟩,⟨(R u114 Z2602 114),Z7383,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,Z5214,Z1100,Z1100⟩,⟨(R u53 Z1874 53),Z6553,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),Z7600,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4192,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),Z5389,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),(R Z6936 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),Z7791,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4476 u42 42) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1415 u32 32),(R (R Z5663 u42 42) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2345,Z7146,Z2345,Z2345⟩,Z3352⟩,⟨⟨Z932,Z4730,Z932,Z932⟩,⟨(R u79 Z1596 79),Z5837,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2660 u113 113),(R Z7424 u80 80),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5103,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1734 u42 42),Z6244,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u114 Z2704 114),(R Z7458 u80 80),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,(R (R Z5272 u42 42) u106 106),Z1132,Z1132⟩,⟨Z1950,Z6736,Z1950,Z1950⟩,⟨Z2892,Z7682,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z478 78),Z4251,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1311,(R (R Z5464 u42 42) u106 106),Z1311,Z1311⟩,⟨Z2220,Z6996,Z2220,Z2220⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4546 u103 103),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1496,(R Z5723 u103 103),Z1496,Z1496⟩,⟨Z2413,Z7238,Z2413,Z2413⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3718,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5148 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1805,(R Z6337 u80 80),Z1805,Z1805⟩,⟨(R u117 Z2739 117),Z7506,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z3931 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1172,Z5319,Z1172,Z1172⟩,⟨Z1984,Z6818,Z1984,Z1984⟩,⟨(R u57 Z2921 57),Z7720,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4354,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1338,(R (R Z5522 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2242,(R Z7068 u80 80),Z2242,Z2242⟩,(R u128 Z3197 128)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u78 Z1536 78),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2469 48),Z7287,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R Z5191 u124 124),Z1070,Z1070⟩,⟨(R u4 Z1838 4),Z6496,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7574,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4150 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R Z5369 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2047 48),Z6866,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z7760,Z2946,Z2946⟩⟩,⟨⟨Z619,Z4392,Z619,Z619⟩,⟨Z1375,(R (R Z5550 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2313,Z7122,Z2313,Z2313⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R Z888 u50 50),(R Z4640 u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1581 96),(R (R (R Z5787 u42 42) u106 106) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7399 u80 80),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3828,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,(R (R Z5225 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u53 Z1888 53),Z6577,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2819 53),Z7619,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4199,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5410,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),(R Z6941 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3036 121),Z7805,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4510,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1425 96),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u48 Z2350 48),Z7160,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3359⟩,⟨⟨Z941,Z5071,Z941,Z941⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5989,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2665 u113 113),(R Z7431 u80 80),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5112 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u114 Z1741 114),(R Z6296 u80 80),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u53 Z2722 53),(R Z7471 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1138,(R (R Z5276 u42 42) u106 106),Z1138,Z1138⟩,⟨Z1963,Z6761,Z1963,Z1963⟩,⟨(R u128 Z2899 128),Z7691,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4274 u42 42) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1317,(R (R Z5471 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2225,Z7005,Z2225,Z2225⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z745 79),(R (R Z4553 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1500,(R Z5730 u103 103),Z1500,Z1500⟩,⟨(R u79 Z2440 79),Z7245,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3729,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1816 u103 103),Z6361,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2744 117),Z7520,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3971,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1179,(R Z5329 u103 103),Z1179,Z1179⟩,⟨Z1999,Z6826,Z1999,Z1999⟩,⟨(R u57 Z2929 57),Z7735,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4360 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1344,(R Z5533 u103 103),Z1344,Z1344⟩,⟨(R u48 Z2261 48),(R Z7076 u80 80),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z4584 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5764 u42 42) u106 106),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R (R u48 Z2478 48) u64 64),Z7317,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3789,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1088,(R (R Z5198 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u68 Z1854 68),Z6524,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7584,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4174,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1217 96),(R (R Z5374 u42 42) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2072,Z6875,Z2072,Z2072⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7773,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4415,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1389,(R Z5563 u124 124),Z1389,Z1389⟩,⟨Z2321,Z7131,Z2321,Z2321⟩,Z3321⟩,⟨⟨(R u114 Z899 114),(R Z4700 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1586 96),Z5794,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2634,(R Z7408 u80 80),Z2634,Z2634⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3832,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1117,(R (R Z5248 u42 42) u106 106),Z1117,Z1117⟩,⟨(R u117 Z1914 117),Z6660,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2833 117),Z7641,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4214 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z5421 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3040 121),Z7824,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4518 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1444 u124 124),Z5704,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u78 Z2383 78),(R Z7189 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3378⟩,⟨⟨Z952,Z5076,Z952,Z952⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6061,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2674,(R Z7439 u80 80),Z2674,Z2674⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z964,Z5086,Z964,Z964⟩,⟨(R u65 Z1692 65),Z6148,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2690 u50 50),(R Z7448 u80 80),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u68 Z173 68),Z3854,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R Z5263 u103 103),Z1124,Z1124⟩,⟨Z1935,Z6704,Z1935,Z1935⟩,⟨(R u117 Z2847 117),Z7661,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4238,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R (R Z5444 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2198,Z6976,Z2198,Z2198⟩,⟨Z3068,Z7837,Z3068,Z3068⟩⟩,⟨⟨(R u78 Z697 78),(R Z4536 u103 103),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1469,(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),Z1469,Z1469⟩,⟨(R u48 Z2402 48),(R Z7199 u80 80),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z5135 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1770,(R Z6312 u80 80),Z1770,Z1770⟩,⟨(R u53 Z2728 53),(R Z7479 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3880,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1153,Z5290,Z1153,Z1153⟩,⟨Z1971,(R Z6789 u80 80),Z1971,Z1971⟩,⟨(R u128 Z2905 128),Z7700,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u79 Z532 79),Z4315,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1328,(R Z5485 u124 124),Z1328,Z1328⟩,⟨Z2235,Z7027,Z2235,Z2235⟩,Z3175⟩,⟨⟨(R u79 Z750 79),(R (R Z4569 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5748 u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u48 Z2456 48),Z7262,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),Z5164,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),Z6425,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,Z7536,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z315 79),Z4134,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1189,Z5339,Z1189,Z1189⟩,⟨(R u48 Z2032 48),Z6850,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2935 121),Z7751,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4374,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,(R Z5541 u103 103),Z1363,Z1363⟩,⟨(R (R Z2292 u106 106) u124 124),Z7089,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u65 Z854 65),Z4604,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1553,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1553,Z1553⟩,⟨(R u114 Z2598 114),Z7357,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3800,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1097,(R Z5211 u103 103),Z1097,Z1097⟩,⟨(R u68 Z1863 68),Z6548,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,Z7595,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z4186,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1228 96),(R (R Z5381 u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6914,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3002 57),Z7787,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4473 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1398,Z5586,Z1398,Z1398⟩,⟨Z2336,Z7140,Z2336,Z2336⟩,Z3339⟩,⟨⟨Z917,Z4719,Z917,Z917⟩,⟨(R u79 Z1591 79),(R Z5829 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2649,(R Z7418 u80 80),Z2649,Z2649⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,Z5094,Z969,Z969⟩,⟨(R u65 Z1703 65),Z6212,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2695 114),(R Z7455 u80 80),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3861,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,(R Z5267 u103 103),Z1128,Z1128⟩,⟨Z1945,Z6726,Z1945,Z1945⟩,⟨(R Z2881 u64 64),Z7675,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4247,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1305,(R Z5459 u103 103),Z1305,Z1305⟩,⟨Z2213,Z6986,Z2213,Z2213⟩,⟨(R Z3075 u64 64),Z7846,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z4542 u103 103) u124 124),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1473,(R Z5720 u103 103),Z1473,Z1473⟩,⟨(R u48 Z2407 48),Z7224,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z5140 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1789,(R Z6328 u80 80),Z1789,Z1789⟩,⟨(R u53 Z2735 53),(R Z7484 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3884,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1161,Z5312,Z1161,Z1161⟩,⟨Z1975,Z6812,Z1975,Z1975⟩,⟨(R u57 Z2917 57),Z7715,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4330 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1335,(R Z5507 u124 124),Z1335,Z1335⟩,⟨Z2239,(R Z7038 u80 80),Z2239,Z2239⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z4575 u42 42) u106 106),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 Z1530 96),(R (R Z5753 u42 42) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2463 48),Z7280,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3479⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z5185,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1834 4),Z6471,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),Z7554,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4146 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5363 u42 42) u103 103) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,Z6860,Z2040,Z2040⟩,⟨(R u121 Z2941 121),Z7756,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4382 u42 42) u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1369,(R (R Z5547 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2302,Z7107,Z2302,Z2302⟩,Z3263⟩,⟨⟨Z875,Z4632,Z875,Z875⟩,⟨Z1571,(R (R Z5784 u42 42) u106 106),Z1571,Z1571⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7388,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,(R Z5219 u124 124),Z1101,Z1101⟩,⟨(R u53 Z1877 53),Z6557,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2810 53),Z7601,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z384 u80 80),Z4194,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u57 Z1242 57),Z5395,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),(R Z6937 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3012 57),Z7794,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4499,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1419 u32 32),(R (R Z5664 u42 42) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2346,Z7149,Z2346,Z2346⟩,Z3353⟩,⟨⟨Z935,Z5058,Z935,Z935⟩,⟨Z1597,(R Z5866 u124 124),Z1597,Z1597⟩,⟨(R Z2661 u113 113),(R Z7428 u80 80),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z5105 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6253,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u114 Z2705 114),(R Z7465 u80 80),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,(R (R Z5273 u42 42) u106 106),Z1134,Z1134⟩,⟨Z1954,Z6738,Z1954,Z1954⟩,⟨(R u128 Z2893 128),Z7683,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4252,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1312,(R (R Z5465 u42 42) u106 106),Z1312,Z1312⟩,⟨Z2221,Z6998,Z2221,Z2221⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z742 79),(R Z4548 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1497,(R Z5724 u103 103),Z1497,Z1497⟩,⟨Z2415,Z7242,Z2415,Z2415⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5149 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1813 u103 103),(R Z6340 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2740 117),Z7510,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z277,Z3958,Z277,Z277⟩,⟨Z1174,Z5325,Z1174,Z1174⟩,⟨Z1986,Z6821,Z1986,Z1986⟩,⟨(R u57 Z2922 57),Z7723,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4355,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1339,Z5528,Z1339,Z1339⟩,⟨(R u48 Z2248 48),(R Z7070 u80 80),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u128 Z3200 128)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4580 u42 42) u106 106) u124 124),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1537 96),(R (R Z5759 u42 42) u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u48 Z2472 48),Z7290,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3784,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1076,Z5192,Z1076,Z1076⟩,⟨(R u68 Z1848 68),Z6509,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2782 117),Z7576,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4152 u42 42) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1210 96),(R Z5371 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u48 Z2050 48),Z6869,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2947 57),Z7761,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4406,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1381,Z5551,Z1381,Z1381⟩,⟨Z2316,Z7123,Z2316,Z2316⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R Z890 u50 50),Z4644,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5788 u42 42) u106 106),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7400 u80 80),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,(R Z5232 u124 124),Z1108,Z1108⟩,⟨(R u117 Z1903 117),Z6584,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2820 53),Z7623,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4210 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5415 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R Z6942 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),Z7809,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4513 u42 42) u103 103) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1426 96),(R (R Z5670 u42 42) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u48 Z2351 48),Z7164,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3372⟩,⟨⟨Z943,Z5072,Z943,Z943⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5992,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2666,(R Z7434 u80 80),Z2666,Z2666⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5113,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u114 Z1744 114),(R Z6300 u80 80),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2724 53),(R Z7474 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1143,Z5277,Z1143,Z1143⟩,⟨Z1965,Z6776,Z1965,Z1965⟩,⟨(R u128 Z2900 128),Z7692,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4276 u42 42) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1319,(R (R Z5472 u42 42) u106 106),Z1319,Z1319⟩,⟨Z2228,Z7018,Z2228,Z2228⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z746 79),(R (R Z4554 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1505,(R Z5731 u103 103),Z1505,Z1505⟩,⟨(R u79 Z2443 79),Z7252,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5155 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1817 u103 103),Z6377,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2745 117),Z7525,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4122,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1180,(R (R Z5330 u42 42) u106 106),Z1180,Z1180⟩,⟨Z2000,Z6833,Z2000,Z2000⟩,⟨(R u121 Z2930 121),Z7738,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4362,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1346,(R Z5534 u103 103),Z1346,Z1346⟩,⟨(R Z2266 u42 42),(R Z7077 u80 80),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z843 65),(R (R Z4585 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R u48 Z2479 48) u64 64),Z7329,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3792,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1090,Z5199,Z1090,Z1090⟩,⟨(R u68 Z1857 68),Z6533,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7586,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4175,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1219 96),(R (R Z5377 u42 42) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6878,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2979 121),Z7779,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4416,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1390,Z5564,Z1390,Z1390⟩,⟨Z2322,Z7132,Z2322,Z2322⟩,Z3323⟩,⟨⟨Z901,Z4703,Z901,Z901⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5795,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2635,(R Z7412 u80 80),Z2635,Z2635⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,Z5254,Z1118,Z1118⟩,⟨(R u117 Z1917 117),Z6664,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2834 117),Z7646,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4216 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5423,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u106 106),Z6964,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3041 121),Z7827,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4520 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1447,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1447,Z1447⟩,⟨(R u78 Z2384 78),(R Z7191 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3382⟩,⟨⟨Z954,(R Z5077 u103 103),Z954,Z954⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6077,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2675,(R Z7441 u80 80),Z2675,Z2675⟩,Z3606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26306 ok26306)
