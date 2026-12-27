import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s22724 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 33538124849165) (lf 1022408384407977998) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040648847) (lf 990888681219162132) (lf 16040648847) (lf 16040648847)) (lf 13577312605488242360368)) (node (node (lf 1384601) (lf 112156897542149) (lf 1384601) (lf 1384601)) (node (lf 16174686381) (lf 1022439171941974048) (lf 16174686381) (lf 16174686381)) (node (lf 12691792317210438467608) (lf 1153043560464629782) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 13872496543863466164312)) (node (node (lf 945853788618670227) (lf 131953878499386) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9224227824150620029098) (lf 1022438074980466758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018337) (lf 1153049058693939232) (lf 53332690018337) (lf 53332690018337)) (lf 17248952545)) (node (node (lf 11476967587) (lf 1135019268364009548) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 1044913185855012878) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117024664621465800) (lf 8191327247407931654200) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309885))) (node (node (node (lf 1138823) (lf 1474565) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 124805710135316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078755344) (lf 17180524564) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 974931)) (node (node (lf 11476885643) (lf 1144031962157006934) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995749) (lf 1022418281623388198) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825608357357895706) (lf 6125057710773940551712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445854497302006923448)) (node (node (lf 2214797333) (lf 131956025983066) (lf 2214797333) (lf 2214797333)) (node (lf 2072765) (lf 5903597691702104670220) (lf 2072765) (lf 2072765)) (node (lf 1153045214564942040) (lf 1153043561404153892) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293453)) (node (node (lf 10846892702916925472774) (lf 126455917625444) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646665) (lf 6936768483318561112078) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 1153030369009254462) (lf 1958091) (lf 1958091)) (lf 3260753))) (node (node (node (lf 1351813) (lf 98967589584903) (lf 1351813) (lf 1351813)) (node (lf 97318524510351) (lf 1022413882503069718) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836805) (lf 8560009908611962896406) (lf 14832836805) (lf 14832836805)) (lf 1859795)) (node (node (lf 1215980696489771014) (lf 1117019160485757030) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12013854871) (lf 1022435874480783408) (lf 12013854871) (lf 12013854871)) (node (lf 15101305051) (lf 1153018272367902752) (lf 15101305051) (lf 15101305051)) (lf 141304224522429)) (node (node (lf 14698111115) (lf 9297942734051098345516) (lf 14698111115) (lf 14698111115)) (node (lf 12819341473) (lf 8191029985643268849676) (lf 12819341473) (lf 12819341473)) (node (lf 108203214782563847118798918) (lf 8560118009296671146032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277079)) (node (node (lf 3825541157) (lf 1117004865827799116) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 1153043559927758862) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 8191345279398627213400) (lf 8389501005) (lf 8389501005)) (lf 3408225))) (node (node (node (lf 335877) (lf 123157383012448) (lf 335877) (lf 335877)) (node (lf 62125695688749) (lf 1022425977399590938) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215052822) (lf 8191183113528157863958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121147479)) (node (node (lf 5436219409) (lf 139649654702126) (lf 5436219409) (lf 5436219409)) (node (lf 12416622745) (lf 1022435875286089788) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 882793493264105504) (lf 69825498701915) (lf 69825498701915)) (lf 141304358756543)) (node (node (lf 120958896783500) (lf 837768498414829614) (lf 120958896783500) (lf 120958896783500)) (node (lf 17248493729) (lf 792710505600253964) (lf 17248493729) (lf 17248493729)) (node (lf 66528037642343) (lf 1153030368069730352) (lf 66528037642343) (lf 66528037642343)) (lf 3457325)) (node (node (lf 3959791659) (lf 1022407284762116108) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 828750296124751892) (lf 44535388872717) (lf 44535388872717)) (lf 16175194343) (lf 3441009)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 1022424877082640398) (lf 95119232770189) (lf 95119232770189)) (node (lf 130855441318030) (lf 1044936275599491092) (lf 130855441318030) (lf 130855441318030)) (lf 141303419347121)) (node (node (lf 1138699) (lf 1080976068271767559) (lf 1138699) (lf 1138699)) (node (lf 8855234388183685070992) (lf 1022413883442593828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384969) (lf 1153009475872096282) (lf 14564384969) (lf 14564384969)) (lf 136905775325369)) (node (node (lf 1237015) (lf 123158993305676) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 124809468690512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555735073) (lf 8191147092427720228900) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 1135024765922148438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 8559964868217642598414) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 1153029269363392572) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227973))) (node (node (node (lf 1204363) (lf 12483354682) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 124807320944660) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586579) (lf 140752253059092) (lf 6107586579) (lf 6107586579)) (lf 2023669)) (node (node (lf 9887652990688889487364) (lf 1080983766396960858) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9002857885867424759972) (lf 124805710479398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066907) (lf 738678305187987488) (lf 122610245066907) (lf 122610245066907)) (lf 1007707)) (node (node (lf 5972959257) (lf 15033204832) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 675616911396077580) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564909216) (lf 8560081975002093977638) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244303)) (node (node (lf 11745435815) (lf 1080990366486626406) (lf 11745435815) (lf 11745435815)) (node (lf 7047028807) (lf 1153022669206519822) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 1153049060707205182) (lf 2056395) (lf 2056395)) (lf 3211609))) (node (node (node (lf 188423) (lf 1035922479140667399) (lf 188423) (lf 188423)) (node (lf 105015240155279) (lf 124804636737558) (lf 105015240155279) (lf 105015240155279)) (node (lf 120960776290500) (lf 1153011674626949142) (lf 120960776290500) (lf 120960776290500)) (lf 2007157)) (node (node (lf 11745222795) (lf 1135043454599921784) (lf 11745222795) (lf 11745222795)) (node (lf 855785096216887446) (lf 140754334122032) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 139103053766861) (lf 8560118000500578123808) (lf 139103053766861) (lf 139103053766861)) (lf 9445872513899808129212)) (node (node (lf 12684894363) (lf 98967590043692) (lf 12684894363) (lf 12684894363)) (node (lf 17248542905) (lf 6051252709085342334988) (lf 17248542905) (lf 17248542905)) (node (lf 131407277777063) (lf 846773492338098224) (lf 131407277777063) (lf 131407277777063)) (lf 3244321)) (node (node (lf 7046897705) (lf 1035951066443448416) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 828744798566531092) (lf 1679563) (lf 1679563)) (node (lf 16175177901) (lf 1153049062720471132) (lf 16175177901) (lf 16175177901)) (lf 3391845))) (node (node (node (lf 335897) (lf 131953476034672) (lf 335897) (lf 335897)) (node (lf 11216124826914795126824) (lf 1044959918455324698) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311441649815) (lf 1153024868766679062) (lf 119311441649815) (lf 119311441649815)) (lf 17114800375)) (node (node (lf 10805715085) (lf 14631207002) (lf 10805715085) (lf 10805715085)) (node (lf 2039993) (lf 140754334220348) (lf 2039993) (lf 2039993)) (node (lf 15101321431) (lf 1153030366995988512) (lf 15101321431) (lf 15101321431)) (lf 9408965512754617893054)) (node (node (lf 1297089471455625232) (lf 1008908583192756282) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1153025970829459616) (lf 828739302619283468) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 66528037642341) (lf 8191345257408394657840) (lf 66528037642341) (lf 66528037642341)) (lf 3244337)) (node (node (lf 11611234467) (lf 1022420478901846028) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 1044923081459761172) (lf 121509793800333) (lf 121509793800333)) (lf 17114718439) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 130304007577765) (lf 1022438071222370318) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 1044938474622779412) (lf 62127843418185) (lf 62127843418185)) (lf 1085498367919587504)) (node (node (lf 5033287691) (lf 1144026464598868044) (lf 5033287691) (lf 5033287691)) (node (lf 12148170915) (lf 1022425978070679588) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 8560081968405024210970) (lf 16711950553) (lf 16711950553)) (lf 141303956185305)) (node (node (lf 14429659287) (lf 119861129461846) (lf 14429659287) (lf 14429659287)) (node (lf 12685107381) (lf 1044959922616074328) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490653) (lf 8560118002699601379364) (lf 141302345490653) (lf 141302345490653)) (lf 3227913)) (node (node (lf 99517413499043) (lf 1080983769416859738) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504451858438) (lf 6493974567954688507918) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 909387) (lf 999902477678149692) (lf 909387) (lf 909387)) (lf 3211591))) (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 124809065988116) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 8559982887014198624278) (lf 1728659) (lf 1728659)) (lf 2007219)) (node (node (lf 9731940491) (lf 123152013983749) (lf 9731940491) (lf 9731940491)) (node (lf 1098981675520925860) (lf 140752723427366) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9224371956382669815962) (lf 747685504442744864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056411)) (node (node (lf 14563877015) (lf 16107044964) (lf 14563877015) (lf 14563877015)) (node (lf 1564847) (lf 828739301008375820) (lf 1564847) (lf 1564847)) (node (lf 1892579) (lf 1153024869840420902) (lf 1892579) (lf 1892579)) (lf 3195157)) (node (node (lf 15503581351) (lf 1135039059573309552) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 1153029266276384782) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 8191345269503022563398) (lf 1941613) (lf 1941613)) (lf 3359067))) (node (node (node (lf 1237127) (lf 1080959575597105159) (lf 1237127) (lf 1237127)) (node (lf 105015105904783) (lf 1130525562327777302) (lf 105015105904783) (lf 105015105904783)) (node (lf 134155184308420) (lf 6789194535126662774806) (lf 134155184308420) (lf 134155184308420)) (lf 16980582645)) (node (node (lf 2214731791) (lf 131952938975276) (lf 2214731791) (lf 2214731791)) (node (lf 1107989974287171734) (lf 124806918438968) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1843421) (lf 8117414157129253093408) (lf 1843421) (lf 1843421)) (lf 14093884496544902529086)) (node (node (lf 14832607387) (lf 1135006073687605292) (lf 14832607387) (lf 14832607387)) (node (lf 12685090993) (lf 8560009903114404757516) (lf 12685090993) (lf 12685090993)) (node (lf 135805189808295) (lf 8560136023695180660784) (lf 135805189808295) (lf 135805189808295)) (lf 3227941)) (node (node (lf 15637749927) (lf 1117019159478976612) (lf 15637749927) (lf 15637749927)) (node (lf 1663171) (lf 999881586956746772) (lf 1663171) (lf 1663171)) (lf 1135039063399170220) (lf 3457383))) (node (node (node (lf 1187975) (lf 139650057429118) (lf 1187975) (lf 1187975)) (node (lf 11216124826914660876304) (lf 1022413883174158368) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976533143) (lf 8560172038198548529174) (lf 122609976533143) (lf 122609976533143)) (lf 17114783975)) (node (node (lf 1543675923) (lf 16107602032) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 1022425980218163268) (lf 16711622837) (lf 16711622837)) (node (lf 17114587355) (lf 1044923081460154400) (lf 17114587355) (lf 17114587355)) (lf 141304358904033)) (node (node (lf 1297089471455625232) (lf 1135009372759359546) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4765294659) (lf 1153025967607234572) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 8560136028093227171896) (lf 66528037642313) (lf 66528037642313)) (lf 3211577)) (node (node (lf 11745452171) (lf 1022435872064864268) (lf 11745452171) (lf 11745452171)) (node (lf 1062962225558880396) (lf 90165322481684) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114718383) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 9060515845) (lf 548899) (lf 548899)) (node (lf 130304812884109) (lf 124804636262420) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192721) (lf 1044942872669356052) (lf 62128917192721) (lf 62128917192721)) (lf 974965)) (node (node (lf 13624254603) (lf 1035945571099918422) (lf 13624254603) (lf 13624254603)) (node (lf 1466515) (lf 1022439172210409508) (lf 1466515) (lf 1466515)) (node (lf 9150593986187843141784) (lf 1044919782925271066) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 9445854497302812360920)) (node (node (lf 1677910037) (lf 139652339056726) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 140752723869788) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490593) (lf 882795692287361060) (lf 141302345490593) (lf 141302345490593)) (lf 3178765)) (node (node (lf 810742502000967812) (lf 1080987067951743072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503777987) (lf 1153009475066789902) (lf 15503777987) (lf 15503777987)) (node (lf 1941707) (lf 1153040264479834172) (lf 1941707) (lf 1941707)) (lf 3375437))) (node (node (node (lf 172037) (lf 16644104312) (lf 172037) (lf 172037)) (node (lf 91277957880799342247591950) (lf 17181728788) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698569923) (lf 7231844335302459260950) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 13758505101) (lf 131948912345095) (lf 13758505101) (lf 13758505101)) (node (lf 12819308695) (lf 1130506872374657072) (lf 12819308695) (lf 12819308695)) (node (lf 68725718605901) (lf 6936768493214165762080) (lf 68725718605901) (lf 68725718605901)) (lf 68726792364093)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1044912086343385100) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 140748629082150) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326229)) (node (node (lf 3288670247) (lf 1144052855897833596) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 8560262105793049591822) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 140751984590928) (lf 7584194605) (lf 7584194605)) (lf 3490139))) (node (node (node (lf 139271) (lf 112162266734668) (lf 139271) (lf 139271)) (node (lf 8781505959783715651726) (lf 1022413882771505178) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 8191147084731138834454) (lf 48934106488855) (lf 48934106488855)) (lf 2007221)) (node (node (lf 3288473613) (lf 119858445107246) (lf 3288473613) (lf 3288473613)) (node (lf 171531867463720) (lf 140752723574840) (lf 171531867463720) (lf 171531867463720)) (node (lf 2072797) (lf 7305766425083811184672) (lf 2072797) (lf 2072797)) (lf 141304358953183)) (node (node (lf 14832607373) (lf 8855419034664868462636) (lf 14832607373) (lf 14832607373)) (node (lf 17248526513) (lf 8191093036038052151308) (lf 17248526513) (lf 17248526513)) (node (lf 9076870067985174806694) (lf 882802289357127728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211559)) (node (node (lf 12416589993) (lf 124803965157388) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 84667764260884) (lf 14698504331) (lf 14698504331)) (lf 7584210991) (lf 3457387))) (node (node (node (lf 1187973) (lf 1144016568994218042) (lf 1187973) (lf 1187973)) (node (lf 11879702673) (lf 1022425977802244128) (lf 11879702673) (lf 11879702673)) (node (lf 9076798001593970114710) (lf 140747555340310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023655)) (node (node (lf 12013723795) (lf 117660227125306) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1044959921273897028) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332690051161) (lf 1153040262600785952) (lf 53332690051161) (lf 53332690051161)) (lf 17249050865)) (node (node (lf 15100813457) (lf 1008918478797406284) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 1153049057351761932) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404873) (lf 972878680488017976) (lf 132506789404873) (lf 132506789404873)) (lf 3359035)) (node (node (lf 1417261) (lf 140752723214348) (lf 1417261) (lf 1417261)) (node (lf 14966939847) (lf 828759092217905172) (lf 14966939847) (lf 14966939847)) (lf 62129454063665) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (node (lf 90673421238059478307651596) (lf 1022413881966198798) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845455) (lf 1044931877552914452) (lf 16040845455) (lf 16040845455)) (lf 13577312604388730732592)) (node (node (lf 1646745) (lf 112156897542151) (lf 1646745) (lf 1646745)) (node (lf 132503030833297) (lf 1044959918857977888) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900403601495359512) (lf 1153049058022850582) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496543863466164280)) (node (node (lf 1243006692703223812) (lf 139650460008506) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227824150620029082) (lf 1044959921408114758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332689952801) (lf 1153012775078117412) (lf 53332689952801) (lf 53332689952801)) (lf 9482770506747171700960)) (node (node (lf 12013838499) (lf 1144026467618766924) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 140747017977870) (lf 13758931139) (lf 13758931139)) (node (lf 1117024664621465768) (lf 1153043562746331192) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3350935))) (node (node (node (lf 1204359) (lf 1474693) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 124806381305876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078722576) (lf 999917870841004052) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 974899)) (node (node (lf 13624369291) (lf 1008926172358901850) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447589) (lf 1022420480646676518) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825607806998102042) (lf 6789140497428692369440) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9445854496202495295672)) (node (node (lf 3825410069) (lf 136354072559706) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 6493893502061884063756) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764448) (lf 1153049058962374692) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326221)) (node (node (lf 88859811084653856798556166) (lf 131953475846244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 792711605111881742) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 140750239694910) (lf 1958059) (lf 1958059)) (lf 3342673))) (node (node (node (lf 1613957) (lf 98967590330412) (lf 1613957) (lf 1613957)) (node (lf 105015240155303) (lf 1022418280549646358) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443482329) (lf 1153009475603660822) (lf 16443482329) (lf 16443482329)) (lf 1859763)) (node (node (lf 9961448974183116652550) (lf 1144040758250029158) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819161239) (lf 1022439173015715888) (lf 12819161239) (lf 12819161239)) (node (lf 14832853197) (lf 828750297735561248) (lf 14832853197) (lf 14832853197)) (lf 9445872513900345131228)) (node (node (lf 14698373275) (lf 918833291573428268) (lf 14698373275) (lf 14698373275)) (node (lf 17248542909) (lf 8559964867118130970636) (lf 17248542909) (lf 17248542909)) (node (lf 108203214782563847118798886) (lf 1153022671488221232) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293463)) (node (node (lf 7046766629) (lf 9150621000632472748108) (lf 7046766629) (lf 7046766629)) (node (lf 1044953874296258756) (lf 1153049057485979662) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389500973) (lf 1153042465382170712) (lf 8389500973) (lf 8389500973)) (lf 3473761))) (node (node (node (lf 204817) (lf 12080414727) (lf 204817) (lf 204817)) (node (lf 62125695688721) (lf 124804905173018) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110881991) (lf 8560117995003019984918) (lf 122610110881991) (lf 122610110881991)) (lf 8523800679)) (node (node (lf 9731956877) (lf 12483723322) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 1022439173821022268) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 8560172043696106668064) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106334)) (node (node (lf 120958896832652) (lf 1144013273076580398) (lf 120958896832652) (lf 120958896832652)) (node (lf 17248428193) (lf 8191147079233580695564) (lf 17248428193) (lf 17248428193)) (node (lf 62129454243913) (lf 1044931877553176624) (lf 62129454243913) (lf 62129454243913)) (lf 3457327)) (node (node (lf 3959808043) (lf 1022408384273760268) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 882793492458504212) (lf 51132727140365) (lf 51132727140365)) (lf 17114734831) (lf 3457393)))) (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (node (lf 103915460059277) (lf 1022425976594284558) (lf 103915460059277) (lf 103915460059277)) (node (lf 130856783528078) (lf 140749836845076) (lf 130856783528078) (lf 130856783528078)) (lf 141303419314353)) (node (node (lf 1006739467) (lf 1080976069815566412) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1022418281489170468) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 6789140494130157486106) (lf 16711885015) (lf 16711885015)) (lf 136905641238745)) (node (node (lf 1252013892092182534) (lf 13691027532) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1548349) (lf 127558583386192) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 8560081973902582349860) (lf 53332287299617) (lf 53332287299617)) (lf 3383707)) (node (node (lf 1351717) (lf 1144031965176905814) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 1153003977508569102) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1117024664621220008) (lf 1153030368875036732) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3260741))) (node (node (node (lf 1335435) (lf 13691314252) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 124807723646996) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761491) (lf 140752387293204) (lf 1761491) (lf 1761491)) (lf 2056437)) (node (node (lf 9887797105876965343236) (lf 1117012563415990362) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098981675520925874) (lf 1022435873809694758) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675210) (lf 8560027928508030550048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007675)) (node (node (lf 5973155865) (lf 138553498501216) (lf 5973155865) (lf 5973155865)) (node (lf 1564859) (lf 720652908340871180) (lf 1564859) (lf 1564859)) (node (lf 1153045214430691488) (lf 1153018272770555942) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3260687)) (node (node (lf 11745419427) (lf 1117019163505655910) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 8191201123528620867598) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 8560181070686570725444) (lf 2056363) (lf 2056363)) (lf 3227993))) (node (node (node (lf 319495) (lf 1080958476085460999) (lf 319495) (lf 319495)) (node (lf 131403519221903) (lf 1022435872735952918) (lf 131403519221903) (lf 131403519221903)) (node (lf 134155184308434) (lf 7305658333195195957270) (lf 134155184308434) (lf 134155184308434)) (lf 8389599349)) (node (node (lf 783705509597364358) (lf 1144050653854679160) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1107989974287270054) (lf 1022420481854636088) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14832853197) (lf 1153022670414479392) (lf 14832853197) (lf 14832853197)) (lf 9335178535360133824700)) (node (node (lf 14832378011) (lf 1035926881885274156) (lf 14832378011) (lf 14832378011)) (node (lf 12819243169) (lf 6493974566855176880140) (lf 12819243169) (lf 12819243169)) (node (lf 135805324288199) (lf 7969840213335401267248) (lf 135805324288199) (lf 135805324288199)) (lf 3277089)) (node (node (lf 11342766245) (lf 1080987063388242016) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 891795194289242132) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 1153049062854688862) (lf 16980484301) (lf 16980484301)) (lf 3424613))) (node (node (node (lf 598041) (lf 136351522422791) (lf 598041) (lf 598041)) (node (lf 91882494582086001678942224) (lf 140752723329050) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 8191210135125922136086) (lf 135804250415255) (lf 135804250415255)) (lf 16712130791)) (node (node (lf 11879456909) (lf 15033860192) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 1022424880303865918) (lf 16711622825) (lf 16711622825)) (node (lf 17114603743) (lf 972865486348484640) (lf 17114603743) (lf 17114603743)) (lf 17249067261)) (node (node (lf 158336117121048) (lf 102266661797946) (lf 158336117121048) (lf 158336117121048)) (node (lf 1153025970829394080) (lf 1153022669072302092) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 62129454227529) (lf 1153042462697816112) (lf 62129454227529) (lf 62129454227529)) (lf 3260721)) (node (node (lf 12550774955) (lf 1022424876948422668) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 140748226035732) (lf 130305886822541) (lf 130305886822541)) (lf 1958119) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 103915728511117) (lf 1044959917650018318) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192781) (lf 140750105313300) (lf 62128917192781) (lf 62128917192781)) (lf 1153054011731837104)) (node (node (lf 9597722763) (lf 981902375571374166) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 124805576261668) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 1153018271965249562) (lf 15101272217) (lf 15101272217)) (lf 141303956185273)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (node (lf 12685107373) (lf 140752723837016) (lf 12685107373) (lf 12685107373)) (node (lf 123710025212065) (lf 8191201135623248773156) (lf 123710025212065) (lf 123710025212065)) (lf 3260681)) (node (node (lf 6641602578041397330052) (lf 1117012566435889242) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430052551) (lf 720654011073822734) (lf 14430052551) (lf 14430052551)) (node (lf 109412288176133264657432618) (lf 140750105477180) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3227975))) (node (node (node (lf 1597603) (lf 1106020) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 124809334456340) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 1153006177068728342) (lf 14698602707) (lf 14698602707)) (lf 2056439)) (node (node (lf 11610988683) (lf 1035951066443415557) (lf 11610988683) (lf 11610988683)) (node (lf 12416606375) (lf 140754334040102) (lf 12416606375) (lf 12416606375)) (node (lf 1810525) (lf 8560036935707285307424) (lf 1810525) (lf 1810525)) (lf 2056379)) (node (node (lf 14563942553) (lf 16643981412) (lf 14563942553) (lf 14563942553)) (node (lf 2089151) (lf 846753699786293260) (lf 2089151) (lf 2089151)) (node (lf 1859779) (lf 1153025969352065062) (lf 1859779) (lf 1859779)) (lf 3227925)) (node (node (lf 8486285992611741450374) (lf 1144046258828066928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1153030365788028942) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 8560280150977884684358) (lf 7584194661) (lf 7584194661)) (lf 3391835))) (node (node (node (lf 1368199) (lf 1116988374160179246) (lf 1368199) (lf 1368199)) (node (lf 7010555477762724118670) (lf 1044959918186889238) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 6936768487716607623190) (lf 1761367) (lf 1761367)) (lf 2040053)) (node (node (lf 3288473615) (lf 139649520484396) (lf 3288473615) (lf 3288473615)) (node (lf 1107989973884518550) (lf 1022435875017654328) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101305037) (lf 8191201133424225517600) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902398014)) (node (node (lf 12684894349) (lf 1144013272942362668) (lf 12684894349) (lf 12684894349)) (node (lf 12685090977) (lf 1153009474932572172) (lf 12685090977) (lf 12685090977)) (node (lf 9076870068535266394310) (lf 1153024870511509552) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260709)) (node (node (lf 11879653541) (lf 1144040757645852772) (lf 11879653541) (lf 11879653541)) (node (lf 1794251) (lf 1044917583901540372) (lf 1794251) (lf 1794251)) (lf 1957999) (lf 3309929))) (node (node (node (lf 1253511) (lf 918836587625283642) (lf 1253511) (lf 1253511)) (node (lf 11879702701) (lf 1022418281220735008) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 8191246163922941165590) (lf 135804116066455) (lf 135804116066455)) (lf 17114783959)) (node (node (lf 1812111379) (lf 16644472952) (lf 1812111379) (lf 1812111379)) (node (lf 16711622825) (lf 124807723745348) (lf 16711622825) (lf 16711622825)) (node (lf 17114587351) (lf 140748226428960) (lf 17114587351) (lf 17114587351)) (lf 17249067249)) (node (node (lf 1319065) (lf 1144016572014116922) (lf 1319065) (lf 1319065)) (node (lf 5033746499) (lf 882782498147827724) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642281) (lf 1153024871048380472) (lf 66528037642281) (lf 66528037642281)) (lf 3227961)) (node (node (lf 12550758563) (lf 1022438071088152588) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472097464460) (lf 1044925280483049492) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1958063) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726469) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 124804904730644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716473473078755400) (lf 1044943972181000212) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 958563)) (node (node (lf 10403045515) (lf 1080981565829988359) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 1044959919126413348) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189211) (lf 140747823775770) (lf 52233044189211) (lf 52233044189211)) (lf 9445854497302812360888)) (node (node (lf 2214797335) (lf 123159932829786) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 1044959923018727518) (lf 16980091067) (lf 16980091067)) (node (lf 141302345474265) (lf 8560172045895129923620) (lf 141302345474265) (lf 141302345474265)) (lf 3195149)) (node (node (lf 810742502202318980) (lf 1117015864970772576) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023044291) (lf 738668409583337486) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 1153042463503122492) (lf 1941675) (lf 1941675)) (lf 3178833))) (node (node (node (lf 303109) (lf 16912539772) (lf 303109) (lf 303109)) (node (lf 91277957943849737030778894) (lf 1022405086409916438) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 720658409120333846) (lf 14698569875) (lf 14698569875)) (lf 2056419)) (node (node (lf 13758734477) (lf 136347495727111) (lf 13758734477) (lf 13758734477)) (node (lf 12416508055) (lf 1022424879364341808) (lf 12416508055) (lf 12416508055)) (node (lf 68725987057741) (lf 7231916398394055458848) (lf 68725987057741) (lf 68725987057741)) (lf 14020088513050675347548)) (node (node (lf 12550627475) (lf 136354877866086) (lf 12550627475) (lf 12550627475)) (node (lf 17114325167) (lf 5903633720499123699724) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 1153049059096592422) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162391)) (node (node (lf 3825541159) (lf 1008918473428697164) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1153040261392826382) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 999920069864292432) (lf 8389501029) (lf 8389501029)) (lf 3195229))) (node (node (node (lf 204807) (lf 119858848129114) (lf 204807) (lf 204807)) (node (lf 8781505959783715618958) (lf 1022418280818081818) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641372183) (lf 1153018271696814102) (lf 52232641372183) (lf 52232641372183)) (lf 2023543)) (node (node (lf 5435957261) (lf 11677761582) (lf 5435957261) (lf 5435957261)) (node (lf 1405189058262794264) (lf 1022424880169648188) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16980353229) (lf 855771895499833376) (lf 16980353229) (lf 16980353229)) (lf 141304358953151)) (node (node (lf 103364831690892) (lf 8855473077860397006892) (lf 103364831690892) (lf 103364831690892)) (node (lf 17248526497) (lf 1153011673955860492) (lf 17248526497) (lf 17248526497)) (node (lf 1908841) (lf 8560172052492199690288) (lf 1908841) (lf 1908841)) (lf 3227943)) (node (node (lf 15637815465) (lf 1022399588180606988) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1044919782924828692) (lf 1679437) (lf 1679437)) (lf 8523735143) (lf 3285391))) (node (node (node (lf 1253521) (lf 963882479503720524) (lf 1253521) (lf 1253521)) (node (lf 16174686383) (lf 124805307826208) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 8191345243114743496726) (lf 1777753) (lf 1777753)) (lf 2023639)) (node (node (lf 14161207443) (lf 119859250413626) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 140752723673156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690051153) (lf 8191345248612301635616) (lf 53332690051153) (lf 53332690051153)) (lf 17249050849)) (node (node (lf 1843361) (lf 112162266447948) (lf 1843361) (lf 1843361)) (node (lf 14161600707) (lf 675618010907705358) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404841) (lf 999900278654894136) (lf 132506789404841) (lf 132506789404841)) (lf 3391803)) (node (node (lf 33538393350181) (lf 124804099375118) (lf 33538393350181) (lf 33538393350181)) (node (lf 13624729743) (lf 846773490995822612) (lf 13624729743) (lf 13624729743)) (lf 13577312605488510992464) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 1022418280012775438) (lf 97318390292645) (lf 97318390292645)) (node (lf 130856783528134) (lf 140749299908628) (lf 130856783528134) (lf 130856783528134)) (lf 141303419363505)) (node (node (lf 1646761) (lf 112159246549068) (lf 1646761) (lf 1646761)) (node (lf 16174686377) (lf 140752723378208) (lf 16174686377) (lf 16174686377)) (node (lf 12691900407449987383320) (lf 720660608143589402) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 13872496543863466033208)) (node (node (lf 151734014066692) (lf 117661435084876) (lf 151734014066692) (lf 151734014066692)) (node (lf 9224227824150619963546) (lf 140752723689542) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800657) (lf 6789194542823244169252) (lf 53332555800657) (lf 53332555800657)) (lf 3227907)) (node (node (lf 11476983971) (lf 981902378591273046) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 675618014800035854) (lf 13758963909) (lf 13758963909)) (node (lf 1080992019110232232) (lf 1153049060304551992) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3547567))) (node (node (node (lf 1335431) (lf 1474567) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 124806918242324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461164236816) (lf 999920069864292372) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 679987)) (node (node (lf 7453250302387237781643) (lf 119855693725786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 1022424878693253158) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350219) (lf 7010501426313609642016) (lf 122610379350219) (lf 122610379350219)) (lf 1024123)) (node (node (lf 5972893717) (lf 138553095848026) (lf 5972893717) (lf 5972893717)) (node (lf 16980091053) (lf 639588118269378572) (lf 16980091053) (lf 16980091053)) (node (lf 9445746397716005191840) (lf 6789194543922755797030) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162383)) (node (node (lf 10847144904496058220550) (lf 136351522422884) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 1153018271159943182) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 1153042463637340222) (lf 1859787) (lf 1859787)) (lf 3424599))) (node (node (node (lf 1105927) (lf 918828887084204039) (lf 1105927) (lf 1105927)) (node (lf 97318524477583) (lf 1022424877619511318) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449541) (lf 738672807629848598) (lf 16443449541) (lf 16443449541)) (lf 1728691)) (node (node (lf 1215997189231337478) (lf 1135039056553410672) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 16577454231) (lf 1044959919931719728) (lf 16577454231) (lf 16577454231)) (node (lf 16980353243) (lf 7969822190140798730272) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345131196)) (node (node (lf 981886983751221386) (lf 981883686356729900) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308721) (lf 1153003977374351372) (lf 12819308721) (lf 12819308721)) (node (lf 108203214755541699262988326) (lf 7231970450385677025328) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178785)) (node (node (lf 3825606697) (lf 9298276023513268551766) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 693636807732150292) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 1153043564893814872) (lf 16980517101) (lf 16980517101)) (lf 3490145))) (node (node (node (lf 335889) (lf 126455917625351) (lf 335889) (lf 335889)) (node (lf 62125695672361) (lf 1022435873004388378) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881943) (lf 1153022669743390742) (lf 122610110881943) (lf 122610110881943)) (lf 8523800663)) (node (node (lf 10805715087) (lf 13691682892) (lf 10805715087) (lf 10805715087)) (node (lf 1515689) (lf 1044959920737026108) (lf 1515689) (lf 1515689)) (node (lf 69825364451415) (lf 891800692518862880) (lf 69825364451415) (lf 69825364451415)) (lf 9445881521099734106302)) (node (node (lf 1318945) (lf 918836590645182522) (lf 1318945) (lf 1318945)) (node (lf 855787295642878112) (lf 8560081960708442816524) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 62129454243881) (lf 140749300170800) (lf 62129454243881) (lf 62129454243881)) (lf 3178801)) (node (node (lf 3154468875) (lf 1022413881831981068) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 87966299193364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1974511) (lf 3482023)))) (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 103915728511141) (lf 124804099866638) (lf 103915728511141) (lf 103915728511141)) (node (lf 130856783495310) (lf 972880879511109652) (lf 130856783495310) (lf 130856783495310)) (lf 1153054011731837160)) (node (node (lf 1812045835) (lf 1117004866834595916) (lf 1812045835) (lf 1812045835)) (node (lf 1482931) (lf 1022420480512458788) (lf 1482931) (lf 1482931)) (node (lf 14564384921) (lf 6789194537325686030362) (lf 14564384921) (lf 14564384921)) (lf 136905641238713)) (node (node (lf 10256777027746147745798) (lf 138552156323916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570860077) (lf 17181728848) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600517712) (lf 1153018272636338212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 10773096719422698307588) (lf 1008926175378800730) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027736542807803314182) (lf 1153006176531857422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909421) (lf 972880879511273532) (lf 909421) (lf 909421)) (lf 3342661))) (node (node (node (lf 1597579) (lf 14362402902) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 124807857881108) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794259) (lf 140753058463764) (lf 1794259) (lf 1794259)) (lf 2007267)) (node (node (lf 81000834017446539126980612) (lf 1135026961925505114) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098979476296319140) (lf 1044959919260631078) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675162) (lf 1153011675298037792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072827)) (node (node (lf 10805780631) (lf 139653010145376) (lf 10805780631) (lf 10805780631)) (node (lf 12819325103) (lf 738667307118788620) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 8560118003799113007142) (lf 827491) (lf 827491)) (lf 3326223)) (node (node (lf 127005338427555) (lf 1144040761269928038) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 1153024868229808142) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 8191345268403510935620) (lf 1663147) (lf 1663147)) (lf 3277145))) (node (node (node (lf 581639) (lf 1144008871808172039) (lf 581639) (lf 581639)) (node (lf 105015105904807) (lf 1022438071759241238) (lf 105015105904807) (lf 105015105904807)) (node (lf 134154915823812) (lf 8191102048734865047574) (lf 134154915823812) (lf 134154915823812)) (lf 8121131109)) (node (node (lf 1187857) (lf 12081004588) (lf 1187857) (lf 1187857)) (node (lf 1107989974287270038) (lf 1022424879901212728) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101305037) (lf 846764696245076000) (lf 15101305037) (lf 15101305037)) (lf 2089087)) (node (node (lf 12684845197) (lf 1080962878159061036) (lf 12684845197) (lf 12684845197)) (node (lf 17248542897) (lf 7231844329804901122060) (lf 17248542897) (lf 17248542897)) (node (lf 128108608413863) (lf 8117414165925346115632) (lf 128108608413863) (lf 128108608413863)) (lf 3326241)) (node (node (lf 11879653543) (lf 8855473106447699329120) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 82468740972564) (lf 14698520779) (lf 14698520779)) (lf 16980484269) (lf 3457381))) (node (node (node (lf 598057) (lf 138550545711111) (lf 598057) (lf 598057)) (node (lf 11216124826914795126800) (lf 1022407286104293408) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976631447) (lf 1153025968278323222) (lf 122609976631447) (lf 122609976631447)) (lf 16712130775)) (node (node (lf 11879587985) (lf 1474660) (lf 11879587985) (lf 11879587985)) (node (lf 12416622761) (lf 124807321092158) (lf 12416622761) (lf 12416622761)) (node (lf 14967070935) (lf 990879885126402080) (lf 14967070935) (lf 14967070935)) (lf 141304358969585)) (node (node (lf 158336117121040) (lf 1080966177230815290) (lf 158336117121040) (lf 158336117121040)) (node (lf 1153025970560958624) (lf 8191201122429109239820) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 62129454227497) (lf 1153043562209460272) (lf 62129454227497) (lf 62129454227497)) (lf 3309873)) (node (node (lf 11745452195) (lf 1022425976460066828) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472097464516) (lf 828752495148040212) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16040911023) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 12080701445) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 140752723230734) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 140750239547412) (lf 62127843418129) (lf 62127843418129)) (lf 1153054011731804336)) (node (node (lf 10403029131) (lf 1008923973335646294) (lf 10403029131) (lf 10403029131)) (node (lf 1532083) (lf 1022435873675477028) (lf 1532083) (lf 1532083)) (node (lf 16711885001) (lf 1153024869035114522) (lf 16711885001) (lf 16711885001)) (lf 141303956054201)) (node (node (lf 963853893275631750) (lf 14362116182) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548475) (lf 1022439175968505948) (lf 1548475) (lf 1548475)) (node (lf 141302345490649) (lf 8560136017098110894116) (lf 141302345490649) (lf 141302345490649)) (lf 3293449)) (node (node (lf 774711505958748292) (lf 1144034164200161370) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503794375) (lf 8191075022739054264334) (lf 15503794375) (lf 15503794375)) (node (lf 1958125) (lf 8117540273311982485564) (lf 1958125) (lf 1958125)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 15436144742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 124809468690452) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134467) (lf 6493974572352735019030) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 13758472331) (lf 1135030260460388448) (lf 13758472331) (lf 13758472331)) (node (lf 12416606359) (lf 1022418282294476848) (lf 12416606359) (lf 12416606359)) (node (lf 53332555817037) (lf 1153012774809681952) (lf 53332555817037) (lf 53332555817037)) (lf 2072701)) (node (node (lf 14564139161) (lf 16912449636) (lf 14564139161) (lf 14564139161)) (node (lf 17114325167) (lf 882782497342128140) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 1153029267886997542) (lf 1859747) (lf 1859747)) (lf 3277077)) (node (node (lf 1384489) (lf 1135043457619820664) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 999877188910710798) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 990910671452045392) (lf 8389533805) (lf 8389533805)) (lf 3440987))) (node (node (node (lf 1630343) (lf 1135002772669693998) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651750) (lf 140752723296278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106587207) (lf 7231916392896497319958) (lf 48934106587207) (lf 48934106587207)) (lf 16712114357)) (node (node (lf 5435957263) (lf 12081020974) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 1022438074040942648) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 1153024869437767712) (lf 16980353229) (lf 16980353229)) (lf 14093884496544365527102)) (node (node (lf 14832377997) (lf 8265060173910305767468) (lf 14832377997) (lf 14832377997)) (node (lf 17248526521) (lf 7231862344203410636812) (lf 17248526521) (lf 17248526521)) (node (lf 9076870068535266394278) (lf 8560145030894435418160) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309861)) (node (node (lf 12416524453) (lf 1144050653250650212) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 140747554865172) (lf 1663115) (lf 1663115)) (lf 7584211047) (lf 3359083))) (node (node (node (lf 1384583) (lf 1008908577555300357) (lf 1384583) (lf 1384583)) (node (lf 132503030849709) (lf 1022420480244023328) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571270) (lf 1153030366324899862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089207)) (node (node (lf 1812127763) (lf 16912908412) (lf 1812127763) (lf 1812127763)) (node (lf 16711622809) (lf 1022435875822960708) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 8117540257918819696672) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17249067233)) (node (node (lf 15100813465) (lf 963882482523619404) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 1044912086343876620) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205487591464) (lf 1153025970560024632) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277113)) (node (node (lf 12550758539) (lf 1022439170599796748) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 140748494503956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 11543830572) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 124805307432980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632368042000) (lf 122052099571732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 958547)) (node (node (lf 11476787339) (lf 1080981567373705302) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 140752723410980) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 1153043560733065242) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9445854497302812229816)) (node (node (lf 3825410071) (lf 14630551642) (lf 3825410071) (lf 3825410071)) (node (lf 1548469) (lf 140752723886174) (lf 1548469) (lf 1548469)) (node (lf 141302345474209) (lf 1044925280483409956) (lf 141302345474209) (lf 141302345474209)) (lf 3244301)) (node (node (lf 1368103) (lf 1135030263480287328) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1153011674090078222) (lf 15503909063) (lf 15503909063)) (node (lf 1958115) (lf 1153043563014766652) (lf 1958115) (lf 1958115)) (lf 3211601))) (node (node (node (lf 565253) (lf 17046741118) (lf 565253) (lf 565253)) (node (lf 97318524510375) (lf 1022407285433204758) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832836819) (lf 7969714098252183502870) (lf 14832836819) (lf 14832836819)) (lf 2056403)) (node (node (lf 7527046280383705464964) (lf 139647037456484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577405095) (lf 1022425978875985968) (lf 16577405095) (lf 16577405095)) (node (lf 1567320846489067596) (lf 792721500716531744) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 14020088513050675347516)) (node (node (lf 14698111123) (lf 139653412798566) (lf 14698111123) (lf 14698111123)) (node (lf 12819341497) (lf 6493929530858903093260) (lf 12819341497) (lf 12819341497)) (node (lf 1892455) (lf 6936804530807277813808) (lf 1892455) (lf 1892455)) (lf 3211543)) (node (node (lf 7046766631) (lf 1035940071327170636) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 8191345238716696985614) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 140752253059152) (lf 7315693645) (lf 7315693645)) (lf 3318163))) (node (node (node (lf 335879) (lf 123157382692869) (lf 335879) (lf 335879)) (node (lf 8781505959233624260750) (lf 1022420479841370138) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 828744800177422358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523817079)) (node (node (lf 3288604689) (lf 126455514972206) (lf 3288604689) (lf 3288604689)) (node (lf 1405189058262794264) (lf 1022425979681292348) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1826911) (lf 8560145022098342395936) (lf 1826911) (lf 1826911)) (lf 141304358887647)) (node (node (lf 120957017735308) (lf 9150620983040286703660) (lf 120957017735308) (lf 120957017735308)) (node (lf 12416589985) (lf 1153012773467504652) (lf 12416589985) (lf 12416589985)) (node (lf 62129454243941) (lf 1153029268558086192) (lf 62129454243941) (lf 62129454243941)) (lf 3309863)) (node (node (lf 15637881001) (lf 1022401787203895308) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921925) (lf 140747823333396) (lf 44535388921925) (lf 44535388921925)) (lf 7449927727) (lf 3375473))) (node (node (node (lf 1384593) (lf 981896878013235276) (lf 1384593) (lf 1384593)) (node (lf 11879686313) (lf 1022435873407041568) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769431) (lf 1153042460952985622) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 12013756563) (lf 12483067962) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 124807857963078) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051105) (lf 1153042461624074272) (lf 53332690051105) (lf 53332690051105)) (lf 17249018097)) (node (node (lf 2617548835) (lf 1080976072835465292) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 882783596853755918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803273) (lf 1044936275599687736) (lf 136905372803273) (lf 136905372803273)) (lf 3522875)) (node (node (lf 26941055082509) (lf 1022405085873045518) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966939791) (lf 882802288551657492) (lf 14966939791) (lf 14966939791)) (lf 13577312605488510992432) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 1022420479036063758) (lf 97318390292621) (lf 97318390292621)) (node (lf 122059348295822) (lf 101160438923284) (lf 122059348295822) (lf 122059348295822)) (lf 132507057856689)) (node (node (lf 7379454317793767374980) (lf 1035940073541779532) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 1022408385884373028) (lf 16174686353) (lf 16174686353)) (node (lf 15101272279) (lf 8560009910810986151962) (lf 15101272279) (lf 15101272279)) (lf 136905775456473)) (node (node (lf 151734215417860) (lf 119860458373196) (lf 151734215417860) (lf 151734215417860)) (node (lf 9224218816401005428890) (lf 124809065988176) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555800609) (lf 6936768495413189017636) (lf 53332555800609) (lf 53332555800609)) (lf 3416479)) (node (node (lf 12013887651) (lf 1008923976355545174) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 8191029986742780477454) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020816129196200) (lf 1153025970828460092) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3195205))) (node (node (node (lf 1597575) (lf 1474695) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 124807186710548) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1044956066809085972) (lf 6107619411) (lf 6107619411)) (lf 111830139851395718072385586)) (node (node (lf 1155085) (lf 119855827943514) (lf 1155085) (lf 1155085)) (node (lf 846777897163571364) (lf 1022425978204897318) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610379350171) (lf 7231862355198526914592) (lf 122610379350171) (lf 122610379350171)) (lf 1040507)) (node (node (lf 3825475609) (lf 139652607492186) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 1152999579327774732) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 6936768496512700645414) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211535)) (node (node (lf 10847144907794660253702) (lf 139650057355364) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286983) (lf 828740402130911246) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 1153043563148984382) (lf 1859755) (lf 1859755)) (lf 3178841))) (node (node (node (lf 122887) (lf 918828891043889196) (lf 122887) (lf 122887)) (node (lf 131403519221927) (lf 1022425977131155478) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269854691524) (lf 8191093041535610290198) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 9224480056518695862450)) (node (node (lf 11745239183) (lf 1144046255204073479) (lf 11745239183) (lf 11745239183)) (node (lf 16577257623) (lf 140752723509296) (lf 16577257623) (lf 16577257623)) (node (lf 1810651) (lf 8191183119025716002848) (lf 1810651) (lf 1810651)) (lf 9445872513900345000124)) (node (node (lf 10805797005) (lf 1008905284121002028) (lf 10805797005) (lf 10805797005)) (node (lf 12819308705) (lf 1153006176397639692) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563297027211302) (lf 7305757426680649449520) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211553)) (node (node (lf 7046832169) (lf 8855446081551400173658) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 720658405899026452) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 1153043565162250332) (lf 16175177933) (lf 16175177933)) (lf 3375461))) (node (node (node (lf 598033) (lf 126455917895782) (lf 598033) (lf 598033)) (node (lf 11215841098488869093392) (lf 1022438072027676698) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415303) (lf 8191201127926667378710) (lf 135804250415303) (lf 135804250415303)) (lf 7986798679)) (node (node (lf 11879456911) (lf 14362771542) (lf 11879456911) (lf 11879456911)) (node (lf 1515673) (lf 140752723607612) (lf 1515673) (lf 1515673)) (node (lf 15101321435) (lf 8560181050895361425440) (lf 15101321435) (lf 15101321435)) (lf 9445881521099197104318)) (node (node (lf 158331889188880) (lf 963872586918969402) (lf 158331889188880) (lf 158331889188880)) (node (lf 1153025970829459632) (lf 1153018271025725452) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 66527500754985) (lf 1153040263674527792) (lf 66527500754985) (lf 66527500754985)) (lf 3211569)) (node (node (lf 11745468587) (lf 1022418279878557708) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 999887084514967572) (lf 112713566560397) (lf 112713566560397)) (lf 16175194287) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 1022435872199081998) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770662473870) (lf 999902477677985812) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9445818464107210014896)) (node (node (lf 1812062219) (lf 1135019265344110668) (lf 1812062219) (lf 1812062219)) (node (lf 12550840499) (lf 1022424878559035428) (lf 12550840499) (lf 12550840499)) (node (lf 15101272265) (lf 6936768489915630878746) (lf 15101272265) (lf 15101272265)) (lf 136905641107641)) (node (node (lf 1252047977019793414) (lf 139651667968076) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 173726931304492) (lf 1022439175700070488) (lf 173726931304492) (lf 173726931304492)) (node (lf 12986944728738600517664) (lf 828752496758816804) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211529)) (node (node (lf 10773348921001831055364) (lf 119858847842394) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821732469624815622) (lf 6125039686479826386958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 990895278289190972) (lf 893003) (lf 893003)) (lf 3162439))) (node (node (node (lf 1335443) (lf 14630838362) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 15234367508) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 693636811356061718) (lf 1728707) (lf 1728707)) (lf 2007251)) (node (node (lf 9887797121270329483268) (lf 1144034161180262490) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1098981675319574692) (lf 140748629237798) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224362949183415074970) (lf 7010510433512864399392) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089211)) (node (node (lf 12416393367) (lf 15435874404) (lf 12416393367) (lf 12416393367)) (node (lf 17114325179) (lf 792710503452540940) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 1153022670817132582) (lf 843875) (lf 843875)) (lf 3178773)) (node (node (lf 15503515811) (lf 1117024661063794800) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 1153025967741452302) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 140750776565830) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342681))) (node (node (node (lf 1171591) (lf 963865986829303854) (lf 1171591) (lf 1171591)) (node (lf 96218744414351) (lf 1022439171270885398) (lf 96218744414351) (lf 96218744414351)) (node (lf 134155184259268) (lf 1153012774138593302) (lf 134155184259268) (lf 134155184259268)) (lf 8389566565)) (node (node (lf 1140973581) (lf 119858310889516) (lf 1140973581) (lf 1140973581)) (node (lf 1107986675349635222) (lf 1022425979412856888) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16980386013) (lf 7969840204539308245024) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902529118)) (node (node (lf 14832328845) (lf 1116991675178090540) (lf 14832328845) (lf 14832328845)) (node (lf 17248542881) (lf 720652911562194956) (lf 17248542881) (lf 17248542881)) (node (lf 131407143297191) (lf 8191201142220318539824) (lf 131407143297191) (lf 131407143297191)) (lf 3195173)) (node (node (lf 12416524455) (lf 1080990361923141732) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 990874387567788052) (lf 13758980235) (lf 13758980235)) (lf 15906480301) (lf 3424615))) (node (node (node (lf 79791760605869320014184452) (lf 138550545801340) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 1022408385615937568) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 8191237156723686408214) (lf 118211661586583) (lf 118211661586583)) (lf 2040055)) (node (node (lf 1204243) (lf 15436513382) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 140750239850558) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 999887084515360800) (lf 140202699612375) (lf 140202699612375)) (lf 17249067257)) (node (node (lf 1297089471455625232) (lf 1116994974249844794) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1153024871049330848) (lf 1153024868095590412) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 66527500738601) (lf 1153049059767681072) (lf 66527500738601) (lf 66527500738601)) (lf 3178809)) (node (node (lf 12550791339) (lf 124803965648908) (lf 12550791339) (lf 12550791339)) (node (lf 990904631520952460) (lf 882795691481792532) (lf 990904631520952460) (lf 990904631520952460)) (lf 2089199) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 117656804573189) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 140754333843470) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 107757508788244) (lf 62128917192777) (lf 62128917192777)) (lf 1153054011597586608)) (node (node (lf 11476770955) (lf 117656804687958) (lf 11476770955) (lf 11476770955)) (node (lf 1466531) (lf 1022438072698765348) (lf 1466531) (lf 1466531)) (node (lf 16711884953) (lf 1153025968546758682) (lf 16711884953) (lf 16711884953)) (lf 136904835801273)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 1044959922884509788) (lf 16980091067) (lf 16980091067)) (node (lf 123710025179297) (lf 1153024869706203172) (lf 123710025179297) (lf 123710025179297)) (lf 3326217)) (node (node (lf 810740302977712260) (lf 123157382725728) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023060679) (lf 8560009904213916385294) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 8191327249606954909756) (lf 1941731) (lf 1941731)) (lf 3342663))) (node (node (node (lf 106501) (lf 16107233392) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 127558583386132) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 6789122477532624715798) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 11611021453) (lf 126452897726564) (lf 11611021453) (lf 11611021453)) (node (lf 12819308711) (lf 1022420481317765168) (lf 12819308711) (lf 12819308711)) (node (lf 68725987057755) (lf 6789194540624220913696) (lf 68725987057755) (lf 68725987057755)) (lf 68727329366077)) (node (node (lf 972878685320454294) (lf 17046683748) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325103) (lf 76971182817292) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 1153030367398641702) (lf 57731139018789) (lf 57731139018789)) (lf 3293461)) (node (node (lf 2751782949) (lf 1144050656874578040) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 140747018469390) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 999917870841004112) (lf 7584194637) (lf 7584194637)) (lf 3473755))) (node (node (node (lf 57349) (lf 1144009971924451374) (lf 57349) (lf 57349)) (node (lf 8781442908838841073806) (lf 1022405086678351898) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775720983) (lf 792716003158392854) (lf 52232775720983) (lf 52232775720983)) (lf 2072821)) (node (node (lf 2214731789) (lf 117659421818926) (lf 2214731789) (lf 2214731789)) (node (lf 171527639466008) (lf 1044959920468590648) (lf 171527639466008) (lf 171527639466008)) (node (lf 1810637) (lf 7231979448788838760480) (lf 1810637) (lf 1810637)) (lf 115457101795695841518534718)) (node (node (lf 14832607393) (lf 8855355984270085161004) (lf 14832607393) (lf 14832607393)) (node (lf 12685025441) (lf 738667310071709708) (lf 12685025441) (lf 12685025441)) (node (lf 9076843046387410583718) (lf 1153025970023153712) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162407)) (node (node (lf 15637749925) (lf 9372063008604333998182) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 720660604922314772) (lf 14698504387) (lf 14698504387)) (lf 8523751535) (lf 3391851))) (node (node (node (lf 1646727) (lf 1080966172666970119) (lf 1646727) (lf 1646727)) (node (lf 11879702697) (lf 1022424878290599968) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 999881586957221910) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577781975)) (node (node (lf 10403111059) (lf 17047126142) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399003) (lf 1022438074846249028) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843297) (lf 8191327234213792120864) (lf 1843297) (lf 1843297)) (lf 17249050873)) (node (node (lf 1319057) (lf 981896881033134156) (lf 1319057) (lf 1319057)) (node (lf 13624713411) (lf 140746884251660) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803303) (lf 882806687403638840) (lf 136905372803303) (lf 136905372803303)) (lf 3309881)) (node (node (lf 6862972516324592599178) (lf 1044959917515800588) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097415308) (lf 140748628738068) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 62129722499121) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 11678048302) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 124805575901204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226405969936) (lf 127550328799252) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 958515)) (node (node (lf 13624270987) (lf 1135024762902249558) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 1022413883576811558) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961242) (lf 1153049058291286042) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9187586568371679461560)) (node (node (lf 5972893719) (lf 126458467762266) (lf 5972893719) (lf 5972893719)) (node (lf 1548461) (lf 140753059471464) (lf 1548461) (lf 1548461)) (node (lf 141302345441441) (lf 140748494864420) (lf 141302345441441) (lf 141302345441441)) (lf 3260685)) (node (node (lf 56628003282983) (lf 1144037462735044704) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 1153012773601722382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 1153049060572987452) (lf 2056431) (lf 2056431)) (lf 3244369))) (node (node (node (lf 1155205) (lf 17046757502) (lf 1155205) (lf 1155205)) (node (lf 105015240155307) (lf 1022408384944848918) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564352197) (lf 8191075027137100775446) (lf 14564352197) (lf 14564352197)) (lf 2056371)) (node (node (lf 1171471) (lf 1080990361923141639) (lf 1171471) (lf 1171471)) (node (lf 16577405079) (lf 124806381568048) (lf 16577405079) (lf 16577405079)) (node (lf 15101305051) (lf 8560081971703559094304) (lf 15101305051) (lf 15101305051)) (lf 114852565098911132447113276)) (node (node (lf 12550627467) (lf 139654083887216) (lf 12550627467) (lf 12550627467)) (node (lf 12819341489) (lf 675616915288408076) (lf 12819341489) (lf 12819341489)) (node (lf 57731273252903) (lf 828759093828583472) (lf 57731273252903) (lf 57731273252903)) (lf 3227927)) (node (node (lf 3288670245) (lf 1080976068271964236) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1153042460416114702) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 140752387293264) (lf 7315693613) (lf 7315693613)) (lf 3375457))) (node (node (node (lf 598023) (lf 123157382692871) (lf 598023) (lf 598023)) (node (lf 1450033) (lf 1022424877887946778) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 7969822184643240591382) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147495)) (node (node (lf 5436088337) (lf 131953073193006) (lf 5436088337) (lf 5436088337)) (node (lf 1515701) (lf 124807186874428) (lf 1515701) (lf 1515701)) (node (lf 53332690034775) (lf 7305793446681575456800) (lf 53332690034775) (lf 53332690034775)) (lf 141304358887615)) (node (node (lf 120958896832666) (lf 9298239971626505338924) (lf 120958896832666) (lf 120958896832666)) (node (lf 17248493745) (lf 6936768482219049484300) (lf 17248493745) (lf 17248493745)) (node (lf 66527500755045) (lf 8560181059691454447664) (lf 66527500755045) (lf 66527500755045)) (lf 3326247)) (node (node (lf 8560118009301034123428) (lf 1022405085738827788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132727140421) (lf 792721498568917012) (lf 51132727140421) (lf 51132727140421)) (lf 8523735087) (lf 3408241))) (node (node (node (lf 1646737) (lf 1008918475777507404) (lf 1646737) (lf 1646737)) (node (lf 11879686289) (lf 1022438072430329888) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 8560289131788860375062) (lf 66526963769417) (lf 66526963769417)) (lf 66527500640313)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1022435875957178438) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 1153043561135718432) (lf 53332690018385) (lf 53332690018385)) (lf 17249018081)) (node (node (lf 11208532131) (lf 1117004869854494796) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 78070694445070) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 140749837041720) (lf 136905372803241) (lf 136905372803241)) (lf 3244349)) (node (node (lf 33538393350157) (lf 1022407284896333838) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966907023) (lf 96762392346644) (lf 14966907023) (lf 14966907023)) (lf 13577312605488510795824) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p22724 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbd20d9c05303650e7e02a839e8dcb1abc37246e78d5e1b9a371c6af0dc51ba635786e89b9b1abc6e6419580820652256c6b109590c26359830889631ac425844ab8d6212aa257c6b1095d160e35885829bcf13246f346c78d5a1b1a0c4c53503110df6299837c8ab314c42ac411580a20452065c04f019502f601f80bc8aaf14c42ab45558a6215522a9c5310aa5064e0208192833701040cd41978082065a0ccc04103310e1e021838686031acc18043038d660c0a182c6b306090c1e35983068d971ab436546c98d5a1b22362c6ad0d891b0e35686c29d6b010475a4e618d62398271ac0531c6937863778de096b707fc0fd8b5a813f194c34d409d8196027404f85ae9d7f0e7c299837b0c8d10de2d381f503e6191c21ac435086e00d275eccd51b26142c6cc40a58b4e16940528e2e9d77058c0af809501793ae62ed85429d6f18b431a8698914f194c45346a38cda194c245869c8d431a8431486a285d719bc2bf82eb0d353ad603a8025032d3ace7318eb19ba61f1a757c2810449188e35286229d5b193c2dd86bd8d4a1af2755c6690bc51d863f287609d5312442244e1f8bca184a311c6bd1c3e188a753c4e50d9d3a9619882e906d93a8e2d186129d4306dc5564e899d1201ba74fc2e906560b2a2f1c5e30dc93a762f2860c9d370ba4337869a8f9b1f943e64725808e1fdc39280c09d33176c2a04e979d26108a74ac7a10fb61d2a388c7eb0e2201ba749c7a302d21e0c3a64e69884639a40374e6d80de39b40c64e918f961fcc4004e8f825e021a121c24303651f9e3d3873b8fee1cea313c7ff0fce189a389c71300dd39ee73d873e9d1b1ea4398c7f90e613a2e1d684849d1339e438747ab8f561fac743c74902e13a1625c84b710fd3a0e078810c9c331dcc3b4471b9c321c6a3f4c7f30fd2189a740c7eb0f5539fe3a28e7d8fee1c9273dc7eb0e9139e63fc871a9cef04cc07680869ceb013c739c055081139c60b2836e9cdf1c6c3fc873c914f125c34e48a5914e22940434e6d8e9e1c3a389c71302061f6c39a4e1d80de38743d64e699cd21c42735c7ab1cd31fac3cf42838506021a3a8c7eb0ea138ae09a80869bb70a1c142808688a31ab426c8dd0889311243178450900f1abc33885e90dc91f5635686571bb51e963f987a48b0710b42c145938b2617ec71587d48fa309cc12a47798fca1f42368c39d0809188e40387790d4e1b4431182fa9ccf17f412f82549ccb109c26f849c9cc7198c2ed86ce9cc3169432084ae9cbf0f4c2d74e318f6638c272ec3830069396e2f985ae9cb3171437c86c488770f241f64439877e021a1e7c6b308720c1c21d829b053a0f3a72bc74b1cab387403744398d6616b40f981f50871394e3a487738fd61dca3bbc7bd0eed394624385249c9f15342c34e4d8b8e1832725c5d70d9d38fe2f386128fb31f642c947fd8b920f4c71f47078e0e1ff2714c6a9078e17047144e498d6607bc19683048e171aa43d9870b1c6138f671e87a49c8f18c4322844a8f63173c05d82208e171ec4367870b0c321fec35d480990121ec2718c6a90942127c2c88e308dab1a9c36a4e45873a373a6f2c6571bc91f162f186e68f671a94403880b0e161c1c3fd87b31c891c2638487c49c8b128424f858f0c3a1aea721c657089539062178431006938fe2f285ae9c7b1fcc40643d187aa0f4401a4e3b8d4e1aec7118e398d4e198c2ed86d08a8f14bc2a34e378a6217ac1ce86770ab138d6298853503651ee638487b89c671ffc3d943cf87b20f5c01a43cb879e0f2c01a4ded9bda1eca3e7c7cf101938c631086ce9c5f14cc29a80349c5b1ff43ff87de8fbb374c3ee4e2b90121f72714c80b0e0e1ecc403870b0ff612e435d861d0939389e2eb8e258d4e1b42711ce1f100d1f3e3f987ce8faf1f5c2c9479985020872367c6a70d9d0f9624e83e50f6220243cc4e218f62387e40487fa8ec71f943b1423b8d4e078c194823b0dae1d8c3f2880e9c3b1f6c38945498532191c07d82cc848f014c2a4824703650ac602081cb02fe065a153c2a70c620ac270dc7311c331fe43a34e17886612b270ac0d702cd01860328061011a02a2709c28f0601384633d81149c1f0a341664dcf8cf2373a706ce0d196e072465f4e0d838a071c6644e0b82fe0652704c6590555381e02981e703d206ca702ce0519c60eac6784cdf99be339c1d18ce299bf0ea41d78cde9c0b0ecc1d78ce09c070fe4701839f06ea0fb2701c3b707d9380635981eb0b5d37fe09a83c11bf537f62f583c90b5d32866508cb3036e32aa650c1bd038632826fdc053039e021a6fcc1c505ad37de1e685ae9beb01541dd80869be734042fc8cf29be30d241a28cc09bdf0d1c1ae83611aad1d3e3fc874e8f1f1fdc3c74de18d5e19a417ac5f1066a1b92179c2f305ea021a25fc42d097e1ac42738de09bdb1c1c4054deb8e7e1fac3944de98d620f342574de78d5a172c1e686cb0c5e12ba6f2c4d90d8d378e358843309da37861e984aa9bbf1ac421984ed07a612c26eec80b0ef71ffc3bd4ddb89b21b0a6ecc6ad09b21b2a6ebc6a70f621ecc38587070ff6202c35d858d0d9d1e6e39287f70f3537562c9880b0faf1ffc3eb4dd39012201a6e8c6570d9510ee2578645060d10e62578439087600d26e7c5310bda06c42ac4dcd8cea1ba22c1c4c5095516062c080850b05) (q (ReplayFast.packedGroup 6 0x1d7a7dcc73b02153ede11380ca8a9700dc06d870488cf152c233839e9f6b035c01b804901e21c4a7d9c50b00d201947d8c1711f5f1d1c7d6c731020d3eae036806900ca1eae3d584809f531a5c1e08586881b0dc41c04407880e1032639c04d009231ca7d3c5e90dd109ae387876d04d53e962858dc48f070e043c187229f47020424c4f0380f61262265c10b002a0682261c4cb1e050f361e684c29f4318a431b844a9f3f16542d083f29f3b1e0c39c4f9b826612626e5c5f91b953e661d487108c7319e42f681b10aa90b462cc85ad04390b26168863905911d560ee83c10d2e162a0c7c17d00c601943ae87770eaa069416d855f031d3e5e24c86530cd6191a7cac43f088a191a7c8c11901e2040c7c880c09f270f241f94f6381c63d8a7c8c7330e513e3e07e86469f1b022c0604f8b81e2040a7c4c0f11e8d3e1e05487250e311c86035806700da06343aa87370e423e16081800f01513df60358067002200547be42b5857e0ad43234f838582191a7c0c7511eff1c740544f7d81523dee7a181029ef303cc0814f778e62040a7bac7550e6d3dce0be81a49edb022c7b64f719cf21c9a7a3c1031e8e04327b7c08b01853db606087271cf202aa7b5c6430c6a0b3a6eece2505f7377417d4f6983a6065a7b3c1d503293d9633782ca9e3712dc2708f1a8873010c21c4e698762142c06f8e689ec7024c05e4f618f461a0a22ec66108fa137c22e4f5f9b2e36342818cce9ebb03d40854f5b81a6034465e4f59811e03025c8c0df01aa2e425f7c73f0215108601c803d00762fba20dc41b00ce10827abc3b116153d5657f8aab0a7e2c423f8c3b70fe13d4e0be818c9ea3083c0ca4f4f8c9e38ea7a6c4d708953d2e2f581af0ab13d260818f478e621cf27a2c29506560c0a7a1c71f0e693d0632e86d29e7f04e41834f1d8cde3c7279ec1b105a53cee07b81149023204440286d50da6163430c86ba9e7319d419c86e49e6f0a5419583009e6b17ac33b839d0aa53cce1e0858a9e630cac174831506d13cbe16f8f01851a3822189c3131e010bd633a82f49e5b0a5c0d94f2b85be0a3432c8f29863a0aaa793c2e90d453c960f382209e2b19d41998f14863319d478a428f86320a3a373c5ef0dcd1b462f586d09e47024c01a4f218b861aea78fc66b0ab1384e1968e128d7f170435f4f1d8caa0bc434e428f851e0c0a78dc7b30da507d60fa83049c2707bc7094f198176173c0f382730441395e72b81669e2f1c443944f158bde1b92789c177010d3c463258ec49e1f01fc1c34e218cb2112a250ce2109413c362f786e89e170f4c2554f098bde102a783c34d0dd13c16398870c9e070f3477a4f0183d60c0277fc3cd099612ba77ec3211ba13bee2dd864f0d753be60f58e138622384a77bc32d1da53bd62e780bb07e5375e6eb849d0b1e164435d8e230d9d3bce71186bc9de3060c0c943cf82860c541e74eef8ba216ba72ec2911cba113a776c5e90ce20ee41e085529dd717a433885590aa607442c54ee98856111a773c8050d753b9607b8e109dc738cc24e4ee187021e0c0374edf813a1022313c62710153b7604d80ca9db7194c24a869c9db31c1c3f74ed783ba161276ac76d0e1d3b4e0f783009da31c3c3b6826e8fe71fcc6e546bf9c421afa767c4d30a553b361e9842d098e12aa6f2c3211bc93b2e1e4840484f309e413b80869d9312d41e387ca8987130c21684aa9d8f12d47414ec589763b0e2e086ba9d83192c75cc5c109723a64757ce210d753a7e23184989d33109c25c8e83878e1272732c1d30335380e0ed858484ff09fc13e80869be31c3c3b68270902710cc25547ff88fa1a023fcc1e305f91fde0ed8588880f168420347f39b0619fc6e247f186ea0e7a354c5ef0dc508c611887ba87cb1aa41f2409d809e027211dc5df04751fae02a8e028fcb14bc75c47e380923a0a3edc52f1d311f662e48eae8487014c12147d3852a3a7a3e5c6a91cc91f261a38df08a8b14bc2a245398a5a14e22a0c52f0a81063e01d818e831b00ec0c64381807a0e02056c037015902a601b80a8815700dc05540af806e02ba086c0490219043e024810e8217012408540c3808e030a060c0470181031602380c48347012c0d141a5809606920d0c04b0341041e01c8106834f012c0d3410580720412081c03902050e36026838c871f01341c7438b809a0e2a1c8c04d07211b4e35386d28a8714bc2a147bd8ffe1f223c5c7db0f151d4e3ed87528e3f1f6c38f476b8fb61daa395c7db0e551e863ed87a08f2b1f6c3ca401b8fd6006a3c4c7eb0f111d6e3f5875a8e7f1fac39f47338fd61cca3c9c7eb0f251eee3f287d88f5f1f943f147a38fe61fc23c6c7f30f951e0e3c1878c8f2f1e0c3d747878f061e8a3c2c7830f2d1e063de87d28efb1ef43c0476d8f7a1db23aec7bd0eb91d563de87548eaf1fe43dd47178ff21e1a38ac7f70ead01be38b806e8e1f1c54037470d8e1e01ba382c70d00dd006e382801a8daf1df43c288130dad0bee35582fa85fb1aac17e46bb8d4a1aea35fc6a50d7d1b5e35386d689431aa425044a38d52128a24ec6a90939127e354849e8a7714b429d4eab8d5e3aaa2f1c6af0bc539662e38e1e8f8b1abc3e246ad8d5a3962708c0511c21091e0e682469ba31ab46e84de58d5a379270bc6b11c2d384e3598e129c17072c70542f58d5e) (ReplayFast.packedGroup 6 0x42ae26390a9885a12ba853c3e307c235342208d44a14b0d846a950a382323aaa7b6c0cf1ed942861ef8f9ca13f022c06780c09f23022c0678f90a13b3f0c08a509b87fe351a84cc1031f731cc43a381669d57040c7dc872e8ddb1bb475550978e8e05c284ac0f11c35424e1ef83809f333e6465c909301be3522849cf991972424c27b81690e8e1cc4243909309262fec08180ef01e2045462950939f3232e40908bfaa12310b4256483d907e20f40434f998a3e354a152c04d1f31008600f8023010d007600e8021010d0a7e152829f0c8d3e1673c8f849bf3048c6fc8fbb9f76041a847c0491cad42367e1906a86ef0ddc1c3508b809a0dc47705089801e040a843c29f032d42160ee8586a1071fc4840c5eb0aa941fe0908f78a0fb025c04c85aea0f711948175079807205c43a387490e6241de3888009020541d611980c29ffb072c7fe50738e92059a389c0390e2541c601c812507621c4a837c3710a7e0e32363c08b07c202b2267c4cf0cae1b1a817c1311e751e4601f80e9010d1c5e1c087170f213e7e20383c9080a3e7c1fdc5f3205d092e1fd84010b5d0906120824b0b5d41b60798f9ca0d704c42328114a0d31c3c833c77705ad41960798e8d824a040c746848088db11b407d8114a0c7070416b506187a612ba82fc1b30056032a82ec42b0916194c226505b82323e2282cc7951caa00141c54e1b82d2386c0815057811e030a82aca210a7e28b2829c45914a541462fc9002a09f026c717504d94ca142c53150498b4e4122171c2e3142d412e02880531ed528360688a0ca093088c7b48220a08f17e453d5045943a410e0928a7c9bb3173431683251bb141061f080db015d40fe0a7815514ad40f60918102a0770464078810a938715744e150398a6240964d089a50ac2268a750d02515f20eac5854a87950e3a8454d5037802a063281ac60b0b0140ce0948121146140b62d3902d0c82190c3168053056238bc15582bb020140c6071902f8126032a816c041007e088a815c0d7202302340544f698a6a3da2807c5310cfe40424d5d00f135540a656f850b15c12a1e0e181bd150d409e01e803b151d40961d983af15e539b60be8e6c9f5b3eb4386502381ae037c4f750218e221c3438e8f858e623e1280fc7110e52030280ec59d0b4a101280dcb0b0a162c4280cc04b008e2802135c5f904d5405e54f8ac503722ab254fc1c7037a2a7a7c1c3b91f052c3e5878b070a022c22587c50b0a062c3a80aca310a1628ba809c74102191f9e08687e7090140464d589a5201f15744d7500d819e3952805ce7d01851c6e38d8168a0133ee43a24a178a6a285a4e5c9cb139215a44e649cb8abe15844e550078a6e29da802c11b0219291e0268049148d400e06e8df0a00318d432185310a6a06cc19d82cc9fff14d47e2c1d7032d1e063c0870e9f0714c42998463073d09ae116826a9d7f2c4c586850b1509393e76a82669c3b0ac412a4a1783aa065a45dc531010602042c2486b828204f401a46a38bae197471246998776393a160c04905822e2a237ce1d09010dee2ca859b04b10b06026804b17662e7c237854d0a9e154445d82c10d323f1434d42c186f6012c5cf82bb175201345d9846f0a9a2f0c160886b17750b060258b9f06f60ac45ce8a15142e01345d9846f0aa215345e182c10d4522ee0268bb300962e7c237854d178615441bd8a17142a18c415d82b117522e747c18bbb0d473e547ff8bb088df0dec0258b9f009a2ecc0288a17142a0b1c16082bb175222ec234846f0d462eec75f8f83178522ee0258b9f009a2ecc3f88bb11176194c1588b9d1d7e2f0c7ffc53710c53afe0e88ffe917701345d987f11752012c5cf8a171d7e0ee41dd8edb17760ac45e18bb111762e727ffc3bb0b0d3e0e329886b8cfe21aa1bdc04b173e01345d98a17142a19641bd82c108dd0dee32c804b173e01345d98a17142a3e0c7ff812f02620dec5d48bbb0a9a19fc5e14f838012016c7ff8f8317063dde7bb87a89fff19640258b9f142e285416182c70576152408a4f8380b6017c096813117322eec7ff84849c9f074472748bb8cfe14dc45d447387a6102a237c46f08e6191a1bdc083073e0dec1638f829fff142c5db4ffd82fe064a22ec42708b93fee14a867905993fe614d81f306013f4e3268fd29a272db468981fd1a9d3fde0728edc9feb109c2514fc99f921fb27f9c1d503353fc622683e90895185e33284270c2d1afe74c84b90d7d3fbe2e18dd79de61b3a30bc4b71bad185630b85950c293fb609681148dcb1bbc3724feb8cc212dc23e8ed98d763b643404fe989de1ba27f3c8030f5e17ea753c6651d4d3a1e3888e869fcb15a434044d589aa37427f1c3171e6d3f8640687a30d013f7e06c8267015239e43b347bd8f7a1a027eec29506013f6e1df83869fb3175c2db84130bf53f5e2ad825f0bf93f5633c86469ec33d844064fd38ad214e23dec7bd0fdd3f46216844e9f9f0a4c1554fcd885a131c7104fcb8aba14e27e4cdd30d9d1a1e07c80fb0d161a1c3234fc7846606826fecdfd073d3f1634b8689057615527e1c0fb01f2191a396c7850e593f0606a80ab0e3a1e4c1c54fbf8bda09521fbcfb90e090fbe1fb859907dd3a4e06f8e9308393ef608182d71f771ddc39b4f9d87460dc40818f9d0701068e29f81a28ebf14fc0d183910f0a))) (q (ReplayFast.packedGroup 6 0x19540ea81dd1a4e351c7e18d071aa214fc0be868f1f32114c3af8ba1011e030439683908ebf032c113875e81ff03fc7c7478387c61c6e045871a8a9708cc2a5471b819e02aa104c2090b5d1a2e1b890ae881b05f40d043ad807a0eac72a40238e3602aa010c3b9010d007e08d908e803335241d68783025a1a2c00c8d510042352c1da840d17f60af40778023003e1c4c081804d008e001c00687351a8e2e8438f878b01ca021c1db8d45217243641c047838d1600646a880211a960ed42068bfb057a32e46a4850b20f11c5e0268e868d1700646a880211a960ed42068bfb01de352406f80db19722d7c0aa8d4d0a0a040c39c8797214a12121d6c0191aa200846a583b5081a2fec15e80ef18a601243898f4708ae11646a78d4707fe352406a8ba0804300646a88d4907660eb465c80df0d16351c1dc840d17f600e415e878318a603dc0988c8f00421c5c5d080471e2e3d623c1c0df057a03bc02487128e2f038c65c80df17f600e415e83ff1a9e140c38b8c5301ee056a38bc0491d0d1a661d78e568d17352420680191aa22fec15e83ad1972037c1d4804d0d15152e29f81a6875b103400c8d5117f6008c00f81331a920eb462980490a96351c78980ef077a351486d83b3057a1a2e07787128a970eb46298049003235446a483b30266103415e8023003e0ee43c8808716be0334072854b174239f47c64687877204cc23185171f2e0e7a1d6c1330046007c0188ab7157203ec07c83ad1a8e0ee42348087073e05e47cb43ad803235446a483b3026610345fd82bd01de008c00f804d075a35141de90cb010d0eb602680f7191e0ecc01c82bd075a2d7c04680db1d1242e21d6c0f7191e0eb4836440d97f6045c0358119024a048c6298d4b1a7a03dc647840d16be02343438d450d12351c1b884671a911a2655b8ab9077211a432a90bd1f311a1e07c8ab715720ef47ca86558d1211ac7cc446787c21e0c85c440d97f6046462981231a7a04946a58121197201ac08b80191aa2008c3c883b9077a351c6a28d4906e20eb438b906f0576349a1d6c3df21ad00665fd802308ce00640908125197208946a5401988ce434c5fd8039057a03bc011801f0caa00646a583c1075a021c7cc80cd01c6114c5d08d491e921f8c62980f708d2323c6a3808f074a407a1d6c13501de34f415e8fbc803319542338bfb057a03bc081872f0e6a1c543c5868b07b61a1c6a283ad081a0e046a3801907761a642c38d270a7a0692345cbfb21a6119c077847b057a352483880df197205546a6868b07760efc6a390a11a891a2e2338155089200c41c3468781de040c39c879721a60af401183e91a9a352483883b101aa141406680df1742120421c8cb9025a314c22b84592136353a32ac67d0caa03bc5fd81030e6e1ddc15e82dd1a79119e5fd90d316be119c3438d4b01de0af486390dc8d0f03bc34584451a8a1a1c629811921991a1e1e090d3057a03bc011801f0262021c06686870e260e8c6a384691f311a1e07b8c8f011a007c1e080230262021c0358121024632e469e90c901ca42ec6a48ba108a611a46a383711f81119e5fd8ab71572119c08c81250246314c6a58d3d0d0e43547e1446796be431c0778bfb21a60af486e8bfb16be119c6a590a71a91119e86980ef057a1c4c1d081030e6a1c7c0188ab7157202ac0468c8f01fe03f432390df1a96119c6a383a51a91437e07782bd21bb41c46a450d38092434c6294f778eee0b72112c3c11eed086e10d859b0449436e7ce80db21b30f7c5af90d782aa353286ac46b2175434e018804d0096351c6938113077615341cf50d1809a1c4a867cbfb023203bc866cf4901de042a865c0cd0e25432603d879116be0f846a450c781b63522861c78f071540266f5810a9eef04cc3c842bd857a3ddc7eac2931c113dde01782bd1a7a070468381b5032d1a3601781b305323f52241cf77090519563498d52857b00a4011801f005e00c455b8ab90532402468381b70386349c6a882bd0caa153486084350c8e1a3434c465585d2351c8048d07036e349c15e81c31aa20a6432a8c5300da01a40da80ef0052008c00f802f156e2ae486183c12176114c21a810d0c8e1d0422287951a8a0dc41c7853d0b0d430e6a3865518a601a407790c31a9543161b8838aa0131954629806901de00c48048679057a19bc33d8d27037a354485d8d4b2182351c861c459021a1cf4398810317f543061dd839ea17704d41e08f999f321262804cab9156e10c401781b521753ece80481668cab06d455b8ab90caa34f415d82bf1f65195632a81bb0382349c1588d06a17f196415850bd8d1e3f0a32ac65501f2382232ac655036a2adc55c82bb0cf23ece69390bd036e341a32ac6551aa206f40e48d27057634f232acbfb00da01a403281b501de2adc55c8fb31f8619542c085870bea0eec1e083bf1a8e35246a58d4502061cd43d0878b081a0f7c1f08d4d16be055465c850b08453ece5fd80f9036a03bc011801f0c520aac0978fb3010e42fc0bb8cb8a17f01a403290989f6701b403480ef07760f041df8d471a92352c6a281030e6a1e2c20683df07c235345af81551f6632e285ec0fb005e42ee14f8196a173036c1f080aaa16f074416550a58cfe429285ac08d015542ce0909094a16319cc2798f0ca14b429469e50af874a0e2a856c49b1235) (q (ReplayFast.packedGroup 6 0x453e37d8de4a29b138c8a5c6651c953ae6248852a8fab139475c46a98de61aa22e2c5c50fa945262e286f90fa939b61c984068e7f13d420246c3836e39b2265c73f0eb6132a328c6510d8539ee73d903aa28f0ef4021804f01ce38aa32ac1250ca9396e32c82ae9c9b179472641ef83de396a87ac7b921e93a468528e911df53a26744902aa28b171c309512d827244b28a1c0f10e2537de3588df68c2f138430b5109866244222a3c6630a8d3e9e0c18fa6a283013c20343f780960fda72ec6311cb944fe03e858aa27b1364192c3250b9b17346e8513b82421c4a876c67121d93c2e2788f0a934715842af89a28f9738cc3e5445f809a012422f47c18f82143289cc5d50bf544de0bd84e90a45449633b91248b07160c2cc8dd08d773a4435d51358bca10222ffc4130b6e17fa899c5d70bf5245679a89149cbf0f4c25847e7898e4242257c11f0fcd04f635883d31cbe12bc09e8e2ea26305fc7e2512f89ae057a896c4d102bd387e3808e1e898305ec26044479eb63f941bf847b088d3f963268fe4a257193429d44cf8df6133a894c3bd089d25060f089409ca3134472851238cae1ab22c8c47d0a19128e2c884a284af16b412b44c18982448a893c4e11d8d44961ce8478a247139c293512187fa16ba88fc205042216ba70fc2810b92387a2bcc5790cee17841cb855291bb3cd446e511d8d0211ec291511b8ac21f4a29dc5690a7543268648558a23316d435d416d80f60a220b5c16b00c605b20d5c1ed03551ef62b487bd1eb515062b085409fd319747254e3f8bae3a9a2e5c5310b022c7a264c5cb099137b613d8e3e9bbb0ca42ef81e31bb9127e6f6849e92ab16e42db89548d93171437c86c898a73fa42d08c52a22f09ec129410f9cf6043a88ac0df0392395a889cde30296377a888c5a304410f5e32290e107ae12c21ecc14107b212c22a3c5db0a8d443e2728912a21b0cdc7fc81b28287050c885c3151e8927262b489c8a213079c1398fbea20f16cc3dd510581e63ef2881c15f02c602540a2510181da43fe0e68288a1fb19d4199806aa1f7060c32350e1852e438287cc6730c8d43de255815109613fa63398fe89a93176c6a450f5900a3b0a264c4c90d9543ce2ef8e24a147072c0d94de78bce428a18dc31b0286379a878c5c71f2543be1e48ef485c30a3417082aaa1db17a42a944378cf610da0d6c5a50c8d06ae0d681aaa1d717cc205466b8cd6154a874c05300aa1562866c5d52199439e3f884048a8717542b0865f0a85439673f81688047023406b8022a1c7158432f868283130a5c0c450e1853200d272fc5f31cbd437e0d882caa1bb0adc12c50db8be6101286cc5990b5a088a19dc5f10676373286bc0310289435607f81449bef171c6fb50d381d602f2867c0bb02c543362b085fca1970f9c1f585ae997317642fe4337866e32e2864c055073600d2863c1cf03653b7e2d185a70b5a3b7a85ec13102293efe0d88fbe9e7b19e479e49d38ac2274a85dc13505913b8e753842709ca3b8c40550a785021724309453b8f9a1ebc29d81fb0bf93f5e09781148aab06c433c86390596156c16a8682835717b412a8fd70aa906260f681ab031142962dd864f0a750fd605d85cf07e912861e384b909423bea7b0c5b30ad21f343d78f5b07be17ea79ccf610d450ce679c85a30671399e2f686390362156c73341eb83d63f72851c1e70b9216ba779cef31c4941e609090789a931a9c6a450a18382419a343cf830d0d120e0928482a1170e8c8455059809a4162816c5972059386e0908e1a9f7b048c7de4e69825239a221bc6b3086d0f961e383e4a137046c831454b837a152a346ce350d191e4632e8790a10f13f48594fb582363ed27d4c1dd1f513e360ed8f8c9e2f0ed478b506f8246041a824c1231ef1402e06a8f588d8f035436350098242040a0d1c1bd03453f4e0e0818c9f4f07548434f53836e3d4a7adc5b31fa53d462cb90489e9719e47a54f25819e3dba78cc1d31ea138e606a8f5a972303845c847e5863e3c623f1c6630fc91f6e08c87e28fa7198c3ed4243839a090a3b2c66f0fa509be069826f20161d921fdc0e307f50b0602382c09c1719c47d344d58b9613526eac0411c1535262978dd51c710ce619c8fdc85270a4c6a4427584ea3c927e5c3210d593f0633c85589c5707647154f99870e00b405e4f9783a6064a7c7c3bf0b0d3e36303821105113df62f984089e9303cc09281029e8f17243084f17825619fc2424381807a1e24388800d07013c4e0738edc8f37033c045850301821e6c20e47219efa1c82781c4fd1dd705a470d87258e8a003c3924d4f9dd616026a6c27101471dac3a540a1814602842d74d4b86ea0e1a6a4c291006900ce01981949a8f17941e485c70b5d351633985e29a7b04fc09d8e2e9a4f3d6407a90089a0f39f439d80c1001e042a12dc07f1e05094e12d85a304a50dee0f3827306f60882189c29506560c4a55cc29506562ae265cc2951da5323e2d98fca98a710cc27784aa97f718dc1664ba185be383a5afc63105992ae617482cc8f23192c6eb478b81e2428a3afc1191f150af6238811480d71bcc2f1401980d62fec00c82bd01de0b947de8d3c8d1303bc08146559caa1cd47bc406ba19e314c5fd80f7191e0064040807d010a0af40148ab7157201ac03181250246352c69e81cf0d12) (ReplayFast.packedGroup 6 0x34f61e08ae183b6188a56ec53523192a8e4f583e315e51e6653881fb14e90b6616c8d3d03ba14ec2fa859d0b4e165c29882e905be161c7c78a1707760f04813919f0f323cdc8c29183151a2b7c5708add009a40a46f6861313ae0d745518a75036e39a2814d19f0e020d8453a9029133d467e2ce859706a20d543095185a30a0b6269ec2d91a7a461616f89b89a7b0b6469e853b0b4e467c16f918515ca3cdc8c1519f85b214ec2d3859705be0a048c28a17043946162ce859706a20d543075183a306254a3ccc5a70b2e1e628c1c30d12e53e3e29881dd1f1d45ce7f88386a18327a456d83e115bd38664ef8a7103fa29b24e9c1950546088223fc1cd1c690b6629d847f21820b641ad89d285b314ec23f90c11c320b64321862d055226e2860c6350c8626dc1a582ca9c3311fc16c904b1a7a14ec31a86410b4e190c298862d02e605dc70c82cb13a61bf41ad82a91e6e43044b9830d15ca07442c3843907821132860c5970b4e08744694e1988fe0b642d386430b2e18b41a7834106560aa410e89530c5a190c15490c093a716742cb861288ff386423f89d28a8b26dc165447f8a8a386469e847ea2af2ad454581fd13cd430e0e081c5151126de2988535230511fe29d86350c8614c429a831d21860b2c23f899f0e02461223fc6430c6a430c165819d063a269c3278531135a170c185853b22ae258c13d836d0dfa3ab423f89b6a2af190c31a82cb0a76089c71a8085050a45ca861c53b0b3a165c19f83430c25151670c831f063a254a23fc8031002197c3e687790f461a0434185390a8a1ffc23f812b22ae0dc4861876ea30b0db48c1c28504f606ca8b9c6350b3a190c2cb86110c261bf485bc343216e188a860c973061a2b9a70cc62d05b2190c15488f685b334f429d85f50c6a167432185970a6a0b647b4819703320ac47ff81b503f20b2c56b860f158a0d3c5418269024e1da43b982d685b3190c31682ab0a7618d42ce86430b2e14d48c783230fa237548cf860e84d3071406e827083bf29cc53882d91c3209a20d4c1a903bd0a0e29a804103a60a0c0ca50078a6214cc234839e9a7b156c29d859d0b2e184469e855b0a7618d42ce86430b2e0a1413d8e3505960d343064f6b8c8218b42264d3d8a6234f416f91829a7b156c29d862d22e5275669e8306848718d432185310a6a0b341218f6a9177401c536453b91760c8445d853b13a70c744dc48bb917614ec321862d08a20aac4dc44518b2e114245dc53b230a165c298862d05d20b7c50b858113a62a6c4dc8dd912a622ec57286c503f60d7c56248bb86aa2c7a29dd18511760ba416f89d30a62160450b82d50b6a169c2cb89a7135a26dc32785d50b96438c1aa835f0fea2b9410e853b12a522ee79488bb13aa2b5c51b812321822a6c0e091899f760b5a860cf691bf22b124ead1851e5214c48d048bba346190c31a918905960cc42988581233a275445d85331e4e430408a91a78052032c8d2c59d0b4a10228d1c5310b021904299862d0d2211347a68fda9e53190c3168f28a343269c2ae89ac8d771aec29c519f86860b2a729c0dd1ca5467631a8643059a3dac19889d693db2bf457883e113d9466e0718086a33304a4743519782aa0fb28caca9d158e07f44fc49d783a238d24eac53100fe01f42c249d38a62274c2b4855d13ad274e29889d313a9464e2fc8ac6a32318d43218249048a0b2a8c7c535041a46360e98194a08f2a0c8238a70a3170ef42254e8994ee27ac52f80d702423a22701c00f20111a7634e83c11c05413e07b904ea31318d4298862d0b02074434e9187878216128c2cf2b1365460e4db89a70abe26b28c0c0d70f9f04840b345479cc61f3c2a3517f99fa36f42818dc6a2fb33f46e1850b1b7945ee28485071b7145e619084509fcf170432585611fce3b0a2bfc57d0afe021a3c0c64b0f01450602a91408f8312dc3e08e330e0e3b1c30e9164a2ef17948bac055009e19c61e484088cd717a433890e88aef15dc33551738dfa3a6a8b8c05100aa11e2010c055004145be21684b0a2db135c0b1516b8b861c2a8b4c1271d0d458e2759162935f3cac4d75167861a078419482fb8bbe0bea8b2c4b91d8507d60658edd03e9458e37a86e6a1d70f248754f0b898e10b478541ad8d6206b425851078a5a441a712c4b302c5188e298858685f7188c712861f05f5389671286190c45201e40381b28dd71bac6f251618b6a1af24cdcf2b133508d60f382348fa3075c0ca44a39ba6202421384e509463a9a11ac5f10fa108c611a82309e9f025401a46d78b763d3a312c6250c420ca436b87f8a2bf196402082ac80371ccc00d805b02051d460df82670ed21d44388800b03191ffe33087fea2bb0c2c19b42758b9209d28adc3ed02b20fc28acc5ad07d9455e16b856f03824292833d0670e853d867b08ee29d2f04a406f8e969ca7049c0b888dd9ca60b5a1fac2d107e9235e46e88d6a24b053c1f646d586521b527a5d125073a1b447a5811307a1449e3a987749277157449d50998bae1b5276cc0f3024242622f3c5e71bed1e0632f85b50ac23b622bac7810ae93c6e1dc839e9d5f170425a86210c323abc76348118dee37923dcc4b51c52204436987b90c42449a773c0a121a938c67a1875e8f671ecc7188f1b0daa1ee430c858d1dcd455607b9153813605128a8c3330dcd)))) (q (q (ReplayFast.packedGroup 6 0x2b8430940bf803a02fc2ce85a508122b362ce85a50c8214cc31683b708160e1c7c18f4c957704648a14aa58a660efc551c4d7070d2a3e32085330c5a462c1c34a77963e464c58640a5808616742d286410c8614c402a87f1014a102c2388100895f116425746bb8c9e16ec35d4a5f961a2c7427f8b12948b04b479d426b80a203dc1354a2b8d221602504c6410a6618b41df917293d7022c7c349cb9ee202a23b6c5a50b3a102a3acc3b9200d007600e8a2a8e8701044cd471b8dde12621cfc04f1e4509be08d80f51f6508be117826e808314c44e5401d8082007456681c503822aec8d98a8e80832bcc00e8acd0246010452280f102060e7c070824315750e7e078804915e600745668123007214c4299872f0e6a1cec72a83a1074a2bc41cf845302190106579801d159a048c01c80510e861d6439a876d14ee2824023870d1cf21d3c0208a8f2092040c52f80ef002a063413589eb0e3608045518fc715b509ae29a8533007e3d3a020caf30eda00e43a1801d159a048c53b8a09008e1c3473c87590e6a014432185350a6618b4020826b0556040c07780f3006a297c04a89eb20521c6a135c01d23662aec0238acd024600e429a82b11ffe06645528af903f209aa53bc7590e6a014400e8acd024629dc5478041209e3de452f4a778eb21cd453b8abb15e61db43a18051003a2b3409180392092040c52f8009002a413c386803f0e9e27ac0fe818c94ef0074566904914be4644789476d81c2037c55d91b914ed1d6657987530eb2038406a876d157628245528af5839a2bae1228e348eb300e45798743003a2b340918e55001200747de8acc8e870e841d883a5236a2bd23a0c7470e6241ba141c08b015101e61248edc803b00743a780390e822a94025876d0eb22aec0dc8af714ee04841418227045a2824818807915ee1d045528759157606e40258743007227ac5758e8880f31d6455d8741154a00e4025801d0e9e1db40dc8af714ee0484141822d1412013c11387310a6a14cc76e809b00f200d4077900885072bcc14187431da10a0e1418afa95ef1d6455d801d0e9e1d04552876d1cf219043168af713d63be60aa844e95ef029c5759011015e297c551814b15ed2bae29a81f903fa3d9c5474759803a1d3c3a08aa50eda39e43ac8a0915d627ac0458fb714ee02a40fc8add1df22a3a7dbc75914122bac4f5808b003a1d3c3a08aa50eda012c3a18e79007204848d68a8f036e407a575c5351e322a3c3a08aa5003a1d3c3988f5303f23edc04a8a5f01e6040c0908aea9f6f16942cb90d307da053c0aa8a5f20fe29da3acc01d0e9e1d04552876d0e62013c7db875914ee04848cb803f0d13024c3448e2e842716942cb821302b20fb47b151978e822a9400e874f0eda3edc54789eb23560d4456d502995463f1e0a88af69f6f013c0ec801d1cf214d402081951e3207e44f58f852022046452f904f14891d6600e874f0e822a94547875913d63be677c91ab15b53be64f5801d0e9e1d04552876d1cf205240ab8a5f15ee2a8c85a47598eb2465a3b6caf30a6a038406a80db01be2aec50489eb14ee3c648cb8a8f0eb307e47a947418e862bcc0e78e350e82038406a8abb048a28223a1c3a10eb11d063a082bb148a04648de91428e83073c71a822723861d0c3a0876d0e563be455d8245018a282277cc1cf1c6a089c2988535037e071c5478af905c606542c081f90bea09b200ec73d23860072575c35d14ed1d662988af307623a8457a869721090a0e29885f50bf22be43498580803b2a943ac91c1057200741418af9037a2bac0d0817d151e3b5e16f8a1695d72bac57d822b06be2aea47fc0df02d10a0e2ce8afb0b4a14c43499085034b0eec202401d85722bac3ac86410c8618ec2988533003a01a4090812514ee2bd4343906b15e200a40d28fa915f106962a5853f1412069c0728fb6803b0ae45758759007214d476b801d15f240a48df81a502fa2a3c0208a1703aa06541518ef915b60a0c50480d3019e46ea141c0510a62413c52f82f7050623fa0d2cfc7034a2824141c53f07fe2bc200ec28305722bac097805100961d640ee91c5151e05f47e381a11412089c0658093003a27ac1d091b70e1947160ee85350082021c1d08af30e1a036c07091bb93d63c6455d4ed7837206f455d91bb15f10a0e09780510a6201fc8e281b7037206f45478abb15f20a0c76b51c5819a01fc02585310e1a40a457c90850d2e2bd41d88af2a3831cf48e051c38576470681d8a44a37f012c0de870ca37b012c0248aa5057629128ddc53115f61a4c81a51b986c62bea8dbc0db15e540a61d09029075246d68038af0a367190c316918f05563da28d8c3a115c23a828cbc5a50b2e465c7b151af83b6182c2c251ad95ba07e405451ab84023d4a4dbc59d0b2e26dc8d589d70c1d46ae2cb8deca353157c2ae89ae9c5b17f471691608d3b18d4298862d0d3a1a6a8d1c31d0331468673e91838e8a059a82ac14f089d26e68c189b89eab3d5424287a90e62040c82a8a36a30b467c57e4f57a30a29e21dacf57076a0ecc5834f579eae2c428cfcb0b0a7e2aa28c2ca6f0a7e2a0a7e5cfcb163d40a61d783b515e9409e578853715213f2e558853f160939d658f8afb0a6e2a7245dc8bb150527562d3864313a939a62ce85a51ce914ee268852a85b314ec16c862d1f95) (q (ReplayFast.packedGroup 6 0x12cc321862d0cfe266c280850b202a27bc57e814f02b2413415580f312fe26944c984830b7a11541f24819803a14cc320862d14be3d341c383b70c6a1a7c056804d15fe2bf4285881a8f6303cc38947178e2e071c0e481c3156a46cc545471795ae07140e08ac523662a6a052c0a5015a035c1da871720f228da38bc01d14be1ec405280ad01ae00dc32a83b510321c5c56747b1814a18d4316869f14be1ec440d8a308f63029405686350c5a1a7c32a801d14be0ed440c87b1103719fc268899a8f631ec457f48198a660edc55140a5815a195400e83b50a622c3c80d9015014a2b4c0e487b115fe1fc42388fb514951ec60e480ad01ae00dc0268fac814b02b400e901b202a2c3c06b80370caa0ed4021850b15a2072405287b115fa013438687310b3a16943af8a4900a2413c20447b1815a007429887f108e23ed452440a5815a007458780d7014e41343d88afd07fe02923d8c0f321a11cfe00881a08d97077421c456f88b212022b3c0450ade157c2b3881900dd15be0228531116e206c2b7806e8d870ec420e8e6b09011a4e026804b154d1956094812715a515d60da8e35150d0fde87290568353037c50641a39d2628ba09ec0390076287a05fcb1120a62c0a056c01d027a02b40d180bf07ee06a2228c3b715e106a652f80e5009e010c2d38535077a04cc547808706b60d8c1b08f290f62066422881a901951146049809b02c10fde056813d003a110425981a30c6a16742cb85350c5a05540ab8af1010a0d8c1b08f290c221a7c0cb845103be2b144fb8ae5153607fc2ba41df8a6240e44d591a90ad226a205fc1a3015a04f405f801d03be11045078a130c6a167432185970c5a0d6c1b1836105561844502869f201d077e0ef8519159a101a0efca1303be2a3c50885a70b2e14d4316835b06c60d847948a070d96280c3d8819913fe07ec4a88945096e251a0efc0430a6214d42998e6110d6014c02a8a01141614fc1b08f2910cd068e00e80bf027a068c1df81df14060fdc5028df913f5068e09e801d077e077c2998387015a16742d285a70b2e013c0728655088204cc1f98439012607440d180ca8cab2bcc00e41a3869e0952056c13d017e00744fe81a3077e077c05683f78d263e3a0efc531235d02b600e813d017e27f450e8a73024629ec01c853303460efc1c383db0a6229c407081c507ee188c2c2867d0d2217d453e8a090762277c50a81df14de012c3868e790e62422405641df94e629c40e289d7044e077a2bac5a70c86165c316818b055a087c4a886bb12910fde5398a7b143a048c29983bf070e013c02185a50b2e14d40e881d714de29b41fb8a7d08820fcc049803501de040c850873687ef012c53880e1143a00e423d83b11412285436141a3950629ec1d98a1d0346277c06d865507ee048c0928a73228e29f21fbc57514da2bd4537804b1506070c01d80430e1a1cc41fb8f7914ad0fde57a8a6f009e14d4299809b209e00d451d80ef07ed195653d81a313be036c50e8a83076615d453681c30076013c021859d0b4e165c82386111c32087c4258655209e2aec51d46559096277c50e8a5720221c740ae87110882410a0d1ca1d14f6013c02185350a66024c01a80ef0346045c0918119024a29cc51d8a7d077a11048a38695070e29fc53890470e7e13dc27d849908ca2a020d1c04f0a6614d40218093006a03bc50e8a7b150615d453681c30c8218b432a80e114e22bd4537817d2062089c45f81030e5e1cd438a87530346063453c81f9076e401c7f88f62917f03bc50e8eab14751956541857514da070c53d83b30caa013c29985350086024c01a80ef0e26287232ac6410a6618b4026804914f228ec1db900722e515d6541804f008616742d285970a6214d42998a7b0766195453981c915ee28748d98a8f0072048c53890470c220fcc07080e3012600d40778af914fa15d433e8713117e46a445c4575877a29ec53880e1208e2a0c1d980430a622bac24584970fe2021c53c81cb009a3d5c2ba4af994e62a0c31a862d08f619fc34f8aea95ef2a0c32a8a730c6a18b42208a7d0d3e19fc8d98aeb8b3a165c8238611135d19565418a7b076614d429981d5142e06541518a1d00722b6c53e812515ee2bac1f48f19070e29c41db903f01c2071c53c804d0ca92bae01c81f90766169c2cb89df0442036c7c291bf15d629ba57bc5a51dea2a3a56dc04f008616942cb8533077a110409a838723360fca52fc6410c5a112a09ec0bf027a2a1250ac53503f21f4470c473f87b629ec54183b301c210943cf873302090bce8c98b1e827b007452f813d077a110454780430b3a16942cb853107e60bcc39f8517090e439a39fc59d0b4a190432185350a663e6c50a804f012600d40a38101200e119420242f38b2e110454785a507e603a41de80430c6a1674298862d09161a6c3f88409009e0bca09ec441151e0ef4021859d0b4a19042d385970a622b6c1f98491091603a43f88409009e024c065813d1bc21cfa52fc01d14be2bce1df8af094bf285452f817b15e526ae29889ab20712bce1ff8af3029605545828b0d16262c7c4fc8a6b1472013406d80f320e207240e38ad906ba2b1a579c5970b3a183475b8b13161a2c7c58c85050e852bc632085330c5a3d341c34a5f82f6165c2ce860d1d6e2c7c52f874295b716742cb85310b02) (ReplayFast.packedGroup 6 0xed61798005026a16742cb801702e2184400e8441151e16941f983bd008614c455f8b0b038e02e46fd8aa900960ed41d48afd0fe2121c3a143b5815a007400284410836165c54785a507e6010409087b11576298c1358a4885e7001434a8b0d0a620074002848b0fe2165c2208695092204d42ce801702e2184454785a507e60ef402182f3139a02e46fd8fca82e3001400e81710d2e3e3a0b8c41b003a00141de8531076a16042c2848b036a1fc423780ad008204840b890790e8e0e94398845488df0104568874108a10ed600b801d000a0ef42ce85970a6217d430986910b0e01d41da4455808241bc5674451883602b4020812102e1106e00b80ad07d3037c06e8abe876b02b40208121002e00740028441151e0f6c1da87490f3e106c55f83e581ba05c21dac597003a00142208a8f0b4a0fcc05680410242010c2ce8733056e1a2420442b78e66165c00e800508822a3c2d283f3015a010409080430b3a3e0c344840a8083005c00e800508822a3c1ed83bd015a14c45198a2301ba0adc3f88f83200e122c51a8a1909fa046c02085810bea28bc0b78e950835010600e80050a620adc3f8848b090e02b42208a331f0628d427e899b002e16742cb8a370c22010215bc01d000a110454783db015a005c51180dd145a28bc1d28a330a120adc21287870e9a05aa15bc017000a288c29885f50bf228e45158a36802f00740028441151e16942cb801707e504f658d908714a502fe7a190b4814b03cc70d401781d6007400283bd008616742d28017228e39cc7154017815a005c090801d000a14d478c813d0882041c39a87370eee029405f82b70a12140c54b8ad5162a07047c18b01009a0dee1d28e54856f02b400b81210a6a3c6408387370eee2b448318a9283470ea472a40bf815a019406f82d715a1029600b80ad0242041c037c7310e8e05aa00bc01d000a14d478c813d01d611041de80ad008628cc517850901be005c0288131200e38ac0438a2d144a06d402683a522d1005e50c8243015a046c00e8005145e1104519850901d62a3c1ed83bd008638ac02a8a2d074a068a002ca5f003a2a942988535014a00140da806f1622005c0e381bd142e06545608aab05463c6457a82b706f606ca037c005014a007452f83b5015a14d4299806f038e070c05f83e9070e0edc13a82bb07ca3c6455f8a41157a142c22c8faa87cb287c5498a3d1522142c07884ae84eb14d480b8f19150d02fe002806f037a02b413a8aa90a1602fa13ac0ad000a01bc0e180a5036a071c1c7806514be059415d827506be3afa1c7c5a70b2e14d454489d3142d09d629885350366089c57a8275143e278451e89ff1ede37ac81d42758a6a06548c782e304ea13443a140bf80d201940da85351442278c543819503f20e3a037c00500d201940da80a5015a14d480d8a3700de06540fc80bf13ee0e3e7c2909680f3039c03c40bf946e02b452f80a5000a007480d806f0a6a14cc1f48f19070e405c1db8fab057602fa037c06900ca02b454382bb212a294a00bcb1103862a52002c00508a22bfc00b80ad160e037c5889033146200e41528482802f001400e83b5015a14c4587838f13e2005c3f8847114963ed480a4017814a0e3c22a800513e202b458380df076a0e4457f801707b602b481990150e1a39e4055800f0e25005e056801d160e037c2998387010640cc80a806f1f6a1ec43c287131496413400b8f3b08a642ba1c7c0ad003a297c0028b0701be02941da853307d240cc80a8387076e0e443d8814f2099001605280ad02ca001475f850b071e03741af8abe871f02b4002850b014a297c1da8451072204a41f280390e1a01bc398878508de1ec4826838f029e27ba1c7cafd20123ed400b8a49071e0aec8c2455f9c0602aa1f2c0ad202a001605283b508a20e440568129000a0f6c2de83e508aa3a1a1f2ca5f003a0ed4228800507b616f4299838700ee02941f280ad0252010c298814f02b213444ea90791436289c32a800310ea22c445982f70abe3d5415b8a288cab0e448cc45bd815a037c06e81a920462afc2b3d03104e63d8a002ca5f076a02941f284510009120e3a481710159115601c803713b10e4634982bb148d00160568129003a010c1c8845508de10743cf87870e663a042428567000a28b401c907f00de29840238a47209e282a002c793054a00141c6855f11621334440446f88a602b40948afd009a1164524812f1e76298c3d88a2e88ab007405686430a6a18b406f80dd20462afc1f48f1902b20abc2688978872304a424087a70f1e115406f80dd03522bf455f839115ea467a22ac4810f5a1b0c82c8afc88a3114400e43e5815a04a400e85310a662c2c80d80df07ca0edc3f8838708a60f6c36143e5815a04a480d83e513ee2c2c06f83b51606013401b8e8687cb2c0c02680ad1616037c80d8129076a28dc01c8454814b007452f83b5015a14cc32a8717014a0f945888b0b13ee406c06f83e9146e0e1c01c83b71606013422ac46f0e1a02fc398826b20fe29a21f2c01d14be1c5c05280ad0caa0ed429983e515a62b444f38a250a16037c1f48039070e0edc567804d08de1c3422c8731148641fc1358a5a87cb297c00e8717014a18d4316869f015a19541da86410a66131c7a684d1070e0edc40c83e5160e28c44f880df029e1c4c0798a6487cb))) (q (ReplayFast.packedGroup 6 0x3b5415744cb80aa0144245866d08ed0ade2828cee82fb05f415b44038806448215ac22b0372132a156c659055904be097846d05690fde06883f68e57048c3a08e1487171cac3ca80c100260e2a3a8c12305ad1d361d5803d01be049c386471786e2424a372c0d701be2dda18cc31909e91a7e1648f2d0599194e329844a8d130eac1d98daa8d0b198423e8fe48cff104c76484df10121efc2c846698296052407b8a451fee026c19b8de30289195602d80871c56076c34d460780b6014474742ab80b6135c32c82ab1f9e191472e45cf807a0f841d58ee080b7016c41145bd8b2a168c11145a1972e08b4659458582a235aa2bbc6690dc9157e6a98b670402343217dc32905f51536332854c8aa319942718dd68a9f17842bb42fb83c60bea2a6c4e30d9d151e18a8f36895f392c241ce23223111be13d86fd1d4911565f38c1d0a16308a228c5d70bf9113e0248aba884b193c762441b8bae16d46eb4401878e12e477143f38c42392a1f4c4e11fd10ed60ff8d08875b11f43308684873f1914227433b8c5218dc227424b83860ebc7da4205995233c429b8ce081c7192c7f540c78116033c4e58f6e80bf16d471d405b851a0b7c8af405980a6013c2d685a104b9015e025804718e631345c380c700ae01645a080e300b6171c6ea805f188e31fc11d8c5903fa212c1028c768477039c87f405b98e608ec63b804b189a038c063805b1baa311c02c8b4107c2211444181fd0a6e31643038c7e80b731dc07180591682012c6268c731baa017c6238c7f040a22e4444853700b6352c63740e380b22d04063804b189a31cc2e785c900be31fc071805b18ee081444440e3818e173c6398d4b18de31dc639804b189a031c2e4805f18fe173c02c8b41040a0f84444405f83a20eec2a6858480b3011c5c3903100af015c02c8b4080af038c0fc8057008e2e1c0258c4d048a3164004805d03fa311c7fe82a318c23ef45e8405980ae016402f805d02b2054c63b8c7b187e2f44284907881c7015c0638047170e092c5a080e30126086419d80bc8497011c5c3804b189a091462c8227000e01747ef405b876e31dc1f08c6e80af012c6268047170e091462c8227000e0174633824b00ae3f7c5a04057809631340238b87048a31641258227018e015c02c805b00be0cec7b182170ea2311a19dc04b189a06c419d80c7009a173c42685471091092e0258c4d03f207ec6ea8c46847731bc108c3b71a95031e0238b870422031c0238b8718e62944527824b008e2e1c10880e7009631341cf8c7700fa31cc2d181850366153463f8611040a2144195833310ee231c1ce823b0cca226a1cfc21100fa012c6268c73075a06141cf855103650eb60238b8718e62944527824a873f011c5c3821101ce31646358c7701c62d0403e804b189a31cc52785a30b5a06146e681b30a9a31fc308820510a2231c1948ba110ee38044258ffd03fa311a108c047170e31cc5288a4f0422100404e438f80ae00340058009000e016400d8f7e840b08142fc8c588423011c5c3804b189a31cc5288a4f049e092a102c5f5008e2e1c0258c4d18e6294452780e7039a091414482050496381c0258c4d008e2e1c0738245149e294463982050a9e0272102c5f5009631340238b87048a07340738289042a2d040238b8703f2001c02c805d1f0231cc0058a51149e07e4108824b040a0e3a108c1f904220e3e0c68c4685e700dc023900c856f3f4c7ba9048855f08b413342758bf20ecc768421381aa0eb20d4c1cd06960b22066c299020102b60e28e52807f02b4002837f0c8218b482a80ad003a19043218101007e03344fe80d514f505c6002837f0c8218b422740cd8c8202b4002837f0c5a3be201fc03f0a6a14cc1cf40ad815a036c58680db003a29ec06c8363157d02b64ed89ef01c227944ec80f1003a277c032835d1f7a279a00ed02307d2037c066800506fe169c32185350c5a3c640d4821301262bd456f8aa9015a05c45318307003a0abc576826b85ee238a0b8c5351e322a4c002837f0b4a165c7a981f9224a02f2056c0df0352013c01f80931c5e03bc03187530e6a040c5174041800a0dfc7b5401d8492032a002c41b015a0104090800502cd005e0da81c70392070c1c78ab4800b1d1c00e8005008202b4398907f002e110454783db00861d7c0b8827504d629242848a4c84eb005c00e8005088202b4531850914cd05c600b801d000a110405689f313ba276c27e907b13e904f684b80439cf21cc42af4017802e00740028441151e16942cb83f3083605c4021827516162b1409e81c515ad09d60218017056e09d40e481c715690ade1d983a908a22bf43a48055056d09d620d804120f202b2021c59702e2106c00e800508822a3c2d283f3076a0bcc021813d827a01341d2827485e7005c002801d0b3a169c2988535036a405c56d90dd036509d6056804102421ec455d8a6904d6294a021c3b505e60e940268005026a165c00b8171083600742208a8f0b4a0fcc056804102420f6c1de8043017237ec13a87b11576109452c826b14810bce1da82f3000a04d42ce8597002e05c4308841b003a110454785a507e602b4020812107b60ef40218531027a02e46fd8743153e109424387f1157904f6020801d000a11041de80ad162e2c0c7c190070279109601c83b30bf210943cf873320ed) (q (ReplayFast.packedGroup 6 0x36c06a8b20959b2d3c0678b929583035c06f80d116492afe6198c7920162e2a55eccbd197e30d41d9844e9577307c2848c2695572f342848bce9553049c08d8bc8954f03445db4aa59c722e445d149c98ac22722301cc0117fe14245ef42ed85da38220bcccbf180629445b2417582ea05e40434601878212622c6c6030b1a1802551c5091ac92a7e2da864b1c59284e6878b6903fa301c5b48ba71426317254bc1c5152916a61b781330b512a560918fbb05b92a4e0698b929523174421a4a8f80aa0edc0434699966e2f3460b80370092046c34c4a7f94fe307a4f8c50b13e129fe5288b7494fb03740708cf0856b046c15a43ed81ba2f4c5f98c191836046c0df83ec80232f6c59c8bf3170200447b88f58935707f44d54a6796a203645334a5781ba2ce45f98b8114ae07f47c343f796f60fdc5e24a67995631045a881bf03fa1c842274a6589e61262509c08b142529862f782b91b99296e178870294b346840604a579702022c59c4a53985a28cc6414a5182423ebc8c041a3809a068a527c1211f61293659d8b4d14970ebc2274a49820e113c39b85711eed001e73c8007015129060908a3d9f72041a3a6c7310e9928d60919188930b2fa42278c408877171c21d44df930a137a519c49908a6416a518c3b908d228ae09884988b5305dc043459f8b52167c205446787be41b21b8c3ab06e2119a1f8c5970b4a0fc2510c20f21a5286e0258047171d286650c8a1b038e06e46964a1b943234940de8d40943306ec0e481c51a51285669781b91a85042e0e0909b0ede1dc439d874f206e042a3becf7905ee1cdc3be830e88ef0464833903a886f0a5421b432d8cee11da14ec7dd1fb107be1968ef703de3fe414e49f393e63272509ce3101511e7e09187128abf07040e28d0c8797157c5ad879e8127013c7b18093079628461be8034941f170c8b34a0d8302064a504c59f0b521022065c0290195281601c9020806700cc7ed47ab8092341c06080010e091e1609487aa8d8f0e8c1b886c7071a1c8e3c28722848f05fc1238053077e375488f83cb06ed280e07b8fd6940303c480249ff9f863fb20b6c08102d927ce64d8503191127c61d8848493ab039c04345778bde15da496c91113aa24b24f7c0e501ce0db24edc05100a60b224ebc05303a2021a0c1c183033126164eb84e109c626124ebc98d09ca261a26fc99f132a137c4c549d5a21e246a4e9cd13076b0ed40fd820116c50ed61da8b58939b3e946df49cb840226ae29b88c0935301fc0428288934b324c64d85f9193d2446488892709be2462488c4e309c224424c9c5030a0236e24c1c03d007600dc5aa495199ba14dc66b44738bca11ca4a4c4c720c1231e1e990a891833cac4a442918522065245fc1c51d0d22e609c90a89167121c89b431789b20c5c7f1859b1ba122c62cc8612913717544d648899e56260a440c5b7082644e2241c483229921de87488c08547156c0ce87e283b3046c0b341a1a252112a00dc2a3032500460fe902a801b08ac06b81b91fbe099c00887690eb60682005c1d903aa086a004c00d00160024003801b1efd0ad615a90728adf047c1d3856e90eb036c85a4833886613b4419486b878e175c7538f61101d219e858811484eb071c13a485186663c32426c12b20d11b46199884a886b41f405e43d58cf217ac8748e37035e20cc21a83d50da120ce33c85eb21d220ca425c5ef1b9909861308cb88aff05dc0b9857e853b0a741e8425784ae3df2424c69706dd1d4e7a987530e6a1d7a02dc05b209d211602d89d48aff016c2bf402180b60082419c05b1e9520c602d90c89047016c87043d780b60f5a21bc05b086d0a4e02d8292879f016c1e7481b80b621aa21ac05b086909e602d82789033016c75d427f80b609fa403c05b1bb50f4602d83d08797016c1e547bf80b639023dec05b1c5d1ee602d8dfa8f5b016c6ff47a780b637d201ac05b0069021e02d80868f3f2dbc0fe8d168be31abc87c45e98be217a40d9479585ea201a33fc11d0215006e01c801a8ca30ec474b45bf8b7e44aa1bdc04d06f5010e06b80428b9f13843dc45ab8b56173a312c4b50cfd07be35981ee8427011c10945fb8bbe1892206c3a3218908ee122823a871f08041c74335836e103211ac33504690b8632c82e08553196415440578092015a2e9c6591f89173e2cd8ede899719343de44c98cba3ce21f6c03d21150e0602d83c103b639da009c3e107021c7405580070026173a1bdc0df06f50e2e08c80f108b60e2c809431b809e0154203883f099613d402a804f07a610242f585e50ba63df42cc8831105a207c41b88350cca453440787cd0f5e17ec41583ed06fe194441d87950c92187c264830b1bba0c6c414479587a6013c02a85990812174c2f288370bd620d48a6880f0f5e17ec41583ed06fe1f3464788328ca316d4419855d0c9e14e22fdc4130b6e17ec2ae8832899720fc02780550b32101c26e8de3099620c4415882f0f3e194441d8eaf0f29194632888388f3f20bc415865d0f2a3bf441d47959c52398c36788350ba619dc87444cb8856132c1e48055009e10242f5859907da0dfc8bb883f080e13744198837106a20e47598f5a8f273fa47588f5a8def013c02a859922f1194637b86508cdb0154028866d09161e1e21584768b3316542cc84088e8304647ce42af8372) (ReplayFast.packedGroup 6 0x8f437081350db202c4532807707720b4c322837d1045132e2fa86ef0dea08f4370806306be1b7437586af0996073c2e8856709e6096a2b3cf63017a10d404b856384b238d2265c23d0dba1b6437086f50dd61bbc35785f50ba213cc12d84350c860b4a031c23d0db21b840588063029e09721fcc3a50d110f7e2b585710ac62742129c25312510dd623c837486f333945f28ce10e8230ea1bace5702ce3ebc5824063847a1b6437080b100c60d940ac825d873e0b32129c9351266247449784b70f0108fe48484cb1235045e48483df04a1018e1ac815f09ae159c37780b1047a1b8436e83590dea057c26b86eb1e5617d412e84f3047e07e41078207042a09f4799837504a611e403181670e8e1cc408b8b7f17b2023c56343758842242c1bc837508f2037c0b387470e62041c5828e570092011c5bd437586ea1abc45d85af07f243b41fb898504ef15a449d425d81d61abc139827721a6025c12e9001152108f6058823d029e0cec428439f8c620e7a2acc02f0289132e25c892a887f10c42169102847b08f41a4884a883312d425d8924882f166c8ac43f78bea1604588856519910dd620c88ea85ff046c0938c5c821719d434f406380c603445d38b9b02162e1211ec23d05fe0dd21f3c08f14b10de620b84111211040608087bc85ff0bfc1a682731c1640c42f7840b080e42c41bc8f1a85ff08f40af84d705fe0dd6199836485ff3d8c86980991e11094e61d8cc3023a32146668be50efa336a11fc9a902da126211ec0b102b20d0c19d8f0c84271f3c3a387310ebe41fc61841879ab6357c601906d1921045e83f875f185d040e1098b8081fb2cac58940c580922932058c6ef077a045c28a80b1026a2992058c0b1017602d41bf80050d5e045c36e90cb088a10fc36c8647030e110417f81f70dc203f41c183eb07ce0ef43778479047a0d940a680c5009e208a062c2270dc2145423d85f504a6060c029803502ce03bc3a287471cfa1cec398810307ee0434229849904a20204301858b018a2e042fc8b7e847b08f411f424d8a1217e41bd8db2831f037406f8d6283070374552411781620e0c05a8445087e110408b83331c161fc405c8f9e822f0dfc002824c81fb02c405a837f000a11141de843f08821bbc35781170a2a1b8436c86dd0c8e432c17f80fd026a0d5424c815f18a6435207ec0b1017602d4357837f000a111421f81170db2191c36e90cb030e110417f81f71e56060c28a8383077a1bbc53281870a2a0ef422085f5010201cc246858b006a03f40af83591c1a132c1ba824f07fe1564339818e8997383426542ff862a0bfc0af467381c22bda2f8cb2f17c9045e37a80b1070602d41bf8005088a10fc08b824d8ce617c48b88822822f02c422283bd087e110437785f50932020409a858b01763cac040819b022e01cc1c180b50172093470587f11f3d132e5248abd17bd0dd65498aa484a3266c48986611336132c494424d869a0cbc706837f000a1abc36f86db2196191c0c381f7049a00d4128818f143603bc5978b0717221c4a058c6f5077a1bbc1998af3077a02c4199831f06fe0014357813516aa0d92058c6ef155202c412d90b1088a10fc377825b00e20dd21fbcaab07ed2aa61de8f9888f30484554410f8236043c0b343758ce60dfc00285f10dc211e41ba882294932d5c61d8be519e2330c08e8a4896af097c2fc8b19965e2c648828c86952703845494b55840e08541bb85ef0b5d2d360e381bf038a28646884b499c2a39fc84f4b3d9c1a113c59e8b41823a2f8259ec44f00262f922b6cb4b197630d4702856d19792ce659c8ad1089e2d0459e4b3794322cda5a0c44f002631524c2c985074a339a050c0a100692cfe06d8abc9677346c638803b003d28661588a1896730eac1d98d5a966f07040e48d0a9217242c2098928966b00f472b4b31837e3442597cbdf0bf22fa2595c9850bf22af2594cbf90bf23022590c0df18a234146a08c8d0092070c1d987b0963332dc2fc8cc8952b070454a4b179c1a2a545f2424b98ba301c6be8d771a1e092c5b44b15824e31145f88b571a32347402480f101ae0ebc0e48712962738142278c3a847f1abc2d7823f0591063e8418ce518762f946618cf1195232c41d4875f089e063c39b4a4d809a012c6254415882a26ee5888cc90386328a20ace05149a018c20a89ba949b38144c28acf15d629342278013187126ee5a48ca701b6004a20ac0db083210545a88b4d0a6e26ea588c1c1039232aa587cf6903a643ec0cb495192a23292585c053039a021a583ce0507660e948418ce6960b2c1460481c317d92c160e081c917e52c061ff8d60939b3cec64949939326273257fc0db019e2eda57dc5ef1dcd2be601c8fac95ef106406f89c9197d2bce858849895e332446a882f71aa92bb606d80df16a527264e4899a954f037c5534aeb8246048408c8c36958f29645eb8d27178d292e5648ac70c8d15ce5ff8d631ab234fc5258c568adb047400945658ae615b42b289d085072ddc1418bb695b74104054808b17612b565ba8b7314962cfa4eac04f13a92b465ff8c03165e2fe45688bfc95a72aa45988b3516522ce40e4803d075e423a525c1c914952b4609381c9075e004a567cbe51c0a2f845e38b2b17d22f8c08e81c900252b3656680d701be2d82566cb4b01b632f2560cac1159a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec5f98df91a2100862fa89a30ad2268200cc0190bf2008202ec0ef0bea174402e81f9004204143b4877f061e2bc4070856504cd04163998789020a309c60c8717183503fe6018c91220a3502010cc111ae2008468a40fd84b216b420440938012147c377834f21623e6c7f680850cea373401780f90bd20b2a004c6af0012024c34a82bb0dea28c407e907b0db2119412d835520d600a40af815b09ae110c05e908d046a469a07ec09314c20022058c1211cad026e01a87bf06f9024e79580090da2119428a80930dde018a049c00902621b4428a8465018a3cac83d86d90dba024c37086af0bea1bbc37581170932096c87683a101620d9418f8103088603f41ed809b04ee007a04dc673084209dc0bc809b030e03fc0c7409b8242026a0c7ce93030e059c126874a82f30fdc58c4103a0f642341bc8277146e29a48828ad6803f307c6be8d63003e326207fce0d160a07140df8ed9191503f60b88a9102b902c63688515001204c437781170dba1b6483d86e10d5e0d6443380f902be0b2c22180b12119031634886008163169457a84088137049c594409382620ef438d4063826212640428197005e045202ec9c9082625ec2b4897e8043070451a401382421ec2004cf2b0012004c33a83330125004e79586af0012017437086d90026110c21e8021161e0d92010c05d1e560024370806280273cac3778021001201740b1815d062a0c7c28a8013033213bc040c02b0ab1018e164831f1ff9017637a833300120084377818f21623cac009805d06c9004e18f8013010a066a02ecf2b03a60d640cb8163005600bc7fc84c70289004e24c8081063e066a004c6ef001204d41af80b10a2a045c36c86e100421abc2fa803b00c601742638443087a11041aa875502b643b404d804f026a045c2fa8755002603fc13b8a41146d026e377805d0162145400481350db21b74010835502b610f422184d709b20d7c3708a65010a17d410d85d10d5e026c1698643052a10fa04dc2b30c8e169c2b140638dde00241af80b10db2008435785f500ba110c21e84410eaa0cbc07e82b30c8d0176004802107d900ee168823c8027026c8a983fd1ff22842004c00901621b64370851500421bbc2fa84cb1e56056c0b184d7088610f422086af098e018c0bc84d9007603141ff805d08f228f4569816702061d2c34c83b300260bcc5be40c588f20d9435785f521da073c78983fd04e609142e880c5048246c454381df15f228da0e7c03b039e017602e806d06e9073e23c803b02ce040c3a387490e620a94129810700922f2a0bcc5f5099610545678cc316222c4a031c03f1582191c07f804f01360ffc8a9829b07fa2842004c0b10a2a1bbc2fa84cb0011007e0e2910480232bac5a08bc680130d6405880211e56018c1258151039e0b4417f800902f229fc5a6801f07fe084c008400985fe00242b98ad116720724590401f93060fe459d8013003e2d0a125c0b100c61b64370825c8013071c2fc824b0d322c5456a8a9503fa00242b88af880c70c5405886d900421104222844f06b2008403182ff05a211040ae80b10db21114357837f000a03fc1de8315063e1bac36e85150dde11ec2fa859b06ee0f6c78584f322a60514044856702ce094452c87470c06010c59145678ace290452b45678bf2284c52c8b250e562dfa2b2c1c51661132e1e0858b1a9e020408b444f9e161abc0b88afb02b910fe3578f0b15f503f665080fc882f15a44ae40fd847a381407e85f087db0d540b143798bea16041bc437786fe00141bb8eee86f32d342b283df1a810bfe1bc82fe87bf2d3459b43798236049c62885f918c50cbe2fa85310b02411a168c0dd159908f656680e101b22d3a031c0631c1a17c411e85f9169e330c61d80d9162e15c422742538aca0f7c388410388f22b040b387470e961cc40838b05183e040c60c40b18162212a01dc039007600dc596423d997e299c5f441cf9c0a073c11e85f919c22d3c61d80d91679081601690d6831f008437782530882056c1ac85f51c16160410285f50b0209dc0c7821317b609bc5e9425380420572058c6eb016108f67068acd0ada32da102c277039f381465f8ce316a2310453e8b3c81631b6c36f80210dde1abc79585f5069a0d0c197821b0161062645d8e191181060e002821b13ca2adc56289cb151102c60b1815b098e135c22185d11dce14c42c081df13ee28dc5288a8280c738342f88cbd167e2d2a010cf2b047a1b8436c80630042024e7d382b105a5008637786f5047a018c09a81170bea1b841aa835f016200841ed84d7017602e43aa90ed04a6073c3dc83a1221a43b479582d1030640c40c4843f1e16024c0778205031e0de20c1c68903060de652083ed18050b46876827784ee24cc2b0892e84a7018c01086ef0dea08f409a81170162135c370841706be1b7412a90310ce1045e1dc8e9e80431bbc37a823d00c604d41aa835f0db21bac05886af08f6132c05b80b305a2159c02981cf0f5a1ee401084891dda0acc703821d0b2e15ac81881890f7e0df4323844302be206c08b42058be208146788cab188232fc33981bf089d08162f889c90aca08143398b2a840b0de41028ced096a263a08bc25304ee1a240c78a41184e2aec08b8c1e8d1317c43c58c408ad70b4436e84088acf018c1aa835f09960b4405986ef0dea) (q (ReplayFast.packedGroup 6 0xf242f2843b050a2a3c20442b785de021a0f4c2e90e05042608484f5056d002e14085c90fb2088400581e9032d0bf603f913e821304241dc417d82fa24fa084c2b70952194c15b84a9073e0424721870285cf034452c4297823a30f2084c3cf021107b617382e5010d04261d9842d0d921ac47e683e70b8e37a41e6813909ba351c21d90f106fe0e0c05c839f1036194c2258fa103da061432485ab07121fac841857b0ab6182c3d382e706ca04dc1938109052e0f5c4dc82fd0d760fba14bc32313720bf435c83ed061a25844b789670bbe11f414b43ed918214e43e38dd31e82253a17ec2fd07d90fbe460830d12d50f9e1d983e687db1b4c7a0866513890bf6406880b0f461dec1f6861f05fa25c21f6c9890ffe26d21f3c5e507a60f9a17ec7f912820bf21f3c16308923d8c108840887bf19747e48682876743bc1a186b107a6379c224821102c602dc2d542b7856e0eca1ecce21077b10bc2248f0f10310e7e1cf917c84d309a41de41ed83da179a1ebcd9519a2142c6c743b387660f5c28085031b690ece67a8cfb09fe33b215bc3b3056d0c8e19185070a1236321ebcdbb0a1637021deccfd1b8614046e343b9885a0974256439fa2f633e42828cf2856f0e7c15b8cf686871ac43fe426984d20d0a1d9c4f909fa13ec675439f8a0e14246db439d81a20f9a1a1ccff0a0e3712191cccf0a0a3332082ce2102be1914218842f02c6396c04a810484d313e427e8cf8840b1d0c2e540a384d2037405141fd83fa250a050c081040a03dc050430f87821842103c3431ec6081a12ccb8b045a313a103c5e5081d061e00283af07462c0a0bec9010652237a0b6c6a70cc6189c731415d89c22482099c9e713ba27644f0817d13c5043e0ef85ca821b074c099403b96ee33cc610872b1afd0036190800c8023013c0c3400d801a0d640088489009e123413c8351067e27bc18f83570bea08ec2458e3704b200ec7b183bc8077135c76e903102b90046006835906ae0d44229803b0912122c246816d08ca13b40c7801118fa2efc67e8dbd01aa043a008c15102b200441038ac102ce04343a2416d801a122c2468489080e11a41ce85f504b20d641d9403b801a0c7c1ac85f5079200ec4d4816d09160e7c79a830f08ca0eca187cf350916101c23483b285e710cc87b424da2fe093467984fd1b7d093627d850919fd006e2eb85d512790036245801b001904361268e7d0e762afc08687db01ea2f72103cbeb1466310a0bccdd506460ac201dcf7d08c643aa006c00d02b20bcc006820702a2055c4d2817900763b62152d09f1749030639680c083870f641eb400d801a122c00dc5f5073d00360068153001a10ac17983b908ca053425681c3061e0a92006c32109160ee4518846508560bcc006814902ee12b40e18f9f031d00361dc815d062a0c7c2458a3108d60bcc6f1808107be0db415d801b0aae09dc00643df867a0b0c2ab83bd84ee2de46808d850e5630b21dcc48b05e612342448f3507650c3e4d2849b02f213f448d400d9a0235bc5bc8da91a760c3c00643b384ee294a1cfc5811e66074471b437d81a205a21bcc50b0ca10dde09489f084c316e4130437583821d420d4c2e503510d6e0db8f72819b03343b6434f81ba2a4a019c1d700650d0e2f28eca8037075400d405b809e016a157c04b055d09d60708274867717547f3432f8cee20c2187cd2303fa2de217fc3430dd10bce24585f500120bca081ca1902050bce190870285a3142447f40bf81b602fa159cc2b0f163202152cdbf1b9635b212ec8c709e901a6034825c82df389c3ee84508147028c0b742558b2a166c12a42a19ffa3bc4165429b81be03445da42978cca1b3c71e84608527074c133429191ee233447a88e3141e2352133c117033509764e189c084b30f043fb425381aa03845d2425189a2149a127c1c10376340a126c12102362f52125c121024e302a120c0d101ae2c9a11fcc5b0f16301211ec31f02c508d647a88cd061a238a10bc2171add088e08d812718c9085e695853f1ac10856104888f096a22b2104c87f116a12e44514207980a30b42fc8c20839f071472b41c39b7a35ac2fc8dc88323002478a418f847e106448684b7120d061e073865482f337cc660406380c6110c21e844107e2191a031c17100c504ce1508ef0822f382414882a68203190c320810082170a4c7044105832200d2081c3df169a34140e18d40810b02147d140ff99be29cc3cf8a1c81fb076c4ea40cd9f064692064c5970b4e088a062c207042a16ba04dc5970b4e0882049c595222101a62b485611379004623c801080c73e541f74019800a3d5c4fe8a7b14f21b1c4ef400980120d8400c8009069e42c200cc6ef003101761e884088033018c004851f069e3e6c77683bd0772021403b801900ba10f40a585ef0cea03346e682cd02160a5c1fe80c9013501761a7805c80c7002428f834f06c600647cd8eed077202142f784090b5a0964085405d873e0cec1664021930225dc25b8978803f085c10440198dde0024099851f01261194062906b01f211b435780310d0e43b436c86e1059600bc36e907b1e563e6c031808507420ef41ad83630dd606cc07e824f020618b422184030032007c01088f28033089c0778f2b11e601741ed8019004204143b480ff00d22c140c38df9166103fe07f80e104ce) (ReplayFast.packedGroup 6 0xdfc53a8adf13d24304503879b15c500d60c78011000a0dfc29890c1090a2b9403489be8033082410a8e85097621f2008c171008203340088695209500462cb862d006a1b1401a80410b4e190c00c814b060e07f4066882902aa063c002837f002238247a8885910de210c18690c0819b05c406688450032010431a862d03fa0e0400883630d3507f600c81550b4e190c2cb8535044207f47048199037a204411a41fd8b4e165c11086950d2e111426541bd8c8638247a8818f000a0dfc55b8a8d13d243040fe4189800a2c6c4fa89cb153103360b8803582ae006601a846b0c8606241ad82a915ba07e429a8f19008213e434880cd00a606f402a8187008a01440278019000a00f401f840f1cad0d6e01a846b008213e434880cd00a606f402a8051081e3da42488187037a103c1ad8a6c892301540c38005007a0114028803f1cad12160028a8d0a6e2b920dec485039206f4550448595ae06ec55640cd82e2135c02084f9000a0dfc01a8189092216742d285310a66417424a84971e361bbc13f80cd080a3d8c242815a89f339a427c40b5816a053c08044f98082125c01a86350c5a11ac34d80410782201c34e44ef8192132e0028ae7163e27e44e58a9c88d700d4008c041026a1a5431a862d092a00440664035806a05c2171c2d909c223a201ac4d70069072e298886d10c61b5c432405b800a00f400e8479227637c4511403580820b8c348800506fe3a8421f81890d2a00f432185310a6a14cc704810320ba3c6c02d8199032e3ad40e581f901361a4c059803501de03fc89d8479144628dc8288a2e85bb001401e846a80b700141bf804105c61a4434a81890c8638240818ea10b2e10fc33e85a7043a03347b1815b0862060c02d8479148e2be416e8a370bf228ba254c1fb03fe2782171c4a90c6a18b434d85970312169c1718221088a1052171c041095218d4316869b03120b8c2cb85a7043a13167b180cc895306244248040893700141d183ab15f906260c4817089231244020446b88f2395a0c4c2e9031218d4316846b06b21a6a0c4c00506fe16942cb915b02b210fc23585310a660104174848b1e3614d4794831f020606640c4849b009a2c0c4f690271105126e23c800506fe3a8459a4479824211e2242c4a709e911e60938a2488d70ba4020869108f2054423544798b3a165c29891b303ae184c8c3446b85d20104348846b0a6214cc2458f1b008e00145428b0d153a28e45358ad903821d34824446b85d20104348867d0c6a1904321862d149628e454b8ad8882b169c2cb821f000a0dfc20a4463950a28e40098a6a808f011c57a869288c329b445d8799118110c606484310009113e00289e9151a26ac572444d803a29c406c89de88970014808904114c5111629a8f66887f007453d80e114e110f654e81b7156110be21790c3037e2a2a023c04d008e282a219d03320890b76002803d0e1e1ddc16e8ab522ae37c2218ca6d14ea277c4e58a82885f430c55a44218096012451f42578be6095a153ce0f054e0b2433c90a288330b7c15344159cea465446043e58b3a165c1f2435b94de00fc002803d148e1c3c3ae8f5706b5103e2078a73023a28ea207c11b024e290a1f8c22f13f90fb608e812718850fae09383ea87cb11941f2419b833628521f5c11d025630f21f2c30f145509b613682cc87bf0b247fd81b2879f366c6cc85051b250f363708364826f123409b4297879e0f3414b8cc4834706f40d141938482064c5a943c389120e4c1e143d98b363a8a1ebc67b0d3d0e0e020844d0c5641f21bbc12b0246303210ccf5f07060dda105c20b043216ba1e7c12907ad0ef64a9894709c225121c1c50109fe3332157c0d3055d0de666e895119b232bc29f89ce86ef36442858cd281c71ffc07187ef0b1e1f2a176c47d0f0105b6297816c85a71c046f642b78c961a0214fc65d21e509b686382d284cf158454f422b898a160a108c67506660d9c16581cd0f29071e01c8f052091066e0dd81c51a55064e12080cf173106060c085d2831f00141bf83f082d7099c14f819a827f00e401b8b32821307540c9406d80da042209dc1e71c3901b64c9806c8213264c67c4105877e275a05cc22b0372393a051c27b1e2501b667f84ff19e5008652f80210b9a13541de8e428043008403683cf125901b60af8021081e04240368cfb02c630947238ef720622ef40688a4e80db00840b1813f02761acc207844900da02e41c283eb070600d40f98dfd1f3d01b61e7818e804301b40108e210c8a11240b18e0905da0e1405c82b6804301b401083d880db0fb426f810900420fbc2078cd302d61d247408d9700da103c6698d97014619f41bb8d9081471c0c6ce406d8bea0de46c84021820a433c1f6840f0212137c0108cfb1b8204a40b587491d0201b420a867d090a3a2c1d38dad042236c2036c16b0e961dac3a48e81025207e42fa82811ad2037405183e504da01b40e3899d090a192c4cf85df07bd10563818dc6881f0fb427a43f986ca18241b441e986ca07a41b543f78cde2ae2010c99d131a12e401043ef933a25a4186894687db04247e688ea87cb0f9406e8d4c87cf18a45af4293841e0a4a1ebc11f07ad000e68387ab0e0a1ca40018bee8003000472b43d7825630da1e6c1270236317a177c28705dd0ece319863f05990c8e683918285df))) (q (ReplayFast.packedGroup 6 0x37da034c0050139018e002854880b7166c2d1860c808f0014772909c8083449c1ba403f87a6436a01ec65f0baa150201ac6450385007606789ea80130474004401781ba0ad2009c20d0219004625c8e291c9618641e3862121ea1272004c1bb05b5001e0e09104800b05c47348007000a0024008815706ba0d8c02040118136001e26c80070b4e190c2cb80090442004401f81831cb6004c2274011800e169c2cb80090442001432185350fa2396c0088361037a004e42282348023001c32185a70b2e002411085350fa2396c002803509a218d4320862d029606b405a400982aa0012003c157000b1364004801309a200d400380170c6a167432185350a66056c40d801d007a46cc704843108f23c1c21880c9002200141bf8703014609ec23f8575236240640fe806905c6062201ec4d1006a001c00480130a6a14cc0ad881b06be007600b80410b3a18d43718017000a00f458e8a8514722c7c4fc892d003a04841d7845309de2b740fc8f850e7a46fc5008ab105762952020d1b309dd004e003801300120d640234017802216742d281a515c1004e1a880068013001c0ac814f002e18b435680070a6a3c640ac809b029e0024008800506fe46c402088450c86396c11a86431cb629d45468a2714ba1214565801d0382218c0094041800e05640a78017013616742cb835f0c19005e29a8f190136190c72d801103be2a0c51b8a69003a3b62004c0070502134401a8dd9000e004431a859d01123c1c3814007800a00f42d38597021e04cc0048221089a00fc0318183089e12a44608041075e005c04285370bea278450f827102421d9c0039002808312a454d8a3713ee06fc1c781210e422812004c133021e02c426886430a6202dc7048103017a00fc15881f91bb2053c05987bd020201040778759030e1a4c00485f500b63d5c4774009830e0104008800506fe1c0c004843f00b603fa05ec005021e02dc32181331c12040c0588035096618d42d285a70b2e0874031801d029e02f437c86a906ca0b64193804103960b7410383af0eb2084c51b40bd8b4e165c10e86431c120044002837f1d42077c5628ae5153602f40fd8840816f04cc058803509a218d42ce8597029e063c01f8a1703aa376405980b702020104303830f02f1063e087859d0b2e184405881330b4e165c10e80350c6a1344008859d06921ba438184db042905e652d83490dd104ce08780b1006a13442ce85970d82184400886350b3a0bfc381410f806a134425980110a6214d4299862d0b02043c422817902b6206c35686430a6a169c2cb82210fa2396c00885310b0217d4002803d0c6a04cc0de842f07de1aa41b282e305b20c9c5408ac316120ed40e584790756400a0bcc0110a6205e40eb8587078201020bcc10f0b4e165c10e803509ae0852099c0110a6242141dd901c821f004405885310c6a190c02083c11f5242da058c03509a202c205ac5a70b2e087c2ce86350dc62c748ca83bc816316742cb8613011300441028b1d161a140c5424047950a2b6451c872b13f100d601a80110b3a190c2cb804702ae0d7470483630696043c32180110c6a14c42c089b70595011e01a8089016a026c023815b008241ec1214047a3663ca4058834d002200141bf91b10c6a190c0a780411f06011c05e854503bd033601490d2817b2a0c56b8a9b146e29a400e84790382071a05ac089006a02d41af859d0b2e183405e82df1ed102f658f8011000a0dfc32185311cea396c81240b5802200141bf91b10b3a14c469e90350b022b8475f83bb008e429c4db8add0199022601a918f00221674321859701120ab404d8359021d02c6008859d0b2e043a04dc0111a7a0102044c351006902160088531118246a420b895a80c7169c2cb821d000a0dfc230403589b2010426880110b3a165c298803500c6211404283e50c223ea48ce40858b4e165c0aa822102ca11ec26e84b30022190c2988581007e396c0c1844f07de12a428787c30f5e063c0ef894d128622044a5406382ae00d201fc6430a6a08240cc4035806a165c2ce803f0c2100d6042813309a200441548ed709a201040428133007e169c2cb821d0112056c0c1803509522304253813900221c0c26e86350c8618ec031800912be255c25089588113169c2cb8133043a01047c1801109a2021415483910e061b8401f8187000a00f41bf8531087e026c23282bb09ae002412d90171ec602f404480b5016229c41f88378816b288c514822f13f5026e05a84c4810b04cc1b7803f026601047c1818707220214222809b0166053c816843f202e118a042c5970b3a183c53b8011135e190c72d85311272268c58f403f80823e0c2688011000a00f429883c10b02188c84283e5036a021401f840f148e114c24d870515f21e3c517868b145904ce29a8133063e468a099c13309a201040bc835509ba16742cb861100221c0c26b81910c860ab40ac847b00220014263899903be25f44c889b113ee0f843e0417982b211340a88f83030e10540bc90170d26118a099c4d1002201047c18005007a14c41e085810c4642141f281b503ae074401f840f084205640a8849b0e1a39e40998e571c310aa61e68702819b10cc0664133889604ca087c60d021d08567b1876c8413111470440cd800a00f4542843d019907f6002803d019b00747434069800a) (q (ReplayFast.packedGroup 6 0x2e0c0338b9d00c62e640048ba9004a009c03a80770ebe1cd438f8195070e07e41ed80af01b20252037cb2700c62e640048ba900de07fc04ac35d000901be0288b8b164e1d7c39a871f0409019e100875280c72a9c0288b8b17061d7c39a871f0e6200e408d8165061601545d98053173e009401382c103462f0c0318b9d00ce1c340dc800500de014c5cf81b9000a009403a81951e3207e41028b2680df3f6c78c916c80cf01545d983a5176d018e0288b8b17061d7c39a8039023601545d98053173e06dc1bd8bb6802f0d4c5cc80091752014c5cf805117160cf41a88baf002e0012004c0511716002482d8b82801301445c580551766116c5e084591776114c0298b9f037601cc03b82c1176e0e9400484990a2e2e0c5cc80f1154e44ea004c05517660e94028805305aa0b245c58b9f03760474160867d0cde00241678775051a205472a837b04a60d2c5cc40439d6a2e72002c00500c63302002c165012a04347128d6b00ce359c0378c93180a359404a8b6701ae083400284411aba0eac1f0813d0086140c3ce8d6d094e041427a8191083d04360378c93021a2a8c2c2410d80de324c10f8c04812b019c6b3806f1926053c04a8de3205e316c6b58c051aca2a8c06f90b2812b01bc649810d029e35ac602814d206202546b28aa301be386c0778337028904360868c051ad62e94068820d023e3c0c6b6411f80de324c60280671ace41ec62d8ba501a208ba086c20700df084c037410580ce359c22984650265019e6028067192603cc1098e1b0a163592033c067041604346028213020a141c85982090572316a033c10d1aca0414033850b04120ae408f8c5a8267416c62d410d9ce20416602810516ce035c52785071ad60544649907f020a2d9c06b820d1f710416109847b02ca05640a68c93180a0e7c052406780ce114c6b6845718b6140423d8165020a2d9c09d8c931406085408641059ada1404106821302d21d1c3988c0508f604140a7810c80cf11ec6b68501000a244c09980671926053c10e8b6680cf3014079814900ce3a320a4c0a5180904ee60280f301ae386a099cd6d000a35ac0868e17215a324a082d07f1925024e090839c8113046c7ae406380c608fa037ced91809018e6b28c0500c6324c079806f06a6350c091815302ae2d9c6b583e31ef621d2037c089180a05943e48d431aa6018c64990490e6e1ddc037408980c6354c7978f45192609ac6ab406f82460c2c0374063828e2d9c6028669029605245d28d6b0f061c743b980631a86048c03740638cd22e940a38b67029635ac3c187191cfa022c06d82bb00c637ba037c2d506ce0b5c161819a80c741d469540238436024c09d4005800a05ec1068cc0800b01bc62d80631ace00146498131090e3cea002c4d102f633046b58d6505a21d1473e84f700462d9c06f852702722b247ac8ba507fa08841fd8e9302be0f6c0028f6280c7301423d84d10a56134423d852100de316c031803909ee2b2404d8d65076204146498f4901e64194397873108a61c5415c8fed005e0aec695804b01121c4c8df81b71ade174c68640899a562b24032813304a6089c12a83ff066a069c0448d0d0302085a082c06f18b613a45224063820e13dc398874700c63304109816880c704140378c5b1a86134427b87390f2e3c5c6b787350f4200e423d8ac91aca14841d8848108a629147f68c930062090c1608e550336157c16190bf058e018a121c4d11ad613dc1ff8d61083a119c1ed8fdb1ab904166a1824316ce03a40378c5b025a13446b584f70e721e5c78b8d6f0e5e1c5423d80670902114c5228c931aca148412983ff206235847f68153044e119c0178f011aba3f140828d0d066a34aa121c7390f2e1cd438f847b09a235ac0378c5b09ee359429583b107c604b4240887508a62732104c16506d501be0bd806e840f053c649406f998213dc602811b00de3e2a08fc12916ce035c0b487491d0215bc6b087451cfa0ffc152410d9ace35b40868c5b08ae047c602410d980a03dc0b28e4704122e94086820716ce40c40a68ed31d9a440a103cd6b1ace141c09480d7040e04f2104cd671ad635b4283812901a208243928e1a845f39ec3e74221874a2c02086c165057230146b38d6d0a02087c086421d843a301210fc14d16ce087606b8a4e842b05441b7421381be3592106c1211809082e0a78d6a841313f41be420787c63592102caff05062bfc56d41fd8a1636020f7c5030a0235e2011c3e30045077e73e87150e7e030a0ebd03102b5031606290d283ab124c247880683a302740ad41c789d606440e341cb89d6149a0e3c4d10a49070e4538edb100d06fe32e8e9d0ab614ac23d82b6835b196421b81ac837b20fc40f881d141e20a20d6c3111e6d069618e86fd05e2196474d8f1d05d60b842be88070b5106662ea8266831f134429141899e5625d20c3ce631271060e29685690b2505e62b48fd882e30b7c153416b8cf24202099c25301b640c45b3412f899a22ca08fc11f1f11043e13d8ded066206c412a410d86d201e41b7410389ca239a080c631059503fe2ad891504ed037679a88ee800b001410540c9800a05aa062c005018902f600283428143001405040b7800a427200fc005003d02d600281ee816700144ff40b1800a091a04ec0050869026e002812e811300142014085800a) (ReplayFast.packedGroup 6 0xcac14a8119148a122c04386a082330c24181835707b1044e380827b05a618541518254821b177c36a40739b9e15541cc80728217144428e851b031d038e38080911d9d009625b864b01c500060008024820b00040e140f18002075206cc0010359030600081a480bb000402e40218002008205ac00103d9028600080a0806b000401a40af8002042a056c001016902460008174810f00042bf407780021b2a03ac001055501ce000882280e300041124059800210e202ac00104f1014e000827e80a30004403404f80020f42022c001010d00660f781fd1af500260ce82388007138c8a681868003006441b80d900020cc440f400181b202b402c914109ba013c004807300e20154029807500ee00040018d371a7220f406a83a5155e176419386a72132203c40587630ef2011400282290bf217dc3f187d706e60244060838c808b0c9c12f834b046e32d40f280ae80070004056804f00120154116800506960d140228ce919e6332c1d281bb023a000a022c0ad009e0024553811b06450006056804f00120154029804500a231e46278c7504b203541d2800506960d146218c65044606ec00082e681b3276c16f8826815f046c1734059803202b402a804f080e20dc02c84f30322005c02a80510bde45d4416882b082636bc63c84591b7101662759140803302b400c80f101b204cc1ed80591a8a1bb43e284dd09e202bc416405980aa013c89a85ad0a8e20a40278055226a0164039807100ea01dc41e8329103d0366056801901b219d42f140d981e21a9400c80ad00aa014c027810522ee44d444883c507a601642e088af10ae0364465864b22ca00245778d330462200a06cc04f00aa44d402c885707a622bc8bb88910b8216b41e2914109ba1a942a7810d01b222f42ee864f0cda228433386bf084e3a6418587b70f6a1eec3f481e305160c0443c4105803202b460a8019015a368c02a8da1074a013c00480d500a634cc0288c6d01e217d40398071008a01d403b8039071604643af8da70e5e1cd473e87a1034639547ac8423083e06dc64b84bb0b9e369474884a7114903c605685c510750366296852f116d009e2688eb880330154027801909ba101a00cc0190666044a00cc0ad004e171441d832722ee013c02a913507a617142f288b10b3203647a0864b10161c1c08280f100323c84140884681e3013c02a8599064e3d0440687a309a203c2082c80b0e0e20343d1864b1e2238a476188a3096603c60bd81be81b322ac4468e291cc61b4c32d8876804f45dc02a854f0d9a0c9c0398071004e013c03a8077226a0f142d683d3070e204433680f1020a202c7198707023e036400c8e291df6229208fc4d11d51041673186d30cca2262078c88f110e21f444281890cc6176c731864f0b76109c4058ef302da3524719830b05160be47fa8f3f10e50366082888e815f20e44158ec1105d02b605780ad0dde20e2056c113015a047c35a813b0e06450406c80f109ae0c6a078c0f109ba175c3368f2b028a202c8a586cf112a06247578892828b1ad400c8e330e0e446430e886110b23b1c42d413b815e047c056914109ba1bcc37e88cb133601540279177226a22341e988ab1c523abc2e786cf064e177c09d885281b33cac43440af823e02b48a080af0d6a19f438186dd0c96137402a804f09e213cc20483c90032036488c88050e12051443f88a31d8222520a2c66b028a221c1768904828b104c19d85911131036644588a91d822272057c11f015a4504057813b0de6051406c81bc828b01c402a85ab0a8d04ee029804f222d03663798055009e0c6c09d86f300a60a0433e807500ee03642f285871e8d02be1a6867d00aa013c03a8077015e16642f285870c2104ee2529134823f1bdc795886e820b19b444f88b51d9222b4078c4c7063502b605680f10df61c0446240f18dfe02b4078914109d2139c03a81050a7a047c37f80770bea162405684dd1cc6203c3d787790bb6145427b911b0a86158409d90cd0b1a163c2db85b3112e0e940a280d5083a1e743ab84bd1dc620ba09dc05500a6013c12f82570276051411686fb10a905160278051171211645dc413b8df6227a056d141020a047c37f84dd1cc620343d1880f0f5e1de4331853d0a32145427b805500a60114027805100ea01dc09d85f50b6a1624274813d0c96446c8718561219a0fac340825f069e095c05683a7109e205c45f85a0815b192c3d186630ac21a048718459015a310209ecf2b11e504ee8a08105023e1374731813b09ba139c274889d112645dc714887a82774504082811f0bb604ec20084e70e0222a209dc837026745dc415411f8dea044e7958870821b015402988c30bd63c7a082c83500aa014c2f58fc081e31bec46440d99c6e13d2057c05500a617847e0409587a612ac0a58e5e80df19747f086a280cf131c45c406389c21edc40783f30939012606b80d116da40c45d540439c6e3cd417e89d6804b19ec73381b11b9e17b40d581f107360cbc41181131e79005e79588ea8007012406a8002801300945d68009002e2ea2012c0091752018c5cc8067028e2e3402180631732019c012814700122ea44148347051d010e17b8347175d00965c18053173e01445c580250ea6010a012c063173200245d4802503f204245ce81fb0129019e5938b8300de01445c58053173e)))) (q (q (ReplayFast.packedGroup 6 0x3b40b9804506ae00c416483b307ce00140bd804b05621a3411a803700c20f5c4a48319125a00e2030c2c9035e17ac1ca805c806f0114818905f0bd60e5486c803721560c64202404b86c63794795834b06ba0d5c00f81a90062012c002404d82960682025c273046900c67fc833707bd007e795801f06c60d5c038401f9e5609cc030801f06c600c4025835d0696013447a84bb096e239426188e8809b07e447b8077009901860bd8016809b35d46d28c9702aa30545b89049220a1cd438f8060803f04b41ab804b06ba0d2c797804d04e609f4029812d1dca007c0968ee5148a023c8898080811f03b40a5814703660e5c24482b1089216f40998552803f052c00f82cb0c8a0682046c8f700ef238c19488d480e30014018804b046901361b18357000a00c40258f2f0469012e096835701da0d741a58ff922160cdc0f58295148a3b9416581cd161644042bc81b2807332746158d83000e348201bc42b09120e5c196403186c63792014c62f0c7a191431b842b01660b3200fc629020100160028c690f16304a002c0391826007c66a80311b3204a401b80051dd62eb2002c0051b3a007c66a8037182600e40528c95006200a42948ecd22aa0ce44964039803e02e466a4031803e335405c8037006205a460987470e6200a400f8cd520fe40bc64a4037803e33540028d9d0a06364a014c01f19aa00146ce8d930a0600a400b4031803e052466a4029803e0014728401f8052366460981251b260ec40028d9d09fe007c22984810f5239e40188c95028e19a40a58b6f175a1e0c6cd40319b32304c2298d930762367427f9064803f05ec00f402982f600146ce803102aa00a46cd40319b2600dc64a8b6f011a007c2348d8b08a600c46c4840d0e4642e2018c0310882366a01bc0310296366a018c0051b3a00a600b84fb1b25007e0968115148a325409680051b3a2ba407d8c13003e02dc01480e501960bd404a892c80532dbc5d6909f16de2eb4067802f0e521c9c0148e791ae640441ae81f902120f2a00fc0fb000a007c6ce40298e6603bc81e401f948a45440aa84ad125900165748029025a11b40028d73003e00dc28b846520d6304c018802f01de03e409186871b1601346c983a5009600e45b7815504220972025cd73037607140e08d311aa602bc68b403981b61c4a01bc037007204ec5b74039806e012c01c8d8a80970ffc5d680d51b2500e601c8d89005200146b9801f02aa32546098d991b3604ac2338d92807300a40028d73003e00dc0aa8c951826366401c8d531e921ce43cb812d1b260f3c06a8f17175a367c1df80fc807303846c940379b3200dc5b7801f192a304c07980051ae604ac01c8d8b009a0e9c38981c50382354c1498d168073007c64a80f3005203a40028d73025604b41ff815305821c4c0da81c90f4e367a01bc0051ae63664095801f192a00a409680371b16054c15e80ef1826364c05f83e11b1205140588712806f00146b98d9902560e9c01b804d0072395439a801f192a3de46094039803e32540468005016200e46c9401f800a35cc0148a4520f6114c1bb814716de19a40a58bad019e366c6cc8d93079e0f8c361400580520aec69883471b0e007c5d68005192a023c119802900ee030c394875b01260b04574809b00962dbc60980f300e2367c0ef872f1e92152c6cc8d8b0a2e1a3c518407781a601da038cc1303ba01c46c98d9901aa41c2049c029037201de1ae8d52809708cc32c80c71e4a07e4394875b066a3fcc68b4005803e2eb40148ae9013604b42368a4520f6051c23882bb1b32304c6c58d31024a0e9c5b780cf027e18a4574835d05ca012c00282af03f2032200fc02901ca0ff4574809b0cb219a464a80771fda00bc0658c130576089c2f98d310126144c28b81611b323d243978715066a345c00f8108812700a415c866907fa42ac18c4077805219a464a80e515d2026c318812d08ca11c46cc8d8b06ba0d1c02680051b0e0c0c0498155182604fc5b78125011a42c46c9803900ee367c30a82750bf2089c0be4093805211946cc84711b160e9c2298669192a0f3c8328c1280730dc46c4402982ba3af40ae84f702ae335405c813120f6024c1ff906b08da362c01481651ae6013466a8c13024200e4574815f02b611041fd90311b120ff417a83a309ea073c77f80c51aa5059683d8ae90136110c0af4093a0f6325466a8bad0126304a0aeccd50172057460940b19ae60704058415d949e3352058c0b11a2d055e2328d9908e2362c1d38cd508a602e475e878482a70ec46c9414f91ba059a0a4c121182502c66b98ae9037607140e48d311aa602c46cf4145809a0b041ff8d8a8277036c6c940b981be364a058d1311faa02c2057c0af06ba35ca057c2d5005200c40bf81d3015e065a025c04b06ba0d1c00283cb0172361a05fc0bf1ef100ce1ed80328267076c02c411f848a3c4a023ce130622011a086c10d0bf6127a039cfbf03e201ca081c10311d1046e06c815d138d03662708016816f0a3432c80b7057e3822037c4f508e244d200cc019198a330c27f8cc6807b198c19490f3101e1ebc3bc85b50c96158401e8543219a01bc264819f04c60e9c42640478cb21acc2a3910b0656036417081f3008e05c208cc11907ee3cc4096876505d20cac189831502ee0cdc1b389a91615046679883f705d2) (q (ReplayFast.packedGroup 6 0x47465681c103f20b5c3b787710e761d3c0c680150cfd006e093801b03820b5c3b787710e761d3c0c680151f7a19fc5ea401b98921e2c5fa400b85ae1dc4398874f001500366568cb517d601047a9400b831a3d4c00a903d17ed00261a68345003e332c0048b6b00162ea40688a411815002e124903080130d141a680a7067e007c005800902b5002e1a68345003e332c1258b48801301e45d44007800e07d4073903100fa0c4c7ee8047141a274c466400783ae001c8188f131dba01fc03d884b06ca0dac16f82e9001200340b1810b0162005c24c8219001602e2006c299005e19ec1ea826c80133b348a94007a062075c76e915500f601a41e984c71025000e18a800304f60a04006831d0165000e006800709ba0c2c06980350076000c00487df0e0e3ab449b4009801a24f400d80d30b6a097c2fe855d126d000e1ac8009027a034c185800709ba003400b8035007616d41a8825f00aa200c3fd87af1ba611440018e630ab6245c24586a080ab034c1858ead063a23b201dc939127e398c40587071d5a24c201ac0d3006a16d42dd8930806b00d41ac8009027a034c00b825f061600ec02a80591d5a0c5447e405990061fec3d78dd308a245342ad8f35023223e202ac315120100ee01a80d306160bec01d864f11b6023c476403b861600d406982fb0a7a005c12f86bd10061fec3d78dd3063a23c4228914d0ab618e446b4035801a02fa004c0d3000e0c5418f800d002e137412f830b0c9600d401d893f11a6240c2da916103c2200c40087610f46080c00485d911c218e4722855b0ffe2462004c64b22c2200c3d78763153e17fc2ad8f6d0c7205ac00488e080770c2c00384dd0c96197420d831d11e100d63258035127224fc468865f0bb63fba01ac01b0b6a06643c8893c801b0d6478a400786b20cfc373801f06b2003400b800700aa0544134902f0566004e7668910800f003400b800712220f4c8b78017001a00d41ac801f0025001e0068035002e0d6400f8007002740bc02c400786b230ac1a88d83067e3274003831f063a34847fe81d300263e5c1508f65005e19e4708813d217a020c3fb87f2806b0cfc1ac801f001a0d44164803b188602541e98035029a047c0614035896200d45fd403b86b20204006803b212224b4159403b803e0cfc1a88359002e020411182c9063e056411d824102ce1d1439d89f3007602242818c8081030d6400f8151010101660a8826880ab1f9c140800d063a399400b835906a2007c02a80590382137c51a8c2a80b3348465685031a3d015626f8d82801b005c062835906a20cfc00f8091015e003402c8da701aa122402a831502f9035624680af86b2007c036409186b2007c03b806c80b3046c49f404b805204f4325802900b212e476187fb101205ec67e84f70a4e36f426e80df1d0610a470d8c28807300e40bd80910c9600a402c890f0cba1854293804b0ab613a423d81890d021fb447284a3063a44b201cc17b00710246014813c80b3035402c80910b8212fc057804711d102be47d864b1c3e233c18680050d7a200c3bc80af124e458c275834104a102be50788d9021e0cc4089891e812312fc0574059897e241c06d85c71cb239340ed83bf099a3e4c07580590122124c29540919cb239340ed809081b7134c21d40d58982248a069cf2b0149033e2da879106161ebc3e688ed0ad21e4c2df90a508a20dfc466818b04be0fd2065cf2b11cd032679588e4818f131c1dc40c587a60bca061cbeb16a63e445cc40b1821602c2043c4d7010d015602a836c8183138425b84ae812b24b404a40bf863a23da05dcf2b11ed01c6380853a808b0f0409a80448087010c03840b9808608d205bc04303d102ce02182908163010c38140af80862492052c04311e9027e02182350431026e37a81c6812b13d467f4043a29e010a049c2df006d023e16f828d0cf20cc486f408781760c7c0b04063853633bc06a8b9480870c5c190912301263cac0478043010e018c4b683e9101e1ebc26a896502f225aa031cf2b227a448c04780430126135447286a7096a0f1c47888ed119a175c03181e1220d024e8918f2b11d23cac04780870086197447888ed09aa08ac2eb88e50ad2137414e86ce811f3cac047865706421ab44cc408f89b20c84021832509aa195c0438f2b12d2265c4aa865d0c9a15a442f894712f221740f0808f01261e343e687e10fea11448998fe50d06038413284111099024e2b485d70cba1a9c2238f5b0fea1ebc88383dd2265023e216842b131a21ac4c340439e561bac19084cf133e1bac79589a71e561bac89e89530126021c0478413062e1bac79589730d56136432b881103c202547ad837f0086262c3128fd11329010e2db85f51bc63ba44ca848d09120f1c021889b030502562b4878d0f9a1f843fa826111021a144b189ad1c8a262a049d1491e561bac4d9408f864213543758888810f204409e4081849a149c00b4077891a122402840718e060012014c6fd005101a679d815a80c33cac474404b873e14ac00b4029809611bc01480870c29012e408811921fa012c0608290809b1794034404b863e1bf4174866f00520dbc043809e80731bc40e5403786ce007c1b4402985d21bf43378104803f0d8c78a835d003e0d2c1f381a901da05cc0228029009a0d2c1ae802906c63794795801f0352) (ReplayFast.packedGroup 6 0x192c00b8005100220143d287a30e12212c85884dd1e562084474800b11cd0006795800d0002050c4744001801a001c46a85df00020c2c00b80d3096e03641898f45119a04e48b5400d800e235400b80d30d9a238c059808d003223a425b80d90b9e043400688e48033034c00080070d9a023400b80b311c6235400d80190976130c472401b83c6177c06986a50c32186c30f86b721e6203c40587bb0ef60f1403387f88033034c00c801d11e60a7c40587071df623b200cc0d30906017c473883311dd001e000800711de00648ae8000800f176c000801701a6001c4058707003602e43f288e5084a23b200dc0010616005c0698e49015a04e42d8814311d212dc06c870a800f176c000830b002e1b34731854d01b2239c4748ddf066e02e40f380070035000600b80d3003e23cc01188ed0b763ab440187fb0ef21ebc6e9802511d20cc400e85d7229a239c00088ef0aba398c3e984dd071200fa012c0d3002e23b475687fb1ba6193c00f88f30046036430b8e6311ce3914477402391aa007447680d30b6a0bec47185df0c9e3ab42a8880311ce1ebc18988cd04c2156c2ae80dc803f034c00f88d50bbe008c2dd88ec803f007c001865d01a6192c01286bd004620042ed87a311de0cc4039402581a617042e188e50fca2332011c65d01a6192c6eb84dd01b23b34474401f8cba034c325867d002e1b342da801f0bae030420d855111d2137406288e68033442405c40138006004c0078018800f17d4003400980720022010c04b0011000e0018008803f17d4021401d8052002200dc0bd001100668a28008802b43f400440138bca0022007c7010011003609c80868017192c25b84270cc2009423e845d075a117c287850d0752049c88a40099e5623c2003c331063e09cc0118147016d001600b9119096e0182001c01f000a000c0788070800b002400a80370c1618140038013000a007c1fc8077001e0a04143839307861e1c1c2863303a10016007800b050200341af8f4501720012006c009006e1c04302801f07f2004c0078007001a01dc140827b050e10ac0ad815f2062135c26390d3013a02641c1863300de0edc23a4013801e001c03b842b05020a141438009003e004c303803707f218140ad815f09ae434c01683870705004e0288013002b0d7c007800900160a0400f815b02be135c8698097000a0c1405c4013800e007c09b400f800e028c13d8285050e002400f800f0026014409b8013050e02d2009c00700ee007c0048287050a09ec051800f072619ec3c3400f801e0e4c73684ed0029003e07b85e50026181c276847107f20174504800e802b17942cc8a090b563cdc05040138bca03dc30383f9081611cc2cf804f001f3fe4050400d8de63512003c0090016001c87e80f1050209ec143801f001a003c00c8f13002613d426381410bca206404282ef03ee061485d4013802e02e400980148033007c1408007001e002c00690fd01e209ec063892d09ea02e400accd3181e319c024822e801f04c4817912f003500361428009001a00c48178f44800f43f400784c709a2002c1408009002a00747fc8f97125a13d400b827b0012007c003802106be182c03180188043002414380b5006d007600784c709a2002c27a801f0502027c00b4015801e020c00f828109ae006c00a40198032115452089bb1469006e08a80cd00d1005600a860b06be0a040058e650742003c26384d104f6002400f801b125a005c003806300ae0a5c22a81070e622be43a381671375006e00784c709a213d200ac00f098e134427a801f00da005a007c281050a0a1c004801f103211247d0838500d6038c010400d850a0a1c1af804500b63cda005c281050a002c1af81168017024c004c333067e0d34193801f000a002c004832b001a3cbc05c88f7041e01a40ad823d026204e425984d1002e029400788e912221eca007c4a700d900360048111058a0cac19882c3067e0d340028333064e097c79580b911ee0a0402980a5104a0034793813c801b1974478882111c623542da803d02de23bc2ad83970aad002600a800b001a083c0fc801f069a00241f6801b0326003c5a9801d1731003e10781f903b21d140078d07164d006e005800d041e0d3400d86e5069a002c006820f003e006c5768cf2803701e400a800b001a083c0fc8009069a007c00d8b53191203d48088e6f0cfd006e00d826f168d006e0ec800f8e8e39e43a2873b0152003c33f40158016003410781f9003e0d3400483ed18862d1406b81670e8e39e4054902b011630cc03c8b8a801b00241a68015003e310c0068b4501ae0fb40b387470e62006c5a48b8a803701e4619904917a900560058dd50012006c0dd81c900ca0054006800b069a34ec5ae8d3900562e7c0ec808b0e8e39e485c80ab006634d2015c34d0012006c0dd8331039234ec559800b03a6039c1448f8d0099006e00a800d003e0d3400483ed0036064c0a7401b80120d3403c82d70ede1dcc39d8749011238545a34015803e0d340058009067e0d1400a81bb196a3c047fe4015803e0d34004847717d50036005833f068a39948c6802b00ea2882005c34d00160cfc002832b083202e2005c00b001200340fc834d0035002e1618009001a049c0fc834d049e002c51a8bf4801b07e4004834d003e0054161800c802b00241a6801f1886))) (q (ReplayFast.packedGroup 2 0x13440648001097e018400080070dfe04f432e80d30c96000c3ea801122ca137440087a3000a44742b480fe800f000425f817b1e56001c26e8e510205001e0018f2b01a6004447440038002034c001800f0026001c0108008800f1344000400582f600067958005000223da002cf0b01a600541998577027a) (q (ReplayFast.packedGroup 1 0x2ec0008005001204bc0034009800212fc03040078006032c2728e3f101e000400284cd0006175c069817b1e56001c067813c800f1bfc01340058002) (ReplayFast.packedGroup 0 0x817b0006001404d8000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22724 : (runProg 6 (evenMask 217) (s22724,get4 s22724 0) p22724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h96 h103 h104 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22724 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1093,Z6050,Z1093,Z1093⟩,⟨(R u103 Z2022 103),(R Z7114 u74 74),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u68 Z171 68),(R Z4489 u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1223 96),Z6338,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2264 u42 42),(R Z7291 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z436 u74 74),(R (R Z4975 u15 15) u79 79),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1495,Z6638,Z1495,Z1495⟩,⟨Z2461,(R Z7488 u64 64),Z2461,Z2461⟩,(R u96 Z3310 96)⟩,⟨⟨(R u65 Z843 65),(R Z5361 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),(R Z6899 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2713 u114 114),Z7724,(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4057 u15 15) u26 26) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1126,(R Z6118 u74 74),Z1126,Z1126⟩,⟨(R Z2054 u39 39),(R (R (R Z7162 u64 64) u74 74) u104 104),(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z218 65),Z4620,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1319,Z6406,Z1319,Z1319⟩,⟨Z2319,Z7398,Z2319,Z2319⟩,Z3103⟩,⟨⟨(R u4 Z557 4),(R (R Z5032 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z6716,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R Z2501 u104 104),(R Z7565 u64 64),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3378⟩,⟨⟨(R Z938 u27 27),(R (R Z5403 u26 26) u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1818,Z6972,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7781 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4127 u26 26),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1158,Z6186,Z1158,Z1158⟩,⟨(R u106 Z2173 106),Z7200,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4700,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u91 Z1381 91),Z6474,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u78 Z2378 78),(R Z7433 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3200⟩,⟨⟨(R u78 Z634 78),Z5071,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1635 96),Z6761,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2634,Z7641,Z2634,Z2634⟩,Z3427⟩,⟨⟨(R u4 Z984 4),(R Z5695 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),(R Z7035 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z7843,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4288 u26 26),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1186,Z6266,Z1186,Z1186⟩,⟨Z2214,Z7245,Z2214,Z2214⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4936 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1423 91),Z6550,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,(R Z7462 u104 104),Z2404,Z2404⟩,Z3247⟩,⟨⟨(R u78 (R Z703 u74 74) 78),(R Z5194 u26 26),(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u96 Z1651 96),(R Z6823 u104 104),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2671,(R Z7672 u64 64),Z2671,Z2671⟩,Z3531⟩,⟨⟨(R u53 Z1032 53),Z5974,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R Z7071 u74 74),Z1937,Z1937⟩,(R u117 Z2833 117),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,Z6070,Z1108,Z1108⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7126 u74 74),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2900⟩,⟨⟨Z175,Z4499,Z175,Z175⟩,⟨Z1231,Z6354,Z1231,Z1231⟩,⟨(R u106 Z2270 106),(R Z7306 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3088⟩,⟨⟨Z493,(R (R Z4995 u15 15) u79 79),Z493,Z493⟩,⟨Z1499,(R Z6662 u104 104),Z1499,Z1499⟩,⟨Z2469,Z7509,Z2469,Z2469⟩,Z3337⟩,⟨⟨Z859,(R Z5388 u26 26),Z859,Z859⟩,⟨Z1765,Z6915,Z1765,Z1765⟩,⟨Z2717,(R Z7747 u64 64),Z2717,Z2717⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4068 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R Z6134 u74 74),Z1132,Z1132⟩,⟨(R u57 Z2102 57),(R (R Z7169 u64 64) u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z249 u14 14),Z4636,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1336,(R Z6426 u104 104),Z1336,Z1336⟩,⟨Z2334,(R Z7405 u104 104),Z2334,Z2334⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,(R Z6731 u74 74),Z1568,Z1568⟩,⟨(R Z2505 u104 104),Z7576,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3385⟩,⟨⟨(R u91 Z948 91),(R Z5408 u26 26),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1828 4),(R Z6991 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R Z7796 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4171,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1163,(R Z6210 u104 104),Z1163,Z1163⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z7214 u64 64),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,Z2946⟩,⟨⟨(R u103 Z323 103),Z4724,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u91 Z1388 91),(R Z6492 u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,Z7442,Z2382,Z2382⟩,Z3208⟩,⟨⟨(R u78 Z681 78),(R (R Z5082 u26 26) u114 114),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 Z1639 96),Z6779,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2646,(R Z7646 u104 104),Z2646,Z2646⟩,Z3471⟩,⟨⟨(R u4 Z990 4),(R Z5838 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7042 u74 74),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2783 117),(R Z7851 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4300 u26 26),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1204 u32 32),Z6286,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2224,(R Z7256 u64 64),Z2224,Z2224⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4944 u15 15) u26 26) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6568 u64 64),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u103 Z2432 103),(R Z7473 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3263⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5333 u26 26),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1655 96),(R Z6833 u104 104),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2677,Z7682,Z2677,Z2677⟩,Z3547⟩,⟨⟨(R u117 Z1056 117),Z5990,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R Z7080 u74 74),Z1968,Z1968⟩,(R u117 Z2843 117),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1115,Z6086,Z1115,Z1115⟩,⟨Z2042,(R Z7135 u74 74),Z2042,Z2042⟩,(R Z2908 u104 104)⟩,⟨⟨(R u1 Z188 1),Z4512,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u121 Z1270 121),Z6374,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2280 106),Z7341,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3095⟩,⟨⟨(R u91 Z529 91),(R (R Z5021 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1527 96),Z6682,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2483,Z7520,Z2483,Z2483⟩,Z3353⟩,⟨⟨Z895,(R Z5393 u26 26),Z895,Z895⟩,⟨(R Z1790 u39 39),Z6934,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2728 53),(R Z7756 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R Z6150 u74 74),Z1141,Z1141⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7186,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z256 78),(R Z4649 u114 114),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1340 u74 74),(R Z6446 u64 64),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2347,(R Z7417 u104 104),Z2347,Z2347⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6737 u74 74),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3413⟩,⟨⟨(R u91 Z961 91),(R Z5413 u26 26),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),(R Z7015 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7827,Z2753,Z2753⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4239,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1169,Z6224,Z1169,Z1169⟩,⟨(R u106 (R Z2188 u74 74) 106),Z7227,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z339 4),(R (R Z4917 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1392 91),(R Z6510 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z7449,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z688 78),(R Z5086 u26 26),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1643 96),Z6791,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2659,Z7650,Z2659,Z2659⟩,Z3491⟩,⟨⟨(R u68 Z1006 68),(R Z5854 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7050 u74 74),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R Z2805 u114 114),Z3789⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4312 u26 26),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1208 u32 32),Z6302,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2233,Z7270,Z2233,Z2233⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4948 u15 15) u26 26) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1433 96),Z6602,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u103 Z2441 103),(R Z7477 u104 104),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3298⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5338 u26 26),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u1 Z1663 1),(R Z6855 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,Z7695,Z2683,Z2683⟩,Z3582⟩,⟨⟨(R u117 Z1065 117),Z6010,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1973 u104 104),(R (R Z7089 u74 74) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u117 Z2847 117),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3950 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1122,(R Z6102 u74 74),Z1122,Z1122⟩,⟨Z2050,(R Z7150 u74 74),Z2050,Z2050⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z208 65),Z4604,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6390,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2293,(R Z7386 u104 104),Z2293,Z2293⟩,Z3099⟩,⟨⟨(R u4 Z548 4),(R (R Z5028 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1532 78),(R Z6698 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2490,(R Z7540 u104 104),Z2490,Z2490⟩,Z3372⟩,⟨⟨(R Z915 u114 114),(R Z5399 u26 26),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 Z1803 103),(R Z6945 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2740 117),(R Z7762 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4112 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1152,(R (R Z6166 u64 64) u74 74),Z1152,Z1152⟩,⟨(R u121 Z2126 121),Z7194,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z269 78),(R Z4679 u114 114),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u91 Z1373 91),Z6456,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2356,Z7424,Z2356,Z2356⟩,Z3178⟩,⟨⟨Z599,(R (R Z5047 u15 15) u79 79),Z599,Z599⟩,⟨(R u91 Z1592 91),(R Z6746 u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2581,(R (R Z7622 u64 64) u104 104),Z2581,Z2581⟩,Z3420⟩,⟨⟨(R u4 Z976 4),(R Z5417 u26 26),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z7029,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R (R Z7836 u64 64) u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4268 u26 26),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1179,Z6246,Z1179,Z1179⟩,⟨Z2198,Z7235,Z2198,Z2198⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4929 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1416 u26 26) u27 27) u32 32),(R Z6530 u64 64),(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R (R Z1416 u26 26) u27 27) u32 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7454,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3243⟩,⟨⟨(R u78 Z698 78),Z5168,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1647 96),Z6803,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2665,(R Z7661 u104 104),Z2665,Z2665⟩,Z3500⟩,⟨⟨(R u68 Z1013 68),(R Z5958 u74 74),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),(R (R Z7062 u74 74) u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2810 53),Z3806⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4420,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1216 96),Z6322,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2241,(R (R Z7282 u64 64) u104 104),Z2241,Z2241⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4970 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1452,Z6622,Z1452,Z1452⟩,⟨Z2455,(R Z7482 u64 64),Z2455,Z2455⟩,(R u96 Z3305 96)⟩,⟨⟨(R u78 Z799 78),(R Z5356 u26 26),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1698 65),(R Z6883 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2698,(R Z7718 u104 104),Z2698,Z2698⟩,Z3589⟩,⟨⟨Z1076,(R Z6026 u64 64),Z1076,Z1076⟩,⟨(R u103 Z2014 103),(R Z7107 u74 74),(R u103 Z2014 103),(R u103 Z2014 103)⟩,Z2878,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1100,Z6054,Z1100,Z1100⟩,⟨(R u103 Z2023 103),(R Z7116 u74 74),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u68 Z172 68),(R Z4491 u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1224,Z6342,Z1224,Z1224⟩,⟨(R Z2266 u42 42),(R Z7292 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4978 u15 15) u79 79),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1496,Z6646,Z1496,Z1496⟩,⟨Z2463,(R Z7500 u64 64),Z2463,Z2463⟩,Z3311⟩,⟨⟨(R u65 Z845 65),(R Z5362 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),(R (R Z6900 u64 64) u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2714 u114 114),(R Z7731 u64 64),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4058 u15 15) u26 26) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,(R Z6122 u74 74),Z1127,Z1127⟩,⟨(R Z2055 u39 39),(R Z7164 u74 74),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z219 65),Z4624,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1325,Z6410,Z1325,Z1325⟩,⟨Z2321,Z7400,Z2321,Z2321⟩,Z3104⟩,⟨⟨(R u4 Z560 4),(R (R Z5033 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1543 78),Z6719,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2502 u104 104),(R Z7566 u64 64),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3380⟩,⟨⟨Z940,(R (R Z5404 u26 26) u114 114),Z940,Z940⟩,⟨(R u4 Z1822 4),(R Z6976 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R (R Z7786 u64 64) u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4128 u26 26),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1160,Z6190,Z1160,Z1160⟩,⟨(R u106 Z2174 106),(R Z7201 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z304 u39 39),Z4708,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u91 Z1384 91),Z6482,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2379 106),(R Z7438 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3205⟩,⟨⟨(R u78 Z635 78),(R Z5076 u26 26),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1636 96),Z6762,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2635,(R Z7642 u64 64),Z2635,Z2635⟩,Z3428⟩,⟨⟨(R u4 Z986 4),Z5699,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1865 u104 104),(R Z7036 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2762 53),(R Z7845 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4291 u26 26) u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1192,(R Z6270 u104 104),Z1192,Z1192⟩,⟨Z2220,Z7246,Z2220,Z2220⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4938 u15 15) u26 26) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1424 91),Z6558,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2407,Z7466,Z2407,Z2407⟩,Z3258⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R Z5207 u26 26),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u96 Z1652 96),Z6826,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2672,(R Z7676 u104 104),Z2672,Z2672⟩,Z3540⟩,⟨⟨(R u53 Z1038 53),Z5978,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1939,(R Z7074 u74 74),Z1939,Z1939⟩,(R u117 Z2834 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1110,Z6074,Z1110,Z1110⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7127 u64 64) u74 74),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2903⟩,⟨⟨(R u1 Z176 1),Z4500,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,Z6358,Z1235,Z1235⟩,⟨(R u106 Z2271 106),Z7309,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3092⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4996 u15 15) u79 79) u114 114),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1500,(R Z6666 u104 104),Z1500,Z1500⟩,⟨Z2472,Z7510,Z2472,Z2472⟩,Z3341⟩,⟨⟨Z864,(R Z5389 u26 26),Z864,Z864⟩,⟨(R Z1787 u39 39),(R Z6916 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2718 u114 114),(R Z7753 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4076 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R Z6138 u74 74),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7171 u64 64) u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z250 u14 14),Z4640,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1337 u74 74),Z6430,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2342,Z7409,Z2342,Z2342⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z5040 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6733 u74 74),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2506 u104 104),(R Z7577 u64 64),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3386⟩,⟨⟨(R u91 Z954 91),(R Z5409 u26 26),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1831 4),Z6998,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z7801,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4175,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1165,Z6214,Z1165,Z1165⟩,⟨(R u106 (R Z2185 u74 74) 106),Z7220,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z328 u79 79),Z4728,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1389 91),Z6494,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u78 Z2383 78),(R Z7443 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3209⟩,⟨⟨(R u78 Z682 78),(R Z5083 u26 26),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1640 96),Z6781,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2647,Z7647,Z2647,Z2647⟩,Z3472⟩,⟨⟨(R u68 Z999 68),(R Z5839 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z7046 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),(R Z7852 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4303 u26 26),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1205,(R Z6290 u64 64),Z1205,Z1205⟩,⟨Z2225,Z7262,Z2225,Z2225⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4945 u15 15) u26 26) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1429 91),Z6570,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u103 Z2435 103),(R Z7474 u104 104),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R u96 Z3294 96)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5334 u26 26) u114 114),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1656 96),(R Z6838 u64 64),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2678,(R Z7684 u64 64),Z2678,Z2678⟩,Z3548⟩,⟨⟨(R u117 Z1058 117),Z5998,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1969,(R (R Z7081 u64 64) u74 74),Z1969,Z1969⟩,(R u117 (R u103 Z2844 103) 117),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1116,Z6094,Z1116,Z1116⟩,⟨Z2044,(R (R Z7136 u64 64) u74 74),Z2044,Z2044⟩,(R Z2909 u104 104)⟩,⟨⟨(R u65 Z202 65),Z4592,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),(R Z6378 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2281 106),(R Z7342 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3096⟩,⟨⟨(R u91 Z535 91),(R (R Z5022 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1528 96),(R Z6686 u64 64),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2484,Z7528,Z2484,Z2484⟩,Z3355⟩,⟨⟨Z911,(R Z5394 u26 26),Z911,Z911⟩,⟨(R u103 Z1796 103),(R Z6940 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2736 53),(R (R Z7758 u64 64) u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,(R Z6154 u74 74),Z1146,Z1146⟩,⟨(R u121 Z2121 121),(R Z7187 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z262 78),Z4653,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u91 Z1369 91),(R Z6448 u64 64),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2348,Z7421,Z2348,Z2348⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6738 u74 74),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3415⟩,⟨⟨Z966,(R Z5414 u26 26),Z966,Z966⟩,⟨(R u4 Z1837 4),(R Z7021 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z7828,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4244,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1176,Z6226,Z1176,Z1176⟩,⟨Z2189,Z7228,Z2189,Z2189⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z4920 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1393 91),Z6514,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u78 Z2389 78),Z7450,(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z692 78),(R Z5087 u26 26),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 Z1644 96),(R Z6792 u64 64),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2660,(R Z7651 u64 64),Z2660,Z2660⟩,Z3493⟩,⟨⟨(R u68 Z1008 68),(R Z5856 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7051 u74 74),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,Z2806,Z3799⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4376,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1210 96),Z6306,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2235,Z7275,Z2235,Z2235⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4949 u15 15) u26 26) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1438 96),(R Z6606 u104 104),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u103 Z2444 103),(R (R Z7478 u64 64) u104 104),(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5339 u26 26),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u1 Z1672 1),(R Z6857 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2684,(R Z7696 u64 64),Z2684,Z2684⟩,Z3583⟩,⟨⟨(R u117 Z1067 117),Z6014,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u104 104),(R Z7093 u74 74),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u117 (R u103 Z2848 103) 117),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3954,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1123,(R Z6106 u74 74),Z1123,Z1123⟩,⟨(R Z2051 u39 39),(R Z7156 u74 74),(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z212 65),Z4607,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z6394,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2299,(R (R Z7387 u64 64) u104 104),Z2299,Z2299⟩,Z3100⟩,⟨⟨(R u4 Z551 4),(R (R Z5029 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1536 78),Z6702,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2492,Z7544,Z2492,Z2492⟩,Z3373⟩,⟨⟨(R Z916 u114 114),(R Z5400 u26 26),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1805,(R Z6953 u104 104),Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R Z7765 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4116 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1155,Z6174,Z1155,Z1155⟩,⟨(R u121 Z2128 121),(R Z7196 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z274 78),(R Z4683 u114 114),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u91 Z1375 91),Z6462,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2362,Z7426,Z2362,Z2362⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z631 78),(R (R Z5048 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1597 91),Z6749,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,(R Z7632 u64 64),Z2582,Z2582⟩,Z3422⟩,⟨⟨(R u4 Z978 4),(R Z5687 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z7030 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z7837 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4284 u26 26),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1180,Z6250,Z1180,Z1180⟩,⟨Z2207,(R Z7237 u64 64),Z2207,Z2207⟩,Z2999⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1418 u26 26) u27 27),Z6538,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u78 Z2394 78),(R Z7455 u104 104),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3244⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z5183,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u96 Z1648 96),(R Z6805 u64 64),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2666,Z7665,Z2666,Z2666⟩,Z3501⟩,⟨⟨(R u68 Z1015 68),Z5962,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z7066 u74 74),Z1924,Z1924⟩,(R u53 Z2817 53),Z3823⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4480,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1217 96),(R Z6326 u104 104),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,Z7287,Z2242,Z2242⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4971 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,(R Z6626 u64 64),Z1469,Z1469⟩,⟨Z2456,Z7483,Z2456,Z2456⟩,(R u96 Z3306 96)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5357 u26 26) u114 114),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1700 65),(R Z6884 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2699,(R Z7720 u104 104),Z2699,Z2699⟩,Z3591⟩,⟨⟨Z1087,(R Z6030 u74 74),Z1087,Z1087⟩,⟨(R u103 Z2016 103),(R Z7108 u74 74),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2880 u64 64),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,Z6058,Z1103,Z1103⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7117 u64 64) u74 74),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2894⟩,⟨⟨(R u68 Z173 68),(R Z4492 u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),(R Z6346 u64 64),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2268 u42 42),(R Z7301 u104 104),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R (R Z4993 u15 15) u79 79),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1497,(R Z6650 u64 64),Z1497,Z1497⟩,⟨Z2465,Z7501,Z2465,Z2465⟩,Z3321⟩,⟨⟨(R u65 Z849 65),(R Z5382 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),(R Z6911 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2715 u114 114),(R Z7732 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4059 u15 15) u26 26) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R Z6126 u74 74),Z1128,Z1128⟩,⟨Z2056,(R Z7167 u74 74),Z2056,Z2056⟩,(R u57 Z2928 57)⟩,⟨⟨Z225,(R Z4626 u114 114),Z225,Z225⟩,⟨Z1329,Z6418,Z1329,Z1329⟩,⟨Z2323,Z7402,Z2323,Z2323⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z5034 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1546 78),(R Z6725 u104 104),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2503,Z7567,Z2503,Z2503⟩,Z3382⟩,⟨⟨(R Z941 u27 27),(R (R Z5405 u26 26) u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),(R Z6981 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z7793 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3719⟩⟩,⟨⟨⟨Z88,Z4143,Z88,Z88⟩,⟨Z1161,Z6202,Z1161,Z1161⟩,⟨(R u106 Z2176 106),(R Z7209 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4716,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u91 Z1386 91),Z6486,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2380 106),Z7439,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3206⟩,⟨⟨(R Z651 u79 79),(R Z5080 u26 26),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1637 96),(R Z6763 u64 64),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2637,Z7644,Z2637,Z2637⟩,Z3469⟩,⟨⟨(R u4 Z987 4),Z5814,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,(R Z7037 u74 74),Z1871,Z1871⟩,⟨(R u117 Z2781 117),(R Z7847 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4295 u26 26),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1195,Z6274,Z1195,Z1195⟩,⟨Z2222,(R Z7247 u64 64),Z2222,Z2222⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4940 u15 15) u26 26) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6562,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2413,(R Z7468 u104 104),Z2413,Z2413⟩,Z3259⟩,⟨⟨Z758,(R Z5328 u26 26),Z758,Z758⟩,⟨(R u96 Z1653 96),Z6827,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2673,(R (R Z7677 u64 64) u104 104),Z2673,Z2673⟩,Z3545⟩,⟨⟨(R u53 Z1039 53),Z5982,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1948,(R (R Z7076 u74 74) u104 104),Z1948,Z1948⟩,(R u117 (R u103 Z2835 103) 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1113,(R Z6078 u104 104),Z1113,Z1113⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7132 u74 74),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R Z2906 u104 104)⟩,⟨⟨(R u1 Z180 1),Z4504,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6362,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2272 106),Z7332,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3093⟩,⟨⟨(R Z515 u15 15),(R (R Z5000 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1509,(R (R Z6670 u64 64) u104 104),Z1509,Z1509⟩,⟨(R Z2475 u64 64),(R Z7511 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3351⟩,⟨⟨(R Z885 u26 26),(R Z5390 u26 26),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1788 u39 39),(R Z6931 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2721 53),(R Z7754 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4088 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R Z6142 u74 74),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z7172 u64 64) u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z251,Z4644,Z251,Z251⟩,⟨(R Z1338 u74 74),Z6442,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2344,(R Z7410 u64 64),Z2344,Z2344⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z5041 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1581 96),(R Z6734 u74 74),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7586,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3390⟩,⟨⟨Z956,(R Z5411 u26 26),Z956,Z956⟩,⟨(R u4 Z1833 4),(R Z7000 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z7812,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4187,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1166,Z6218,Z1166,Z1166⟩,⟨(R u106 (R Z2186 u74 74) 106),Z7224,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,(R u57 Z2948 57)⟩,⟨⟨Z334,(R (R (R Z4905 u15 15) u26 26) u79 79),Z334,Z334⟩,⟨(R u91 Z1390 91),Z6502,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2385 106),(R Z7447 u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3211⟩,⟨⟨(R u78 Z686 78),(R Z5084 u26 26),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1641 96),Z6785,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2649,Z7648,Z2649,Z2649⟩,Z3475⟩,⟨⟨(R u68 Z1002 68),Z5843,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R (R Z7047 u74 74) u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2788 117),Z3780⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4307 u26 26),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1206 u32 32),Z6294,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2228,(R Z7264 u64 64),Z2228,Z2228⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z4946 u15 15) u26 26) u79 79) u114 114),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1431 96),(R Z6578 u104 104),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u103 Z2438 103),(R Z7475 u104 104),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3295⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z5336 u26 26),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1657 96),Z6845,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2679,(R Z7686 u64 64),Z2679,Z2679⟩,Z3550⟩,⟨⟨(R u117 Z1062 117),Z6002,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1971 u104 104),(R Z7084 u74 74),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u117 Z2845 117),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3910 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R Z6098 u64 64),Z1118,Z1118⟩,⟨Z2046,(R (R Z7144 u64 64) u74 74),Z2046,Z2046⟩,(R Z2910 u104 104)⟩,⟨⟨(R u65 Z206 65),Z4596,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6382,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2282 106),(R Z7361 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3097⟩,⟨⟨(R Z541 u79 79),(R (R (R Z5023 u15 15) u79 79) u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6690,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2486,Z7529,Z2486,Z2486⟩,Z3357⟩,⟨⟨(R Z913 u114 114),(R Z5396 u26 26),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z1797 103),Z6943,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2737 117),Z7759,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4104 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R Z6158 u74 74),Z1148,Z1148⟩,⟨(R u121 Z2123 121),Z7190,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z263 78),Z4668,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u91 Z1370 91),Z6450,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2350,(R Z7422 u64 64),Z2350,Z2350⟩,Z3158⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1588 96),(R Z6740 u74 74),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7611 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3417⟩,⟨⟨Z970,(R Z5415 u26 26),Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z7024 u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),(R Z7833 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4248,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1177,(R Z6230 u64 64),Z1177,Z1177⟩,⟨Z2191,Z7230,Z2191,Z2191⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4921 u15 15) u26 26) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,Z6518,Z1394,Z1394⟩,⟨(R u106 Z2391 106),(R Z7452 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z693 78),Z5131,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1645 96),Z6798,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2661,Z7658,Z2661,Z2661⟩,Z3495⟩,⟨⟨(R u68 Z1010 68),(R Z5861 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z7052 u64 64) u74 74),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u53 Z2807 53),Z3801⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4393,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1212,Z6310,Z1212,Z1212⟩,⟨Z2236,(R Z7277 u64 64),Z2236,Z2236⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4950 u15 15) u26 26) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1439 96),Z6610,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2450 u79 79),Z7479,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u78 Z797 78),(R Z5354 u26 26),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1689 65),(R Z6872 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2691,(R Z7704 u64 64),Z2691,Z2691⟩,Z3585⟩,⟨⟨(R u117 Z1069 117),Z6018,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,(R (R Z7094 u64 64) u74 74),Z1975,Z1975⟩,Z2859,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4052 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R Z6110 u74 74),Z1124,Z1124⟩,⟨(R Z2052 u39 39),(R (R Z7160 u74 74) u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z213 65),Z4608,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),(R Z6398 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,(R Z7396 u64 64),Z2316,Z2316⟩,Z3101⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z6706 u64 64),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2496,(R Z7555 u104 104),Z2496,Z2496⟩,Z3375⟩,⟨⟨Z917,(R Z5401 u26 26),Z917,Z917⟩,⟨(R u103 Z1808 103),(R Z6958 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2742 117),(R Z7767 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4118 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1156,Z6178,Z1156,Z1156⟩,⟨(R u106 Z2163 106),Z7197,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2940 121)⟩,⟨⟨Z277,(R Z4692 u114 114),Z277,Z277⟩,⟨(R u91 Z1376 91),Z6466,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7428 u104 104),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z632 78),(R (R Z5050 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1633 96),Z6752,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2613,Z7633,Z2613,Z2613⟩,Z3424⟩,⟨⟨(R u4 Z980 4),(R Z5693 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z7031,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R (R Z7839 u64 64) u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4285 u26 26),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1181,Z6254,Z1181,Z1181⟩,⟨Z2210,(R Z7242 u104 104),Z2210,Z2210⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4932 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1420 u26 26) u32 32),Z6542,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2401,Z7459,Z2401,Z2401⟩,Z3245⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z5184,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u96 Z1649 96),(R Z6817 u64 64),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2667,(R Z7666 u64 64),Z2667,Z2667⟩,Z3505⟩,⟨⟨(R u68 Z1016 68),Z5966,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1925,(R (R Z7067 u64 64) u74 74),Z1925,Z1925⟩,(R u53 Z2819 53),Z3826⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4484,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1219 96),Z6330,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2248,(R Z7289 u64 64),Z2248,Z2248⟩,Z3052⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,(R Z6630 u104 104),Z1473,Z1473⟩,⟨Z2458,(R Z7485 u64 64),Z2458,Z2458⟩,(R u96 Z3308 96)⟩,⟨⟨(R u1 Z814 1),(R Z5359 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z6893 u74 74),Z1706,Z1706⟩,⟨Z2709,(R Z7721 u104 104),Z2709,Z2709⟩,Z3596⟩,⟨⟨Z1088,Z6042,Z1088,Z1088⟩,⟨(R u103 Z2018 103),(R Z7110 u74 74),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R Z2881 u64 64),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,Z6062,Z1105,Z1105⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7122 u74 74) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2898⟩,⟨⟨(R u68 Z174 68),Z4496,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),Z6350,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2269 106),Z7305,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3086⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R (R Z4994 u15 15) u79 79),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1498,(R Z6654 u104 104),Z1498,Z1498⟩,⟨Z2467,Z7502,Z2467,Z2467⟩,Z3331⟩,⟨⟨(R u65 Z854 65),(R Z5383 u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u114 114),Z6914,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2716 u114 114),(R Z7740 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4060 u15 15) u26 26) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,(R Z6130 u74 74),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z7168 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2929 57)⟩,⟨⟨Z228,(R Z4628 u114 114),Z228,Z228⟩,⟨(R Z1335 u74 74),Z6422,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2325,Z7403,Z2325,Z2325⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z5035 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1553,(R Z6730 u64 64),Z1553,Z1553⟩,⟨(R Z2504 u104 104),Z7568,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3384⟩,⟨⟨(R Z942 u27 27),(R (R Z5407 u26 26) u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1827 4),(R Z6986 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7795 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4144,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1162,Z6206,Z1162,Z1162⟩,⟨(R u106 Z2183 106),Z7212,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u103 Z317 103),Z4719,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u91 Z1387 91),(R Z6490 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7441,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3207⟩,⟨⟨(R u78 Z680 78),(R Z5081 u26 26),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1638 96),(R Z6778 u64 64),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2639,Z7645,Z2639,Z2639⟩,Z3470⟩,⟨⟨(R u4 Z989 4),Z5819,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),(R Z7038 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),(R Z7850 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4296 u26 26),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1203 u32 32),Z6278,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2223,Z7254,Z2223,Z2223⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4943 u15 15) u26 26) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6566 u64 64),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u103 Z2429 103),Z7472,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3261⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5331 u26 26),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1654 96),(R Z6828 u64 64),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2675,(R Z7681 u64 64),Z2675,Z2675⟩,Z3546⟩,⟨⟨(R u117 Z1053 117),Z5986,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,(R Z7079 u74 74),Z1957,Z1957⟩,(R u117 Z2836 117),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,Z6082,Z1114,Z1114⟩,⟨(R u103 Z2029 103),(R Z7134 u74 74),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2907⟩,⟨⟨(R u1 Z186 1),Z4508,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),Z6370,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2279 106),Z7333,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3094⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z5001 u15 15) u79 79),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),Z6678,(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R Z2477 u64 64),(R Z7516 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3352⟩,⟨⟨(R Z888 u26 26),(R (R Z5391 u26 26) u114 114),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1789,Z6933,Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R Z7755 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4092 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z6146 u74 74) u104 104),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7182 u104 104),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z254 u14 14),Z4648,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1339 u74 74),(R Z6445 u64 64),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2346,Z7414,Z2346,Z2346⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1583 96),(R Z6736 u74 74),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7587 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3412⟩,⟨⟨(R u91 Z958 91),(R Z5412 u26 26),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1834 4),(R Z7008 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R (R Z7822 u64 64) u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4220,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1167,Z6222,Z1167,Z1167⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z7226 u64 64),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4913 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1391 91),Z6506,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2386 106),Z7448,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z687 78),(R Z5085 u26 26),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1642 96),(R Z6787 u104 104),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2658,Z7649,Z2658,Z2658⟩,Z3489⟩,⟨⟨(R u68 Z1004 68),(R Z5853 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z7049 u74 74),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2789 117),Z3787⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4308 u26 26),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),Z6298,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2230,Z7269,Z2230,Z2230⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z387,(R (R (R Z4947 u15 15) u26 26) u79 79),Z387,Z387⟩,⟨(R u96 Z1432 96),(R Z6597 u64 64),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2439,(R Z7476 u104 104),Z2439,Z2439⟩,(R u96 Z3297 96)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5337 u26 26),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1658 96),(R Z6847 u64 64),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2681,(R Z7687 u64 64),Z2681,Z2681⟩,Z3581⟩,⟨⟨(R u117 Z1064 117),(R Z6006 u104 104),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u104 104),(R Z7087 u74 74),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u117 (R u103 Z2846 103) 117),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3938,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,(R Z6100 u64 64),Z1121,Z1121⟩,⟨Z2047,(R (R Z7146 u74 74) u104 104),Z2047,Z2047⟩,(R Z2911 u104 104)⟩,⟨⟨(R u65 Z207 65),(R Z4600 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6386,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2284 106),(R Z7369 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3098⟩,⟨⟨Z546,(R (R Z5024 u15 15) u79 79),Z546,Z546⟩,⟨(R u96 Z1530 96),Z6694,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2487,(R Z7530 u64 64),Z2487,Z2487⟩,Z3359⟩,⟨⟨(R Z914 u114 114),(R (R Z5397 u26 26) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1799,Z6944,Z1799,Z1799⟩,⟨(R u117 Z2738 117),Z7760,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4108 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,(R Z6162 u74 74),Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z7191,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z268 78),(R Z4676 u114 114),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u91 Z1372 91),Z6454,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2351,Z7423,Z2351,Z2351⟩,Z3176⟩,⟨⟨(R Z595 u74 74),(R (R (R Z5046 u15 15) u79 79) u114 114),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u91 Z1590 91),(R (R Z6742 u74 74) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2576,(R Z7617 u64 64),Z2576,Z2576⟩,Z3418⟩,⟨⟨(R u4 Z973 4),(R Z5416 u26 26),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R (R Z7026 u64 64) u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R Z7834 u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4252,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1178,Z6234,Z1178,Z1178⟩,⟨Z2196,(R Z7232 u104 104),Z2196,Z2196⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z4928 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z6526,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7453,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3237⟩,⟨⟨(R u78 Z694 78),Z5134,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 Z1646 96),(R Z6800 u104 104),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2663,(R Z7659 u64 64),Z2663,Z2663⟩,Z3498⟩,⟨⟨(R u68 Z1012 68),Z5867,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),(R Z7053 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2808 53),Z3803⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4407,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),Z6318,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2239,(R Z7280 u104 104),Z2239,Z2239⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4951 u15 15) u26 26) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1450,Z6614,Z1450,Z1450⟩,⟨Z2454,Z7480,Z2454,Z2454⟩,(R u96 Z3303 96)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5355 u26 26),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1692 65),(R (R Z6873 u64 64) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2697,(R Z7706 u104 104),Z2697,Z2697⟩,Z3586⟩,⟨⟨Z1070,Z6022,Z1070,Z1070⟩,⟨(R Z1976 u104 104),(R (R Z7106 u64 64) u74 74),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2875,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4056 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R Z6114 u74 74),Z1125,Z1125⟩,⟨(R Z2053 u39 39),(R (R Z7161 u74 74) u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z214 65),Z4616,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1316,Z6402,Z1316,Z1316⟩,⟨Z2318,(R Z7397 u64 64),Z2318,Z2318⟩,Z3102⟩,⟨⟨(R u4 Z555 4),(R (R Z5031 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z6710 u64 64),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2499,(R (R Z7556 u64 64) u104 104),Z2499,Z2499⟩,Z3376⟩,⟨⟨Z924,(R Z5402 u26 26),Z924,Z924⟩,⟨Z1815,(R Z6970 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2743 117),(R Z7768 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4120 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1157,Z6182,Z1157,Z1157⟩,⟨(R u106 Z2164 106),Z7199,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2941 121)⟩,⟨⟨Z281,Z4695,Z281,Z281⟩,⟨(R u91 Z1377 91),(R Z6470 u104 104),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2375 106),Z7432,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3183⟩,⟨⟨(R u78 Z633 78),(R (R Z5053 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1634 96),(R Z6758 u104 104),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2623,(R Z7637 u104 104),Z2623,Z2623⟩,Z3425⟩,⟨⟨(R u4 Z982 4),(R Z5694 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z7033 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),(R (R Z7841 u64 64) u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4287 u26 26),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1182,Z6262,Z1182,Z1182⟩,⟨Z2213,Z7243,Z2213,Z2213⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z4933 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6546 u104 104),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2402,Z7461,Z2402,Z2402⟩,Z3246⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z5188,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u96 Z1650 96),Z6819,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2668,Z7671,Z2668,Z2668⟩,Z3506⟩,⟨⟨Z1018,Z5970,Z1018,Z1018⟩,⟨Z1935,(R Z7070 u74 74),Z1935,Z1935⟩,(R u53 Z2821 53),Z3827⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4488,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1222 96),Z6334,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2259,Z7290,Z2259,Z2259⟩,Z3072⟩,⟨⟨(R u65 Z431 65),(R (R Z4974 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,Z6634,Z1490,Z1490⟩,⟨Z2459,(R Z7487 u64 64),Z2459,Z2459⟩,(R u96 Z3309 96)⟩,⟨⟨(R u65 Z840 65),(R Z5360 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R (R Z6895 u74 74) u104 104),Z1712,Z1712⟩,⟨Z2710,(R (R Z7722 u64 64) u104 104),Z2710,Z2710⟩,Z3601⟩,⟨⟨Z1090,Z6046,Z1090,Z1090⟩,⟨(R u103 Z2021 103),(R (R Z7112 u74 74) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2883 u64 64),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22724 ok22724)
