import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s18977 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026922976333217820) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 138555109113976) (lf 1417261) (lf 1417261)) (lf 9076770979996205891734) (lf 1121531563521802424)) (node (node (lf 1812062219) (lf 113261241024556) (lf 1812062219) (lf 1812062219)) (node (lf 3825639445) (lf 1022418280818081818) (lf 3825639445) (lf 3825639445)) (lf 827491) (lf 3457327)) (node (node (lf 1237015) (lf 113261777895476) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 15571116136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941707) (lf 3416479)) (node (node (lf 1297054836503805968) (lf 9298239979323086733370) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12249124497688531337228) (lf 14765260832) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1085498367650955440) (lf 1026922978548154426))) (node (node (node (lf 1335443) (lf 15435874332) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 9372081028500401651824) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1117015867454570648) (lf 139105000063196)) (node (node (lf 918813498284261508) (lf 9298239971626505338924) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107986675349635222) (lf 15235022880) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 57731273252903) (lf 3260743)) (node (node (lf 5972959257) (lf 8855401024664405458996) (lf 5972959257) (lf 5972959257)) (node (lf 118211393167559) (lf 96766418878476) (lf 118211393167559) (lf 118211393167559)) (lf 8389501029) (lf 1089564)) (node (node (lf 99517413499043) (lf 9372026965513663807564) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027448519) (lf 11811668016) (lf 14027448519) (lf 14027448519)) (lf 2023635) (lf 14362386518))) (node (node (node (lf 1171591) (lf 1080989262411497500) (lf 1171591) (lf 1171591)) (node (lf 1071953480082866342) (lf 1022405085873045518) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 123160135155916) (lf 3260681)) (node (node (lf 5435957261) (lf 9298086850338686091310) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 124809335062566) (lf 16711622809) (lf 16711622809)) (lf 66527500754985) (lf 3473755)) (node (node (lf 10404368996933625331722) (lf 7600977394952135344186) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5973352521) (lf 82473304375316) (lf 5973352521) (lf 5973352521)) (lf 1957999) (lf 11543814188)) (node (node (lf 1384489) (lf 9298276019115222040654) (lf 1384489) (lf 1384489)) (node (lf 101553901350691461164236816) (lf 127557308317776) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16712114405) (lf 1026943869403299936))) (node (node (node (lf 1253511) (lf 8264952087519248678956) (lf 1253511) (lf 1253511)) (node (lf 16174686381) (lf 1022435872601735188) (lf 16174686381) (lf 16174686381)) (lf 2089167) (lf 3293463)) (node (node (lf 1812127763) (lf 7896044232040197341236) (lf 1812127763) (lf 1812127763)) (node (lf 8389042221) (lf 15235317828) (lf 8389042221) (lf 8389042221)) (lf 8855486620552901755048) (lf 3285391)) (node (node (lf 2214830101) (lf 125356808634426) (lf 2214830101) (lf 2214830101)) (node (lf 6107521091) (lf 114359142055956) (lf 6107521091) (lf 6107521091)) (lf 16040911055) (lf 927840488210939956)) (node (node (lf 15637749925) (lf 125359358771296) (lf 15637749925) (lf 15637749925)) (lf 6107619411) (lf 17114783975) (lf 1080958476085461020)))) (node (node (node (node (lf 286739) (lf 1144016568389681180) (lf 286739) (lf 286739)) (node (lf 3288702989) (lf 8486529212276024311894) (lf 3288702989) (lf 3288702989)) (lf 66526963769417) (lf 1024123)) (node (node (lf 13624254603) (lf 125355869110316) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 124809334964250) (lf 101716973625493) (lf 101716973625493)) (lf 1859779) (lf 3211577)) (node (node (lf 1253527) (lf 8855364995867386429492) (lf 1253527) (lf 1253527)) (node (lf 125907840311491) (lf 7674512144379207122956) (lf 125907840311491) (lf 125907840311491)) (lf 1958091) (lf 3359103)) (node (node (lf 1319057) (lf 9372080998813587701818) (lf 1319057) (lf 1319057)) (node (lf 114912724033677) (lf 96768029491236) (lf 114912724033677) (lf 114912724033677)) (lf 958547) (lf 1135009369605242938))) (node (node (node (lf 106501) (lf 17046683676) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 1022399588180606988) (lf 26941189316623) (lf 26941189316623)) (lf 1558312547387064394) (lf 14093884496544902529086)) (node (node (lf 9961448974183116652550) (lf 7527082325669036064814) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524279119897) (lf 1022425978070679588) (lf 66524279119897) (lf 66524279119897)) (lf 128108608413863) (lf 3391821)) (node (node (lf 12416393367) (lf 8855419039062914973748) (lf 12416393367) (lf 12416393367)) (node (lf 7896134315035445444742) (lf 14765096972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389500973) (lf 125353386082332)) (node (node (lf 8412490009117514285188) (lf 126457662455886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165199) (lf 118759067680816) (lf 13893165199) (lf 13893165199)) (lf 1859795) (lf 16107217008))) (node (node (node (lf 139271) (lf 1117019159478976540) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 1022431474152505358) (lf 1450033) (lf 1450033)) (lf 138553499295948) (lf 3244301)) (node (node (lf 9731956877) (lf 123156980039726) (lf 9731956877) (lf 9731956877)) (node (lf 137451504287914) (lf 1022431476434206768) (lf 137451504287914) (lf 137451504287914)) (lf 66528037642313) (lf 3408225)) (node (node (lf 12550627467) (lf 8265060181606887161914) (lf 12550627467) (lf 12550627467)) (node (lf 14027399367) (lf 7674566191972782178324) (lf 14027399367) (lf 14027399367)) (lf 7584210991) (lf 1116987274514333740)) (node (node (lf 3288670245) (lf 125358687682646) (lf 3288670245) (lf 3288670245)) (lf 132505178579145) (lf 16443547829) (lf 1080989263820882020))) (node (node (node (lf 1253509) (lf 9371756731943835041836) (lf 1253509) (lf 1253509)) (node (lf 8855234388183685070992) (lf 1022401787874983958) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 193520556769360) (lf 3211553)) (node (node (lf 14161191059) (lf 9150422829054728552500) (lf 14161191059) (lf 14161191059)) (node (lf 174826577149998) (lf 1044959921408114758) (lf 174826577149998) (lf 174826577149998)) (lf 909421) (lf 3482023)) (node (node (lf 10805797007) (lf 138550948364346) (lf 10805797007) (lf 10805797007)) (node (lf 13758980235) (lf 90170020102166) (lf 13758980235) (lf 13758980235)) (lf 16040714415) (lf 963869285229969460)) (node (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 14430134419) (lf 2023655) (lf 11677319196)))) (node (node (node (node (lf 1204357) (lf 1026933971449659420) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 8486529214475047567450) (lf 95119232770189) (lf 95119232770189)) (lf 12691900407449987383320) (lf 2072827)) (node (node (lf 7453250302387237781643) (lf 9298122878036193493036) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098979476296319124) (lf 1022408385615937568) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 107598678076773038304280612) (lf 3522875)) (node (node (lf 1677910037) (lf 117659824472116) (lf 1677910037) (lf 1677910037)) (node (lf 1026930679425286276) (lf 7674539165976971395084) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056363) (lf 3473791)) (node (node (lf 2885984291) (lf 126457528238156) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132676) (lf 114360215797796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 111830139851395718072385586) (lf 1026932874152804428))) (node (node (node (lf 1155205) (lf 1117010363385823260) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 1022408384273760268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832853147) (lf 3195139)) (node (node (lf 7600842263877932630150) (lf 8855247898978539700270) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622837) (lf 1022435873675477028) (lf 16711622837) (lf 16711622837)) (lf 9076843046387410583718) (lf 3260753)) (node (node (lf 14563877013) (lf 9298167918430513791028) (lf 14563877013) (lf 14563877013)) (node (lf 1646665) (lf 90169483231246) (lf 1646665) (lf 1646665)) (lf 16175177933) (lf 136347495137287)) (node (node (lf 1368103) (lf 139651802185806) (lf 1368103) (lf 1368103)) (node (lf 62127843434573) (lf 1802302) (lf 62127843434573) (lf 62127843434573)) (lf 2007157) (lf 16912449543))) (node (node (node (lf 335889) (lf 1144046255204073500) (lf 335889) (lf 335889)) (node (lf 11879702701) (lf 15234875406) (lf 11879702701) (lf 11879702701)) (lf 1843415) (lf 3260687)) (node (node (lf 11879456909) (lf 139649654702126) (lf 11879456909) (lf 11879456909)) (node (lf 1126002723126591642) (lf 15235153968) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 132506789404841) (lf 3457381)) (node (node (lf 981886983751221386) (lf 9371864826031473524794) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14564270277) (lf 990882087907393556) (lf 14564270277) (lf 14564270277)) (lf 8523735119) (lf 981880385338818606)) (node (node (lf 7046832169) (lf 138552827412566) (lf 7046832169) (lf 7046832169)) (lf 132506252353681) (lf 8121147479) (lf 1080990363466727526))) (node (node (node (lf 1384593) (lf 8855274919476792344620) (lf 1384593) (lf 1384593)) (node (lf 1532083) (lf 1022425977131155478) (lf 1532083) (lf 1532083)) (lf 15101305049) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 112162266251316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1507488) (lf 1044959922079203408) (lf 1507488) (lf 1507488)) (lf 1007727) (lf 3375481)) (node (node (lf 1319055) (lf 9150548933142830039098) (lf 1319055) (lf 1319055)) (node (lf 14698504387) (lf 990879889286758426) (lf 14698504387) (lf 14698504387)) (lf 13577312605488510992464) (lf 1035926879268028468)) (node (node (lf 11745468587) (lf 136354743648356) (lf 11745468587) (lf 11745468587)) (lf 48934106488855) (lf 13872496543863466164312) (lf 981883680853491740)))) (node (node (node (node (lf 1204359) (lf 14362001436) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 9298240003512342544486) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 136904298930377) (lf 1711436586065756268)) (node (node (lf 81000833945388945089052676) (lf 9371927868729675431980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508055) (lf 1022431475360464928) (lf 12416508055) (lf 12416508055)) (lf 8707908163813707907236) (lf 3547567)) (node (node (lf 2214797333) (lf 136351522422836) (lf 2214797333) (lf 2214797333)) (node (lf 56630687948871) (lf 8560009903114404757516) (lf 56630687948871) (lf 56630687948871)) (lf 7584194661) (lf 95666571690012)) (node (node (lf 8338730055520019054755) (lf 139651667968076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 11140579366) (lf 1695823) (lf 1695823)) (lf 2007251) (lf 1026933973664432206))) (node (node (node (lf 122887) (lf 1035951066443415580) (lf 122887) (lf 122887)) (node (lf 97318524477583) (lf 1022435872064864268) (lf 97318524477583) (lf 97318524477583)) (lf 139103322218715) (lf 3383707)) (node (node (lf 3288473615) (lf 112161863598126) (lf 3288473615) (lf 3288473615)) (node (lf 12416622761) (lf 1022418281623388198) (lf 12416622761) (lf 12416622761)) (lf 66527500755045) (lf 3277145)) (node (node (lf 1269787) (lf 9372026952319524274228) (lf 1269787) (lf 1269787)) (node (lf 7047028807) (lf 114358739402766) (lf 7047028807) (lf 7047028807)) (lf 15906676909) (lf 783720902088310828)) (node (node (lf 10847144907794660253702) (lf 9298167932724164952142) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62128917192781) (lf 114362497499206) (lf 62128917192781) (lf 62128917192781)) (lf 8389566565) (lf 1080981567239487574))) (node (node (node (lf 598057) (lf 7527082324569524437036) (lf 598057) (lf 598057)) (node (lf 16174686383) (lf 1022408384810631188) (lf 16174686383) (lf 16174686383)) (lf 1794255) (lf 3162391)) (node (node (lf 14027202705) (lf 9298276001523035996206) (lf 14027202705) (lf 14027202705)) (node (lf 3959791645) (lf 1022435875017654328) (lf 3959791645) (lf 3959791645)) (lf 136905372803273) (lf 3359083)) (node (node (lf 15944730714125) (lf 8412643141396086767674) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638143177) (lf 101165002326036) (lf 15638143177) (lf 15638143177)) (lf 17114734831) (lf 1080959577006932014)) (node (node (lf 12416524455) (lf 131956025983066) (lf 12416524455) (lf 12416524455)) (lf 8855446076609906966672) (lf 17114800375) (lf 837764092583575580))) (node (node (node (lf 1646761) (lf 112161729380396) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 1044959918186889238) (lf 12550824083) (lf 12550824083)) (lf 15101272225) (lf 3260711)) (node (node (lf 83572884127876) (lf 8855355988668131672116) (lf 83572884127876) (lf 83572884127876)) (node (lf 1597507) (lf 1044959922616074328) (lf 1597507) (lf 1597507)) (lf 109412288176133264657432618) (lf 3187075)) (node (node (lf 1237135) (lf 9150566947541339553850) (lf 1237135) (lf 1237135)) (node (lf 12249124497688531386436) (lf 14765211674) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1085498367919587536) (lf 1135006071070359604)) (node (node (lf 12550791339) (lf 136354877866086) (lf 12550791339) (lf 12550791339)) (lf 12618104419557713690646) (lf 136905641107641) (lf 1135006070465789980))))) (node (node (node (node (node (lf 90119) (lf 1080966172666970140) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 139654620758136) (lf 26941055131685) (lf 26941055131685)) (lf 1777753) (lf 9187586568371679461560)) (node (node (lf 9597722763) (lf 117659287601196) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1022425977399590938) (lf 31339638464533) (lf 31339638464533)) (lf 843875) (lf 3211569)) (node (node (lf 1252013892092182534) (lf 7896134304032744914996) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1613893) (lf 5682263784414951669772) (lf 1613893) (lf 1613893)) (lf 1941675) (lf 3441021)) (node (node (lf 10625756950164750401552) (lf 9372026955618059157562) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114912724082829) (lf 7674593222366639472676) (lf 114912724082829) (lf 114912724082829)) (lf 1085497268139327664) (lf 1080966174076698682))) (node (node (node (lf 1597603) (lf 16107044892) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 9372081032898448162936) (lf 1433647) (lf 1433647)) (lf 9150593986187843141784) (lf 1139548161054703836)) (node (node (lf 918828891447050372) (lf 9298276000423524368428) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135252279607446) (lf 1022408385884373028) (lf 135252279607446) (lf 135252279607446)) (lf 108203214782563847118798918) (lf 3293511)) (node (node (lf 5973155865) (lf 9150548929844295155764) (lf 5973155865) (lf 5973155865)) (node (lf 127008023060679) (lf 9395748876) (lf 127008023060679) (lf 127008023060679)) (lf 7315693645) (lf 1105948)) (node (node (lf 125906229436579) (lf 117661569302606) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912858267791) (lf 107763951239216) (lf 114912858267791) (lf 114912858267791)) (lf 2023603) (lf 14630821978))) (node (node (node (lf 1237127) (lf 1117018059967332380) (lf 1237127) (lf 1237127)) (node (lf 1071953480082866318) (lf 1022407284896333838) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 138553499295962) (lf 3293449)) (node (node (lf 3288604689) (lf 9371873826633658515502) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 1044959919260631078) (lf 1531963) (lf 1531963)) (lf 66528037642341) (lf 3490139)) (node (node (lf 10404369013426299748362) (lf 112162668904506) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 7047094345) (lf 7674539170375017906196) (lf 7047094345) (lf 7047094345)) (lf 7584211047) (lf 963864887183458348)) (node (node (lf 2751782949) (lf 9372081009808703979598) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595533) (lf 14765719640) (lf 132505178595533) (lf 132505178595533)) (lf 16712114357) (lf 1035951068658057312))) (node (node (node (lf 1384583) (lf 8855247897879028072492) (lf 1384583) (lf 1384583)) (node (lf 132503030833297) (lf 124809334915092) (lf 132503030833297) (lf 132503030833297)) (lf 1144037465285902542) (lf 3326231)) (node (node (lf 10134659219) (lf 8043618184630142189620) (lf 10134659219) (lf 10134659219)) (node (lf 8389042205) (lf 1022431477910601798) (lf 8389042205) (lf 8389042205)) (lf 9150634525732254580904) (lf 3375473)) (node (node (lf 2214830093) (lf 126456320278586) (lf 2214830093) (lf 2214830093)) (node (lf 13893214411) (lf 118757188632596) (lf 13893214411) (lf 13893214411)) (lf 16040911023) (lf 927840484519739399)) (node (node (lf 12416589993) (lf 126458870415456) (lf 12416589993) (lf 12416589993)) (lf 6107586627) (lf 17114783959) (lf 1135001672419213340)))) (node (node (node (node (lf 548899) (lf 13690830876) (lf 548899) (lf 548899)) (node (lf 3020201997) (lf 9298239994716249522262) (lf 3020201997) (lf 3020201997)) (lf 66526963769369) (lf 1040507)) (node (node (lf 10403045515) (lf 136350985551916) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025301) (lf 1044959918455324698) (lf 134702591025301) (lf 134702591025301)) (lf 1859747) (lf 3277113)) (node (node (lf 1237139) (lf 9150512901047276126260) (lf 1237139) (lf 1237139)) (node (lf 125907840344261) (lf 990873291277369356) (lf 125907840344261) (lf 125907840344261)) (lf 1958059) (lf 3383707)) (node (node (lf 1843361) (lf 113263388508236) (lf 1843361) (lf 1843361)) (node (lf 121510062301325) (lf 101166076067876) (lf 121510062301325) (lf 121510062301325)) (lf 974931) (lf 13690830853))) (node (node (node (lf 172037) (lf 1008923970718318620) (lf 172037) (lf 172037)) (node (lf 34637904994319) (lf 1022401787203895308) (lf 34637904994319) (lf 34637904994319)) (lf 1558312547387064346) (lf 1720444884832141374)) (node (node (lf 9961593089371192508422) (lf 98967723868206) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1405154423310975000) (lf 936838889090973732) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 135805726941351) (lf 3457357)) (node (node (lf 14563877015) (lf 9150566944242804670516) (lf 14563877015) (lf 14563877015)) (node (lf 8486430125394151096454) (lf 127552744914956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315497005) (lf 126452897726492)) (node (node (lf 8412526037914533249156) (lf 131955220676686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8781587041621250719886) (lf 14765391920) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1859763) (lf 16644087928))) (node (node (node (lf 204807) (lf 1135033558256893980) (lf 204807) (lf 204807)) (node (lf 62125695688749) (lf 1022435872199081998) (lf 62125695688749) (lf 62125695688749)) (lf 17114603739) (lf 3162383)) (node (node (lf 11879456911) (lf 131953073193006) (lf 11879456911) (lf 11879456911)) (node (lf 137451504287898) (lf 1022435874480783408) (lf 137451504287898) (lf 137451504287898)) (lf 136904835916005) (lf 3440993)) (node (node (lf 14698111115) (lf 8855355991966666555450) (lf 14698111115) (lf 14698111115)) (node (lf 14564270279) (lf 8560009907512451268628) (lf 14564270279) (lf 14564270279)) (lf 8523735143) (lf 1135001673023848492)) (node (node (lf 3825541157) (lf 126458199326806) (lf 3825541157) (lf 3825541157)) (lf 132506252353741) (lf 1135043461982748852) (lf 1080989263955099748))) (node (node (node (lf 1384581) (lf 7600896322462261133356) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 1022405086409916438) (lf 3959857203) (lf 3959857203)) (lf 193520556769312) (lf 3244321)) (node (node (lf 10403111059) (lf 9297996781644673400884) (lf 10403111059) (lf 10403111059)) (node (lf 12416589985) (lf 15235334214) (lf 12416589985) (lf 12416589985)) (lf 893003) (lf 3424627)) (node (node (lf 1319067) (lf 139650460008506) (lf 1319067) (lf 1319067)) (node (lf 13893198019) (lf 96767089967126) (lf 13893198019) (lf 13893198019)) (lf 9372026984762097385646) (lf 981883683739484212)) (node (node (lf 3154485291) (lf 139653010145376) (lf 3154485291) (lf 3154485291)) (lf 14698569923) (lf 2023639) (lf 837768490630152220)))) (node (node (node (node (lf 1335429) (lf 1035941170838618140) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 9298240000213807661152) (lf 97318390243469) (lf 97318390243469)) (lf 136904298930391) (lf 2089211)) (node (node (lf 1155085) (lf 9371909854331165917228) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 1022413883174158368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 134705812644005) (lf 3162431)) (node (node (lf 2214797335) (lf 119858847760436) (lf 2214797335) (lf 2214797335)) (node (lf 1026932878448541828) (lf 990876589812301836) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1663147) (lf 3506559)) (node (node (lf 11208532131) (lf 131955086458956) (lf 11208532131) (lf 11208532131)) (node (lf 8707800064226900869260) (lf 118758262374436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669) (lf 1035940073407561804))) (node (node (node (lf 1220741) (lf 1135024762163740700) (lf 1220741) (lf 1220741)) (node (lf 91277957880799342247591950) (lf 1022418279878557708) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 14698569883) (lf 3260675)) (node (node (lf 1187857) (lf 9297969756748374245422) (lf 1187857) (lf 1187857)) (node (lf 1515689) (lf 124809335046180) (lf 1515689) (lf 1515689)) (lf 9076870067985174806694) (lf 3342673)) (node (node (lf 12416458905) (lf 8855473082258443518004) (lf 12416458905) (lf 12416458905)) (node (lf 4899528773) (lf 91268994875406) (lf 4899528773) (lf 4899528773)) (lf 16175177901) (lf 136348502523932)) (node (node (lf 10846892702916925472774) (lf 8412679181188222074958) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 62128917192783) (lf 114362363281476) (lf 62128917192783) (lf 62128917192783)) (lf 8389599349) (lf 16912539772))) (node (node (node (lf 598033) (lf 1135043453861691420) (lf 598033) (lf 598033)) (node (lf 132503030849709) (lf 1022401787740766228) (lf 132503030849709) (lf 132503030849709)) (lf 1843407) (lf 3326223)) (node (node (lf 14026940557) (lf 9298122879135705120814) (lf 14026940557) (lf 14026940557)) (node (lf 3959857197) (lf 16845766704) (lf 3959857197) (lf 3959857197)) (lf 136905372803301) (lf 3359079)) (node (node (lf 18143888236565) (lf 113262180548666) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638012101) (lf 8560027921910960783380) (lf 15638012101) (lf 15638012101)) (lf 8523735087) (lf 1026916381478387758)) (node (node (lf 7046897705) (lf 139652339056726) (lf 7046897705) (lf 7046897705)) (lf 8855446076609906966728) (lf 8523800679) (lf 1117019160351539302))) (node (node (node (lf 1646737) (lf 9150422824656682041388) (lf 1646737) (lf 1646737)) (node (lf 1466531) (lf 1022431474689376278) (lf 1466531) (lf 1466531)) (lf 15101305041) (lf 3162407)) (node (node (lf 83417800140907063963435012) (lf 7896125296833490157620) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1441952) (lf 13959454800) (lf 1441952) (lf 1441952)) (lf 909387) (lf 3408249)) (node (node (lf 10403111055) (lf 9298122885732774887482) (lf 10403111055) (lf 10403111055)) (node (lf 14698504331) (lf 87971265249306) (lf 14698504331) (lf 14698504331)) (lf 13577312605488510992432) (lf 1080962875541815348)) (node (node (lf 11611234467) (lf 138553766936676) (lf 11611234467) (lf 11611234467)) (lf 12618104419557713788998) (lf 13872496543863466164280) (lf 1026919677798285340)))) (node (node (node (node (lf 1204363) (lf 14630469660) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 9298276032309361573990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 136904298930329) (lf 1139548161054703836)) (node (node (lf 81000834017453136398098436) (lf 8855446056262632734764) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101167016493206) (lf 1022435873407041568) (lf 101167016493206) (lf 101167016493206)) (lf 9003056068993060733092) (lf 3195205)) (node (node (lf 3825410069) (lf 138550545711156) (lf 3825410069) (lf 3825410069)) (node (lf 98530627489893313900199942) (lf 87970325725196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389533805) (lf 98964972404764)) (node (node (lf 1351717) (lf 8412679180088710447180) (lf 1351717) (lf 1351717)) (node (lf 44535523106831) (lf 118758396592166) (lf 44535523106831) (lf 44535523106831)) (lf 2007219) (lf 1035941172919189582))) (node (node (node (lf 188423) (lf 1135030259721961500) (lf 188423) (lf 188423)) (node (lf 131403519221927) (lf 1044959917515800588) (lf 131403519221927) (lf 131403519221927)) (lf 139103053766861) (lf 3178761)) (node (node (lf 5435957263) (lf 7896125293534955274286) (lf 5435957263) (lf 5435957263)) (node (lf 12416622745) (lf 1022425978204897318) (lf 12416622745) (lf 12416622745)) (lf 57731273498665) (lf 3359067)) (node (node (lf 50029725442067) (lf 9298276004821570879540) (lf 50029725442067) (lf 50029725442067)) (node (lf 5436416069) (lf 118756785979406) (lf 5436416069) (lf 5436416069)) (lf 16980484301) (lf 810742499852582956)) (node (node (lf 15503515811) (lf 9298194954321929224270) (lf 15503515811) (lf 15503515811)) (node (lf 53331750395921) (lf 14765572166) (lf 53331750395921) (lf 53331750395921)) (lf 8389566517) (lf 1080981567373705302))) (node (node (node (lf 79791760605869320014184452) (lf 7600869300864496861228) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686313) (lf 1022418280415428628) (lf 11879686313) (lf 11879686313)) (lf 2089179) (lf 3211543)) (node (node (lf 1204243) (lf 7527109350565335220276) (lf 1204243) (lf 1204243)) (node (lf 8389091373) (lf 1044959920468590648) (lf 8389091373) (lf 8389091373)) (lf 136905372803241) (lf 3391851)) (node (node (lf 1946378261) (lf 117660227125306) (lf 1946378261) (lf 1946378261)) (node (lf 5302231115) (lf 9932619796) (lf 5302231115) (lf 5302231115)) (lf 16175194319) (lf 1135002772535476270)) (node (node (lf 15637749927) (lf 136354072559706) (lf 15637749927) (lf 15637749927)) (lf 8855446076609906933904) (lf 16712130791) (lf 11543085084))) (node (node (node (lf 7379454317793767374980) (lf 8043699245025388494892) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482805) (lf 15234940950) (lf 1482805) (lf 1482805)) (lf 123709890961617) (lf 3309863)) (node (node (lf 810731505810817156) (lf 9150503893848021368884) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4765294659) (lf 15235481688) (lf 4765294659) (lf 4765294659)) (lf 1958125) (lf 3219847)) (node (node (lf 87971266216078) (lf 9298140900131284402234) (lf 87971266216078) (lf 87971266216078)) (node (lf 12248998395249496195084) (lf 90170691190816) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1085498367919587504) (lf 1144013270325116980)) (node (node (lf 11745452171) (lf 138553901154406) (lf 11745452171) (lf 11745452171)) (lf 12618104419007622332438) (lf 136904835801273) (lf 1144013269854748700))))) (node (node (node (node (node (lf 155659) (lf 1116994970222805020) (lf 155659) (lf 155659)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 66526963769431) (lf 1121531562716496056)) (node (node (lf 10403029131) (lf 119858310889516) (lf 10403029131) (lf 10403029131)) (node (lf 3557072917) (lf 1022431474957811738) (lf 3557072917) (lf 3557072917)) (lf 1876195) (lf 3309873)) (node (node (lf 10256777027746147745798) (lf 8043708256622689763380) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11953832472922519257092) (lf 6051198665889813790732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1958115) (lf 3473789)) (node (node (lf 10625756950164750401552) (lf 9298276008120105762874) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 121509793849485) (lf 91270471270436) (lf 121509793849485) (lf 121509793849485)) (lf 974965) (lf 1116994971095728186))) (node (node (node (lf 7158066364012550996100) (lf 16643981340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 1022395190134030348) (lf 26941189349391) (lf 26941189349391)) (lf 1117015867454455960) (lf 2089087)) (node (node (lf 918828891648401540) (lf 9372080991117006307372) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135251876954262) (lf 1022413883442593828) (lf 135251876954262) (lf 135251876954262)) (lf 108203214782563847118798886) (lf 3342663)) (node (node (lf 10268893333) (lf 9298122882434240004148) (lf 10268893333) (lf 10268893333)) (node (lf 127008023044291) (lf 114358605185036) (lf 127008023044291) (lf 127008023044291)) (lf 7315693613) (lf 117656804573212)) (node (node (lf 125906229502117) (lf 119860592590926) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040730831) (lf 108863462883376) (lf 16040730831) (lf 16040730831)) (lf 2056419) (lf 15301910628))) (node (node (node (lf 1368199) (lf 1135032458745249820) (lf 1368199) (lf 1368199)) (node (lf 1071953480082833550) (lf 1022413881966198798) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1135030266232520908) (lf 3326217)) (node (node (lf 5436088337) (lf 117659421818926) (lf 5436088337) (lf 5436088337)) (node (lf 4228341787) (lf 15235072038) (lf 4228341787) (lf 4228341787)) (lf 66527500738633) (lf 3318163)) (node (node (lf 12550627475) (lf 7896125300132025040954) (lf 12550627475) (lf 12550627475)) (node (lf 7047159881) (lf 990876590349172756) (lf 7047159881) (lf 7047159881)) (lf 8523751535) (lf 981879285692973100)) (node (node (lf 3825541159) (lf 119861129461846) (lf 3825541159) (lf 3825541159)) (node (lf 132505178595529) (lf 127557845188696) (lf 132505178595529) (lf 132505178595529)) (lf 16980549861) (lf 1035953267547095140))) (node (node (node (lf 1646727) (lf 9150395803058917769260) (lf 1646727) (lf 1646727)) (node (lf 16174686377) (lf 1044959918052671508) (lf 16174686377) (lf 16174686377)) (lf 1843297) (lf 3195163)) (node (node (lf 10403094675) (lf 8264979113515059462196) (lf 10403094675) (lf 10403094675)) (node (lf 8388976669) (lf 1022435875957178438) (lf 8388976669) (lf 8388976669)) (lf 9150666052579047833768) (lf 3441009)) (node (node (lf 1946329101) (lf 131953878499386) (lf 1946329101) (lf 1946329101)) (node (lf 13758980291) (lf 14765162516) (lf 13758980291) (lf 13758980291)) (lf 17114718415) (lf 12080685108)) (node (node (lf 15637815465) (lf 131956428636256) (lf 15637815465) (lf 15637815465)) (lf 14698602707) (lf 2089207) (lf 1144008871808172060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117004865827602460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421184014633310388236) (lf 9298276023513268551766) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 12691792317210438467608) (lf 1007707)) (node (node (lf 11476885643) (lf 138550008840236) (lf 11476885643) (lf 11476885643)) (node (lf 828761849185206420) (lf 15234973722) (lf 828761849185206420) (lf 828761849185206420)) (lf 57731139018789) (lf 3309881)) (node (node (lf 14429642899) (lf 9298086853637220974644) (lf 14429642899) (lf 14429642899)) (node (lf 918844288368394372) (lf 8559955859918876213260) (lf 918844288368394372) (lf 918844288368394372)) (lf 1859787) (lf 3408255)) (node (node (lf 1335331) (lf 117661435084876) (lf 1335331) (lf 1335331)) (node (lf 130306155323533) (lf 936838887815757860) (lf 130306155323533) (lf 130306155323533)) (lf 811091) (lf 13691297868))) (node (node (node (lf 303109) (lf 1035945568885194780) (lf 303109) (lf 303109)) (node (lf 34637770743823) (lf 1022405085738827788) (lf 34637770743823) (lf 34637770743823)) (lf 1558312547386998810) (lf 1720444884832075838)) (node (node (lf 9961593105863866925062) (lf 7896017207143898185774) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1405189058262794264) (lf 1022431475628900388) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 9076870068535266394310) (lf 3457359)) (node (node (lf 10805780629) (lf 9298140896832749518900) (lf 10805780629) (lf 10805780629)) (node (lf 8486466154191170060422) (lf 81373390077966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175177957) (lf 131950321729564)) (node (node (lf 8412526040113556504708) (lf 136353267253326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712209) (lf 127555160834096) (lf 1712209) (lf 1712209)) (lf 1728691) (lf 16912449541))) (node (node (node (lf 204805) (lf 1117024657037197340) (lf 204805) (lf 204805)) (node (lf 11215841098488869093392) (lf 124809334865934) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1843419) (lf 3211535)) (node (node (lf 14026940559) (lf 136351119769646) (lf 14026940559) (lf 14026940559)) (node (lf 137451504222362) (lf 124809335144496) (lf 137451504222362) (lf 137451504222362)) (lf 136905372803303) (lf 3490145)) (node (node (lf 14698373275) (lf 9150503897146556252218) (lf 14698373275) (lf 14698373275)) (node (lf 15638012103) (lf 87970862596116) (lf 15638012103) (lf 15638012103)) (lf 7449927759) (lf 11678031918)) (node (node (lf 7046766629) (lf 131955757547606) (lf 7046766629) (lf 7046766629)) (lf 132505178579089) (lf 8523817079) (lf 1117018060839911524))) (node (node (node (lf 1646725) (lf 8043618180232095678508) (lf 1646725) (lf 1646725)) (node (lf 1482931) (lf 1022407285433204758) (lf 1482931) (lf 1482931)) (lf 193520556703776) (lf 3277089)) (node (node (lf 12013756563) (lf 9371783757939645825076) (lf 12013756563) (lf 12013756563)) (node (lf 12349472928) (lf 1022435876628267088) (lf 12349472928) (lf 12349472928)) (lf 892971) (lf 3473779)) (node (node (lf 10805764239) (lf 8043744288718243676218) (lf 10805764239) (lf 10805764239)) (node (lf 14698537163) (lf 14765178902) (lf 14698537163) (lf 14698537163)) (lf 1974385) (lf 1008905281503756340)) (node (node (lf 3959791659) (lf 126459138850916) (lf 3959791659) (lf 3959791659)) (lf 14698569875) (lf 2039929) (lf 927840484519739420)))) (node (node (node (node (lf 1597573) (lf 1080977167783411740) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 9371981942711529554020) (lf 130304007577741) (lf 130304007577741)) (lf 136903762043081) (lf 2056411)) (node (node (lf 42334217805837) (lf 8855419034664868462636) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098977826827436180) (lf 1022418281220735008) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 9003074085041039229124) (lf 3309887)) (node (node (lf 3825410071) (lf 123157382692916) (lf 3825410071) (lf 3825410071)) (node (lf 1026932878649892996) (lf 7674566187574735667212) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9224444023323630321834) (lf 3539327)) (node (node (lf 11476967587) (lf 136353133035596) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132620) (lf 127554355527716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056437) (lf 1135019265209892940))) (node (node (node (lf 1351813) (lf 1008926169741606940) (lf 1351813) (lf 1351813)) (node (lf 97318524510375) (lf 1022425976460066828) (lf 97318524510375) (lf 97318524510375)) (lf 9224362949183415074970) (lf 3416479)) (node (node (lf 1140973581) (lf 8855274920576303972398) (lf 1140973581) (lf 1140973581)) (node (lf 1515673) (lf 1044959919126413348) (lf 1515673) (lf 1515673)) (lf 1908841) (lf 3424599)) (node (node (lf 14563942553) (lf 9150620987438333214772) (lf 14563942553) (lf 14563942553)) (node (lf 5436416071) (lf 96766553096206) (lf 5436416071) (lf 5436416071)) (lf 16980484325) (lf 138547391594524)) (node (node (lf 88859811084653856798556166) (lf 8486466157483194499150) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 14765555780) (lf 62127843434513) (lf 62127843434513)) (lf 8121131109) (lf 17046741118))) (node (node (node (lf 335897) (lf 1144052852273938460) (lf 335897) (lf 335897)) (node (lf 11879702697) (lf 1022405086275698708) (lf 11879702697) (lf 11879702697)) (lf 2089185) (lf 3178773)) (node (node (lf 11879587985) (lf 9150566940944269787182) (lf 11879587985) (lf 11879587985)) (node (lf 3959857181) (lf 1022425979412856888) (lf 3959857181) (lf 3959857181)) (lf 132506789388489) (lf 3424615)) (node (node (lf 18143888236557) (lf 7896134307331279798330) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335817) (lf 90169885884436) (lf 14564335817) (lf 14564335817)) (lf 7449731119) (lf 1035923580733145134)) (node (node (lf 11342766245) (lf 123159932829786) (lf 11342766245) (lf 11342766245)) (lf 8265082710607389065360) (lf 8523800663) (lf 1135039056419192944))) (node (node (node (lf 1384601) (lf 9297996777246626889772) (lf 1384601) (lf 1384601)) (node (lf 1466515) (lf 1022435872735952918) (lf 1466515) (lf 1466515)) (lf 15101304993) (lf 3211559)) (node (node (lf 10182728842672787832836) (lf 8043699249423435006004) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12349472928) (lf 15235416144) (lf 12349472928) (lf 12349472928)) (lf 811083) (lf 3424633)) (node (node (lf 1269911) (lf 9371909862027747311674) (lf 1269911) (lf 1269911)) (node (lf 1679437) (lf 96767358402586) (lf 1679437) (lf 1679437)) (lf 13577312605488510795824) (lf 1080962875676033076)) (node (node (lf 12550774955) (lf 139653278580836) (lf 12550774955) (lf 12550774955)) (lf 12618104419557713788950) (lf 13872496543863466033208) (lf 1080962874132037660)))) (node (node (node (node (lf 1335435) (lf 15033171996) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907596) (lf 9372063008604333998182) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1117015867454570696) (lf 139105000128748)) (node (node (lf 112711552835723) (lf 9298167914032467279916) (lf 112711552835723) (lf 112711552835723)) (node (lf 135252279705766) (lf 124809335013408) (lf 135252279705766) (lf 135252279705766)) (lf 9003074083391570215076) (lf 3342661)) (node (node (lf 5972893717) (lf 139650057355316) (lf 5972893717) (lf 5972893717)) (node (lf 98531217785703672605851654) (lf 90169349013516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584194637) (lf 98965106622492)) (node (node (lf 55528894341157) (lf 9298122895628379537484) (lf 55528894341157) (lf 55528894341157)) (node (lf 12322920481182758551622) (lf 14765309990) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056439) (lf 1080977169192976462))) (node (node (node (lf 319495) (lf 1144037459110920220) (lf 319495) (lf 319495)) (node (lf 96218744414351) (lf 15234859020) (lf 96218744414351) (lf 96218744414351)) (lf 139103322218701) (lf 3211529)) (node (node (lf 2214731789) (lf 8043699246124900122670) (lf 2214731789) (lf 2214731789)) (node (lf 16711622837) (lf 1022431475763118118) (lf 16711622837) (lf 16711622837)) (lf 66528037642343) (lf 3391835)) (node (node (lf 50031738724379) (lf 9372062981116543303732) (lf 50031738724379) (lf 50031738724379)) (node (lf 5973286981) (lf 14765113358) (lf 5973286981) (lf 5973286981)) (lf 16980484269) (lf 810742499986800684)) (node (node (lf 15503581351) (lf 9298239990318203011150) (lf 15503581351) (lf 15503581351)) (node (lf 101553310987325458780586000) (lf 118761215164496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7852564533) (lf 1117010363385823237))) (node (node (node (lf 1106053) (lf 7896017206044386557996) (lf 1106053) (lf 1106053)) (node (lf 132503030833321) (lf 1022425976996937748) (lf 132503030833321) (lf 132503030833321)) (lf 1761487) (lf 3227927)) (node (node (lf 1543675923) (lf 7600896326860307644468) (lf 1543675923) (lf 1543675923)) (node (lf 8389091357) (lf 15235219512) (lf 8389091357) (lf 8389091357)) (lf 9150666052579048063176) (lf 3457387)) (node (node (lf 1946378253) (lf 119859250413626) (lf 1946378253) (lf 1946378253)) (node (lf 6107537483) (lf 107762072190996) (lf 6107537483) (lf 6107537483)) (lf 16175194287) (lf 837768495663366196)) (node (node (lf 11879653541) (lf 138553095848026) (lf 11879653541) (lf 11879653541)) (lf 8855446076609772716176) (lf 16712130775) (lf 1008900880973791260))) (node (node (node (lf 1006739467) (lf 8855355984270085161004) (lf 1006739467) (lf 1006739467)) (node (lf 3825639475) (lf 1022405086678351898) (lf 3825639475) (lf 3825639475)) (lf 123709890896033) (lf 3457325)) (node (node (lf 98966046916740) (lf 9298077846437966217268) (lf 98966046916740) (lf 98966046916740)) (node (lf 13356277955) (lf 1859804) (lf 13356277955) (lf 13356277955)) (lf 1941731) (lf 3375485)) (node (node (lf 1318945) (lf 9371927876426256826426) (lf 1318945) (lf 1318945)) (node (lf 12249124497688531386380) (lf 96767761055776) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8892402629997261095088) (lf 12483338298)) (node (node (lf 12550758563) (lf 136355548954736) (lf 12550758563) (lf 12550758563)) (lf 14564384967) (lf 1121531563521933528) (lf 12482723868))))) (node (node (node (node (node (lf 548875) (lf 1135009369000722460) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 9298140915524447191126) (lf 26941055082509) (lf 26941055082509)) (lf 53332287348761) (lf 1121530463204868280)) (node (node (lf 11476770955) (lf 123156845821996) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 1022435873004388378) (lf 101716973740181) (lf 101716973740181)) (lf 1892579) (lf 3178809)) (node (node (lf 1252047977019793414) (lf 8486430114392524308532) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 112713432342723) (lf 6493920523659648335884) (lf 112713432342723) (lf 112713432342723)) (lf 2056431) (lf 3506557)) (node (node (lf 1319065) (lf 9372062984415078187066) (lf 1319065) (lf 1319065)) (node (lf 121510062301381) (lf 8560081973902582349860) (lf 121510062301381) (lf 121510062301381)) (lf 958563) (lf 1135009369000722437))) (node (node (node (lf 1089541) (lf 16912449564) (lf 1089541) (lf 1089541)) (node (lf 34637904994343) (lf 1022398488668962828) (lf 34637904994343) (lf 34637904994343)) (lf 1794139) (lf 1720444884832141422)) (node (node (lf 1171471) (lf 6862999539014284247086) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1022418281489170468) (lf 1515577) (lf 1515577)) (lf 108203214782563297027211302) (lf 3375437)) (node (node (lf 10805780631) (lf 9371909858729212428340) (lf 10805780631) (lf 10805780631)) (node (lf 127008023109831) (lf 118756651761676) (lf 127008023109831) (lf 127008023109831)) (lf 8389501005) (lf 125353251864604)) (node (node (lf 6641602578041397330052) (lf 123159127523406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027448463) (lf 114361021104176) (lf 14027448463) (lf 14027448463)) (lf 2056371) (lf 15436128358))) (node (node (node (lf 1630343) (lf 1080990361923141660) (lf 1630343) (lf 1630343)) (node (lf 1071952929991475342) (lf 1022425976594284558) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 138553297944780) (lf 3195149)) (node (node (lf 5436219409) (lf 119858445107246) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124557991190806554) (lf 1022418282294476848) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 66527500738601) (lf 3375457)) (node (node (lf 14698111123) (lf 8043699252721969889338) (lf 14698111123) (lf 14698111123)) (node (lf 13490512069) (lf 84672327663636) (lf 13490512069) (lf 13490512069)) (lf 7584211023) (lf 1026915281966759980)) (node (node (lf 7046766631) (lf 123159664394326) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353743) (lf 15571058792) (lf 132506252353743) (lf 132506252353743)) (lf 16980549813) (lf 1035953267681312868))) (node (node (node (lf 1187973) (lf 9297969755648862617644) (lf 1187973) (lf 1187973)) (node (lf 16174686353) (lf 15234924564) (lf 16174686353) (lf 16174686353)) (lf 53332287299617) (lf 3178785)) (node (node (lf 12013707411) (lf 8855274923874838855732) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705583) (lf 124809335324742) (lf 69823216705583) (lf 69823216705583)) (lf 9150666052578913616040) (lf 3457393)) (node (node (lf 10805797015) (lf 136351925076026) (lf 10805797015) (lf 10805797015)) (node (lf 14698520779) (lf 127553281785876) (lf 14698520779) (lf 14698520779)) (lf 17114718383) (lf 12080701492)) (node (node (lf 15637881001) (lf 136354475212896) (lf 15637881001) (lf 15637881001)) (lf 14430134467) (lf 16577781975) (lf 810743593928343580)))) (node (node (node (node (lf 1138821) (lf 13825064988) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 9372081014206750490710) (lf 97318390292621) (lf 97318390292621)) (lf 103972048137830297584074776) (lf 1007675)) (node (node (lf 13624369291) (lf 139649520484396) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296319140) (lf 1022407286104293408) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 107598678076773038304280644) (lf 3473723)) (node (node (lf 1761431) (lf 9371873829932193398836) (lf 1761431) (lf 1761431)) (node (lf 8412634141899923931268) (lf 81373255860236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859755) (lf 3441023)) (node (node (lf 2617548835) (lf 125358016593996) (lf 2617548835) (lf 2617548835)) (node (lf 121509793800333) (lf 11006361636) (lf 121509793800333) (lf 121509793800333)) (lf 679987) (lf 13690830855))) (node (node (node (lf 565253) (lf 1080981565829988380) (lf 565253) (lf 565253)) (node (lf 34637770711055) (lf 1022407284762116108) (lf 34637770711055) (lf 34637770711055)) (lf 12765696388194831515674) (lf 140204511772910)) (node (node (lf 13892968591) (lf 8043591159733843034158) (lf 13892968591) (lf 13892968591)) (node (lf 1515701) (lf 936838890701586468) (lf 1515701) (lf 1515701)) (lf 9076870068535266394278) (lf 3244369)) (node (node (lf 12416393365) (lf 9371927873127721943092) (lf 12416393365) (lf 12416393365)) (node (lf 8486466157489772093574) (lf 7674584203072756809742) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16980517101) (lf 136348368306204)) (node (node (lf 8412526040113757855876) (lf 138552290541646) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 53331750412365) (lf 118759604551736) (lf 53331750412365) (lf 53331750412365)) (lf 9224480056518695862450) (lf 16912523388))) (node (node (node (lf 204817) (lf 1135039055815114780) (lf 204817) (lf 204817)) (node (lf 11216124826914660876304) (lf 1044959917650018318) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15101255887) (lf 3244303)) (node (node (lf 10805715085) (lf 138550143057966) (lf 10805715085) (lf 10805715085)) (node (lf 1126002723126591642) (lf 1044959919931719728) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 132506789404873) (lf 3424613)) (node (node (lf 120409073868939) (lf 9298077849736501100602) (lf 120409073868939) (lf 120409073868939)) (node (lf 14027399365) (lf 7231862348601457147924) (lf 14027399365) (lf 14027399365)) (lf 7449927727) (lf 963865986829303854)) (node (node (lf 3825606697) (lf 136353804124246) (lf 3825606697) (lf 3825606697)) (lf 132506252353737) (lf 8121147495) (lf 1080990363332509798))) (node (node (node (lf 1253521) (lf 8264979109117012951084) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 1022408384944848918) (lf 12550840499) (lf 12550840499)) (lf 1585320401054597152) (lf 3178789)) (node (node (lf 14161240211) (lf 7600977391653600460852) (lf 14161240211) (lf 14161240211)) (node (lf 1507504) (lf 124809335406672) (lf 1507504) (lf 1507504)) (lf 909411) (lf 3252619)) (node (node (lf 1319063) (lf 8855401027962940342330) (lf 1319063) (lf 1319063)) (node (lf 13893197963) (lf 7674566195271317061658) (lf 13893197963) (lf 13893197963)) (lf 62129454063665) (lf 1026919680013271092)) (node (node (lf 3959808043) (lf 131956697071716) (lf 3959808043) (lf 3959808043)) (lf 1761367) (lf 66527500640313) (lf 12080021532)))) (node (node (node (node (lf 1138823) (lf 1135020364117164060) (lf 1138823) (lf 1138823)) (node (lf 792728653582860428) (lf 9372063007504822370404) (lf 792728653582860428) (lf 792728653582860428)) (lf 136903762043033) (lf 2056379)) (node (node (lf 80999653353768227677749252) (lf 9150566939844758159404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1098979476296204436) (lf 1022425977802244128) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 9003074085041039229092) (lf 3350935)) (node (node (lf 5972893719) (lf 131953475846196) (lf 5972893719) (lf 5972893719)) (node (lf 1630279) (lf 990879888347234316) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 1089543)) (node (node (lf 11476983971) (lf 138552156323916) (lf 11476983971) (lf 11476983971)) (node (lf 8707854107422429315212) (lf 96768163708966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007267) (lf 13825515598))) (node (node (node (lf 1613957) (lf 1035947767908483100) (lf 1613957) (lf 1613957)) (node (lf 97318524510351) (lf 1022431474018287628) (lf 97318524510351) (lf 97318524510351)) (lf 123709890977997) (lf 3514795)) (node (node (lf 2214731791) (lf 9297996778346138517550) (lf 2214731791) (lf 2214731791)) (node (lf 2039993) (lf 15235055652) (lf 2039993) (lf 2039993)) (lf 62129454243941) (lf 3178841)) (node (node (lf 14564139161) (lf 9298239976024551850036) (lf 14564139161) (lf 14564139161)) (node (lf 5973286983) (lf 9529966606) (lf 5973286983) (lf 5973286983)) (lf 15906676941) (lf 138547525812252)) (node (node (lf 10847144904496058220550) (lf 9298122896727891165262) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750395977) (lf 127556503011396) (lf 53331750395977) (lf 53331750395977)) (lf 8121131061) (lf 1008923973335646294))) (node (node (node (lf 598041) (lf 6862999537914772619308) (lf 598041) (lf 598041)) (node (lf 11879702673) (lf 1022407285298987028) (lf 11879702673) (lf 11879702673)) (lf 1794263) (lf 3195157)) (node (node (lf 14027071633) (lf 9298239972726016966702) (lf 14027071633) (lf 14027071633)) (node (lf 8389091381) (lf 1022431476971077688) (lf 8389091381) (lf 8389091381)) (lf 132506789388457) (lf 3457383)) (node (node (lf 2214830107) (lf 8265069188806141919290) (lf 2214830107) (lf 2214830107)) (node (lf 15638077641) (lf 96766955749396) (lf 15638077641) (lf 15638077641)) (lf 16175194343) (lf 1035923580867362862)) (node (node (lf 11879653543) (lf 125358956118106) (lf 11879653543) (lf 11879653543)) (lf 8855378520966094717072) (lf 7986798679) (lf 810742494416699420))) (node (node (node (lf 1646745) (lf 9371783753541599313964) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 124809334931478) (lf 12550824099) (lf 12550824099)) (lf 15101272273) (lf 3227943)) (node (node (lf 810731505810817156) (lf 8412634130898297126964) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12349472928) (lf 124809335472216) (lf 12349472928) (lf 12349472928)) (lf 614443) (lf 3449251)) (node (node (lf 1269903) (lf 8855419042361449857082) (lf 1269903) (lf 1269903)) (node (lf 44535388872717) (lf 118757591285786) (lf 44535388872717) (lf 44535388872717)) (lf 132506789224625) (lf 1116991672560844852)) (node (node (lf 11611234443) (lf 131956831289446) (lf 11611234443) (lf 11611234443)) (lf 103367511405016791359471638) (lf 136905775325369) (lf 1116991671687872540)))) (node (node (node (node (lf 1597579) (lf 15301640220) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 9372081023002843512934) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1008925627905540248) (lf 139105000128732)) (node (node (lf 774698310208405636) (lf 9298194935630231552044) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135252279705750) (lf 1044959918857977888) (lf 135252279705750) (lf 135252279705750)) (lf 1892455) (lf 3162439)) (node (node (lf 3825475609) (lf 8043744285419708792884) (lf 3825475609) (lf 3825475609)) (node (lf 98531217821732469624815622) (lf 8560081960708442816524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194605) (lf 102263507337244)) (node (node (lf 88253503491431971867082756) (lf 9371909871923351961676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12322920481182758551566) (lf 101166881374256) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2023651) (lf 1117005966212005966))) (node (node (node (lf 581639) (lf 1035953265466703900) (lf 581639) (lf 581639)) (node (lf 792729753094504590) (lf 1022398488803180558) (lf 792729753094504590) (lf 792729753094504590)) (lf 1135030266232520908) (lf 3227913)) (node (node (lf 3288473613) (lf 113261375242286) (lf 3288473613) (lf 3288473613)) (node (lf 16711622825) (lf 1022435873809694758) (lf 16711622825) (lf 16711622825)) (lf 66527500755017) (lf 3440987)) (node (node (lf 50031738707979) (lf 9372080995515052818484) (lf 50031738707979) (lf 50031738707979)) (node (lf 7047028805) (lf 127552879132686) (lf 7047028805) (lf 7047028805)) (lf 15906480301) (lf 837764097616855084)) (node (node (lf 8486285992611741450374) (lf 9372026966613175435342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553901283135817486237712) (lf 14765654096) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16980582645) (lf 1080983766262743130))) (node (node (node (lf 1187975) (lf 8043591158634331406380) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 1022431474555158548) (lf 11879686289) (lf 11879686289)) (lf 2089175) (lf 3277079)) (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (node (lf 3557138461) (lf 1859646) (lf 3557138461) (lf 3557138461)) (lf 9150666052579048063144) (lf 3506539)) (node (node (lf 18143888187405) (lf 123157785346106) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107553867) (lf 108861583835156) (lf 6107553867) (lf 6107553867)) (lf 17114718439) (lf 927840484519739397)) (node (node (lf 12416524453) (lf 139652607492186) (lf 12416524453) (lf 12416524453)) (lf 1728595) (lf 2040055) (lf 1035922479140667420))) (node (node (node (lf 1812045835) (lf 9298077842039919706156) (lf 1812045835) (lf 1812045835)) (node (lf 3825639461) (lf 1022407285701640218) (lf 3825639461) (lf 3825639461)) (lf 123709622460577) (lf 3440943)) (node (node (lf 98966248267908) (lf 9371864822732938641460) (lf 98966248267908) (lf 98966248267908)) (node (lf 14161600707) (lf 2056412) (lf 14161600707) (lf 14161600707)) (lf 2056429) (lf 3391869)) (node (node (lf 53328528777241) (lf 9298167921729048674362) (lf 53328528777241) (lf 53328528777241)) (node (lf 12249124496039062568972) (lf 10737926176) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1085498367919390896) (lf 12483354682)) (node (node (lf 12550758539) (lf 138554572243056) (lf 12550758539) (lf 12550758539)) (lf 119311441649815) (lf 1121531563521933496) (lf 1008908577555300380))))))
set_option maxRecDepth 524288 in
private def p18977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd40d341af806a06ba0d5c035035506b601a81ac861f00dc187430d806e0c32189c03706250c4601b8310862b00dc18a42c98c2e0b22165c617059512662428498893b121424e46218c22188230ec6110c39186e308861a989b14cc65547098c2a1c22104c045189908161048205163933065d68ba90bde2e7a65ec5af01e232f265fc3e707d2009265ec50f0a1a024461e4cbb8a961292650c5970b3e17f25ccc487037a32822eec27118a50c9e2ee855b090e1334193439f86b60ebc1cf4b37966e08a45cc460796ea055459046058c0a164c3034cb986960d441804cb782a6057c5894cb5991a008407581bf054932962ad83c30afd0f162ad84d9078a15e202ec05d04b2320e15b82ee80bb324c3d7805d190531c62ef8ca48dff31c437f4c83806200d41e38c830eba0b8439f43c784c2088202ec05d00d6004c036801500d20f1a1ffc48719410f1e2ef82b704e2329414f8c4d037e13342ab85790c0a12b41ff841f078e0ca2659c5d9194d19f6374867c994313342ed8ca096e72d3458d815916e532c62ab857a995f06745c44cad87c210aa356c6e90d5932ae018803504a607c410d4c938b86324a64dc50b0afd324e019803504da326a168c1c3158508de11b82d08137016c649809a99530f0c2bc4ca78ab218ba652c2b70539328e15b82f49943155c25746bb8d761c2c3638468993f157412c857a993b0adc2ef85fe8da31ba43684c9b856e0a4a31fc6ef0c7e016a357c6af00b531fe02d8c7f033d1ade35b86598df2196264cc6d70d81325e0c18c899912197232bc6fb0cad325643482d710ed324e323863c992319ac0c24c8f81ba04121e8c3d100f53236021804505491bae37b86eb0b21322e333864b8df2192a644c6ef0cd5321e15b86008c8f1bec3234c85826a035403d42a1808601141504c8385b60b5c39d4c8182fa0bda63fc0030c791046208864180b6190435c46af8c7e1bbc3574c7d84c601ea63dc13700f531e6133826500f531de12983eb8aba090a0f9c709086a14541f683eb03ee07cc01245678c26159a631c6130bc2157c31744ff8a0613fc27d8c630c5d1ad637b86b48daf1ba436b4327864e12b263ac3e1085131ce30b861d0b360b22354c6a918e31c0436444a78906129a637c5d30a96189a384c50d0b5210d2251c3190945186630c870898db14bc30e4bed8a5602545fa4bcb84e213da5e4c3c307550dce1a9807a859f185c5e482cf179609dc13c83728c3f185c30f86210b362fb2635c66d18d3190402d4bc98c2e144c0fe81ff17911a36362868c98cf0f841fa4c658952138a631c5a3059131862a2862698bf15742bf46dd8dba13e21b7c53306da0dba31ac6350dfd31761d8857498b709c46144c5982721082619c60d06ba149c61942cd8c2e07e41664c578e161aea384c60d085a10ac2798c3e8c5b182c31646cd864e137a31cc5510c59188e30b86228c331824384870d0c7218d437e86bd0c3118de31b86cc97b3185c5ec4619885a10ac27585890c312f3e0ff81491875108630b8bce883b107403b842098ab185c1684c538bd6043c152436f8ab614521b5c36f06d60092314c60b0ba6152c3144c5186c6302a627c1db03aa125a626c487091606fa36cc6390db213e2625c25905e530362998c0d0432094c0df46c38c6e1b0a624c60b1892186437e86390d761c245f04c4986be154430585850b12189c1ec8428988f1c0435e437386e60dc40124c4583ea2f6a621c36906ca00921ecc3d90d79310636a870e987f162c3134c3d8912122c0124c3b8c2e09c41684c398baa189a355c6e90d5530de21e853b0c4130d65e686e2981714fc6054c338e1a18d435e87090c721bf430c8589085130c63058628985f02bc616c1f9048530ae0c582f4985317ac087829e983f307c38446d58dee1b52118c1ef04611b6e36d84f8894f0c64253450789f21b0437486dc89ef142c28382c889db098410c422589da13dc2ba8225073d309e28d8c258c121862313c60b0c4d308e214837d0d761c2c3534c218d76307e38586fc8d031ba434046418dc2190260ec2fd06550a5e01a81d5032606aa146c28d0b360a5a60dc6570df619a260cc0bd030103a607480e70b5d305e13782c8982b09b414f44df8bd2137a609c033025e01ea608c1930351303e02281f103e606fa606c1d703aa0862605c61703ea1452604c56106c6145207bc0e501ed301e072812f01ed30161a483a107b51a7e023834d00f519c604f80a10a7e086204fc031013d000e37d86708003001c001800100b60c6c31d86f90d3d159e2b3862e9807184429a85c50c390afe15f82c100f5300615b82f097ff0d5c03d4bfd829a2fc25fdc0e301f92fe6037841e97ef2f7c23443d98c6a1c321e9c3d300e60f625fac3af06b60df25f9c3af08d92fc630b81f505992fbe30b861d17db140c1644beb8a7611025f4c26f05292f9e053817a892b121424a462385960b342cd85030c452f9632e86ef0c9d2f8e30a836708692f86305855106be189c2c5842897bf2f343634bdd8c22187a5edc61704e20b225ecc27103f20b225ebc3af08d12f561a984e497a7182c35d86bd0c7218d437e870d0c3213a43134bd18c2e05345e7c27105951b6e38086da979b1c2c3844bcb886a16b41674bc9886a0fac1f6802489bf121c2b181bd0965137626e807909bd) (ReplayFast.packedGroup 6 0x36ae2e884051b533094665cccb0be11b162a38483097a1b126d3c1fd17b5324631f8c909b4b130c2f84ced8a3633b26d1c085187536860a682ca9813121c6044d9f88ae110a6cec271056e30a26cdc26d0bd60a7a341c0bf049a025c32386829b3317cc6cbc69d0dc9164635985909b2b351c6184d938aca18ba6c8c5450a3a0ee42b84d8f8a76347a6c6c2490ae5333e388870f0da21a7424885f30336333a6c3cd870e21362e1378be9051e04bc07c41a5834a14e410c4d559aaa1c3a6c4c4c3091d361e35285729b0b177c1588c149b072f343134c35986a189a5e3c4a1178d35b6098841e9a1314e4684405d89b6017403d469586c615a46b646538d2a194a2b1c5630481360627d8509072506d625081b49aff19640814d7d805203043194d7b817a00a401d80dd0c76195c0af80f49af3037c0a980f49aef0a2407d405980b201541cd831b020e198e34a86629aeb01bc2114d7387160f726b8c4fb0a120e526b7c88b080a220a6b6c53f1a2935ae09a8422895f0ce431f43838bd2158c0de84ae85470e0c1c6851485370a8c2d1829a81db03b42d74d6984da16ba249c4930355359e0798005012d359607280f89ac702140504d6180fa02ac04c8d5f8c8e19326aec2750049352e6a5864e9ab7021c06980a09ab307740d54d5783be06a21b9c03706e5355634e85f29aa70f844ee4d518ba210141f94d4f81c2040a6a6c0810155352e32e81029a930d0457846ed868e1bb26a3c69d0e1d35160c7819e9a87084c0d44d41850a2ad269fc31707f534f609880fe9a77033c0524d398aa630c269bc1cd18d134d61658c3b0b46142c3174d338b9a18aa698c9cd080a27f2685c5df1a1534be2ea862a9a5b06f41524d2b8e261c1c316862b09d234a62c28c249a4f17943174d258a7a18722dec19d0b7a124227fc2af05e113de27b84ff0c39348e2f285669a430adc2df86009a3f171c30e4d1d84e606fa68dc1f1043934660f882429a2f09246404d1583e2145243ec52710f9344e1b58514991f16ec6474cc38b92330a428c2dd10a113d627a84289a23020c0124d0f8a523092686c4050be9342e2e182bd0c0134260d2849690fb14a443e4d0783fe30ea682c1f9182d31ae63581809a0716cc6474d018a26087267fc3e1139924de67f893705aa260267fc2e305ba239a27bc5930b3613dc3174cfd99fa0b8c16f88a099fb24dc172886299f701cc1874cf980de0f7267bc539093933d65ef846a99e707d41644cf18686074c357c6af077d33be2e685b319c933b63868635184933ae29085b9184933a60fa8c1699cf021c04f4ce597a610a427584f3184a307c3134ce38d921b1c31a8bcd184a13a43134ce1979a10a466fc4f30c4d337618b83f299b712d466cc3170959335e361842a981b0bf4194443d991e0ebc606870684af10f412b4cd586b212b2669cc4708511a5e182869700b5334629a85c50c351b1625185f10d8a1bc2185c53706161252667c2a7051d32b629a8cac999b16fc38083590c01332e31a86f2967716d425c85f2845308a459d4cc987e61ad435f46858d0a18f2663c12f01f5331607480fa998706941474cbb83a6071436f4cb98c62193265ac1050cb218ca656c5c50929095e29d861a84ab095c12a807a991f149c6124c758a7610ec30d4c238a761872606c63708d11c561f0870b86ba10a2380c5bf0bfd1bee0f284e08df30d7c21446f784be096c03d424f8c7a1a1412746f5880a17c2377c1ef058d1bb617e832c813700a404d41f38c2a07ca112c55504491ba63068c228dcf09d465a46e1808a3032338c0310ce1128e2eb84a28dbf120c65d42378c2e08da36ec03b191d0f1e29983c68da7182c65646cf8c1a31d2247c481091d03ce01580f2833f00b40cf4305805e0c1204bc029012d02660148098820b00ec08241078076041a081c03b020502a601c80a8815700e405540ad807202b20dac03d036906de01e81b6836700f40d941b9807a06e207ac02b01e90c7601f831c863f00fc18f431b807e0c6a315c60b0c55129624184a48d8b1c2c369400d8dc2003233cc6e10cf1194637086508d631b8435846a18dc21a8233bc6ef0ced1976377865c8d671ba436e46a58dd21b9a34ec6f70de91a6e37b86ce8d2f1a5c34e46998d2e1aca34ac6970d491a4e36286948d0b1b14342467b8d8a19ea318c6fb0c6119ce37d869a8ccb1bec33246458df21a4a321c6f90ce51646376859089f31b7c27c405b8c8a016a31ec64300b518ee31e805a8c6718ec02d400d8c660032318c63100191a4634886990e2a30c235ec70d0e021af421746398c1618e2163c60f058d10b6306842c88531834214442b8c1a10aa217c60d085d124624084909967122465c46138c2632ca653c613194d32962988ca498ef07c463b4c6d8c2231b2627c485189d30760238c1c985f15a46174c378c2230da655c5511871305e30b8c16982307546084c078066301a07bc03301ed06fe02281be865b011c196432b808e0caa194c04706510cbe023832e8c5f184c31741a9806a06a221ac6150869028e01880a2814300c4050419989160662180c489060103f601980fc81f300cc07c40b1808202c2259c48709652fee0198bfa814b00c405240fb806603ea07fc03301fd125e24284968937121424d44b1890e12c2257c487095d12b624384ac834f)) (q (ReplayFast.packedGroup 6 0x15fa591cb8f04162c8a731c5210b72124271fcd551b8d361e2a285191b8e130c6c3425392ca208c09e89d8848315740f882530a66090414b82189b4713ec2c9862e9b33148c29288788d1f148c28c8992858f182c2a981ef05ce1acc34786c1058e163c21743d19b3215ca043c0a3010e368a1e7c3cf07a138ce0c582f293db130c4f6405d89b2017207ac11901e91a5e1998696851704bc14546c58bae1b12374c35d0dd1325e0708c969c4b038473141838226060a6fac4fd1c6535ee0898d7a908b00d44224d61855e3a1a08dc43b1d09037e08d80de871b0e2c1c648018176200259dc0b51ac106d60e381b48927173c59d436983c2124a04ec369013935160e18d44860f0d941834d898a3236226bbc4fd1c49350e0978d76894715342514cbb83ba350a43ec5d319751b7e28d887c8dbb174c36f411182221b721a3c0831c7d0bf61a382fc819303246fa4ea586a23772606c347181930761a38c1c982300d46084d1b84a6346a185c4d506153a8e09e842c9d3f3a8c74f89e09d4714844f485170a4a221c40e8d1f122a3a8c16a895e9d47145c0fa8c729d430f646184e9f9d3e27a42e28d251d3e27a42e288870a3e31b44f24e9f8a4227842948887188a257c6618e9d85ae2452661c26d055e330a738c4d30b82327263dc35908490c460f18c7a861b0c3473883109d370d0406386329d33034c0524dc386920e84197440d9b86103274bc56907553a56091863e908b304442285c906153a4e299857c9d23034473c4e8f81a60e2c6b14bff89f6142c10c40cd819a02c2047c1e517fd0236047808d0a293a361d380cd07a93a2e2ad83630a6214522f1c5e3194d3a261ad83789d0f09b414742578b7e095a6bac349065509160398d74847f0914285823e9d0b0d9c29d840f0b32186a741c59b0c353a060f882511b8a0872384c25105dd0e3630a838d010a1c2404447ff85b61ffa73bc2711ced11be6308bdf08dd39fe1578c149cfb166c14f4e7b819e39e6042809e9cef0adc14f409d813a39d60fb80908d73155c256440f82d610d2077cc690d72103a076c0ef01d939ce03e80b5013139c629b84969cdf063c0d94e6d85460282735c02f067631a2734c34b00f5200604088009cc700a406281130076398a074c5f70bf203a2733c03f192138160698e048307054c0c14e65895e193c6a64e6398d2088632f8102842f085c28182209cc309ec1554e5f820a3976331831e9a97352c71c4e5b826a38f272cc43108850d4e1a983109caf0e3c0504e55819e0282729c0cf013d39461c483d49c9f0d4420f4e4d80fe026264bc113192e0412725c1e700f50ab608182ad0d1a1982724c07d016a02aa334c6690309391e04180c9014138ee0728e3a895f00fc25740118022006403d4e45801e005c03d4e4381d203e26b3c6471acd1a5e01f82fb0d2d39060f384e2851703ec143828b0b5d35e608c8d788113021c04485149b8308bc054484583aa3702400c39b01551fce40087f305ae211271fc0c9013d38f601880cf00f5037e06f828301e518f631e868d055506de33d81b69a6f00b408b803b068a34da71dc13101f12fe60398bf881eb060c60d80f487530d1c1d48c0c97ff03645ff4e39810202a2581c16102ae2c0a71bc5c70b8a06aa71ac16302ae28aa719c50f090a122c71280a100e203440d582189c630fc453c4e2f811630f2716ca8708ce2a12712c50f1c4938ae2338ad89c0f381c553828514b538a605b8a489c4f14f46f94e25843e356410e42b1856237a208eca55023a2a6a4f6c4bd13d9388e08880dd020538862cf85ab02da0a92551c4b913ed0b4655182d11569387e090811914c138760b18a329c3700d4018821e9c33006c07c4d59890a122c6ac4e178262109270ac0f90521384e06380b91491384670682909c1f167c2d58e0d853e382e09280e301f138260b882469c0f0a0413f8a569c0b0e2c0504aa3839a071c5514e03831e31fa700c16102ae294a6ffc0bd018a28da6b3c6571acd37f61c783129be305846f84dfb802e017c0504df9851237a26fbcaf108ce2be26fac083016137ce2cb861c9be3058c5134def94c2119c52f4ded9602375624284871ba927e64f884b713f11ade08286b70819378607280fc9bab37546f08deb897a130c41f4de9890a122c6e74de7822604126f2c03f007629c26f1c59f0b52121c244840107420caa57dcb0115f617bc56e4de1890a121c42384b91081377e242848b03c206aa6eec48509120c4238dc71b0e3a01ea6edcafb15ea119c5504dd9870e0d3c18742a18b3e16ac1504dcd806637326ebc59f0b560a7a6eac485090e2136421884d096e21226e9c12f01fd35ce1a780d307120f72342c0d31ae50936342824c9ba3034c1ea4dcf83be06aa6e6c0e5010a30f26e5c3570aee372606c83da9b8f15142e68c309a1317246844c65869a3192320c6410819371627d85030485370e35086b898cb076c63242fd85fa0c426e0c193034d35461f08d509b7f09c42f4829e9a0f12740f08494829f053c6834d898b6a36226dec5d90c5d36ee06b80d905e536e606880d907250c1e29883c9060e0e4a6dbcd830de136d60ef81ae9b67155c26685789b6314bc68f4daf8bbe0a7a672c5d50b070f8467245818b0613ec2c04dad8a620f2c2bc44a38906128a2acc5591a4d30866128c210df1) (ReplayFast.packedGroup 6 0x1a745e68c6f0c4e15042a885530b0602bc33fc9cb0cfe2312057c5cd19c6339420288c7134a11a42f88259015e0eb425a8dc48b0727542c189c6983f1b2c22c8c1f135327cc2e68c6f0c4e15442a989a90cfe22fa320c64113e617342e3899313fe340c37e8bcd18de189c4fb867f1d9919062e389f30d9616c478985190a8a130c6a388c30e221c3409186d10d4a18d424885710396190422c8ceb1e5d190635284c319d63ce42a2851909861a942b88573018e1b446c4833d005e265c3d889dd0c823d661ae8cd29e5f3cbc4cb4dad8aae36b275ccc6f0e1e1a7436a89f30d96166c2c986dd1d72124a79bc35b1e6d33662ab8cd89eaf307c7894eef836206f436e89fa9d9b15142a988ca9a8f17347898d471b4931961c188d2940304f430c49f39402319416e89f2906317544184c658b86209211ec55b04b215f47808c65047a0eaa75fc1ef1d99345e60f86269403171c2e18a0093e7170c77d896692c3151431646cb8b921b2c77789608d9717244f982dd103d19fe157859b0b263afa118c67f0d9608c468b846a9ddf164c7774ea188d611a408f80c50c7936a62e7851b097a36a24f9c5c90b8e27ca6e2cdc50af903b62d885930d6a1a741fa80ed0be91c2615787089aab15443134aa39d421b4a4fcc35f0dd1230e2e68d551e2515262a38549118527be4f78aa313f927b64f689f89eab27fc50084c313e53d4e78983b917ed3bde1a5832c9a57098477b4c33986634ac31586c30b161c2a7a8c4fb0c5d392e1ab8e4a8dd31544669452b8a5602543744f4f8baa318237fc3b30a3611a437f8c248213042415a829e9e9b17343134021803a00840a84e03815e0eaa645c1c31c0502a603e80a8830702dc0c18c8b1c713d2e0518d5703fe31527a4c01b1e8f01bc07d443d880a10f27a2c3e10df13c3e1ae86b29d87121478745378a6e3b0a76bc5311dad16f629285bc9a43177c6904ccf8b6a333a7a1c07109cd21ee16a82d910d1164643d8f0911e9120e24185909a2b178468a45358b8e2f721fbc03f00760fda1f4c53507d11aa635484689e8301bc1ea4f3f898636946cb8f3d8a8e0ecc2b84cad860612d46564c5d8a3a317275dc54707663aea44cc8991e1224ba79dc9d5080a271279cc9971b2227fa43fc51d10fd344e2ad8d128d6f045c35b4f378902148c79ac60f0aa607bc3594da58b6a369224ec61109393b7e76f8f269e6716d429184909ab714cc6ad48639e66218c16a87e09e670b4c16c87f49ab7098410b8bff0432356c7424d19815e09442b48d189e6310142344f2584b230aa1e5c3cb1e493cbe1d889ae9e5b12f42514ca98ab614c46544f2b876611a2794c52f193d3c9e2a88c309e47154c7914b47969a055c0b18b471ac62c3a792c53118bd3c8e2a888c09e4309447194f1f8796160278ec4cf0bce155c19184ac8723096471943098a6e310c012830907213ad629d843b0c41347e1b18eb497d7171c68f8beb17b912762b4849c983f307c6754f1b8a6615ea78cc53d0c4135c627d8d71072e0d3c1ed4c1383c6304a15dc2bb057231e403d83cd0afd3c5e2128400834b09440d24f1586b615c466d839c834b07c40d24eb39bc203f413c82ca83db183c0f6835b1d6531ee65f8325080231ec2564f138b9a318261cc6d307b30f6461c4f1184c2329227ac60d0c4e1c3c27a870c9e1f121c26e8b009d9f17a47674f0d810a3952785c5c518e93c2629e8d1e9e0f32fc2004eb58ab60f0c75a82fd0721317e12c8c5e8dd71bac35f84288a27144c1214f058a5e1882781cc1105353c0613682af05391b662aa835b0db13b361af8ecc9dff09841794c899912041a77ec50b0439125629684949df733a41388eef055e341460b85930bd2369c1658be90a060a445ea8e0b05353be629f825104351b7625c86dc9def14cc10e4ef584da3bce1578c289de32f646d381be9ddf39fc0ba84208ac707c412885629ddb14643594eeb83ae09a26aec2731ab93ba674c8eab0afd3b9e01a803305293b965bc815316c913d63758c4709e93b8e2ad83c30af93b462218bc29d6b0f0c7688eb49dc307540df4edf87b21be276ec35108493b6e5c08b6502be2ca276cc5c718e93ad629883c31d693b5e1e18363072503b608080ec9dab06c42a140ed854e3052046c08d01d93b4e36b85429a2b157c256449d8a7a389c68a431586a20c521f4c037006a1272086c10d07d203c2768c34707553b3e2b084ac9a0f17046834ecd8aaa1aca259c045008e12ca3a9cec50ea519e60d986790cbd3b2e1ae837c9d9304e41664ec7832606fa2a1c543097a173c2524ec58a721262744c3b11d110f961f285ae9d87008c1848d069d8302140a84ebf837a0a7275ec0c5192d03b607681509d77146426185708d271a4c3304eb983620a9c14e4eb7806a00c410b4eb586c60e52759c52b0d653ac60978d649d5f0d7c2174c5d8a8e3172586c16102c62c32756c08901413aae06880a49d5313ec28483909d4f15242b94325808e0c940124e8784e230a42ee8e7983b206fa696c0d31cf1158e0de8562989f17a46964a15897a28525eacc4f037d125e24b8bd50939341e24e8d07034d38562e685d5139d07e60fc8c5499a730e41f08cd30e19362e2e3826f17dd355e04280a297d309bc6c580e517d2355c1484d8b84de362c0d4807503be3852742c2610a66))) (q (q (ReplayFast.packedGroup 6 0x2a442508a9e95d72c0456284a115d528765808ae1091a2ada50bc145029230f233fc67f13120b94404467f85b60b6442a41278b2e19fc6368126942b0d644f949ff83ce17724f9c1e507691cd6242848b0d95049e093867f0a1e0abc6f484ed17b627cc09382af127e37a433f850f09da2f6c39a49f393e63252276c50f09fa13b24f9c2e105b623b24d4c50509fa15fa467c21d035121460ed81be8f5b075c104405d85420172093c67f0f5a049a39ac7351311049e42882a10cfe01762cf85ab053e0a740938505090a13f4243857f0af60d5c06b81db00ba138a3d9c48709161eca428c4870cfe167c2d5848b10a20a72129c25904a5214617a87b384ca09640df430f87120c3a3d8c485091600d40ee8c7d03511eb62cf85ab04ca0964104829c8e6b0b4c45246f589fa37ca252c5d709491a461418ab08cff19fc37a86908cff19fc36dc597193919fe36d867e8deb19fc15b86db8db63b0a103cab715a2081c51e46ef83b6082236dc4870db6130c25b8a1c8db712142438a15142d15be2b78ad08d9707740d442438a0a143c1218dd6872b143424284fd09120d3c1ca83128d4f18041ac86fa8d23167c2d5868905391a2e0758e2e848705b412146898b3e1214243859709ba076c300868786b2138233fc50f17b6260c27e85970c3a2144510464586aa0f6a2eec35707691726281850b0af5094e2ae8c2c83b32f3c13882cb03b20514129459596b62d5c1158b2c84a7160c2ee81bb0bd609c46468cbf021e114401285c90b2a313c6ce8253084a142465945958b0617ac1388c8d18b6177408781370b2a05240a285c883b3177462d81d91de118663788bcd18dd165662d812f026e160c2ee81d90bd609c4646810f18aa165408681ff0b9317ac0dd83251e0d171e5c08bc308ce2efa2e1cba71722081c592459583f207f40df45838b0631143a045839dea1c8416f87648a9b1cd416f877889f30f8467744eb89b2136c03d44c58b6636a2256c06500c2107a253c55b008e01041b18bc8891f15447a644298abe1784259440b86be334a1fcc0a1014a14cc04443f3808e39a21f2cd830d4d0aee1af86cf19320aea1f1c431087d0f0e1f08eae877f0d2419642bb8bae0aea1c0c4811dd90dee1c084eb06f50ed6243848509c50dc663181be860f3c242f28003055e3c041478c03182109de240852306b613e20fec27703fa315215dc54d094d0aae1b8830084a709c408785eb1d0e042463d423d810a0092118c61507c9080e2c7858b05ce1a44377419f87e6319c18e8663020502be18b8d5080af00f46454003833e02bc2d886cb0006015c10185210b36118477989ab19fe3082101c0af0006164c653845b13b1067e2ac8002815f000c2c98d9300ae27cc05786cb0986148467587050d4a3cf42d88dab0006117c4d140af80ae1b2c05780030b2633ac37e8c57033e116c4ea419f9b26117c4d38f45138d03b616e881a80af015c057c4550005015e2e389e9000627cc36585c90b86171c2d88593194e118422f89ff1eaa26bc4e885191e7a365c0264003800620a42e38a0505ba0b944b58c45111d01362e886f4809714cc68d400b896a0c5c68a4003815e000c22689f301da173436585b119d62f4c37e8bcd1e26189c2a88553001627647668d0504a61862005c453079622fa001c9f301da173436580030aa2345a001c9f301da1b2c7ab80ed0d9633ac4f985cd01da1bf45e686270aa618ac38386370e061a7438286d1015e0dd4365827b0b62002c1f78003134e11642c1400380063432005c9f30b9a189c2a98c6f0b363bcc33f40038016000c02b804b009a102c750400b898e072c73140038a420aac34386890d16191400186730d620ba410185f11cc6123c204830500160b6c0cf4203898a17bc234846b018a0efa0c8c4c3118503b630589f30d9612042e485c30b8e09ec2d887b10f5a03b44d78551046227741af823d1eaa27fc78985191a8e230c388870d0db6048c36886a51b1212442b88573067a072c1018191076a31fa11ec5c701da26bc11889dd06be02bc4f985cd0b360f0c6aa870d188e0aec4f4840504790aee2e387b30f5e0aec4b48ea3104d0aee0c585310b360b2c60b81f503fe07f471982f1028a3a442858025060e0aea1e1c0af0b8e03b44d7823113ba27cc2e686cb0b62166c2c98d550e1e1ad434e85f1096a12e44fd8dad0aae27a425683171aa208f677989d0846303b44f985cd0d96171c2d8859b0b2611344f489a90e1e3bcc73f86b50d3a274475c8101080a27ec6a385f107f227fc25a8cd881db11642e387ad0f6202bc1ba89f30d9617242e185b113ba03b47aa89ff1e2614642a28d4711861c4438681230da21a946238d89092215c42b9833d0396031c31d8673060a0f8c1b0842881db02bc1b189f30b9a17242e185c70b36165c2ca85930a62114c1e18e8b13d233844b48ef3055e3c0411e89d10362233c6a984050aa60b9c076823099c314c40fa84431a3d336e62b8ce0983f025459440af815e19060c584fe815f166c779864113e61b2c24085c70b36164c05789970a46307c6d0845912d226bc4d4835b0e223cd436b8f011dde233a60fc9f30b8e27a44e88405132e173431285b10b26277438a835d08c61afc669855b0d6a1a742a58d510be2336c4fd40af8c8227cc2e686cb0b62307c67587030dfa) (ReplayFast.packedGroup 6 0x17bc51b83750d1718ec323869080032b8424284890d5e2b8457e8b2501260e5457e8ae1164a0d0c0028c1d000210440498121054e1a2c37685ef147a18ec32386910f7a29747588a828f7b2c943de812f1aca2a323deca5f14a60e6c0bb8a3e8ddb1bb4570468b95fa2b845928343000a3074208809302421214244802b0c7e19ac1de8dfd14790ef6049815f03090006208809302420a9c5708b25006e12142448ddd0626019403b838f1bfe17bc31d805b0c8e1a641de8ae3146e1a443988a8502be0264739800114920fc43458a728d23055472645ef805600b40148aef144d104601e82991bc90e5605989591bfe020c72b41cf95c2121417e809315c22bf45928af1018a37dc090834315d200fc0778a3b0052022c64840ef95c21bb457e400595c22bf42428489039e00140778dfd147503be5708afd039e00142cf85970c06024c4dd8b2506861214244831305fa0e3c51a8a39146e28cc01f85ef08ce03140778e0b144e00ac20840ef946a00fc51c859f0b52100451483f10f7a03ba0e7c59f0b56073c0e881d3039a2b1c5538e0d0ddd073e56d81cf03962b3c55a8e0f0ddd0016348809313762b8457e8b25068600140458093017a00a4570848505fa399c574408b81262b840af815514ca3254545400581262b84002808b02be055452d8c951501022e5708afd164a00143488093017a00a44dd8343072a399c56a40058d22024c05e802913762b8457e8b25068612142448005137229846ee831305fa01dc1ba8ae51aca12bc543864902aa022a4dcc093017a00a457084850bde0bf4208803f1bca382c52e473194be359454240058d22024c05e80290b3e165c30189bb15c22bf4592834302be0e5400285ef0e623242002c00515c91a4604989bb15c22bf45928343090a37dc5258def13722b6400282fd15c900160e9809302be02f40148ae1007e12bc32480290c76195c242848b09123774189807906ea026404d8005040203cc0d486909373024c5708afd164a37dc5258def02be02f401489bb006e119c56b81d300fe307457184af0c9226e46ee8a4900ca1a2c6eb4c1d872a2b8203fc09302be2b8457e8b25017a38b403f839515c501fe03f8029090a122425786490d5e0262525c093017a00a44dd8ae115fa2c9424284891bba0c4c17e807706ea3594716807f02aa02643248a4b095e2b942338ae294972b9c0e98e2a81170264739807f1496022c5434aa99bf20b4455483f1053229b2577ca2f1bf228ca573c1d3039a2b5c6fc8aac9513055c54440e38086038a55dc121022629d201ec03f007a2aea4ddc121136b047c56c4209838208241684959818a38a240aca8b15e229e475e881195f238c457447b397a6388235bc0e10d6d1abe1ba8312861f2f4c2cf85ab0549024e0498aa102e229420b6c48b0912010404180250b5216ac0b6816901e1029e2bc8dec8127024c0538ae11bba0d3c2438399183a122424283530d5e3a942cf8597061e17f46ea46af95e20e6c57443ab8a0a13f43d982eb0af5029e04986af15c2327c570848509120d4c05385050a1a0e541d58ae90a0a121427e84871026256440846af8126029c57085050a1a12142438317136a1abc64f83ab15e2204c40884b7061e20524dcc48509120c4c5778375071e39cc51b4577890a121c2bb46fb866e3a522bbc5770df526d604983170a1a141405383ad0756203a4acc4b70af22052049cae11932024c1bf8a9d0ddb12142448dfc86ff29f40ae8a2c812732645708093072a0dfc0ae8a3c8adf2bec4fe84bb960215bc57a4395890a0bf21bfca2b016a00a45708395164a2a1401c80a70a0a14341d58a8307360dfc6ee8ae1006e167c2d485ab0b4a165c032816f19790dfe5418b25150a3a9454383410b3e16a4242848709120c4c1a98e0b06ea2a2c2008a69022e0fc44d984bb13690c3e28284fd0af1024e57084870126307422e86ec81272b845738c990a1a2b841878505014e0eac65980cf0126167c2d4850f0b562bf47528475071e0294713816f088a100462a845b024e33641bf895705ba26e21bfc5d506fe121c4dd8c6f0e2618dc23583f114f50dfe242837f05ba25021bfc52712b21c1437e86ab179a337c1bf495985ba33ac4ac4cd9936e0b744aa4cb3861e2bd42438399183a0e6c573ccb3071e2b9a4f9c505090a13f424384dd13e615fa659c48509120c4a187c48509120d3c1874395872a377211ec485091202141c78cfb1cad03ae02180eb0479327e1a78ddc993305ac55046af890a12241a944bb896e12ec3574c9581ca377403b80f8812f357c04b4c8b8b3e16a40218047080131fe0208d1098fb0e2c224442386aa108a63dc3551c2d038e0718c3c98cf386404f4c5b87163a62045c04101150efe2438489077d30b61578bfa847b122c244803104792f4e0eb823904111ece0f385fb0bb91bbe2d58597052235620d9c1c50365090e28284fd0f66090c377857a8487090c27e8c9f18be0bd60ed85dc8487096415b824305e92f3e25c84b713f926262cf85970bfe180409884ea8d4f167c24284870b2e1a9c2ff408b8066122c244808b01ca0092404c80905c60b544c4480990aa0b5c4044bc994de29e42508a7097232a540b08e1d1b9a296a3f2c67f0fc92a7e54f8a9686872e441a2834315d92e466a48af8964b12142448dd8953f)) (q (ReplayFast.packedGroup 6 0x60c0138031006a1e543a581f11df1060e3d780f10f4a060c3d581a90b6a00cc01a87651b620a343d482a7032106a616f8720804f1ebc036806b0f5603c43d282d10a4616d40c185cd0e2e088c01382fd0e221c3c36886d70d4a1a740d4830f0f4e138c2a584b910fa1b7479485f11e6639bc3d481230c8615cc74d8570861f0e0c0de85e90ac612d478087410b7a1d9217ec183091e11643cb41a98b6a060c2e685f3092612d40d442d185a22f643be42d18f461c841ae8183027a10b436187131e261ea462682d90e8108f617082db0eb908de01d8cb4846300c401b8b2b176e0ddc5e0420997ae07e65ef848e839f096461741cd897a1f120e4c5c119ed06de105873a836b1e04078878883530e0c3d341839a461ed20b6c5b31b55025e03e80b5012e02a209fc383037a17ec14d410b8bd6000c136823081e7094475b40f18b8a0fa2077c00304da3b9a065c1f10a7a386a049c0cb1dd501560a2827903f1013e05d8e6a8097075c14d400994f6375c025804f0012024c713805508fa31f202ac04f0012024c018850f09fa0bac10c8df902da0152049c00900963a641c58347009e0bac02acacd01722932025c04f0012012c6eb8093006205b2025cdd7009e002402a804b01270bac7098a4501762b2202acdf9009e0024059850f00360bac338404f8082013c54c80bb018e29041878a92809f002402780411d1e2a72027c009009e012c0bd4053874203ca027c04f0082002400d8e051539013e0208a7d01c200242d485ab090a122c54c80bb018e2904549804b068e32ec078820100a601045478bd31522013c13d8d451afe19ba029cdd31bad012e018848b091231fa004ca3d001202fc05a8a45008205c454940099bae28f405a804100122f4c1758a408013375c049808b00aa012c1df8041009e014c028800101de0bac54d8a91153e2a5c17d83f1063e397c3518009036d03be6eb804105d629aa025c59f0b52012c2004093947a02fc0608041153201245644055947a030457a805501660d5404980ef07b60eac6eb40ef81de28f405f80b5074e2912077c049012701045504055947a0104049805508fe11ec54e4093947a03042cf85a90126100422780f315e9024e51e8041012603bc09f810b14d611f453b413f953611f457b410b88ca02fc05a8041009e014c000810b14822a4c54b808b17a60bec1f88a9f081a0c7a085c47d15f903be51e8055817e02d4060804100a9024e51e80bf016a030402083bf00ab2a6452487b31591012e1a48de280930bac6eb404180a6000405e80b7009601246ff8a2501162f4c51d8a3100aa28d417d84a101de28a40bb8a2b01c20104049831f0cc6379a049c055146a0fbc1f88a3908ee0d546b64041809202f40778a2900a637fc05b8a2500962f4c518808b1476015451a84a10216000417d80410166289c09f83f114720d54049413f9cba0442085c001090a121c01a87c5091a28ba077c049017a02dc0bc8a24809301244ac81790092012c1878958809302dc0248a5081270c446eb4055874603ca024c0490b3e03ac02585ab17a60a92024c0410062020c61e804b17a6022c24584851976012405985ab00aa0e9c0588223046e03bc079810b01b6000428685a9090e29a45368a6f14e22f24702818f05f606d44b18435012619d2079c487091235d2077c04b010602cc1d380b1044601540208031187a036c5e9808b0916121465d804f00a229e45618a8b156a038c532815301de03cc32a86431cdd03be532848b090a32ec6a04093800200bc2428487031e1234318813f1421022e1ab857680ab012c0418041006230f424584851976036c702805480ff0bec18d405580962f4c027805101662acc560818f074e02c411186790205012e0618ad0800b0ce4634400195c23a94570848509120d4c0498485090e122c00280010382022c02a8af900fe07440e38acb157e32ec6f8804b037d01565708afd090a12246fe800101de071c045800515c22bf4592809303062af423380548307024c045800101de073400281c103a206a46f880510532060a0d4c50f090a13f424588cf1549060e243848b037e088c5e9804b14ae28bc5368a4301522f94711404b890a122c0d482b10096375202ac05500a20704242848b14b228c41688de9035209ec100815f039103be045800100aa01440e0800515c22bf45928093090a122c6fb8a65030637a40d4827b040205840778a3b0393359c334418380a2024c57082d104122ad411181c905322b3c53c8bd31c46293c32f81830ca22a2c054823d1475022e000800515c22bf45928093090a12246fe8df9025e0bf41688d65053201fc0e78df71476022c40a41cf9bf20b4414c8051039a2b9c5178aa914da29fc2338155192d01fe57c81cd156100060028ae115fa2c941a18093090a12240008aed00fe37f40978a391aca2a1c7128e0b14e901fe0008c1d15ca01fc0498ae115fa2c9457680c515f212142448e1f14c200ac257866b06260e3c1de8a3880ff2b8457e8b25012605f46ed400195c22bf45928093072a024c000800515c22bf45928343183a10440e78121090a12242f7802b0c76191c1898ae115fa2c94049846702420dd41c78a3702be01fc7398177149117be049800108ce00145708afd164a0d0c60e841102420a9c24284891bde37f409783130e62) (ReplayFast.packedGroup 6 0x9560078254878f003c65e43bf801e1bda0f9c00f03e50ef60078c78859f003c167436b801e0daa1d5c00f18850e8e007869e804b003c012407b801e01ea15fc00f057d0e562a9834286e3348c1b843779c6e18721b4c11502050ba600182e886a700fc37d4057805a015a1a1c5d515450ce63068ebe81d33a940744069876201a2027c039009d080e2a9820280ff0ccc03f40938472024a18dc1c31cdd0c1e136830684eb15142a440a9816a02a2086c27502190c4e0018d60851f000c147429580060a52148c00305210c3e00185ca861b000c1b442fd8006333a174c26d1c210a4e0018be8851714246b84283805e1a5a140c51d1d1108f6007835903ca3212118c5bf00c2011c02180650b26166478b422d8242047c2fa421780060a4a0f8c4d11961020e0418e54839b003c72541c980521a2a003c6510d4202ac003831a836b0cec01780c5023e18ea074c13106a2109420f85f90bee17ec074828b1a860f9c18641ab82061a4c17440f18bd6043c20040ef86323542065c29b1a3a0a7a058c5b313b5023e28c85d1080a3cfa036c3e1184101ae2a386a50d5a0ec478a406986b6151c1ce406787721c5462b86c71e6100de19e8304806b045c082403387720ec44ab40318a7a085c10e81950355009e007807b062207942ff4015801e036404783110bfd003e077800e802713ec285821e801f07c400a8033006a004c013800f16ce0a145ca4027806a00dc24d8da30931004e0f88c630392004c01b806b00da138427280cb01e1003e0f88c630162003c0e481b50062009c3e984b70f99009e0f880690392009a018c793096e1e42013c067006200dc0368dbd09f614246c0839708e60f6a007c069001e07243ce806700da0dd41eb81f100d6318c3cd8027039a1e7c27284bd046107360e481f118c6032c009803701e317647a88d06819700d401b806b00da032c29c84e50931009e034800f0f3607243ce806700da0dd41eb806b09c21e6425b8230801f019c03681c900d20dd41eb8027006200d4035800f0eb20ec407882690b861ce2078c0270392003c3ac83b10a8e03c43ad852706b6019c036806906ea0f5c0f88015002600d4035822d191e1c1435686a5073a15c418b84b5039a34540df875509422e0a116c037176507360138035006e12d42468752801f003c058c1c901e21f5400a82e30e59003e033806d039201a41ba83d7001e009c0588035076207345558aaf165e2e3428e822b045a317436c86e2839b00cc5b08285002905ce2dd8c2680d301a423087b4802b07243b980690ef6019c00a806d039a05cc3b6823d0ed2364c63183db0ec20ca43b883b306322ee211ec06908be1dea0e6c0690bca1dea0b9c06908aa1dea078c0ef0eca073411e81f101e2009c0338031001e004c01a806b00da0a1458e85e50ab205942738c630c5e2e3c5ca81bf09f6142c2b28b851c3602c40e3826916622e24115807d02e61a0a0e6c23d03e203c40198031006a00dc035806d16ba2d54587820b0bca1564273862f16ce13ec285848d1c361d1a0dac1b5039908f60f885bf01e201ac036861318c6138464e41f180d21ed20e4c0690ab21ed20dac4c309721f3a0c1c52f0afd01a617e806904ae060c07787770a7a386c0fa878505aa1cba034c74102e601a40778067004e01ac1348031006a06d439d81b79712082c59041b580ce01a4013806b04d2060c0198035036a1d245c48b5705060adc5cf41b5847a01a417e80ef036a019c013806b04d200d465741b580ce009c035826901e200d43e487470ede092c1408b8883070bf40c181b50a7a07c20dac18305fa08f42a980ef0b9a01ac034806d01e217b427381b500ce009c13481c9036e1e92140c0330062082c1428b06836f00c401a85b50a32130c5c383d1163e09fc0db41b5830606d40e4c421027201a411e85530b0605343dc8c390f7d06d61248eb7030608f42a9824b084204e42c1814d0e8630e43a2418380d601a403682fd01e217b427385cd01de08f40e48033006a0c3c0da824904963adc0c1873f0e7616d426182e71c7e09fc1408b52861f01a43c1877305aa1cb20dac2fd01e203bc0e4830f036a1dbc16a8726861f173411e85530b6a14642618d870ae60f4417386e50eba1a6c13f849085fb07243d7406980d20bf40b9c031006a0812034c2fd00d20b4c16f871f05fa01a416f823d006200d4189830f08422c8c19c828517122c741758b7b0232306433386591c462da414c8b85045e05cc5984339806600c401a8b5504162c3a189c033006a09fc1408b54861f00cc01a8b8b050a2d62034c30f01de31b42cd80690eba08f42a984210272160c6d0876918721daa034c0ef05fa01a4033806b00da0b6438d430f83920c3c0778778861f072417e827b0a990bf60188035078e1d02168c52f051b16fc30e42578b7e349211ec0270e9907260e480ef0e821d9416b8c450ef907c60fa8e1a839303bc1708764835333b4630419180060af42ff41838e9603c43a340f38a8a15ca065c035006e0722013c02701e61eba013c1910306009c6498765033a032c3c68031006a06a439040cb81961d040f887a10b061df40138c9305a61d920f8c02704ae01a403683ef083e34820d4c0951639060e07887a4804f009c079c0f317b203bc11e40f381e61d02013c027030606460658740804f)))) (q (q (q (ReplayFast.packedGroup 6 0x391c1308bab16ca2de459e85a71701140629982610a0213ec0f946bb88b219e46b282f11e0a3bfc74c8edb055e1acc41346b790121fea359c7ef05ae1ff2357c2f10d470ad4159807a8d3f0b9442b469b85b60b843f546978b9a36dc2f946939bea02146bb4691829a0b3a345c54518711a0e4e98405140519e603b8f4086df18541b746758d7a3c9a227c50f0b56113c62a466f93420ebc4df466b8a0a13f44f985788cd30d641aa857c8cc70d641aa85808cb3000419f833315d119265dd8bc71739098e24683bc84bb0974131807a8c8b14c47714633979a2f82317c7fd05b61f6a2f7caeb0f8d16fe1a3817a87a314641e845a98b7e10922c7c485090e15b42fc8ec2844f2cdc113822b16650c7619a831c825704ac5ab43e788ae1102088c111000e197a089c3e7053d041e08981068497147c12545698a363cf2025c2b30095067e2c7819e802b0d5400a41c9817a0722249cb2916ca2cf45b68493022112de04084b688f311e459e45138ad2144c74b4539986a15d2256c01d032e19c2250cbf119ce30ea063c0bb018e2cd2060c0bf01822e9a24cc16302c22c3a08cc11902262d020aac155168619245b74155893219240aa8b08893314e45a4415f9a4606fa019c65908aa00ca095c15f164100ce2778c63006605d4319403388aa00cc2b68bf908c21912019c41d0bb22fe4256803308b6159c2d485ef027e18bc09582bf06a2198a095c41d027e10742ec862f088604ac24c8ea8883f12845d6412b883a1764317817b0256107c1a88ccd0cc7110c75445a9806610742ec84ef18c618bc6c083510cc6107a1e3c5970b5616a41e34663825604dc33144a1972e12845d2466785a20a6a329c2131d8918ce15b866288f32cec594403388aa1074600856d08f210745fc813f0ca6118422d843f1a6a2ec45bc8bbf058a00ca318c6330c61009e06880268cc7348c065465988aa10722d3c0b90b4d19567728b808ca70d541ee46398c722e02319c1570c65182658686088c93054c0af8b108c8f09b4148464391b60ee44724639996e2d140aa8b0a8b7b16f45b9463382c62c4a318cb1702ba2dc2316c853100a0b5c3fb462b9c6a2a7210fc4fd0a1e087a314c20f042a1452280c5011a0113ee27d8efc8c132d2c0b28b188bf315b46f5884c8a73056458a44978a72125a0d6c195035917de08c8c6a8b4f169c60d8d788be3146c28f887e8bdf118406440cb8bca032a2f3c113191206022edc1750801172e06285ca8367011403d418f831e06ca0c8c5df0321172e05b8b388b4f04640c04005807e00120dac657036916762d3859d053d126609a8e4e85730ae424c45c389fa14341c9439b87362004329807e81330304319863f0c96192472483af01311706470892705ce22b22dec163160516362f384008b0f2cd41cd8ba4836f08140db4585880a1aec7a245298a5207ac304835f0aaa161435986c10e0a1be42c48d0e8b0b16342c38c208b0716cc37f425588320952155c15105560092143c287180d15de1f08cc91e890de628e86a50d560de465685708ae7000c24385e91ad10eae1d58c0a8acb04cc06b81cc834f06540d3454d86821ada18ec39b1002194c18e454981a60d3c728452b826a107a0fcc1f91e5514262b48e0284ab106c12a8c2a89c311644d544b3877214aa246c043008a0a6a1b2c3650d810b4602281db00f5095e3558c470c6e10b209fc5bf027e3272105c20b091a222209fcc830b7e187427d8c0305a2079409f84e10bb612cc284413f9906095c168813f0a6f01cc03c8268806700cc4a483b31281126e48e888f05a625aa04bc20b012d04fe60182d10b7e34842ef82b7193a333424d8043027d148e09e8c388a130adc24d40119c8a00440a844ef80f201d420f413f853604fc0ed84e089a7061c0c4840c885b0d7428e83b909a610b2275c2df10ed124677d84eb09ee247213cc1611635051613c81450595066e2da869b0d3a12442f9819b054e0a3a24dc49b05dd13ae62284eb09ee0b7c41444eb89ee223a274c07719f1139e0f081e7042d13966768f4e88ff11fc65144d1880a013425e84d084230e84231408981a608440448e6c89a711b40aa8eca89a303142fa85f1045a33c2266c4f309de1baa25bc0e102810c9e66b8326895f09b414744a385ce34e224cc2ef03ba0a3a193cbb1064e12642df8c2308ca109c220449b8b7e1c04300823d05e112663898d3312c227f41938db1123212bc4e781d912ce0b5441243278e2634bc3898d33064e1c1c31486390c5618b42c284e90aa6309424c43278e26258438384a3095e18e4315862d0b0a13a42a98c25064e126c4de86cd141512be3898d2e864f235c460832711a5128e389862d0e261c1c27484a31a5218aa251c7130c5227ea24dc553099a31941938b991e45126650d8a0d11b21b344e041a383462f520eac1d51d8d124e5f28e4888ff04241de447d8312061c03d424b84963a9a1b2c60d1e1d0c061b2830088f714dc012402b805200b4017802b16a22c141c78b4e86f700a4017837a8617128c6208caa858317042698f1f06160ef420d82c088ef17ec17b437b87720dea160c2c10c09003e007898881c7003c071444f801e285a206c00f09d50fce00783f287d3003c6894309801e0c221f3c00f1ab90c960078324879f003c1e74311801e0c421ebc00f197d) (ReplayFast.packedGroup 6 0x9dc60189f4858f113409f82d505b20b9c70a82c70aea04f41018ede858f0b9c4d284b1134509d661b844d058e234413a8567117e231c462835b19a50b1e13a81ef058e0b541ca851d05b20b543078c03113226c44e9847f13e90e5632088fe858f0b5416c84ff0a3a0b6416a8c0305ce15d409e835d058e0e5424089c88aeb244c784888489ff0b9c0c58591027a0e5427f88f28acf22f429188ba84f309e45a3453f965205945b2451785aa0b644334343827a0b9c2a982d50686249226fc2e7096304f41ca44198b9a17544b840b181620f662298128816302c42ac80b102520e441ec436f89be0dbc62743d988320f644b4447f890212c21ecc419025211341ec818b05aa13fc49f43d9816204a423f813d04c60f644db88d3141a0d7c17382030b9a19d21eccf2307b2145a23fc1290c82141a20cc12901620b740c5853e84c7062c23f82b71946106c20c82628ac70c644fd43cf856a0f3a29fc2e505c60bcc27f826110ad14de2e68d38816304a422a80b087b30f641e1451785aa062c27f890c816304a4058844d0a2e283c16e89748a2f274428b82dd12dd145e28d82dd12da31244aa40b1816204a2283c2d5125902c60588a050162141c4b4451585aa24ea283c0b1135e32ac3868c47078611e622689dc816311e428382dd12ca11344a98cab0e1a311c31a8f450162309a283c2dd12d5140616e88de89d30b8c16e88dc89070b8c16e88e288f3062c6004129903a01b6094806d09ee04a423089c7025201b423c85e50ace116c1838d270a8227544af88c907c204fc4f385d103de183448a8e9f134e278c2db826b06be120a23ccc63025101b623c89e70252116c4e389e91d3e27542d9806d08c2269a23cc479025213660a381751a691356064817702e216f210ec5a30c0104a640e812913d5054629981f517fa2fc41308151043912c61af85071e890c2e165859b18d904a609484b1061634144e389d51192154c62c8c38899f154c7ac44b18252311444382df12290dbe0808d3e82a311146fd8f0d02a10a9673c82a486172f4409442e98b763392094c12912bd01ae28e806a825311e40948db105aa24520cac55b18da389c1b68d5b032a0dba094c479027e279c4e389eb13ca04a446482e905b2221a174cd190ac6269c18589e2825304fc4f589e705ce371c38886d705aa2454157826d02520ba470585e905363b544f144ab8a96148a1e1c13d07850c2e25e830a88ff177c15b86010c0a12342cd84d909a611fa249c5570bd2133c74983490d7111e64af82dd13d110d62668c3884f3059413c443382ea051a1d2c2bf05e10e5e18c8576871b12340894195832a0c321b6c2611e350c3e00083030b850c264958405123d0a2e145898c859f259c202895a8557244420289188547135c26a807a84e709cc6d7429389f63a12145c4051329054657e800682530abc1484007800e04a409f8f0519a2279c4f589e51d3e27842da84c30a8a3c4c4618711054e1a946c682ec8253001c0a8812908420602108c2af04da382c14841518252001c0ba81810d22051c4f3821102a20abc2578dbf05da0a6c0ee8ef0842320ec41e882b09f220d20a8c15105c60b9443041818302084417282dd10dd084644e82d912fd04a600384ff188a04a20d0c2af034212ba107c2af1e0612ba0c0c83b0ffe1f720a8c89d10760b7c49841478bbe39da094c9e91d3a257a072c825019b101440c40859e76276a037cd471111001e2e382f300de118c0428007042203641788129185a073432a82991d9e1924410408580de118c003817b074e171a003c1750b8e01bc066808508c605dc108839905e236ec1798c130662084c003408588c6039404281511b4e0dac0a38181061237846748292830303946ab8d6319d23d1a0a3c3a51a5a302c35e40cd80de118c0bb8399019a0dd40a38edb08f1051e0378463019a171c69683a505e6083c57f82a2819b171c03780cd08c60e640bb821117862db45dd83f10925033635e85c6816f0fc4088400797022f0c59e8b6d1776048405b818107e2001c336406f828e01bc06685c706da10d42cc8bdc80df01bc2e341f3900e1fe416987e28333200c42782db0fc101be0cc8147019a18541b684350b32168414586551c8601dc03784e907b60e940f986308517051c0cc82cf0a0107ce1c6809e8333171c0a380cd06da10d42d082f108b20f4c29f81f305e60f4c06c82511b96301414580c90ad605ec14c84b0828f171c0a380cd1d6a11641e941478b8e0bc406681471a5a084c0cc8bd91b760bcc29b86a284272e040b18b288333051c06682f1056e0abc3f28d2d06da0eb431686d11e26151438886a508b236ec17983d307b609241a785750a2e0e5a0a3cc45028d052e5c0816116c9051e17882b7019a0db430a8dbb05e610cc60282510296051c22c83d31b92372c29f834f072e0aac10782130ca609cc28a8199061e16bc255856a8ddb218c40146eb8b2639f2371c86310e20b7c47346dd8a36147c3f1436d86ce0db41e946d9901223b416e893e8da324dc3fa884f05ae200a35ec0d31ac51aee0398f428d5f06f414d45a7919a101446240cd8d2203321e6c2af05d103362e380cd07920f3435740cd98960332280c62f104d033622c86790d76140470580f9003603340bd45018d763c1432a88270b4e140431745a79d32)) (q (ReplayFast.packedGroup 6 0x11940b98a02824f21ec275406780ce14cc2ad81270c22389c1308c6d030617141b68f111ab602240f08030824f049c033855b012a0f641308d190276129c32284b5029211640ae81ef03fe054449688eb09be22ca0a8c5d509f216cc0a88195094622ba0f7c5d503de16dc02686f30de2311c5e6862709e60b8c367837883df07bc2dd8ce505aa25e20a4c44f18a104ee68c82610ab60f642328459027605240aec15d040505260a481ff032a0b744968343116505262ea860b029216dc171837906fa0f842a984cd04d622da0a4c1ef029216ec2a98ce511a904ee5f88693027506562ea88eb114e16cc2a9862702a3101438787130d3a18dc0a8412780ce0f64232812704c2329478c81950881049e0938067012a0f64232813b0db1054602684b51d260eb4234413b8ab6185c0fa8c5102a234ac12283f880cf0f0c0338363012a0f6422c825f093a04ec62282a90407247c47088ad0b8204f4101832685530b544ad413b86c612741cc8c450276067c49483c511cd067e16a89648277151409d89130a46237a09dcf4f0e1e1a7435a85450baa0b3420285b7009a17d426484bd05520b1c1f0868b19a613d409d8361033d0b1e16a895c810b02144ed8da513ad097e22c83c300ce0dd404a83d9073231141e783a5058e248c49285cd04be06a2163c2c70b6e17340d48394879f1b442a28f4f0e1a311c1e783e507ea13e429188ea87eb238c16e837887cb23a40f78a0112550f3e7a787130c6e1c3c34e86b50a8a1754171837903de0f84345852319a635442028f310b6e13d41fb83f502761e1c1b0833508d617d408a84d1033d0f0e62283b1923a0b544b54173880a03de20e8ed080cf02541ec806708b203dc68c83b102e60e961d2892082e70f0c16a8923123e23cc0b98f12878710644b6894502e631821d8c3b107860b5449483c589be22c21e1c9771296133c45a43b188ca15147a787130c6e0ec41e184051e623d4c321852311e90f0e474852312550ec67a7870f0d3a1ad42a28149080a16dc0268f53096a12f416a894712c6354418b8ece82930b544bc8f59129903de23280f70a7a11047418cf281ef11942228bf10292061c78680f70a7d0e9616a896e859b0b544b342c792e20b5c50641ff91d20b7449d41ef8a2a2612033c09507b2311422c80670297249c16a897480cf052c49e892f1272019c47f414b85aa25f44c1895100ce261a04ac095029614c42538ca519520f1413384d30749052e09f814b03de04fc62281ff059a24920ffc13f188a0576171839482971164163814b07b204fc67e813f014604fc1d8846508860f0c345813902ba056c7598c3b0caa07fc58543c384ee24b21d8c13f05c6277462c868a84270b7c446414b827e029662280a38146140448d40a385aa0b8c4b44095827e0f6422c8465088a02540528d3b0146052a052cb29042605740b58b78812b02542ad853306da0f1426d82b701490df61bc8f590a46253a0f7c3cf03dd0d7612b851711d5095e16f82d505c621d204ac13f012905ce388870d04ae1c4a04ac459058e0f641ae837d0da205cc68c809482e705cc48f892511e61704619417382e60e5616a897282e705cc38286fd0e0e1aac62b8637072a28042168944872b0b5c4b6437d86ba116416386d11e9e1c34623863506fa13940b9858909060b7438588da86fb3d3c3868c470a8a0de42918715129d0de6283897a86bb11641638c4506f233f41ec8095879e17c42a28a07112226741ae809509660ee41be858b07c90de66228459058e33f42a28379072a24b47ac88fc872b151413b8f5905ca21621bccf4f0e1a311c1718d5313ba1c2c4cb436f85ba1a7a166c2dd11c10b1e163813f07620de2163c13f188a1b62052c48d08fa0bc2051c0a31e920292143c0230659097e2d985bb1245094e094845300ab04a422a81e70252097c163839504a63414143805514410a1e50789c3050e288c2e8835f07c20b3409c842f0d821afc36b86b51e5a0dbc50f4253872a079c682825f03ce0e5409483c300ab109c1e5844700aa062c79082531e4a0d1c66381770c710f0e16389d104be0b1c0f383c307290dbe138836e878727e44de85451d9230e21cac2c7140a0b1c1ca89d083ff07fc729439584be0b1c791840b135e0b1e0f382c71a0a0b1c09483951e420ec21cac25f058e0e541e189f9079f0b8c172885c87870b1c1ca82e505c6216a1cacf2102510b1e094864103ce0b1c1ca43b187620b9443443b185c2223a1cac2e305ca311443442c784be079c09482c71346311417188ad0a522172163c9f909f20b1c13189ac858f311467285bb058e242212fc12908f204a432081e704be04a2143c4330599097e2268c4504ed05265f88cf305e60bc40a4828704be028413c4379927e0b7c45242c785ca0b8c28d88691892216a13bc2e505c6217a0f7c92505be22420f3c3d9016304a422a80b112d602c409481e712b627e44a941e7889a2572058c12908aa02c4094864103de09dc16a89170ece14bc7948f2518be079c1e7427784ee0b5448e427783de113409f82771e420b1c16a8910858f0b1c1e186c305b21c4c789888a858f2214169891284ef11344d1854505aa148c482427587620de20f7c27503de232c6d882d5115507be22682c71362274c4ef83c30d8607bc61b899883df26c42aa81ef0c1e) (ReplayFast.packedGroup 6 0x19c02a843b02023c644ad82d3110501562f68465083a0f4c5de86831a620a2c2a8848f06b61c4435282751d762722003c055001604fc003891880ab01a42ac8055010a0256232806708c5021602a8007012a02bc04283af11e10216034845b001604fc02a8465083a1014003809500ce021433c80ff01de09846018d5b123a090414b820909aa2e6c4548229175103be232867901fe04fc20e8e9917862d8c593843102b22dda042c13f08ca10745de40698ba201542028007012a01a4631845b010a0ecc4948397126502162c2891280d30154003809500d20ecc48b40699e621b1c5e6848f1239001e005800700d213dc09f82cc80d3002c0038c6300aa02542ac84f7033e16dc20286c505aa258a003c00b027e025402a80ef000e01a44fe8a030baa318438689db188e3d12034c06909220ec2034c5d1027e1194247870f0e1a1a746238f4513b2300c0424007801604fc02a80ef012a001c4fe8a03027e01a44ca843b1e32040444582d312cd001e005813f00aa119420e80ef012a019c003849101ee10ec78c849a81ef101423283d301ee2ef2034c5d518c21c4435286ad0c160ecc2a3835b00d209d4112838113e103de1d9866e800f0154202800b027e119420e80ef012a03dc29d843b01fa389c30d811b000e164c2cd8c8c81fb10ec07e8101829a188a07ec1f910c6259207bc405041207e44c940ef80160154232806701de0c2c0a6846281df0154232806701de118a044c557090e14bc30882611d0a300c6ad81f1011200c2077c00b027e015404a80af01de0b5416740ef827e0b544b3896b0412250a057c00b027e0154232841d01710256005809509ee02ba04ac06700aa119404a842708c5025604a80af80ce02bc48040b988760d9c05c8c751e3216645f1840f0b8e34b476d40b99bc203f41f68be2815f019c16a8952812b019c5e889a480ab002c033812903ce0154226890109221544205891280ab079c0058055012a0d7c3748490812b04a40f3844d188a0b7c442405583ce019c62282df1101002e00589110016015448d406f8766161202ac00b012a019c02a806f015e02e47a286c10d7e1b0c35686a50d6a1c1c07b81010ab227f4077893282030d7c2a383b30b0a0e7418c893481ef0f8430980f71266175c18c82bb07f606c415b810081ef17640198569184e12d42d885fc8173116c48940af8abe17842148dbd194e116c05789171e8a1b0424383b300d60b742c2815111f623a46d38145075502be49583090b0624a2037c06700aa002c04a846508b601bc484861302e6242a037c055015e241c03784d909d101be037890a815f157c2f08dbd194e116c4858909120a17442d984050a360f84613816d0e0612d435a8cdd1a29002e0a4809500ce02bc1718055001604ec05c8f450d821afc35686b501ee178465389371e8a315c36383b31e620b544c2413b80160154309845b13ba0d7c7a286c10d5a24dc6de854118c60ecc2b1839c8017015426c80b91e8a1b0435f86ad0d6a1a7400580f781ee156450c80ef13f903de1af8547076616141ce83191435002e2f08ca701ee27f42db8d510016013207bc6a50d5a0d7c2a383b30b0a0e7418b8d15096a3cf428f8c45114502e622d89dc812b02e448880b9123602e40338055012a240407b8cab0e1a18d40aa850119d62ff40a681fd05ca05146d0814f11121cf42cd847a81ef02e448e409580ce015405c809501ee05fc65587110e261aac31b815d11f616cc27282e505ba23e442c813b11b505fe47f893d0b6610f207bc90f0ebe1d8c477890b0baa340c2d984050e06338c234846b0d3a0eec1db817f009a17d40e9863c812b015404a891d19561c4438687130d5618d431b8ceb02ba23dc7388055012a247465587110d561c3431a87130c6e0574352846507a6055407b82dd11b50576293815c81ef2ff40a680870dbe30942d88cfd1b4205142d180f6812b13a402a88ef08ca3114043809510b505765fa816317e50406080829a82130ebc3548bec8173042405140699e9e1c4c31b87110d4a1ab4355855106f636441408069073e31745eb8bed067e00fc0e880b9080e0932057c067015d055623284628213019c084414985c62742084c05508ca0424231413b83ea3bfc5f88f0d1a5504265fe82e3042503de2a883b30be23cac2b8846d080612d40be8603198e0552057c2e3135d02562248c1e80df1014262406788c2019c037891105be220a037c067012a0f64232813b01ee184422c806f1e0a31b42c985970b36110474584a7194a32a4132826719ce3b5c084837280df0f6422c806f0baa05241f0891919b61014363846b08d2055c1d6868b18721b4c37187750aa61afc6d3814511621ad41b580af0a110526489806f85be01bc30884651e0a31b46018597083a11046b78e8b094e329465481ad04ca099c5c98ce704fe0a1476b8baf16c604bc1b9406f85be01bc44585d507c2336c37886c70c1610142db814880df225c44a8405180601ba07bc3d902761754033809508b203dc0a8840502ba0d7449683e119b61b1c23581570d1630e467e8553039e22ca0aec4f904ed054649d82e510c9052623585f502ae09f421a40f7812a019c09d814907b2101422c846501ed052622c82df112e0ba4451413b80ce04ec248814910f623b20a4c491024d04ee1ec809508b2))) (q (q (ReplayFast.packedGroup 6 0x4de10f812d800212145808a3d04162ada093ca67050a2ada092c0270bf626a425d82b100020c0c2428123943a2102090c6db08ee040206fc00115422bd455b8a67151a2b740e581b501bd029628784fd0436000418184850149046e08d8bd30079026e0208001005e1044009863b0136195c5138d79145502fe0208a93017e28b2009c0130001047654781c31521015e55b80571589042655d8108821f043c4da8a9a823700fc01c8a468233000419d833d15d904362cf85a5008a2f4c14c83c681c7387c08e4027804e001c15e859f0b2e038c2ff82a109a5038e080859f0b5612142438597024617fa013c1010236038c08d8027020204340898e3b0231046e013805901fa3a3c54e816114c5038e71d80f8804f001c0c8811b021a0004181850d09fa009c1c9828d0892038c3154027820204c41ac85fb0b3e14142d5848509fa121c2cb812101b6009c2bf8123851e078434341219a7a040208dc1010bf614142d5848509fa121c00384e7042e1a1c377857e82332a2454e411398fa389c62d410f8246048454a410d827e0404209846504a5042654d811714d504062cf8597190d03fe55e81c3155903f67008a7d02b6295207cce3506fd03be232845103cd038e2cf85971c763ac430040db8032018407c40b9982a12bc14d85e91dc102c610782af0a5a000c10784af1cfe0a6c2f481a2815f279c3e084b90f85029650e82071111024609280e300860004181850d0a1e13f412e80a507260f8c0bc8090814b0f240bc83e31ce9027628284fd013a15ea051c06500c60ed204ec9ff0afd02562f28c14810b099c2858503077a0a8c2bc834f092901ae28881d7046a065c2b981be80d3141427682611bbe3c6a033c0d504d101666f88a2d02ca2952015c2a5053d009614d8dbf037d006e00e8017003607dc1f4402187160f4a00fc38b1ba1004e199833d15c9002e2e68d950be9001e02a8013000e05ac0058c070171002e74882f2800f001c0ec8055004a04dc00f8013000e1174228845708be00840be82eb0146300c6da800b012a31b2012c00703b20084003845100aa0bac0be801f0026117422b845f0566028c6018db5004a002e0db86e300ce218442f88690016216a012cc6d015e16640784021803e04042de401f8026001c02a8025019e394c00b801f0042105415f4021804201540038451004a004c69d801f0266308c2d480cf05d6198c22b845d08be12840be802a803f015415b801300aa009472980cf000e1284175801f1a7605bc0be845d0042308c29d85930b3218842008c5b01fa004c003845d08a2115c22f802b80ce01a2010c00708a200840774025800e043c00985be8043004c1a3805517f6331c00d8e5302f5004e00982b700a9004e012817702d6001c228845700aa17ac0ec82b3056a008401580590a7a34941bb85990b3608c41798e810026314c1df8e79064633542ed405980aa001c2288025180e05ac015845708863b6a015c00708ae00940ec802100aa0ad4159817702d6301c228845f1d82006406d806b014a184429e8e271e320ddc7478441070a0e3c179802b0c520efc042833102ee05d40b58055180e001c22e845108ae117c1f7809d0b9604640b08b5d16822cb45af8b6105f6016411b409d80d22dec1428b4c80d7006415985eb18ee1b9c2ab8f1d1d0a034c351402581fe0154003845105d60acc6e9802501de00c66018030804b001c02a80ff08a20bac0c48dd3021a0acc0b88457016203bc2208d25180602741c785990b3608c462982970ce212b4607806b004903fe003810f08ba05ec08080ff05e504066e9805481ff094406485bc81fb16042bf834d0aae0caa07bc5eb022502161288085077d03be6cf80b08173126458d81651699015602a800708a230a42cd80b880ab001c0878c290b3616746eb85eb08a2115c178816b00aa110c05840b998460f9c5ee40b196ca056c5bc40a181422e9a057c0470312061c1d1847d06921602050cba5166a2e8c1cd8b74812b198c2d440898a06326a043c4a910a1021619083230ad501ce1ae825706dd01b620b841500f501ae192830080d324544808917076611b43638bcd00d2002c48e4069925e3c4c495406785be0b54371812710d621b4005886e80ab04b4662400b876611b436486c7188e18ca003c00b00aa001c0368c3700ce02c4622852f0c3a166c7a5818b05e63acc1338278800f01542ac808508ca019c231800b027e119402a841d00d202e40034069829a0c2a003c00700ce268c003800b027e01a449382ab041223ca034c0070016015409f806b1a4a0224601824100e60eb4034848f0e221c4c31b846905160b3c2d38f37139101ce6ad82610b020a4c18681e1003a138c03980a080d7021c24787110e261aac31b806b075a11a41458bed1add01ae03583af05aa2512043c99f0d060424449406b891e1c442a88465083a2ef4579828b1ade07b41674055800e002c09f89cd139e0154036818b0016019c0588eb3186e31140438491180604fc00382790d762f2c138860917de12f42618f130b2626cc4cd8a0900d61c4202ac00b000e015427b82a91221015602a809480d312440a5405580d20154042c007001604fc4e74069889a01b202ac5ed000e019c02a82ab120624840fc845b124d015622d800700ce268c00380550766273202ac0070016) (ReplayFast.packedGroup 6 0x1061578006807b014c01e401b808207ca00ac05f002a10e400d881a81173bd40f3405f88aa006c414845308a2017a00dc0ef002a362c00340018002006a03bc0011d5901b6000808c80d30004085405780020fe2024c0010d29005623980150092015c21b881a80af115402b40618ab2208a02bc049104e012402b8829104a13e4228881880af015c024801510521ff403488230a620b041e58db3103e1fa441084810a420b9c2a985d318621c4419c806080d3146c624806188a6203a02bc04900c22154229845100ad0186024805c80bf203c4fc881880bb3bec62287ef05c21f6a02dcefb000d016617d831e80af20cc4fc881680a70b74172887280931194228825280831a6c3ec82d70fad00f64c282d9114500ae2e68830804f0abc32340198b36087200bc2151d55004e24680f6802300e404c400f89ea13c4266400195fa0004007816b08422b7c3bf82c51519003e000806100ca003c00984250032389c000805f002e027c0088026803300ac000801700323814008402b8002003c24284870e6e1ccc394872b004e16cc67585cf0972100c66540118002018402f806300ca143c2d580f905920042013cc8b001e028c0238043090a121c39287330e521cac25c8810802310c400840198026003c00080a300ca016c00c8e1700b20bca00cc00f0146011c0218485090e322c6ed87b7015e2042009c00f0002028c023804500ca1214245847108e619ac00984bb02762c0465d80271ba9004e645800f0146011c0218485090e1eec3e587d1179e2042004cc6d09b90006009800102de0122000c4fd0b2e18740048013007a003c02b801918f600ac000805d0e6a003c63d805d090a122c65d800f0b1e2bec4fe80911bad0006004802b007a004c02b8df900d237e40078001060612142c7826102450026015803d00a61964009811b001e015c00c8c7b000200bc2d584850916001c13d8041051e043c65d873501f22e4412887ad00da05d4004863c8083015c6fc803d00560104034cc5b0259010602b8df9043e3734020403d8056016c27e85970c3a015c01e804080af13f42cb861d00d2004c01585ab00ee015c14886ef1aee04b202bc01300320164034807700a600ac02b80e3089239641ba810d158a04dc39a82011542026c0e38b0080af036402b40778032044a034c01300b200ac02d40598b561214245800700b232ec14a405d801e0004181848515f62874421405786aa0c42015c013001e167c2d58485090e137401582eb04860a72015c487090a004c00784fd0b2e18740458a1509ba006428785ab1bb600ac01e8c5504c20602015ce5901fa2072009c6f500ae004c01580070b3e05bc73f40578026003c242848709ba027402e403d8032373401e405592c61f7c16d884a807b0c3c1f1401380260064007803d1b3e107201ec50f09fa00f401582f71bf2086402a8c5b0149015628784fd043214142bd84bb1bb6284c172889a807b003c242848709ba027417b40138dea004c1798019001e141427e803d0cd235ac02a857d08ba05ac00f812080ab003c282850f0b56121427e8487076a390427381e103b6381c02a82191c12115c22e87f90fae1f9c3f685290fe100f6179800f090a121c26e816b14ce2a340ad802b801e141427e857b1bd9004e27e85050056006427e85970c3a39640078505090a121c26e857f00a6044c0908012805715ec0154013817e003c243848509ba038c28284fd0afe17740f081c105ea15b4000802f002600f45688207049d00662398471003100ae0078ec3001e121424389ed0201006637a818b0031009e550816314790066013802b1c16375c0158dcd001e141427e80190af237b4020caa102ae2a3200cc02b1b9a0064068812f1ba609ec242848b19760424004850f0232003c24384dd18ce080437080568033143c2d58c55001e141424284fd090e15fc00c84dd1bf212ec10c80ef033100ae232802b0b5603ac07e80e30232003c242848b01f632ec14a805b13e60d3408d80df001e27cc03b81e50532010202dc00f0a0a13f4053404181a212142458cbb001e141427e848709ba0e8c2b6806902360d1c774837500b6010454c80bb1481016e02d811d030a19b435883c101fd016e000802f00b6324434c83c1153103ee0078505090a13f4243857f09ba12ec411402b81f60bcc74885ab0916167c2438251005504060078485090e27ba07dc0fd001e141427e80a7001e121c24284dd0b3e16ac27e848b18be00aa013c30f002900660078505090a13f4243857f09ba15ba00ac44d088d003e00782a1001e018400c8027057a37a438e80fb024d003e0078125020204d4098859f0b2e00541774131801e049406b813106aa0afa098c00f0266049406b81cd19410496080800f0b3e165c0928131047a17fa098c101024a167c28285ab09fa165c2ff857f0d1231c2092c00f05d60492090c59f0b4a05c40b783c680db01b40e981c7157101b656d81c51585003e15b82a10242167c2cb82b70bfe04041ac86a700da003c57e406d8b560a4414781310f61003e090859f0b2e0adc2ff81e501161a9c27e8101004e0004181850d090e12246ac81451b720e4c007806d1dee046c2768e9101bd05160a2859709fa187422441458242167c2cb82b70bfe04041ac86a708360ef209dc001060612142438a1d0bdd)) (q (ReplayFast.packedGroup 6 0x40c197865f0ca20082008c00d044600140b78b6b02d62dd40708171166a00445d4811707e22e941a48ba7018e352a008c171001a348c00283ef02d62dd459a808102de2dac070803906aa0d2c5d38ba50a262004231864f0c9a109c32e866502820da400f400d82e22cd40b58b75000200345d48029037e127c016835506a20d2c008402d800a0fbc01c852a805300345d4800507de05bc5b5816b16ea03840b88b35007600e4011818d03262e2401681bb1dee2e94295808106aa0d445d38ba310020bec65c4011974a2e9c5d182fb063900360b58b7502de2dac0708117044200141f7816f16d60fc45d2800d175a045c0b58b7501c205c459a800100722b4c3288021181a2e8c0088349174e031c0278d3703a62e245cf819306e2040c231865b084e199402084b68023038400881bf06e2040c32d86650652118c17f84270ae6001c25b4021966a0e641d08d4d018e2e9a008c02303760cb2006c34d010e12a41434005800205ac5ba816f16d603840088ba9006a197c3288171166a00145d38801174a011c0638ba1010237045cb8e390446003423e834d06462eb40ea8d37171100360b58b7502de2dac0708011175200d432d8005174e15340b88b350cbe194404080c701560ebc1d9839910022e94339811700ae2e8c027800d069a2eb42c081d3105e007e0208b9e801b2e8c5d4832905f200da002cba102e22cd400f800d008a0012006c00d000211f2006c01f02de2dac0b58b7501c200445d480350cbe1a8432d866502e22cd40408ba10076000401c833106ae0d3c1a48ba3174a00bc17d807f00b200341cc849f083e06340af8463084e0b140a1401f82de2dac0b58b7501c200445d480350cbe1a843288171166a020401d80010072117400f806506620d5c1a7834917462e9401782fb00b2003424f841f031a06fc078822307ae02a40fd8b2107d600845d5401f88ae035c0b78b6b02d62dd407080111752045c5d08171166a00040c3847d03662e5c11f822f0ea21c6409e81aa802305ac5ba8ba102e22cd40008135003e004406b807b03662e5c11f822f0e9e0764162877e802305ac0b8801f00020044023847c802305c45d380c702de2dac0b58b7501c22cd401c8ad3174a028404e83350022044432f8b5706d203a45cf401f86aa0d441a580a0802319443508e49100201fc5908ba7003e2e8a002cb97047e08bc3a7400180022dd40b580a2800300145be816f16d60384014816f16d6010c08a83ef020a198433d8001054e070403a807100f205c41fe8b351742004466081e105a22e245cb822f031d00a60028b7d02de2dac070807500e2010c15381c100f200a40088667198100a60028b7d02de2dac07080390086070403c8d6b0bda00465b5811505590016021817d054e0bda000c079174a01f404f8b7500222df4021816f16d60384031865f0ca200145908bab00722b4c0418001166a20045d34005813e2dd40148043174a00445be816f16d60384031865f022a01f403880790072001406080b507aa0e9c59a4005807e07040388079007200146348bad066e0ccc19a8ba917462e9c18a84d707b9018e0b7836916d5004604f8ba5007e010c0e0811f01362c843038029017a00445d3833518d5004603c806300e201d40e08043174a01f404f8b7501362c843038011166a00e47464011817a00a408f803900222e9c1ea80a5073239945d64011866a0042052c03f00720f541ee8399081a3534327863f06a60ccc5d48edd1745026e5d580a500f200e4569800108ae2e9c09484670135029603e80390881027e052807d174a01c46b1809f02d62df204fcb2116d600e405e809f00862dac08a81c1020e179c33080070d1a3982052c16f0147010c1538c8116f901f603e8baa813f0fbc1f8809b89de2ea203ecba5007e010c0e0807d164200a404d8b7d02de2dac08a809f174e030419a8c6902d6197c5ba80e106d1027e021809b16fa05bc5b58375174a0e1c5d1833305f605ac5ba80e106d2196c3398304813701f4590802906ea2e9401f8043038201d408f80bd01362e9c1c38ba3066607245ba8d6516ae04ac2fb409b974a00fc19a81c91afa2dd4325809b1c9205dc59a409b82ee161a03ec375174a010c1c5838f174e2e8c03e809b16f901f65d2804302de2dac08a807d02e2031a04ec1710b0d026e08f80c500fb0704141401f807215246b9855b003d010e1598b9e80732eac01c8b6b0086005201ccbab007211cc5d3403980722eac06d8014807300e45d48471175500e65ab803916fa03145d58465068201f45ba8177002a2cd40238ba50b0e02da03ecb5701ba03140a980f480af0ea46068b35018e0e646a6401f95a6034c1c480568003381462d8685003e14cc000403988ea2eaa008c07d007202f40148011192101ce21f8bbe803701cc00d40998132245413682af185204a204cc27b000e2072048c307000d01be6228491186e300c210813917b607a430f843917b21fa42a988191016207c6cc881b0da612041b2406198c6117c030806f08c2204a037c0610ab2211c09f8849012220dc416806f08aa20e2048c399108e00cc416844b10720ecc202808f177a20fc78583d280c304fc41280610ab204fc25e8c0309ba117c019809108aa2072048c0cd1789023609f882480bf10147a940538342009c70582af0171) (q (ReplayFast.packedGroup 6 0x81444484c30d2d004606780430ffa0b4c3ed400f8c2214f4008800f17fe033c03b4017980606bc6e78011001e007472a40138026209a006c0010266013429980170432008400684930ab615740ea87e90192089a009c013188a0abc35940138006000415982af0fde006c00c8bdb0842004c5ec81a702d21fa42ca822b050a2cc200cc2b3055e31145ed8013034e2d6c1428b8e802f13ec78d80351d09004e6038cc701ce0b2a008cf090061002617782f10007000c17580090022001a004c00305d60024008c16f0129002600180610052318c175801b1a46096c0b780ca800705bc1758249030e0024003800300220a6c73f8d9b1b0a0c4c0d885a10bd201ac0ea825904a208e411d8047007a00e401f801312c612f42a186d50dca1c3c0798f4f0a3e146c448401385ba0b64448889f1e9e31042a1401180060bac6d38d0519d2305c13782b9051e019c01b86ca801305bc175804b0dd60a6c0098011180604fc30e8c2318da3494022820f052e005c04986ed04461abc00485f9172a2cfc04b8b2a8027369c5ec8024802305bc025802f05d60a6c0c5881d02fa00440248261009e1adc3688013037e17a414f85ad003218b42e6802310320c8c2c6845708060d440b8816b088611bc5da8b3d16f20e6c5dd402382fa3d3c2028cf480271b4414d86eb0046007413981bb0326004c3168819080a351c24b87f2809f068405c40498096035400d80b104d100460b782eb053606c4124825904a21abc0cc801b0fca012402a86dd0a8a366c6c285d310323d3c008871107721b5c2528543096a211440640498626006a023cc0303ba30441238044805305ac69a40198032166c2d180290bfd01166928c6d00cd00266018008808739ec250403f8cfe21dc16e88a4807300e416e82d9114100e643882e5130100ce3608711187e10aa016cd8b000e1144037402b81220182007cc3706ea00b40158d8f188a001c75a87ef103a04fc2a2882500761ff440785cd0b6e3c4c13583b306be1c44356839d062e07e40078403003e0f7c078402d9052363c003402b801600ac308804900a6001c414402b801630dc30880490a8a04fc22e8053000e00ac00f8c610e221c3c38986810d3a18dc01682a7104a17d42db87ee805b30dc09f845d0c2201240298007003e1fa422c8099188a14f4016829b036200cc375846b02fa0bb4124825b037e17a4604856103d201b45f382328067008c00e838d0b263492016c16f05e1007e0728098801b0db41ab8e84801700344cc800b08be2632005c00d13321154006899908c2262c00f800b0ada02641e983b308b601ca00fc00b001a26641f780330ada04fc230898b08aa02641e983b305162ef2006c03f055e0034108829a801b007c4ca800d1172002c0d881bd1322150c36a870f1e25007e01f800d11720af400f802d1a15007e09f8997003e26442e980430b7616e44788039131d010e4cb81a9001500e609f8997001a22e468281a5008e250a00fc099027e265c00688b90016007c25a84cb131e16e467584e50e0a263435285690d9a262a00fc043001b00344cb801f11e20b5c4a182e1009d007e00689971df601644a1400d801a002c09f89950986300c4c7400d807e09b4006894305ce002c2b68059132e04fc4ca85cd1b8e1c4438786a5049621e4661898f0d1e066a005c993001636c401f400b808a266402d88b900160b9c4a1800d9df600fa005c99300ae2644006805b117201144cc8039132a265c2a785b30f161e3c29b870f0d3a002c130887905b60b844a18efb11e1002e2e7818b16fe08b423280011856030c15382af001617cc0038345003d016e4c98391001900e60068263132500360068039128601644cb40458ab2264a006c997132a16cc04c80571322173c4c9805b1332152c031898d0516011463784b5097212fc260870f0e1a1c4c4c7869d0c6a18dc2d9878b0f1e00342358d0f018a08b443c8c6b1a12001a031cef5007d016e22d843f0bc610741458bc280af015c01f405985ba202a02bc5e90799013e6228878808f0b6c43c4043870622e201fc007101500ee01d804f007e257201dc03b009e257429a89131e320b4c442403b808e27640218db10075011e01d8057110a010c09f804713be276c66189d700a314640284057809e257416c881a80a3130c2e6826d05fa3c4a023c0470087110c027804312b9013e02d881a809b022401a85c8808f156409f89db13b2115404c846108be26944e2808f1806275a022c6190099010e01d82c308ca022c40d403f81da277201dc007103500e60a38c0104e2059c165401f8982324200ac01f002900de00f8084806b007c2b2402f803e11f2016c01f04a900a600f823c804338f400fc01f055e123200fc0070e4500462a28538801b2fdc3134005800e1fda000c2f302de2dac0b5817116ea2cd45d080e1001a2e5c11f822f0002193c32e867706d2388c18d8b9f16ae2e2414480070fd100060b78b6b02e205ac5ba8ba1000a00345cb8011175204d459a822f047e0fbc0408001007238e405480ad0166031c590839907e62e9c5d2835507b6108c18c8e5b07fe1d5a008cb35045e0fbc08b83f11a9e2e94330865f0cf6194471c8051018e06e45d3849f1b850036008800d005a2ea2006c011001a00141f7816f16d605ac5ba80e102e2045c1f88ba5037a) (ReplayFast.packedGroup 4 0x300020174004800500a6001c3fe40098ffa001c3848004800f1fbc16b8000800b18bc000400380820022000c827000600b4232800501160002001c0031df60012001c003000b001c0004003801a003c0348ed90006001409f80991b62000400580111a620824270401180a2017c4e48cc305b2220a007c00d004e382c1578003000a36c4000803b027a0f3414d8d9b0bd206c400785450d1600cc76989ca801f273425589f6801b2fac002813f013236c40018ed900d20b3c0058f5312c90006002800300020022002c005005620a2002c005000e00ac784888e800b00ac24882d912d5000e046813f0006001c6c58966800704fc41282d905aa222c784800480030abc60187ef000609240f1800d0a5e18746e9859b001e004412c82610fd206bc000829918a500062a9881d0b6e00042e682a70c4e1a5c388870f0cfa1a742fa87db103e1024292819d03d6131c5bd8b5516d235ec10640119ba6078c3f785ed083a007c5b18285172609840d7400f801a0054782400d800609243f78c03054e207c2db85cd1046151426183d080070bcc000c0130006300c15787ef000214bc0268c730ffa0b4c00781df001a06ba007c2190fb50006312801300060abc3f785b71806000415382b31046151400b800f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18977 : (runProg 6 (evenMask 217) (s18977,get4 s18977 0) p18977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h42 h46 h64 h78 h79 h91 h96 h106 h111 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18977 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4820 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,(R (R Z5786 u42 42) u106 106),Z1076,Z1076⟩,Z2239,(R Z3101 u128 128)⟩,⟨⟨(R u1 Z186 1),(R (R Z5138 u42 42) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u30 Z1300 30),Z6250,(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u57 (R u53 Z2512 53) 57),Z3540⟩,⟨⟨Z493,(R (R Z5363 u42 42) u106 106),Z493,Z493⟩,⟨Z1706,(R (R Z6710 u64 64) u128 128),Z1706,Z1706⟩,(R u117 Z2740 117),Z3875⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5582,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1950 u46 46),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2910 u128 128),Z4398⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4863 u42 42) u78 78) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u94 94),Z5871,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2291 u106 106),(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z276 u78 78),Z5188,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u91 Z1391 91),(R (R Z6346 u64 64) u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2623,Z3647⟩,⟨⟨(R u4 Z564 4),Z5386,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1796,(R (R Z6828 u64 64) u128 128),Z1796,Z1796⟩,(R u53 Z2758 53),(R (R (R Z4010 u42 42) u78 78) u106 106)⟩,⟨⟨Z895,Z5704,Z895,Z895⟩,⟨(R u111 Z2008 111),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u121 Z2937 121),(R (R Z4554 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4890 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1177 u95 95),Z6042,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R (R Z2396 u78 78) u106 106),Z3355⟩,⟨⟨(R u4 Z347 4),Z5266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1439 96),(R Z6434 u46 46),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2675,Z3738⟩,⟨⟨(R Z621 u15 15),Z5521,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u4 Z1836 4),(R (R Z7052 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2806,(R (R Z4150 u42 42) u106 106)⟩,⟨⟨Z970,Z5750,Z970,Z970⟩,⟨Z2056,(R (R Z7842 u64 64) u128 128),Z2056,Z2056⟩,(R u121 Z2974 121),Z4652⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5081,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1223 96),Z6150,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u111 (R u79 Z2447 79) 111),Z3428⟩,⟨⟨(R u1 Z398 1),Z5331,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1518 30),(R (R Z6626 u64 64) u128 128),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2715,Z3823⟩,⟨⟨(R u30 Z664 30),(R (R Z5545 u42 42) u106 106),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u53 Z1888 53),(R (R Z7162 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2844 117),Z4270⟩,⟨⟨(R u68 Z1012 68),(R (R Z5768 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u57 Z2095 57),(R u121 Z3036 121),(R Z4764 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4825 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1090 30),Z5802,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2259,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z208 65),(R (R Z5151 u42 42) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,(R Z6278 u46 46),Z1328,Z1328⟩,(R u121 (R u117 Z2550 117) 121),Z3582⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z5369,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1744,Z6742,Z1744,Z1744⟩,(R u117 Z2744 117),Z3880⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5586,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1963,(R (R Z7511 u64 64) u128 128),Z1963,Z1963⟩,(R u57 Z2917 57),Z4414⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4867 u42 42) u78 78) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,Z5962,Z1135,Z1135⟩,(R (R Z2316 u46 46) u47 47),(R Z3233 u64 64)⟩,⟨⟨(R Z302 u15 15),Z5196,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1410,Z6374,Z1410,Z1410⟩,Z2649,Z3672⟩,⟨⟨(R u68 Z580 68),Z5393,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1813,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1813,Z1813⟩,(R u53 Z2762 53),(R Z4028 u78 78)⟩,⟨⟨Z913,(R (R Z5712 u42 42) u106 106),Z913,Z913⟩,⟨(R u111 Z2021 111),(R (R Z7681 u64 64) u128 128),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2942 121),(R (R Z4574 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4895 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1182,Z6078,Z1182,Z1182⟩,(R (R Z2400 u78 78) u106 106),Z3375⟩,⟨⟨(R u68 Z361 68),(R (R Z5270 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6470,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,Z2683,Z3759⟩,⟨⟨(R u79 Z639 79),Z5525,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u68 Z1851 68),Z7076,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2810 53),Z4178⟩,⟨⟨(R u4 Z982 4),(R (R Z5755 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2068,(R u121 Z2981 121),Z4678⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5087,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1231,Z6170,Z1231,Z1231⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3470⟩,⟨⟨(R u65 Z422 65),Z5337,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z6646,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,(R u53 Z2721 53),Z3830⟩,⟨⟨(R u79 Z733 79),(R (R Z5549 u42 42) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u117 Z1907 117),(R (R Z7214 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2848 117),Z4278⟩,⟨⟨Z1023,(R (R Z5772 u42 42) u106 106),Z1023,Z1023⟩,(R u121 Z2125 121),(R u121 (R u91 Z3040 91) 121),(R (R (R Z4774 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4853 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5823,Z1108,Z1108⟩,(R Z2268 u42 42),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z225,Z5163,Z225,Z225⟩,⟨(R Z1337 u94 94),Z6298,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2582,Z3596⟩,⟨⟨(R u4 Z548 4),(R (R Z5373 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1762 u106 106),Z6773,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2750 117),Z3884⟩,⟨⟨(R u1 Z817 1),(R (R Z5667 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1971,(R (R Z7556 u64 64) u128 128),Z1971,Z1971⟩,(R u57 Z2929 57),Z4490⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4873 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,Z5978,Z1151,Z1151⟩,(R u111 Z2325 111),Z3319⟩,⟨⟨Z330,Z5204,Z330,Z330⟩,⟨(R u91 Z1424 91),Z6382,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2663,Z3692⟩,⟨⟨(R u68 Z587 68),Z5401,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1818,(R (R Z6958 u64 64) u128 128),Z1818,Z1818⟩,(R u117 Z2782 117),(R Z4039 u78 78)⟩,⟨⟨Z917,(R (R Z5716 u42 42) u106 106),Z917,Z917⟩,⟨Z2033,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z2033,Z2033⟩,Z2946,(R (R Z4583 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4900 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1210 96),(R (R Z6098 u64 64) u128 128),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u111 (R u79 Z2434 79) 111),Z3386⟩,⟨⟨(R u68 Z372 68),(R (R Z5276 u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1499 u95 95),(R (R Z6490 u64 64) u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2699,Z3780⟩,⟨⟨(R Z650 u78 78),Z5531,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1859 68),(R Z7091 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2820 53),Z4224⟩,⟨⟨(R u4 Z989 4),(R (R Z5759 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2076,(R u57 Z3002 57),Z4696⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5111,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6206,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u111 Z2481 111),Z3489⟩,⟨⟨Z436,(R (R Z5353 u42 42) u106 106),Z436,Z436⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z6666,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,(R u53 Z2727 53),Z3858⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5556,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u117 Z1914 117),(R Z7303 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2880 u64 64),Z4294⟩,⟨⟨(R u117 Z1053 117),(R (R Z5776 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2198,(R Z3073 u64 64),(R Z4791 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4859 u42 42) u78 78) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u94 94),Z5864,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2285,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z250,Z5171,Z250,Z250⟩,⟨(R u91 Z1375 91),Z6326,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2609,Z3620⟩,⟨⟨(R u4 Z557 4),(R (R Z5379 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1782,Z6791,Z1782,Z1782⟩,(R u53 Z2754 53),(R Z3984 u78 78)⟩,⟨⟨Z859,(R (R Z5671 u42 42) u106 106),Z859,Z859⟩,⟨Z1977,(R (R (R Z7604 u64 64) u95 95) u128 128),Z1977,Z1977⟩,(R u121 Z2933 121),Z4530⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4884 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1161,Z6010,Z1161,Z1161⟩,Z2377,Z3341⟩,⟨⟨(R u4 Z340 4),(R (R Z5248 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1431 96),Z6406,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2668,Z3729⟩,⟨⟨Z599,Z5414,Z599,Z599⟩,⟨(R u4 Z1828 4),(R (R Z7026 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2786 117),Z4122⟩,⟨⟨(R Z942 u27 27),Z5736,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2044,(R (R Z7822 u64 64) u128 128),Z2044,Z2044⟩,(R u57 Z2951 57),Z4606⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5076,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1217 96),Z6118,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u111 (R u79 Z2442 79) 111),Z3422⟩,⟨⟨(R u68 Z379 68),Z5310,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u30 Z1508 30),Z6514,(R u30 Z1508 30),(R u30 Z1508 30)⟩,Z2709,Z3801⟩,⟨⟨Z657,Z5536,Z657,Z657⟩,⟨(R u68 Z1864 68),(R (R Z7127 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2834 117),Z4238⟩,⟨⟨(R u68 Z1004 68),(R (R Z5764 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2080,(R u121 Z3026 121),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5128 u42 42) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),Z6226,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u111 Z2487 111),Z3503⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5359,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1659,Z6682,Z1659,Z1659⟩,(R u53 Z2736 53),Z3866⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5563,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1945 u46 46),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2906 u128 128),Z4306⟩,⟨⟨(R u117 Z1064 117),(R (R Z5780 u42 42) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2214 u47 47),Z3094,(R Z4797 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4822 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1077,(R (R Z5787 u42 42) u106 106),Z1077,Z1077⟩,Z2242,Z3102⟩,⟨⟨(R u65 Z202 65),(R (R Z5148 u42 42) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,Z6266,Z1302,Z1302⟩,(R u57 (R u53 Z2518 53) 57),Z3546⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5364,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1712,Z6732,Z1712,Z1712⟩,(R u117 Z2741 117),Z3876⟩,⟨⟨(R Z780 u15 15),Z5583,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1954,Z7495,Z1954,Z1954⟩,(R Z2911 u128 128),Z4406⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4864 u42 42) u78 78) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z5872,Z1129,Z1129⟩,Z2293,(R Z3209 u94 94)⟩,⟨⟨(R Z279 u78 78),Z5190,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6350,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,Z2634,Z3649⟩,⟨⟨(R u4 Z566 4),Z5387,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1799,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1799,Z1799⟩,(R u53 Z2759 53),(R (R (R Z4012 u42 42) u78 78) u106 106)⟩,⟨⟨Z899,(R (R Z5708 u42 42) u106 106),Z899,Z899⟩,⟨Z2010,(R (R Z7666 u64 64) u128 128),Z2010,Z2010⟩,(R u121 Z2938 121),(R (R Z4558 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4891 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1179 u95 95),Z6046,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R (R Z2397 u78 78) u106 106),Z3357⟩,⟨⟨(R u4 Z351 4),Z5267,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1447,Z6442,Z1447,Z1447⟩,Z2677,Z3739⟩,⟨⟨(R Z625 u15 15),(R (R Z5522 u42 42) u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u4 Z1837 4),Z7062,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2807 53),Z4154⟩,⟨⟨(R u4 Z973 4),Z5752,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2059,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2059,Z2059⟩,(R u121 Z2976 121),Z4656⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5084,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1224,(R Z6154 u46 46),Z1224,Z1224⟩,(R u111 Z2448 111),Z3430⟩,⟨⟨(R u65 Z415 65),Z5332,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1519 30),Z6630,(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2716,Z3826⟩,⟨⟨(R u30 Z666 30),(R (R Z5546 u42 42) u106 106),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u117 Z1900 117),(R (R Z7166 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2845 117),Z4271⟩,⟨⟨(R u68 Z1013 68),(R (R Z5769 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u57 Z2100 57),(R u121 Z3037 121),(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4839 u42 42) u78 78) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u30 Z1093 30),Z5812,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2261,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z212 65),(R (R Z5154 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1330,Z6286,Z1330,Z1330⟩,(R u121 (R u117 Z2551 117) 121),Z3585⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z5370,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1750,(R Z6744 u46 46),Z1750,Z1750⟩,(R u117 Z2745 117),Z3881⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5653 u42 42) u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1965,(R (R Z7521 u64 64) u128 128),Z1965,Z1965⟩,(R u57 Z2921 57),(R (R Z4473 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4869 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,Z5966,Z1137,Z1137⟩,(R (R Z2318 u46 46) u47 47),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z303 u15 15),(R (R Z5198 u42 42) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6377,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2657,Z3675⟩,⟨⟨(R u68 Z581 68),Z5394,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1814,(R (R Z6883 u64 64) u128 128),Z1814,Z1814⟩,(R u53 Z2763 53),(R Z4032 u78 78)⟩,⟨⟨Z914,(R (R Z5713 u42 42) u106 106),Z914,Z914⟩,⟨Z2026,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2026,Z2026⟩,(R u121 Z2943 121),(R (R Z4578 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4896 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1186,Z6082,Z1186,Z1186⟩,(R u111 Z2430 111),Z3382⟩,⟨⟨(R u68 Z366 68),(R (R Z5273 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6474,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,Z2694,Z3760⟩,⟨⟨(R u79 Z640 79),Z5528,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u68 Z1853 68),Z7080,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2817 53),Z4182⟩,⟨⟨(R u4 Z984 4),(R (R Z5756 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2070,(R Z2998 u106 106),Z4680⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5104,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),Z6174,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3471⟩,⟨⟨(R u65 Z424 65),Z5338,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1649 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2724 53),Z3837⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z5550 u42 42) u106 106),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u117 Z1909 117),(R (R Z7237 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2857,Z4282⟩,⟨⟨(R u53 Z1027 53),(R (R Z5773 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u121 Z2126 121),(R u121 (R u91 Z3041 91) 121),(R Z4785 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4854 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5848,Z1114,Z1114⟩,Z2274,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z228,Z5164,Z228,Z228⟩,⟨Z1338,Z6302,Z1338,Z1338⟩,Z2601,Z3606⟩,⟨⟨(R u4 Z551 4),(R (R Z5374 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1763 u106 106),(R Z6775 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2751 117),Z3885⟩,⟨⟨(R u65 Z840 65),(R (R Z5668 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1973,(R (R Z7560 u64 64) u128 128),Z1973,Z1973⟩,(R u121 Z2930 121),Z4494⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4874 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1152,Z5986,Z1152,Z1152⟩,(R u111 Z2334 111),Z3323⟩,⟨⟨Z334,Z5206,Z334,Z334⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z6386 u46 46),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2665,Z3696⟩,⟨⟨(R u68 Z589 68),Z5408,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1822 4),(R (R Z6970 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2783 117),(R Z4040 u78 78)⟩,⟨⟨(R Z938 u27 27),Z5719,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2038,(R (R Z7807 u64 64) u128 128),Z2038,Z2038⟩,(R u57 Z2947 57),(R (R Z4584 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4901 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1212,Z6106,Z1212,Z1212⟩,(R u111 (R u79 Z2436 79) 111),Z3390⟩,⟨⟨(R u68 Z373 68),Z5283,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1505 30),(R (R Z6492 u64 64) u128 128),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2703,Z3784⟩,⟨⟨Z653,(R (R Z5532 u42 42) u106 106),Z653,Z653⟩,⟨(R u68 Z1860 68),Z7093,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2821 53),Z4230⟩,⟨⟨(R u4 Z990 4),(R (R Z5760 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2077,(R u57 Z3010 57),Z4698⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5112,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6210,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u111 Z2482 111),Z3498⟩,⟨⟨Z461,Z5354,Z461,Z461⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R Z6669 u64 64) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,(R u53 Z2728 53),Z3859⟩,⟨⟨(R u79 Z742 79),Z5557,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u117 Z1917 117),(R (R Z7306 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2881 u64 64),Z4298⟩,⟨⟨(R u117 Z1056 117),(R (R Z5777 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2210 u47 47),(R Z3074 u64 64),(R Z4793 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4860 u42 42) u78 78) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,Z5866,Z1125,Z1125⟩,Z2287,(R Z3205 u128 128)⟩,⟨⟨Z254,Z5174,Z254,Z254⟩,⟨(R (R u91 Z1388 91) u95 95),Z6330,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,Z2610,Z3633⟩,⟨⟨(R u4 Z560 4),(R (R Z5380 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1787,(R (R Z6792 u64 64) u128 128),Z1787,Z1787⟩,(R u53 Z2755 53),(R Z3986 u78 78)⟩,⟨⟨Z864,Z5674,Z864,Z864⟩,⟨Z1984,(R (R Z7626 u64 64) u128 128),Z1984,Z1984⟩,(R u121 Z2934 121),Z4534⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4887 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1162,Z6022,Z1162,Z1162⟩,Z2382,Z3351⟩,⟨⟨(R u4 Z341 4),Z5249,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1432 96),Z6422,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2670,Z3733⟩,⟨⟨Z606,Z5415,Z606,Z606⟩,⟨(R u4 Z1831 4),(R (R Z7030 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2787 117),Z4126⟩,⟨⟨(R u91 Z958 91),Z5745,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2045,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2045,Z2045⟩,(R u57 Z2953 57),Z4608⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5077,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1219 96),Z6126,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u111 (R u79 Z2443 79) 111),Z3424⟩,⟨⟨Z387,Z5328,Z387,Z387⟩,⟨(R u30 Z1509 30),Z6526,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2710,Z3803⟩,⟨⟨(R u30 Z658 30),(R (R Z5542 u42 42) u106 106),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u53 Z1874 53),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2835 117),Z4246⟩,⟨⟨(R u68 Z1006 68),(R (R Z5765 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2081,(R u121 Z3027 121),(R (R (R Z4758 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5130,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1288,(R (R Z6230 u64 64) u128 128),Z1288,Z1288⟩,Z2491,Z3505⟩,⟨⟨(R Z490 u106 106),Z5360,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u1 Z1663 1),(R (R Z6686 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2737 117),Z3868⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5564,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R Z1946 u46 46),(R (R Z7410 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R Z2907 u128 128),Z4310⟩,⟨⟨(R u117 Z1065 117),(R (R Z5781 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R Z2215 u47 47),Z3098,(R Z4798 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4823 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z1087 30),(R (R Z5788 u42 42) u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2248,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z206 65),(R (R Z5149 u42 42) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u30 Z1305 30),Z6270,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u121 (R u117 Z2538 117) 121),Z3550⟩,⟨⟨(R Z515 u15 15),Z5365,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1734 u42 42),Z6734,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 Z2742 117),Z3877⟩,⟨⟨(R Z784 u32 32),Z5584,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1959,(R (R Z7500 u64 64) u128 128),Z1959,Z1959⟩,(R u57 Z2914 57),Z4410⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4865 u42 42) u78 78) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,Z5954,Z1132,Z1132⟩,(R Z2294 u106 106),Z3211⟩,⟨⟨(R Z280 u78 78),Z5192,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R u91 Z1393 91) u95 95),Z6354,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,Z2635,Z3651⟩,⟨⟨(R u68 Z574 68),Z5388,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1805,(R (R Z6873 u64 64) u128 128),Z1805,Z1805⟩,(R u53 Z2760 53),(R Z4016 u78 78)⟩,⟨⟨Z908,(R (R Z5709 u42 42) u106 106),Z908,Z908⟩,⟨(R u111 Z2011 111),(R (R Z7672 u64 64) u128 128),(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u121 Z2939 121),(R (R Z4566 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4892 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1180 u95 95),Z6054,(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R Z2398 u78 78),Z3359⟩,⟨⟨(R u4 Z352 4),(R (R Z5268 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u30 Z1450 30),(R (R Z6446 u64 64) u128 128),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2680,Z3756⟩,⟨⟨(R u79 Z637 79),Z5523,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u4 Z1838 4),(R Z7064 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2808 53),Z4158⟩,⟨⟨(R u4 Z978 4),(R (R Z5753 u42 42) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2062,(R (R Z7848 u64 64) u128 128),Z2062,Z2062⟩,(R u121 Z2977 121),Z4674⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5085,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1226 96),Z6162,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2454,Z3443⟩,⟨⟨(R u65 Z418 65),Z5333,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1520 30),Z6634,(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2717,Z3828⟩,⟨⟨(R u30 Z669 30),(R (R Z5547 u42 42) u106 106),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u117 Z1903 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2846 117),(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5770 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u121 Z2121 121),(R u121 (R u91 Z3038 91) 121),(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4846 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1099,Z5814,Z1099,Z1099⟩,(R Z2264 u42 42),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z218 65),(R (R Z5155 u42 42) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1335 u94 94),(R (R Z6290 u64 64) u128 128),(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2576,Z3586⟩,⟨⟨(R u91 Z535 91),Z5371,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1760 u106 106),Z6746,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2747 117),Z3882⟩,⟨⟨Z811,(R (R Z5663 u42 42) u106 106),Z811,Z811⟩,⟨Z1966,(R Z7533 u95 95),Z1966,Z1966⟩,(R u57 Z2926 57),(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4871 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1143,Z5970,Z1143,Z1143⟩,(R (R Z2319 u46 46) u47 47),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z307 u15 15),Z5199,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6378,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2660,Z3684⟩,⟨⟨(R u68 Z583 68),Z5395,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1815,(R (R Z6900 u64 64) u128 128),Z1815,Z1815⟩,(R u117 Z2780 117),(R Z4034 u78 78)⟩,⟨⟨Z915,(R (R Z5714 u42 42) u106 106),Z915,Z915⟩,⟨Z2030,(R (R Z7687 u64 64) u128 128),Z2030,Z2030⟩,(R u121 Z2944 121),(R (R Z4581 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4898 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1203 u32 32),(R Z6086 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u111 (R u79 Z2431 79) 111),Z3384⟩,⟨⟨(R u68 Z367 68),(R (R Z5274 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6478 u46 46),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,Z2697,Z3762⟩,⟨⟨(R u79 Z641 79),Z5529,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u68 Z1854 68),(R (R Z7081 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2818 53),(R (R Z4214 u42 42) u106 106)⟩,⟨⟨(R u4 Z986 4),(R (R Z5757 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2072,(R u57 Z3000 57),Z4682⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5107,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6178,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3472⟩,⟨⟨(R u65 Z430 65),Z5339,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z6654,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,(R u53 Z2725 53),Z3839⟩,⟨⟨(R u79 Z736 79),Z5551,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u117 Z1911 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2859,Z4286⟩,⟨⟨(R u53 Z1032 53),(R (R Z5774 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u121 Z2128 121),Z3052,(R Z4788 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4855 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,Z5856,Z1118,Z1118⟩,Z2276,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z248,Z5168,Z248,Z248⟩,⟨(R Z1339 u94 94),Z6306,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2607,Z3611⟩,⟨⟨(R u4 Z554 4),(R (R Z5375 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1764 u106 106),Z6787,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2752 117),Z3886⟩,⟨⟨(R u65 Z843 65),(R (R Z5669 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1974,(R (R Z7566 u64 64) u128 128),Z1974,Z1974⟩,(R u121 Z2931 121),Z4506⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4876 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1156,Z6002,Z1156,Z1156⟩,Z2346,Z3331⟩,⟨⟨(R u4 Z335 4),Z5231,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6394,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2666,Z3719⟩,⟨⟨(R u68 Z590 68),Z5409,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1825 4),(R (R Z6981 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2784 117),(R Z4042 u78 78)⟩,⟨⟨Z940,Z5720,Z940,Z940⟩,⟨Z2040,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2040,Z2040⟩,(R u57 Z2948 57),(R (R Z4586 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4903 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 Z1213 96),Z6110,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u111 (R u79 Z2437 79) 111),Z3412⟩,⟨⟨(R u68 Z377 68),Z5289,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1506 30),Z6506,(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2704,Z3787⟩,⟨⟨Z654,Z5533,Z654,Z654⟩,⟨(R u68 Z1862 68),(R (R Z7094 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2822 53),Z4234⟩,⟨⟨(R u68 Z999 68),(R (R Z5761 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2078,(R u57 Z3011 57),Z4714⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5113,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6214,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u111 Z2484 111),Z3500⟩,⟨⟨(R Z462 u42 42),Z5355,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z6670 u64 64) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,(R u53 Z2731 53),Z3860⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5558,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1924,(R (R Z7342 u64 64) u128 128),Z1924,Z1924⟩,(R Z2883 u64 64),Z4300⟩,⟨⟨(R u117 Z1058 117),(R (R Z5778 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2212 u47 47),(R Z3075 u64 64),(R Z4795 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4861 u42 42) u78 78) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u94 94),Z5867,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2289 u106 106),(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z264,Z5176,Z264,Z264⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z6334 u46 46),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,Z2611,Z3641⟩,⟨⟨(R u4 Z561 4),(R (R Z5381 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1788,(R (R Z6805 u64 64) u128 128),Z1788,Z1788⟩,(R u53 Z2756 53),(R Z3988 u78 78)⟩,⟨⟨Z882,Z5678,Z882,Z882⟩,⟨(R Z1998 u47 47),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2935 121),Z4538⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4888 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,(R (R Z6026 u64 64) u128 128),Z1167,Z1167⟩,Z2388,Z3352⟩,⟨⟨(R u4 Z345 4),Z5250,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1433 96),Z6426,(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2671,Z3735⟩,⟨⟨Z609,Z5416,Z609,Z609⟩,⟨(R u4 Z1833 4),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2788 117),Z4128⟩,⟨⟨(R u91 Z961 91),Z5748,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2052,(R (R Z7836 u64 64) u128 128),Z2052,Z2052⟩,(R u57 Z2955 57),Z4609⟩⟩,⟨⟨⟨(R u68 Z159 68),Z5079,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1221,Z6142,Z1221,Z1221⟩,(R u111 (R u79 Z2445 79) 111),Z3425⟩,⟨⟨(R u1 Z389 1),Z5329,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1510 30),(R (R Z6530 u64 64) u128 128),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2713,Z3806⟩,⟨⟨(R u30 Z660 30),(R (R Z5543 u42 42) u106 106),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u53 Z1879 53),(R (R Z7151 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2836 117),Z4258⟩,⟨⟨(R u68 Z1008 68),(R (R Z5766 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2082,(R u121 Z3028 121),(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5134,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u30 Z1289 30),Z6234,(R u30 Z1289 30),(R u30 Z1289 30)⟩,Z2495,Z3531⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5361,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u65 Z1689 65),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2738 117),Z3873⟩,⟨⟨Z758,Z5565,Z758,Z758⟩,⟨(R Z1948 u46 46),(R (R Z7433 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2908,(R (R Z4382 u42 42) u106 106)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5783 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u111 Z2220 111),(R Z3099 u128 128),(R (R (R Z4816 u42 42) u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4824 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,Z5794,Z1088,Z1088⟩,Z2249,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z207 65),(R (R Z5150 u42 42) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1317,Z6274,Z1317,Z1317⟩,(R u121 (R u117 Z2544 117) 121),Z3581⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z5368,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1739,Z6736,Z1739,Z1739⟩,(R u117 Z2743 117),Z3878⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5585,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1961,Z7510,Z1961,Z1961⟩,(R u57 Z2916 57),Z4413⟩⟩,⟨⟨⟨Z35,(R (R (R Z4866 u42 42) u78 78) u106 106),Z35,Z35⟩,⟨Z1134,Z5958,Z1134,Z1134⟩,Z2295,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z281,Z5194,Z281,Z281⟩,⟨Z1394,Z6358,Z1394,Z1394⟩,Z2639,Z3671⟩,⟨⟨(R u68 Z577 68),Z5389,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1808,(R (R Z6877 u64 64) u128 128),Z1808,Z1808⟩,(R u53 Z2761 53),(R Z4026 u78 78)⟩,⟨⟨Z911,(R (R Z5710 u42 42) u106 106),Z911,Z911⟩,⟨(R u111 Z2012 111),(R (R Z7677 u64 64) u128 128),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u121 Z2941 121),(R (R Z4570 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4894 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1181 u95 95),Z6074,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R (R Z2399 u78 78) u106 106),Z3373⟩,⟨⟨(R u4 Z353 4),(R (R Z5269 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1473,Z6450,Z1473,Z1473⟩,Z2681,Z3758⟩,⟨⟨(R u79 Z638 79),Z5524,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u68 Z1848 68),(R (R Z7067 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2809 53),Z4166⟩,⟨⟨(R u4 Z980 4),(R (R Z5754 u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2064,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2064,Z2064⟩,(R u121 Z2979 121),Z4676⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5086,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1228 96),(R (R Z6166 u64 64) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2472,Z3469⟩,⟨⟨(R u65 Z421 65),Z5336,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1568,(R Z6638 u46 46),Z1568,Z1568⟩,Z2718,Z3829⟩,⟨⟨(R u79 Z732 79),(R (R Z5548 u42 42) u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u117 Z1905 117),(R (R Z7172 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2847 117),(R (R Z4276 u42 42) u106 106)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5771 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u121 Z2123 121),(R u121 Z3039 121),(R Z4768 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4849 u42 42) u78 78) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,Z5816,Z1105,Z1105⟩,Z2267,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z219 65),(R (R Z5156 u42 42) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1336 u94 94),Z6294,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2581,Z3594⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z5372,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1761,(R (R Z6747 u64 64) u128 128),Z1761,Z1761⟩,(R u117 Z2748 117),Z3883⟩,⟨⟨(R u1 Z814 1),(R (R Z5666 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1968,(R (R (R Z7538 u64 64) u95 95) u128 128),Z1968,Z1968⟩,(R u57 Z2928 57),(R (R Z4475 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4872 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1146,Z5974,Z1146,Z1146⟩,(R Z2320 u46 46),(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u79 Z327 79),Z5200,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6379,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,Z2661,Z3691⟩,⟨⟨(R u68 Z586 68),Z5396,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1816,Z6953,Z1816,Z1816⟩,(R u117 Z2781 117),(R Z4038 u78 78)⟩,⟨⟨Z916,(R (R Z5715 u42 42) u106 106),Z916,Z916⟩,⟨Z2032,(R (R Z7726 u64 64) u128 128),Z2032,Z2032⟩,(R u121 Z2945 121),(R (R Z4582 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4899 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1208 u32 32),Z6094,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u111 Z2432 111),Z3385⟩,⟨⟨(R u68 Z371 68),(R (R Z5275 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1498 u94 94),Z6486,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2698,Z3778⟩,⟨⟨Z645,Z5530,Z645,Z645⟩,⟨(R u68 Z1857 68),Z7087,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2819 53),Z4220⟩,⟨⟨(R u4 Z987 4),(R (R Z5758 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2073,(R u57 Z3001 57),Z4694⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5108,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),Z6182,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2479 u47 47) u64 64),Z3488⟩,⟨⟨(R u65 Z431 65),Z5352,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R Z6658 u46 46),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,(R u53 Z2726 53),Z3854⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z5555,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u117 Z1913 117),Z7301,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2878,Z4290⟩,⟨⟨(R u53 Z1038 53),(R (R Z5775 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2189,Z3072,(R (R (R Z4789 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4857 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1123 u94 94),Z5861,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2278,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z249,Z5169,Z249,Z249⟩,⟨(R Z1340 u94 94),Z6322,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2608,Z3613⟩,⟨⟨(R u4 Z555 4),(R (R Z5378 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1765,(R Z6789 u46 46),Z1765,Z1765⟩,Z2753,(R (R Z3935 u42 42) u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R Z5670 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1975,(R (R Z7577 u64 64) u128 128),Z1975,Z1975⟩,(R u121 Z2932 121),(R (R Z4514 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4878 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1158,Z6006,Z1158,Z1158⟩,Z2376,Z3337⟩,⟨⟨(R u4 Z339 4),Z5233,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z6398 u64 64) u128 128),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,Z2667,Z3725⟩,⟨⟨(R u68 Z592 68),Z5413,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2785 117),(R Z4044 u78 78)⟩,⟨⟨(R Z941 u27 27),Z5723,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2041,(R (R Z7817 u64 64) u128 128),Z2041,Z2041⟩,(R u57 Z2950 57),Z4596⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5074,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1216 96),Z6114,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u111 (R u79 Z2440 79) 111),Z3413⟩,⟨⟨(R u68 Z378 68),Z5308,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1507 30),Z6510,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2705,Z3789⟩,⟨⟨(R u30 Z655 30),Z5535,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u68 Z1863 68),(R (R Z7117 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2833 117),Z4236⟩,⟨⟨(R u68 Z1002 68),(R (R Z5762 u42 42) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2079,(R u57 Z3013 57),(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5114,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),(R Z6218 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u111 Z2485 111),Z3501⟩,⟨⟨(R Z487 u78 78),Z5357,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6674 u46 46),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u53 Z2735 53),Z3861⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5562,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1937,(R (R Z7391 u64 64) u128 128),Z1937,Z1937⟩,Z2904,Z4302⟩,⟨⟨(R u117 Z1059 117),(R (R Z5779 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2213,Z3088,(R Z4796 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4862 u42 42) u78 78) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u94 94),Z5868,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2290 u106 106),(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z275 u78 78),Z5185,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R u91 Z1390 91) u95 95),Z6342,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,Z2613,Z3642⟩,⟨⟨(R u4 Z563 4),Z5382,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1789,Z6827,Z1789,Z1789⟩,(R u53 Z2757 53),(R Z3994 u78 78)⟩,⟨⟨Z885,Z5679,Z885,Z885⟩,⟨(R Z2001 u47 47),(R (R Z7642 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2936 121),Z4542⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4889 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1176 u95 95),Z6030,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R Z2395 u106 106),Z3353⟩,⟨⟨(R u4 Z346 4),(R (R Z5258 u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1438 96),Z6430,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2674,Z3737⟩,⟨⟨Z619,Z5417,Z619,Z619⟩,⟨(R u4 Z1834 4),(R (R Z7036 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2789 117),Z4134⟩,⟨⟨Z966,Z5749,Z966,Z966⟩,⟨Z2053,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2053,Z2053⟩,(R u121 Z2973 121),Z4634⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5080,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1222 96),Z6146,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u111 (R u79 Z2446 79) 111),Z3427⟩,⟨⟨(R u1 Z392 1),(R (R Z5330 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1517 30),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2714,Z3808⟩,⟨⟨Z663,(R (R Z5544 u42 42) u106 106),Z663,Z663⟩,⟨(R u53 Z1885 53),(R (R Z7157 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2843 117),Z4269⟩,⟨⟨(R u68 Z1010 68),(R (R Z5767 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2083,(R u121 (R u91 Z3029 91) 121),(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5136,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u30 Z1299 30),Z6238,(R u30 Z1299 30),(R u30 Z1299 30)⟩,Z2498,Z3539⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5362,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u65 Z1700 65),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2739 117),Z3874⟩,⟨⟨Z771,Z5570,Z771,Z771⟩,⟨(R Z1949 u46 46),(R (R (R Z7460 u64 64) u95 95) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2909 u128 128),(R (R Z4384 u42 42) u106 106)⟩,⟨⟨(R u117 Z1069 117),(R (R Z5784 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2224,(R Z3100 u128 128),(R Z4819 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18977 ok18977)
