import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s30801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 7969840206738331500580) (lf 90117)) (node (lf 7046766629) (lf 136348368306230) (lf 7046766629) (lf 7046766629)) (node (lf 14430052551) (lf 1116987273641623596) (lf 14430052551) (lf 14430052551)) (node (lf 134705812644037) (lf 16845537300) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1253509) (lf 3359063) (lf 8560181070686570725444) (lf 1253509)) (node (lf 34637904994343) (lf 136347495596039) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966989003) (lf 9371783757939645825076) (lf 14966989003) (lf 14966989003)) (node (lf 13355938164704931299370) (lf 972874283179769904) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1543675923) (lf 131950455947269) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 117659287601196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9371864826031473524794) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 96766418878476) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 981886983751221386) (lf 1144008872278605868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064504365) (lf 15435874388) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126021967331868826) (lf 1144050653250650196) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136905641238745) (lf 104463537258516) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1204359) (lf 3375405) (lf 114360350015526) (lf 1204359)) (node (lf 3959791659) (lf 1116994971095728186) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 9371972904725949218860) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 1022408385213284378) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5033385995) (lf 3539301) (lf 5033385995) (lf 5033385995)) (node (lf 105015105872015) (lf 1026940570868416602) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978770662473870) (lf 8855401024664405458996) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941613) (lf 1022421581634715708) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 688133) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 125356003328046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 9371972912422530613306) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 82472901722126) (lf 2023635) (lf 2023635))) (node (node (lf 1335331) (lf 1026916381478387758) (lf 1335331) (lf 1335331)) (node (lf 34638576148527) (lf 139652607492186) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 8855464099248444571744) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089087) (lf 103364159832086) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1220741) (lf 3424567) (lf 122057602613296) (lf 1220741)) (node (lf 1417261) (lf 1026932874152804428) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 1144009971319881774) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642313) (lf 811040) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11610988683) (lf 3482023) (lf 11610988683) (lf 11610988683)) (node (lf 97318524526761) (lf 1117015861816655968) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948497) (lf 9372026952319524274228) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 1022431477910601798) (lf 1957999) (lf 1957999))) (node (node (lf 117657878806662) (lf 16107233392) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279136281) (lf 13690830902) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287332425) (lf 8412697194487219961932) (lf 53332287332425) (lf 53332287332425)) (node (lf 958517) (lf 101164599672846) (lf 958517) (lf 958517))) (node (node (lf 99517413499043) (lf 98961684070407) (lf 99517413499043) (lf 99517413499043)) (node (lf 12752224432) (lf 6862972516317008347180) (lf 12752224432) (lf 12752224432)) (node (lf 6510338137) (lf 1022407284762116108) (lf 6510338137) (lf 6510338137)) (node (lf 3195139) (lf 118757591285786) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598023) (lf 3547567) (lf 7969876248729490063420) (lf 598023)) (node (lf 103915728511141) (lf 119855693643860) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 9371927869829187059758) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 1022418281623388198) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 1117019160351539302) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1008926169741606966) (lf 14430134467) (lf 14430134467)) (node (lf 1958063) (lf 15571116136) (lf 1958063) (lf 1958063))) (node (node (lf 14563877013) (lf 963864887317676076) (lf 14563877013) (lf 14563877013)) (node (lf 33539064422427) (lf 126456320278586) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008925627905540248) (lf 1035947767908483156) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 84672327663636) (lf 7986667575) (lf 7986667575))) (node (node (lf 88859811084653856798556166) (lf 102263507337270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1008900880973873196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101264080) (lf 1044959917650018318) (lf 15101264080) (lf 15101264080)) (node (lf 3211535) (lf 12751192096) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3211553) (lf 118758262374436) (lf 548871)) (node (lf 11342766245) (lf 139647037456438) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 9150548925446248644652) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 1022413882503069718) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1384593) (lf 3227993) (lf 8560226107782356140102) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 139647037456468) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027382927) (lf 8265060178308352278580) (lf 14027382927) (lf 14027382927)) (node (lf 1941707) (lf 15235153968) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 11678048302) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 126455380754476) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 8043744288718243676218) (lf 52232641470535) (lf 52232641470535)) (node (lf 958515) (lf 103363488743436) (lf 958515) (lf 958515))) (node (node (lf 12684796045) (lf 95666437537838) (lf 12684796045) (lf 12684796045)) (node (lf 1423171021246464044) (lf 119861129461846) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510305365) (lf 9371954913417183887446) (lf 6510305365) (lf 6510305365)) (node (lf 1121531563521933528) (lf 122055723565076) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1335435) (lf 3359023) (lf 8560118009296671146032) (lf 1335435)) (node (lf 3959775267) (lf 112155823800325) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 9372062976718496792620) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 1022425977399590938) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3457383) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1080983766262743130) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632368042000) (lf 8855419039062914973748) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 893029) (lf 1044959920737026108) (lf 893029) (lf 893029))) (node (node (lf 10268876947) (lf 14362402902) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 12080037940) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 981896874993287244) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 936826793187606542) (lf 2056371) (lf 2056371))) (node (node (lf 12013838499) (lf 1080959577006932014) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 136354475212896) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195735) (lf 9371981940512506298464) (lf 123710025195735) (lf 123710025195735)) (node (lf 1720444884563640382) (lf 114359276273686) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 122887) (lf 3227961) (lf 7969876246530466807864) (lf 122887)) (node (lf 26941055082509) (lf 1080976068271767557) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 918829987132964910) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404901) (lf 1022413883442593828) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758505101) (lf 3473779) (lf 13758505101) (lf 13758505101)) (node (lf 11879702673) (lf 1035953267547095140) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556881) (lf 1116994970222805046) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735143) (lf 15235334214) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 17046683653) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 15033172022) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769417) (lf 8412724216084984234060) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114405) (lf 103363622961166) (lf 16712114405) (lf 16712114405))) (node (node (lf 125905692598437) (lf 1026919680013271092) (lf 125905692598437) (lf 125905692598437)) (node (lf 5570601027) (lf 9371729710346070769708) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018337) (lf 1022425976460066828) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178761) (lf 792724797103849504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3162439) (lf 114361826410556) (lf 204817)) (node (lf 130304007577741) (lf 123154362794068) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 8855473078959908634670) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 1022425978204897318) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1144040758250029158) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 1080987063388209206) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312605488510992464) (lf 7674485122781442850828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50031738707987) (lf 981879285827190828) (lf 50031738707987) (lf 50031738707987)) (node (lf 11584834534455803985946) (lf 13690896460) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1794139) (lf 1035951066443415636) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 9932374036) (lf 17114783975) (lf 17114783975))) (node (node (lf 783718705347707014) (lf 8926167094) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125907571876035) (lf 8855274919476792344620) (lf 125907571876035) (lf 125907571876035)) (node (lf 811075) (lf 1022401787740766228) (lf 811075) (lf 811075)) (node (lf 3178773) (lf 13153894432) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 8560118003799113007142) (lf 286739)) (node (lf 11879653541) (lf 981886982274367546) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 8486484153190006341676) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 1022431474689376278) (lf 1892455) (lf 1892455))) (node (node (lf 1646761) (lf 3277149) (lf 122059750096976) (lf 1646761)) (node (lf 97318524510351) (lf 1026938369496236039) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966939847) (lf 1008905279020630068) (lf 14966939847) (lf 14966939847)) (node (lf 1958091) (lf 1022425979412856888) (lf 1958091) (lf 1958091))) (node (node (lf 14161191059) (lf 1089590) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 98967723868206) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511405016791359471638) (lf 8265123232001670463546) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13651122103079349665842) (lf 114358605185036) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12617728140) (lf 918829990421299246) (lf 12617728140) (lf 12617728140)) (node (lf 103916399665325) (lf 131955757547606) (lf 103916399665325) (lf 103916399665325)) (node (lf 745557) (lf 8855446081551400173658) (lf 745557) (lf 745557)) (node (lf 1121531562716496056) (lf 828744798566613014) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597603) (lf 3178801) (lf 104465416306736) (lf 1597603)) (node (lf 12550774955) (lf 963882479369502796) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 8043591159733843034158) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 124805575901216) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476885643) (lf 3391851) (lf 11476885643) (lf 11476885643)) (node (lf 26941189365777) (lf 1117012563415990362) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027432137) (lf 8486529193584326639668) (lf 14027432137) (lf 14027432137)) (node (lf 892973) (lf 1022431477373730878) (lf 892973) (lf 892973))) (node (node (lf 1237015) (lf 15033475168) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 119858847760436) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1080976068271833164) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 7305658328797149446158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8338730055520019054755) (lf 1144009971924451374) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044462) (lf 139653278580836) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202833862871) (lf 9372063007504822370404) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204310257855) (lf 10335027226) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1171591) (lf 3391803) (lf 118759604551736) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 1117004866700378188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 8855355985369596788782) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803303) (lf 1022425978070679588) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1215980696489771014) (lf 3408249) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11879686289) (lf 1117018059967332357) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609772716176) (lf 1144026463994478646) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114734831) (lf 15235416144) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972893717) (lf 810742499852582956) (lf 5972893717) (lf 5972893717)) (node (lf 16711622837) (lf 16643981366) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509769) (lf 9150621000632472748108) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 114358739402766) (lf 8121147495) (lf 8121147495))) (node (node (lf 8412490009117514285188) (lf 1035926879268028468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161584323) (lf 7896017206044386557996) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 15234859020) (lf 6510223393) (lf 6510223393)) (node (lf 3293449) (lf 936845484885409824) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3178833) (lf 127555966140476) (lf 598057)) (node (lf 6936768500368374268044) (lf 126450682986501) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 837768490630168628) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052578913616040) (lf 1044959919260631078) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731956877) (lf 3473791) (lf 9731956877) (lf 9731956877)) (node (lf 837768498751226002) (lf 1144050653720461432) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5704933445) (lf 1144040757645852726) (lf 5704933445) (lf 5704933445)) (node (lf 132507191877809) (lf 82472767504396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1270064576834265106) (lf 1035922479140667397) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105015911276699) (lf 126457528238156) (lf 105015911276699) (lf 105015911276699)) (node (lf 6107586635) (lf 1080989262411497556) (lf 6107586635) (lf 6107586635)) (node (lf 2039929) (lf 6936768486617095995412) (lf 2039929) (lf 2039929))) (node (node (lf 1035923583015338118) (lf 123151745204229) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 7896125292435443646508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1022413882368851988) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 14496235552) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 103365233573926) (lf 1204357)) (node (lf 15637815465) (lf 1026922978682372154) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 9371954890327439704108) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 15234940950) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812045835) (lf 3391845) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 1008926169741606917) (lf 105015240155279) (lf 105015240155279)) (node (lf 999913480043151502) (lf 1144013269855010868) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056395) (lf 12348842040) (lf 2056395) (lf 2056395))) (node (node (lf 12013756563) (lf 12482723847) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 11677630510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 8855446063959214129210) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 7231790287708884205582) (lf 2007251) (lf 2007251))) (node (node (lf 158336117121048) (lf 95666572001326) (lf 158336117121048) (lf 158336117121048)) (node (lf 1548469) (lf 125358956118106) (lf 1548469) (lf 1548469)) (node (lf 794701) (lf 8855473103149164445786) (lf 794701) (lf 794701)) (node (lf 2056379) (lf 6789149499130388987926) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3375413) (lf 8560181059691454447664) (lf 172037)) (node (lf 11745452171) (lf 981896878013235276) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 9371756733043346669614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500754985) (lf 124807723647008) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 1026943869403299936) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206729) (lf 8855473082258443518004) (lf 15101206729) (lf 15101206729)) (node (lf 15906676941) (lf 16845881406) (lf 15906676941) (lf 15906676941))) (node (node (lf 118207768879251) (lf 15301910628) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 8265105227498765598796) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131093) (lf 7231916388498450808846) (lf 8121131093) (lf 8121131093))) (node (node (lf 88253503491431971867082756) (lf 918833285130780677) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685090993) (lf 139654083887216) (lf 12685090993) (lf 12685090993)) (node (lf 17114587355) (lf 1022398488668962828) (lf 17114587355) (lf 17114587355)) (node (lf 1148555360443547838) (lf 101165404979226) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 57349) (lf 3195197) (lf 7969849227131725791292) (lf 57349)) (node (lf 97318390292645) (lf 117653516222469) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996997) (lf 1144009971320127534) (lf 5167996997) (lf 5167996997)) (node (lf 136905372803301) (lf 1044959919126413348) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 783705509597364358) (lf 3187075) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8855234388183685070992) (lf 1144039658604183652) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 981902372551442486) (lf 6107619411) (lf 6107619411)) (node (lf 1958119) (lf 14496325720) (lf 1958119) (lf 1958119))) (node (node (lf 10268893333) (lf 94563637493765) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424494424216) (lf 117660227125306) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 1008923970718318676) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 675621310113693716) (lf 8523800663) (lf 8523800663))) (node (node (lf 1368103) (lf 1116991672695062580) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8855247897879028072492) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 1022413881966198798) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244301) (lf 972880879511109664) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3293521) (lf 114361960628286) (lf 1253511)) (node (lf 8707709974640019669132) (lf 131950321729620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 837768492375031860) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909411) (lf 1022418282294476848) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 8925921287) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 11543167020) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 7896125300132025040954) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506789224625) (lf 936825693675978764) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627467) (lf 1080958477629521964) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 14362001492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765570287405265141786) (lf 1117019159478976596) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 13872496543863466033208) (lf 101165002326036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825541159) (lf 126450682740741) (lf 3825541159) (lf 3825541159)) (node (lf 12027664485213765386246) (lf 1008900880974118956) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076773038304280644) (lf 1022431474555158548) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227927) (lf 91270471270436) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 103365099356196) (lf 155653)) (node (lf 3825606697) (lf 139646432886789) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 1144008871808499756) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 124804636344342) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1384581) (lf 3424599) (lf 8560226106682844512324) (lf 1384581)) (node (lf 26941189316623) (lf 136348502523988) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415695) (lf 918833285667848244) (lf 14027415695) (lf 14027415695)) (node (lf 1958125) (lf 1022439173015715888) (lf 1958125) (lf 1958125))) (node (node (lf 1812111379) (lf 136348368306183) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 119858310889516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 981886979388637242) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367650955440) (lf 101164465455116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403094669) (lf 1144008872412823596) (lf 10403094669) (lf 10403094669)) (node (lf 4094124085) (lf 16107044948) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967331803290) (lf 8412697199984778100822) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905641238713) (lf 7305793440084505690132) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335431) (lf 3440941) (lf 8191327237512327004198) (lf 1335431)) (node (lf 3154468899) (lf 1144016568389681157) (lf 3154468899) (lf 3154468899)) (node (lf 7047159881) (lf 8855473077860397006892) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 1022413882771505178) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9597722763) (lf 3359079) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 1035947767908483077) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 9371909858729212428340) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 1022425979681292348) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182981044251920580612) (lf 1089620) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424645268) (lf 126455514972206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 9372026955618059157562) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 84671925010446) (lf 2023603) (lf 2023603))) (node (node (lf 2617548835) (lf 1026916381612605486) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 125359358771296) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 9150612004428334268512) (lf 69825498701915) (lf 69825498701915)) (node (lf 69826975096895) (lf 104463671476246) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1351813) (lf 3473719) (lf 127555160834096) (lf 1351813)) (node (lf 33538124898341) (lf 1026932874287022156) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679563) (lf 8043618181331607306286) (lf 1679563) (lf 1679563)) (node (lf 66528037642281) (lf 1859616) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758472331) (lf 3359091) (lf 13758472331) (lf 13758472331)) (node (lf 11879702701) (lf 1144037459110920197) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 9372062981116543303732) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 1022435875957178438) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 16643981317) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 688182) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769429) (lf 8486484170782192386124) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852564565) (lf 7010609502809062080526) (lf 7852564565) (lf 7852564565))) (node (node (lf 125905692565667) (lf 98965106884660) (lf 125905692565667) (lf 125905692565667)) (node (lf 12752191664) (lf 783720898799976492) (lf 12752191664) (lf 12752191664)) (node (lf 6510338129) (lf 1022408384273760268) (lf 6510338129) (lf 6510338129)) (node (lf 3227907) (lf 127553684439066) (lf 3227907) (lf 3227907)))) (node (node (node (lf 139269) (lf 3195205) (lf 107764756545596) (lf 139269)) (node (lf 97318390243469) (lf 119855827861588) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448781) (lf 9371954891426951331886) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803273) (lf 1022420480646676518) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 3691405347) (lf 1117019160485757030) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 1144034160575987766) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 16846225512) (lf 1974385) (lf 1974385))) (node (node (lf 14564139161) (lf 981879282806915077) (lf 14564139161) (lf 14564139161)) (node (lf 34638576115739) (lf 131953878499386) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454570648) (lf 1080983764853276756) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114800375) (lf 792714901499150356) (lf 17114800375) (lf 17114800375))) (node (node (lf 88859811120682653817520134) (lf 112155286749189) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 1144008871808253996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 15234875406) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 891820483057057824) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 6789194543922755797030) (lf 155659)) (node (lf 11879653543) (lf 918836587491065914) (lf 11879653543) (lf 11879653543)) (node (lf 15503909063) (lf 9371909854331165917228) (lf 15503909063) (lf 15503909063)) (node (lf 8707908163813707907236) (lf 1022418280549646358) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1646737) (lf 3277145) (lf 114362497499206) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 981902375437156438) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040845521) (lf 8486421107193269551156) (lf 16040845521) (lf 16040845521)) (node (lf 1941675) (lf 16845766704) (lf 1941675) (lf 1941675))) (node (node (lf 10134659219) (lf 12080685108) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 8265105217603160948794) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 104463000387596) (lf 974947) (lf 974947))) (node (node (lf 103364428988556) (lf 95666571755566) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685107381) (lf 123159664394326) (lf 12685107381) (lf 12685107381)) (node (lf 6510305357) (lf 8486529212276024311894) (lf 6510305357) (lf 6510305357)) (node (lf 1121531563521933496) (lf 127553281785876) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597579) (lf 3408175) (lf 101166881374256) (lf 1597579)) (node (lf 3959775243) (lf 112159112200268) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 7527082325669036064814) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1022431474957811738) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3228009) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 1080983766396960858) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226405969936) (lf 9371927873127721943092) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7315693645) (lf 12617277500) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147925139) (lf 14630469637) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 102266661453876) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571270) (lf 1008918473160163404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 9529720846) (lf 1859795) (lf 1859795))) (node (node (lf 11476983971) (lf 1116988374025961518) (lf 11476983971) (lf 11476983971)) (node (lf 17114325179) (lf 139653010145376) (lf 17114325179) (lf 17114325179)) (node (lf 15101321435) (lf 9372026976508780085344) (lf 15101321435) (lf 15101321435)) (node (lf 1720444884563509310) (lf 118757322850326) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 188423) (lf 3277113) (lf 107764488110136) (lf 188423)) (node (lf 33538393350157) (lf 1080976069681348684) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 7896125293534955274286) (lf 1663171) (lf 1663171)) (node (lf 136904835916005) (lf 1022418281489170468) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13758734477) (lf 3539315) (lf 13758734477) (lf 13758734477)) (node (lf 16174686383) (lf 1035953267681312868) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 112155823800374) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449927727) (lf 16845946950) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 17046741118) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 15301640246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103971162662587912732344344) (lf 9371954907919625748556) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712114357) (lf 104463134605326) (lf 16712114357) (lf 16712114357))) (node (node (lf 125906229469349) (lf 1026919677798285319) (lf 125906229469349) (lf 125906229469349)) (node (lf 5033746499) (lf 810742494550982700) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1022431474018287628) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211529) (lf 972868784883023904) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3260743) (lf 8191327249606954909756) (lf 335889)) (node (lf 103915460010125) (lf 125353251864660) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 9371981913024715604014) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 1022431475763118118) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1144046255204073477) (lf 12148170899) (lf 12148170899)) (node (lf 5973385299) (lf 1144037459110920246) (lf 5973385299) (lf 5973385299)) (node (lf 13577312605488510992432) (lf 78074720927756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738707979) (lf 1008900880973791237) (lf 50031738707979) (lf 50031738707979)) (node (lf 11584825526706189451290) (lf 117661435084876) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087635) (lf 1080987063388209236) (lf 6376087635) (lf 6376087635)) (node (lf 17114783959) (lf 7231862348601457147924) (lf 17114783959) (lf 17114783959))) (node (node (lf 8486285992611741450374) (lf 117656670355510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 9150422824656682041388) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 124804502126612) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 936857579513495584) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 101166210285606) (lf 548883)) (node (lf 12416524453) (lf 1008908577555300357) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 8855419034664868462636) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 1022435872735952918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454317793767374980) (lf 3318163) (lf 122060286967896) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 1026938371845161046) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966939791) (lf 1026919677798547508) (lf 14966939791) (lf 14966939791)) (node (lf 1958059) (lf 1022431476971077688) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 1105974) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 11677384750) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110882003) (lf 8412697184591615311930) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 118756651761676) (lf 2023669) (lf 2023669))) (node (node (lf 12617678988) (lf 918829990555516974) (lf 12617678988) (lf 12617678988)) (node (lf 12685107381) (lf 136353804124246) (lf 12685107381) (lf 12685107381)) (node (lf 745549) (lf 9371954915616207143002) (lf 745549) (lf 745549)) (node (lf 1121530463204868280) (lf 10066591766) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 7305793455477668479024) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 963882479503720524) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 8264952088618760306734) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 124805710135328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3457387) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 1144034161046044762) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206733) (lf 8855464075059188760628) (lf 15101206733) (lf 15101206733)) (node (lf 16175177957) (lf 1044959920871243838) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256632912558071889926) (lf 15033171975) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 123157382692916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 1117004865827668044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 7969741115451901263886) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 98964972421172) (lf 1351717) (lf 1351717)) (node (lf 12819341497) (lf 136354877866086) (lf 12819341497) (lf 12819341497)) (node (lf 17114603743) (lf 9372026979807314968678) (lf 17114603743) (lf 17114603743)) (node (lf 140203773386943) (lf 90170288537626) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1237127) (lf 3440955) (lf 122058139484216) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 1117004866834595916) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504331) (lf 1008901980485746734) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404873) (lf 1022431475628900388) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448974183116652550) (lf 3424633) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686381) (lf 1117018060839911524) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 123151745450038) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 16846028880) (lf 1974511) (lf 1974511))) (node (node (lf 3825475609) (lf 94566925910060) (lf 3825475609) (lf 3825475609)) (node (lf 136901614280873) (lf 17046683702) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930391) (lf 9371981929517390020684) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 118756785979406) (lf 8121147479) (lf 8121147479))) (node (node (lf 8412526037914533249156) (lf 1035926879402246196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 8043591158634331406380) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 16845471756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 11811553312) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 107764890763326) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 126452763508820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697860) (lf 981883680853508148) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 909421) (lf 11140882470) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3539327) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1144050653854679160) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 1144046255204073526) (lf 5704933397) (lf 5704933397)) (node (lf 132507057856721) (lf 84671790792716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1270064576834265098) (lf 1035922481221517356) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015911211163) (lf 131955086458956) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107586587) (lf 1117018059967332436) (lf 6107586587) (lf 6107586587)) (node (lf 66527500640313) (lf 96766955749396) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1384489) (lf 123154228576310) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 8043699245025388494892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1022418280415428628) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 14898937888) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 104464745218086) (lf 1335429)) (node (lf 15637881001) (lf 1035930177802911802) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 8486529189186280128556) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 16845553686) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812062219) (lf 3424613) (lf 1812062219) (lf 1812062219)) (node (lf 131404458762415) (lf 1008926172224684122) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074081079438) (lf 8043744285419708792884) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056363) (lf 15235219512) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 12483354682) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 117659421818926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 9371954898024021098554) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 158336117121040) (lf 963865986829303854) (lf 158336117121040) (lf 158336117121040)) (node (lf 1548461) (lf 126458467762266) (lf 1548461) (lf 1548461)) (node (lf 696397) (lf 9371981937213971415130) (lf 696397) (lf 696397)) (node (lf 958525) (lf 91269531746326) (lf 958525) (lf 958525)))) (node (node (node (lf 303109) (lf 3424565) (lf 108863462883376) (lf 303109)) (node (lf 12550758563) (lf 1008918473160097797) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 95663149203502) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 124807857881120) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797105876965343236) (lf 3408241) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215841098488869093392) (lf 1035951066443415557) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948553) (lf 9150620987438333214772) (lf 16174948553) (lf 16174948553)) (node (lf 15906676909) (lf 1022425980218163268) (lf 15906676909) (lf 15906676909))) (node (node (lf 83573018345606) (lf 15436128358) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339772813353) (lf 136351522422836) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 8412679180088710447180) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131061) (lf 7674638246268285353998) (lf 8121131061) (lf 8121131061))) (node (node (lf 88255274378863047984037892) (lf 918833288956182580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104466222612656) (lf 139654620758136) (lf 104466222612656) (lf 104466222612656)) (node (lf 17114587351) (lf 1022399588180606988) (lf 17114587351) (lf 17114587351)) (node (lf 1148555359906676926) (lf 103364428267546) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 139271) (lf 3244349) (lf 8191210156016643063868) (lf 139271)) (node (lf 97318390292621) (lf 117653516222471) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 8855401021365870575662) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 15235055652) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1144039658738401380) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 1008923970718318646) (lf 6107586627) (lf 6107586627)) (node (lf 16040911023) (lf 15235481688) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 94566926155820) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 1117010363385823316) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800631) (lf 6124994653782087483412) (lf 8523800631) (lf 8523800631))) (node (node (lf 30239724216359) (lf 1144013269854748677) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042054213) (lf 9371756731943835041836) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101313240) (lf 1022420479036063758) (lf 15101313240) (lf 15101313240)) (node (lf 3260685) (lf 12616957984) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 3342673) (lf 118760007204926) (lf 1384583)) (node (lf 8707709976289488437388) (lf 131950455947348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 8264979113515059462196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909355) (lf 1022420481317765168) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 9060384773) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 102266124582956) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704818709) (lf 8043699252721969889338) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367919587536) (lf 9395503116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14698111115) (lf 1116987274514333740) (lf 14698111115) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 14630469716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 1144040757645852756) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456473) (lf 7969840197942238478356) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7046766631) (lf 126452763508790) (lf 7046766631) (lf 7046766631)) (node (lf 12027736542807803314182) (lf 1026915279752036396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304280612) (lf 1022439171136667668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277079) (lf 96768029491236) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155655) (lf 3277083) (lf 104464611000356) (lf 155655)) (node (lf 7046832169) (lf 139646903238710) (lf 7046832169) (lf 7046832169)) (node (lf 14430036163) (lf 8043744281021662281772) (lf 14430036163) (lf 14430036163)) (node (lf 134705543946405) (lf 1022407285433204758) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1646725) (lf 3178841) (lf 118760409858116) (lf 1646725)) (node (lf 34637904994319) (lf 139646903238740) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966988999) (lf 7896125296833490157620) (lf 14966988999) (lf 14966988999)) (node (lf 1941731) (lf 1044959919931719728) (lf 1941731) (lf 1941731))) (node (node (lf 3422724115) (lf 11543814188) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 123156845821996) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 1008908577555513402) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085497268139327664) (lf 7010609501709550452748) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12684845205) (lf 810743599364210734) (lf 12684845205) (lf 12684845205)) (node (lf 4094124077) (lf 16643981396) (lf 4094124077) (lf 4094124077)) (node (lf 1126020317460381850) (lf 9371927891819419615318) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136905641107641) (lf 107762072190996) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597575) (lf 3457325) (lf 118758396592166) (lf 1597575)) (node (lf 3959808043) (lf 1144016568860000314) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 9371981911925203976236) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 1022420479841370138) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403029131) (lf 3408231) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 1035947770123173978) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 8265123228703135580212) (lf 62128917192781) (lf 62128917192781)) (node (lf 925805) (lf 1022431477239513148) (lf 925805) (lf 925805))) (node (node (lf 83418980840614172431630340) (lf 1106004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 136351119769646) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 9372062984415078187066) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 792711602964267022) (lf 2056419) (lf 2056419))) (node (node (lf 11208532131) (lf 1035923578652311557) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 126458870415456) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 9371972933313251541088) (lf 69825498701911) (lf 69825498701911)) (node (lf 69826438225983) (lf 107762206408726) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1613957) (lf 3178809) (lf 103366441533496) (lf 1613957)) (node (lf 33538124898317) (lf 1035940071326973957) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980291) (lf 8264979110216524578862) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 2056224) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552835723) (lf 3391859) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849709) (lf 1144037459110920199) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 963872580610506806) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523751535) (lf 1022439174492110918) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 16644087928) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 14362001462) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865737) (lf 8855419052257054507084) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852564533) (lf 7969840194643703595022) (lf 7852564533) (lf 7852564533))) (node (node (lf 125906229436579) (lf 981883683739484212) (lf 125906229436579) (lf 125906229436579)) (node (lf 12617973936) (lf 8043564137036567134252) (lf 12617973936) (lf 12617973936)) (node (lf 6510338081) (lf 1022413881831981068) (lf 6510338081) (lf 6510338081)) (node (lf 3416479) (lf 792723697592205344) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204805) (lf 3260741) (lf 7969885255928744820796) (lf 204805)) (node (lf 130304007577765) (lf 123154228576340) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167947789) (lf 9150611976940543574062) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803241) (lf 1022421580158320678) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 3691405331) (lf 1144040757645852677) (lf 3691405331) (lf 3691405331)) (node (lf 14698569923) (lf 1026943867054456886) (lf 14698569923) (lf 14698569923)) (node (lf 62129722499121) (lf 639588115048153100) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 972878684850667668) (lf 981879285692973100) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11584834534455804051498) (lf 136351925076026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117012018962432152) (lf 1144034160575987796) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130791) (lf 828743699054985236) (lf 16712130791) (lf 16712130791))) (node (node (lf 88859811120685952419553286) (lf 112159112134710) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681115943860034904068) (lf 8264979109117012951084) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 16845488142) (lf 827491) (lf 827491)) (node (lf 3260687) (lf 936856480001851424) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 8560081975002093977638) (lf 286731)) (node (lf 12416524455) (lf 102260219002885) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 8265123224305089069100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 1022420479572934678) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1384601) (lf 3342681) (lf 118760544075846) (lf 1384601)) (node (lf 97318524510375) (lf 981902375571374166) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966988943) (lf 9371864822732938641460) (lf 14966988943) (lf 14966988943)) (node (lf 1958115) (lf 1022420481854636088) (lf 1958115) (lf 1958115))) (node (node (lf 10403094675) (lf 12080701492) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 136350985551916) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 8855401027962940342330) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 107761535320076) (lf 974899) (lf 974899))) (node (node (lf 10335977612) (lf 837765197128482862) (lf 10335977612) (lf 10335977612)) (node (lf 12685107373) (lf 125358687682646) (lf 12685107373) (lf 12685107373)) (node (lf 794715) (lf 9372026971011221946454) (lf 794715) (lf 794715)) (node (lf 1121531563521802424) (lf 84672461881366) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1335443) (lf 3440943) (lf 7231970450385677025328) (lf 1335443)) (node (lf 11745468587) (lf 112155823800327) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 810743596075876398) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 1044959918455324698) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1117012562409111557) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078722576) (lf 8855446060660679245876) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7315693613) (lf 15235252284) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147957909) (lf 14630821978) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 12080283700) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 1026932871938080844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859763) (lf 6493992582353198022670) (lf 1859763) (lf 1859763))) (node (node (lf 12013854883) (lf 1116988374160179246) (lf 12013854883) (lf 12013854883)) (node (lf 17114325167) (lf 126459138850916) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 9371981942711529554020) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884026638398) (lf 122055857782806) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 319495) (lf 3309881) (lf 108863999754296) (lf 319495)) (node (lf 33538124849165) (lf 1080976069815566412) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794251) (lf 8043699246124900122670) (lf 1794251) (lf 1794251)) (node (lf 128108608659657) (lf 1022420480512458788) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849681) (lf 1080989263820882020) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353737) (lf 1008918473160097846) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735087) (lf 1022435876628267088) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 17046757502) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 15435874358) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297584074776) (lf 9150611993433217990732) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547829) (lf 107761669537806) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229502117) (lf 1026919680147488820) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 6862999537914772619308) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 1022439170599796748) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 11140382752) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3293511) (lf 118759872987196) (lf 598033)) (node (lf 130303739076749) (lf 125351037140999) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 9372026949020989390894) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 1022435873809694758) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 1144046255673950320) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 1117018059967332406) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510795824) (lf 6051198665889813790732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1270046982567772170) (lf 1026915281966759980) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11584834533905444192282) (lf 119860458373196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376087627) (lf 1144037459110920276) (lf 6376087627) (lf 6376087627)) (node (lf 16577781975) (lf 90169885884436) (lf 16577781975) (lf 16577781975))) (node (node (lf 1035920284480454790) (lf 119852807667717) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907840344261) (lf 9371783753541599313964) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 1022407285298987028) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 13288128544) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 7010609516003201613862) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1008908580038639674) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 9371927868729675431980) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 1022439171270885398) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1138699) (lf 3514795) (lf 127557845188696) (lf 1138699)) (node (lf 97318524477583) (lf 1080981567373705302) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 1080962874132299828) (lf 14966907023) (lf 14966907023)) (node (lf 1859787) (lf 1022439173552586808) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 12482723845) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 102266258800686) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 8855419042361449857082) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 122055186694156) (lf 2056437) (lf 2056437))) (node (node (lf 158331889188880) (lf 95663149137925) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685107373) (lf 139652339056726) (lf 12685107373) (lf 12685107373)) (node (lf 6510256205) (lf 8486529214475047567450) (lf 6510256205) (lf 6510256205)) (node (lf 2089211) (lf 6125057705276382412822) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3260721) (lf 8560172052492199690288) (lf 1089541)) (node (lf 11745452195) (lf 981896874993221637) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 8412526041208705155118) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 124806381305888) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7453250302387237781643) (lf 3539307) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 1144034161180262490) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948557) (lf 9150611980239078457396) (lf 16174948557) (lf 16174948557)) (node (lf 16175177933) (lf 12751495230) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777027746147745798) (lf 15033491552) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730989123407855638) (lf 125356405981236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1144026463994544204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991349) (lf 91268994875406) (lf 991349) (lf 991349))) (node (node (lf 55528357437477) (lf 837768495663366196) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819341489) (lf 139653412798566) (lf 12819341489) (lf 12819341489)) (node (lf 14967070935) (lf 9372063008604333998182) (lf 14967070935) (lf 14967070935)) (node (lf 1148555360443678942) (lf 91269800181786) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1368199) (lf 3473723) (lf 127555697705016) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 1144026464464650316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 1026916379263664174) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1022435873675477028) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1215997189231337478) (lf 3449251) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 16174686377) (lf 1117018059967332359) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 131948912214070) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 1022439175700070488) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972959257) (lf 837764097616855084) (lf 5972959257) (lf 5972959257)) (node (lf 16711622825) (lf 112162668904506) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509721) (lf 9150666036628746534988) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 122055320911886) (lf 8121147447) (lf 8121147447))) (node (node (lf 8412526040113556504708) (lf 1080962875541815348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 8264952087519248678956) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 1022398488803180558) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178765) (lf 12348489760) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1106053) (lf 3244369) (lf 108864402407486) (lf 1106053)) (node (lf 8707655931444491223180) (lf 126452897726548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936861435992506508) (lf 1008905279020384308) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 893027) (lf 15235072038) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 95666571689989) (lf 14026940559) (lf 14026940559)) (node (lf 33538661834773) (lf 95669054717996) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973385285) (lf 1144050653250650166) (lf 5973385285) (lf 5973385285)) (node (lf 132507057856689) (lf 792710503452639244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550627475) (lf 1035922481355735084) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 136353133035596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107521051) (lf 1144039658134208596) (lf 6107521051) (lf 6107521051)) (node (lf 13872496543863466164312) (lf 7231952420594004721684) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2751782949) (lf 123154362794038) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 963864884029325356) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 1022420479438716948) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 15570108448) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 107763280150566) (lf 1597573)) (node (lf 1400875) (lf 1035930177937129530) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 8855464070661142249516) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 124804904779802) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5033287691) (lf 3457381) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221903) (lf 1008926172358901850) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 8265105214304626065460) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1663147) (lf 16845832248) (lf 1663147) (lf 1663147))) (node (node (lf 7748434236364146507923) (lf 13690830853) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 119858445107246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 8855464078357723643962) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 6493929531958414721038) (lf 2056439) (lf 2056439))) (node (node (lf 1297089471455625232) (lf 981880382318559237) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685058221) (lf 131956025983066) (lf 12685058221) (lf 12685058221)) (node (lf 1567305452923551820) (lf 9372026973210245202010) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 892989) (lf 96767089967126) (lf 892989) (lf 892989)))) (node (node (node (lf 565253) (lf 3473717) (lf 114361021104176) (lf 565253)) (node (lf 12550758539) (lf 1008918475643289676) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 1008901980485500974) (lf 6107537483) (lf 6107537483)) (node (lf 62129454227529) (lf 124808529051680) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887797121270329483268) (lf 3441009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914795094032) (lf 1035951068658057312) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16175079633) (lf 9371981916323250487348) (lf 16175079633) (lf 16175079633)) (node (lf 15906480301) (lf 15235317828) (lf 15906480301) (lf 15906480301))) (node (node (lf 963853893275631750) (lf 15436144742) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136309) (lf 139650057355316) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 8855401037858544992332) (lf 53332287348809) (lf 53332287348809)) (node (lf 958565) (lf 8560081961807954444302) (lf 958565) (lf 958565))) (node (node (lf 88255274414891845003001860) (lf 918833285130780679) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 104466222612656) (lf 6641611587432091074604) (lf 104466222612656) (lf 104466222612656)) (node (lf 1144037465621479638) (lf 1022401787203895308) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9408965512754617893054) (lf 104463939911706) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204807) (lf 3277117) (lf 8560145037491505184828) (lf 204807)) (node (lf 95119232770189) (lf 117656804573268) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996941) (lf 8486484154289517969454) (lf 5167996941) (lf 5167996941)) (node (lf 132506789388457) (lf 16845668388) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 1080990361923141637) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 1035945568885194806) (lf 6107586579) (lf 6107586579)) (node (lf 2089199) (lf 16846094424) (lf 2089199) (lf 2089199))) (node (node (lf 14563877015) (lf 94563637493767) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399027) (lf 123157785346106) (lf 34638710399027) (lf 34638710399027)) (node (lf 136904298930329) (lf 1008926169741606996) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798679) (lf 6789077440436839301140) (lf 7986798679) (lf 7986798679))) (node (node (lf 56628540203047) (lf 1144013270325116980) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 837764092583657516) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101313232) (lf 1022425976594284558) (lf 15101313232) (lf 15101313232)) (node (lf 3326221) (lf 936853181466918944) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3424597) (lf 122058542137406) (lf 1646727)) (node (lf 1433647) (lf 136347495596037) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 8412553066105004310580) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811051) (lf 1022425978875985968) (lf 811051) (lf 811051))) (node (node (lf 936845489248256140) (lf 119855827861509) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538661720085) (lf 112161729380396) (lf 33538661720085) (lf 33538661720085)) (node (lf 7852433429) (lf 8265060181606887161914) (lf 7852433429) (lf 7852433429)) (node (lf 1085498367919587504) (lf 90169349013516) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14698373275) (lf 1116987274648551468) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 15033172052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 1117024657037197396) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456441) (lf 8191201126827155750932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288670245) (lf 126452897726518) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 1035922479140995116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 1044959918052671508) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 101166076067876) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286727) (lf 3178785) (lf 114360215797796) (lf 286727)) (node (lf 7046897705) (lf 139646432886791) (lf 7046897705) (lf 7046897705)) (node (lf 15503777987) (lf 8265105209906579554348) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 1022408384944848918) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1253521) (lf 3211609) (lf 127556503011396) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 139646433132551) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730823) (lf 8043699249423435006004) (lf 16040730823) (lf 16040730823)) (node (lf 2056429) (lf 11811971120) (lf 2056429) (lf 2056429))) (node (node (lf 5570207763) (lf 11678031918) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 125355869110316) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 1144016568389894202) (lf 48934106488855) (lf 48934106488855)) (node (lf 974965) (lf 8191201122429109239820) (lf 974965) (lf 974965))) (node (node (lf 12684845197) (lf 810743599498428462) (lf 12684845197) (lf 12684845197)) (node (lf 4094074925) (lf 17046683732) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956382669815962) (lf 8855446079352376918102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904835801273) (lf 114359142055956) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204363) (lf 3522861) (lf 127554489745446) (lf 1204363)) (node (lf 3154468875) (lf 1144016568994218042) (lf 3154468875) (lf 3154468875)) (node (lf 14027399367) (lf 9372026947921477763116) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 1022421579353014298) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476770955) (lf 3424615) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1080983764853276677) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 8486484157588052852788) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194605) (lf 1022439173821022268) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981059645284720644) (lf 14362001413) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772796951) (lf 139649654702126) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976533143) (lf 963882476215369804) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 828740400520101902) (lf 2056403) (lf 2056403))) (node (node (lf 11476967587) (lf 1035923580733145134) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 131956428636256) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 8855473106447699329120) (lf 69825364451415) (lf 69825364451415)) (node (lf 1720444884563640414) (lf 108861718052886) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1105927) (lf 3211577) (lf 104465953177656) (lf 1105927)) (node (lf 33538393350181) (lf 1035940073541779532) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 9371783754641110941742) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205353373736) (lf 1022408385884373028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11611021453) (lf 3424627) (lf 11611021453) (lf 11611021453)) (node (lf 11879702697) (lf 1035953265466703877) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353741) (lf 1008908577555300406) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210991) (lf 1044959921408114758) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 16644104312) (lf 2214797335) (lf 2214797335)) (node (lf 94300641405253634983526424) (lf 14630469686) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865689) (lf 9371927886321861476428) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852433461) (lf 8191201123528620867598) (lf 7852433461) (lf 7852433461))) (node (node (lf 99517413531813) (lf 1008905279020367877) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 9150368781461153497132) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1022420478901846028) (lf 53332690018385) (lf 53332690018385)) (node (lf 3383707) (lf 11006148640) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335877) (lf 3342661) (lf 108864268189756) (lf 335877)) (node (lf 103915728511117) (lf 123151745449991) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 9371972905825460846638) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 1022424878693253158) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 1144040758115811430) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1035951066443415606) (lf 14698569875) (lf 14698569875)) (node (lf 62129454063665) (lf 6493893502061884063756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 981879282806915079) (lf 1269787) (lf 1269787)) (node (lf 11584834534455804051482) (lf 139650460008506) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1117015867454455960) (lf 1026943867054456916) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130775) (lf 882786895388737556) (lf 16712130775) (lf 16712130775))) (node (node (lf 127005338427555) (lf 5637586949) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713432342723) (lf 8412553061706957799468) (lf 112713432342723) (lf 112713432342723)) (node (lf 843875) (lf 1022399588717477908) (lf 843875) (lf 843875)) (node (lf 3326223) (lf 972885277557686304) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548875) (lf 3326241) (lf 96768163708966) (lf 548875)) (node (lf 15637749927) (lf 102263507550266) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 8412697176895033917484) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 1022425977131155478) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1646745) (lf 3391835) (lf 118761215164496) (lf 1646745)) (node (lf 105015240155307) (lf 1008923970718318597) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040730767) (lf 981883680853753908) (lf 16040730767) (lf 16040730767)) (node (lf 2056431) (lf 882806688678707256) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 442373) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 139649520484396) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 9371909862027747311674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811059) (lf 108861046964236) (lf 811059) (lf 811059))) (node (node (lf 12617728148) (lf 918829986595848197) (lf 12617728148) (lf 12617728148)) (node (lf 1548475) (lf 126458199326806) (lf 1548475) (lf 1548475)) (node (lf 6107603021) (lf 8412724223781565628506) (lf 6107603021) (lf 6107603021)) (node (lf 9187586568371679461560) (lf 792716001010778134) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597587) (lf 3457327) (lf 103365904662576) (lf 1597587)) (node (lf 11611234467) (lf 112159246417996) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 7896017207143898185774) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 16845586458) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3359083) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1117012563281772634) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 9371954894725486215220) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 893005) (lf 16845865020) (lf 893005) (lf 893005))) (node (node (lf 810731505810817156) (lf 14630838362) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680279) (lf 117659824472116) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061571222) (lf 1035940071327039564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 90169483231246) (lf 1728691) (lf 1728691))) (node (node (lf 12013887651) (lf 1144009971790233646) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866543) (lf 131956697071716) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321431) (lf 9372026978707803340900) (lf 15101321431) (lf 15101321431)) (node (lf 14093884494345342271550) (lf 127553416003606) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 581639) (lf 3359035) (lf 114361557975096) (lf 581639)) (node (lf 59927477723173) (lf 1117004865827602437) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663115) (lf 8265060175009817395246) (lf 1663115) (lf 1663115)) (node (lf 128108608659625) (lf 1022421580024102948) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 1080989263955099748) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353681) (lf 1026932871938015286) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 1044959922079203408) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 783720902088310828) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 16107044918) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297449857048) (lf 8855473095452583051340) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523817079) (lf 108861181181966) (lf 8523817079) (lf 8523817079))) (node (node (lf 6641602578041397330052) (lf 1035926877187244037) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 810742496564248620) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 1044959917515800588) (lf 6510288929) (lf 6510288929)) (node (lf 3260681) (lf 828759092217905184) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598041) (lf 3342663) (lf 122058407919676) (lf 598041)) (node (lf 130304812884109) (lf 125353386082388) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 9372062977818008420398) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579047833768) (lf 1022439172344627238) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1144046255808168048) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 1144039658134208566) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192074417) (lf 81373255860236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1270064574753816586) (lf 1026915282100977708) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105016045559963) (lf 123158993305676) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 1035953265466703956) (lf 6376087579) (lf 6376087579)) (node (lf 1144050661371723990) (lf 91269397528596) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1035923583082487942) (lf 119855693643830) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 918844288368394372) (lf 918828887621337132) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1022408384810631188) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 13959299104) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 7969840207837843128358) (lf 1138821)) (node (lf 12416589993) (lf 1026922978548154426) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 8855446056262632734764) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 1044959918186889238) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1006739467) (lf 3375461) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 1117010363385823237) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159878) (lf 1116991671688134708) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859755) (lf 1044959920468590648) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 12483338298) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 112161863598126) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 9371927876426256826426) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 127552744914956) (lf 2007267) (lf 2007267))) (node (node (lf 1297089471455625232) (lf 95666437783598) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685058221) (lf 123159932829786) (lf 12685058221) (lf 12685058221)) (node (lf 794709) (lf 9150612001129799385178) (lf 794709) (lf 794709)) (node (lf 2056411) (lf 90170020102166) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3309873) (lf 107763951239216) (lf 106501)) (node (lf 12550791339) (lf 981896877879017548) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 8855247898978539700270) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755017) (lf 124806918242336) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 1026943867054456837) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432081) (lf 9371972909123995729972) (lf 14027432081) (lf 14027432081)) (node (lf 16175177901) (lf 15235268670) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517546404981246148614) (lf 15301640197) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 126455917625396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 8043744298613848326220) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 6789194530728616263694) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528894341157) (lf 837768490630152199) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819308721) (lf 136355548954736) (lf 12819308721) (lf 12819308721)) (node (lf 140202699612375) (lf 1022395190134030348) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555360443678910) (lf 96767358402586) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1630343) (lf 3522875) (lf 7674701321951836094524) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 1144026464598868044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448843) (lf 1080959575597416494) (lf 5436448843) (lf 5436448843)) (node (lf 136904835915945) (lf 1022439172210409508) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11745239183) (lf 3473785) (lf 11745239183) (lf 11745239183)) (node (lf 16174686353) (lf 1117018060974129252) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 139646433132598) (lf 6107603027) (lf 6107603027)) (node (lf 17114718439) (lf 1044959922616074328) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 918828890909671468) (lf 5973155865) (lf 5973155865)) (node (lf 16711622809) (lf 12482936890) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043081) (lf 9372026965513663807564) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800679) (lf 127552879132686) (lf 8523800679) (lf 8523800679))) (node (node (lf 8412526040113757855876) (lf 1116991671687872519) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 8412526040109193527340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062288) (lf 124804099473422) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195149) (lf 855787287454646304) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3260753) (lf 7969930293024530235454) (lf 1187975)) (node (lf 8707709976289488486540) (lf 131948912214021) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1144013269854765108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892971) (lf 16845684774) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 9060139013) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 98967589650476) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973385237) (lf 918836584202731578) (lf 5973385237) (lf 5973385237)) (node (lf 132507057660081) (lf 882782497342226444) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111123) (lf 1080958477495304236) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 139651667968076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 50033349713947) (lf 1080990361923141716) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543863466164280) (lf 7969822183543728963604) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3288670247) (lf 125353251864630) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 981879282807242796) (lf 1630279) (lf 1630279)) (node (lf 64328208785445) (lf 1022425976996937748) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211543) (lf 6936723459416915230756) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 108862791794726) (lf 1138823)) (node (lf 3154485291) (lf 1080966174076698682) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 9150611975841031946284) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 1022407285701640218) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2885902347) (lf 3506533) (lf 2885902347) (lf 2885902347)) (node (lf 105015105904783) (lf 1026940570734198874) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071978771065127054) (lf 8486466143189543338036) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224444023323630321834) (lf 855787289937690684) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1220629) (lf 13691314252) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 123156980039726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 9150611983537613340730) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 7305586271203111387150) (lf 2023651) (lf 2023651))) (node (node (lf 1297089471455625232) (lf 981880385204600878) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564735) (lf 136354072559706) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8486529217773582450784) (lf 1826911) (lf 1826911)) (node (lf 208914994790460) (lf 101165136543766) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1155205) (lf 3408183) (lf 118759067680816) (lf 1155205)) (node (lf 6862972516324592599178) (lf 1008918475777507404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521091) (lf 1116988373153005614) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738633) (lf 127558583386144) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731940491) (lf 3457393) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914660876304) (lf 1080987063388209157) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101206673) (lf 9150666023434607001652) (lf 15101206673) (lf 15101206673)) (node (lf 1080994217999302828) (lf 16845930564) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117657945956486) (lf 16107217008) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279136297) (lf 12482723894) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 8265123241897275113548) (lf 66526963769431) (lf 66526963769431)) (node (lf 958549) (lf 96766553096206) (lf 958549) (lf 958549))) (node (node (lf 88255274414894044227608580) (lf 98964972666932) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12752224440) (lf 783720896786710572) (lf 12752224440) (lf 12752224440)) (node (lf 1843297) (lf 124803965255692) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 114359544709146) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335879) (lf 3350935) (lf 104466221613116) (lf 335879)) (node (lf 103915460059277) (lf 119852807913477) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448837) (lf 8855419035764380090414) (lf 5436448837) (lf 5436448837)) (node (lf 136904835899593) (lf 1022413883576811558) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731791) (lf 3391869) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 1080990363466727526) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 1117010363385823286) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 1044959923018727518) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393365) (lf 94567060373548) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 125356808634426) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570696) (lf 1026940568519524436) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798647) (lf 82473304375316) (lf 7986798647) (lf 7986798647))) (node (node (lf 88858040197222780681601030) (lf 1144013270459334708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 94563637575724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958062288) (lf 1022431474152505358) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162383) (lf 972881979022753824) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3490133) (lf 7674737355146901635140) (lf 1187973)) (node (lf 26941189349391) (lf 136348368306260) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027415751) (lf 8855274923874838855732) (lf 14027415751) (lf 14027415751)) (node (lf 614443) (lf 1022431476434206768) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 126452897726469) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 11543412780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 8412634134196832010298) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8892402629997261095088) (lf 91268860657676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 120409073868939) (lf 1144008871808172037) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548349) (lf 15301640276) (lf 1548349) (lf 1548349)) (node (lf 1126021967331868874) (lf 1144046255204073556) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136905775325369) (lf 103364025614356) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825541157) (lf 131950321729590) (lf 3825541157) (lf 3825541157)) (node (lf 13490512067) (lf 1080958476085788716) (lf 13490512067) (lf 13490512067)) (node (lf 130307766132933) (lf 15234924564) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326231) (lf 7010609514903689986084) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p30801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3abc16b89cc943325bc8dc89a30d361a3c3cc87011d5e273407c827706a2286454f8c7c94330e0c5eb49cd86a2273486e8a17070627224e6ca19070627324b7d1b913461c7438a878b0cca198c75790e9070625ba874c79921d20f124b7c7290d361c545eb831d070a01048dd896f235e0f128ddc2d307892f5e4e689c9070a024c8d78bd7018e09da8dcc9a30e521c743cc871517ce196475783570f1a3a740b0831d1c020be463e83c5070a0b4c5eb4be78e3a1c543c481630f152a7e1c38be69347391438a871d13461e2c8dc868f23762a7c38091c10e2a1c743c586630cca1a6434782d7012643d4028849aa37f1f5c46d87f6953f198c3328797237e1e5c2c884c1153d46ee38a871d13461e2c331878d23721e5c040855d02c238048dd84b507ea3afc27d91bfa38a16346af51bb8f2e3b4c2e88d8f0b22359a54fcaa1153e024a874ca19142e46ba75cc8130f95268e8df86510cc6086c8dc869b0d1e0ecc1dc83571d721c0474584c121d2268c73b82a5050226824d1c79506ae2b6c3cc90dd237628641d289a28f9f1f3c09188b70fdd18660398619111547166af8d670b26131c69651c38f9a233443a51c19da61a64022803f08ee3afc6e98461148146fe34791bd87721bf28ddc69b0d1e43fc049805105592056466881495b72b6456d8092a3731c7434787150cb21bf48dbc3b90f1546d607a8092a367058c04951b185960f0a8d7c2d705aa024a1b4c221070a0da28d6c7970dba11343de87210afd46563cb85830b021a448ca51aba31e161434f84e709ca08cc8d4c22f0065469e17782ed228d454e3ca86df22a546963ca87690dae1eda8d1c3a322c5220e46a8882a343058c10b919f81f6024a42bc86110ad4676421919b918222a2896c3a3225923a6474884f0f5246663868364a32f435446e51958e421ef28b6c38f02fa45b28c9c38f22d946463ab86c90f4d463e34a872b0b094636226869ea3171b8434f5189896a126a8c3c44308e542662188092a12f1e6484b837b21320bb4177914a900323644005185901a460e30c8072a12f1e6434e823b047a425a8c0c80b10932334424517f8d4a1bb2426c89310990ebe3cc83af0f7545f630d866c8f8f1f1c410517b8d6a1bea8bcc6c50f4d45de36a8700916722cc34051758da21ed28b9c6b7089a457a8b8c76b0f6945263cc872f05da0bbc8a4858691bf1e640be85830b021a74397837c8f8b1f1446f516f8f8e23743cf516d8f3208dc1d48378a2d31af48b4516b84620e548b4c0cb04ed05fe3cc823d02fe0dea8b3c6d30df5459636887ba992f1cfc64b51638eb61eaa88fc073223e0d2a2b1c1130281157e362875b0f4d14ce2af808f0ac514b629987210a594586366875b074e1ea28afc6d30d3d4576227844b0065456e89c91598eae1b243d446178bce185a8abc5ed0db2102c3b68628a2ab110c89e5153875e1eda8a8c20f041218228a7c5ed0be207aa457c7c7115e1a02458c681050e22c4470882aa29b1a0446e88eb115d223e470888ea297114c8a4c4510065451e2248445006545163168614a28717bc2f88032a283237c47088baa27f426c45c513d8d7a440a89dc6c50f5144e689488e8a26f20b4453c8d5114d44d647787a6a14b429434051338f5e44968928286a2630e6c139512f819609e2896c2e106c944ae11282e106d944a647588dca24f23044175125905e23044785123821604ba890c34900e6447e4258619916e1f3a14bc0550c320a5c0f5511d808a02a423480cc8647010c10481a503a50c6618c871b0645446e02a820b052607a288cc14d020604840cc91178fd605ce46d880882e305cc0058170a22b03940ca410f8222043c398511385ce0dd2888c7230e5e14aa28dc5130a361cc2887c11b0af613a2886c04102be024a87bc61b085643da7f5c1a503a13f8e7f1841308223f927f1cfeb08323f8a885c6b90d6a19aa884c1ab047d441e2489105081a12141e68472a20b10942138472a2071e64118869ea2031b64221869ea1ef015487b50ff80aa083404950fd84060d12006c00d000207fc0dc50fb845a1af487cc4470d3d43de0f68031081943d602b842b012543ce7fa86e71fdd43c62f687950ed21cc2409c8db1025439e02a90e6a1db082487650ef801a00040dc86ad037943b602a81a503d943ae14990e4a1d3015410690e783da006c04950e580aa082c0f7486991b221a2871c7950ec6437a870c4c30125437e36f83ad0f6d43761aa83570125436e21a8092a1831e5c2d590c0a1b3021c2b050d78dc2128286ac8eb109d434e170875b06da434685e87a88cd319a42c350b58bca1d1435690b4a19f0b9c19050cd8bd6181a865c797088e1612855c797215543261a8831ca18f10bc3c450c587d600ca861c79709be16d4860c44d0afd42e63cb84df0b6a11342c350b18e821ac41c3879e90a342e43e388dd216221443e288ed217f1eac3d687070ce61e7a858c3670e1242c285ec8ed2177238442850b9909e23a41b3870d0f5542de16f8364a16b06dc2fe50b38b2e35da858c3690cee1e7a857c799215b0e3c1ba50ab889a137c2c350a98d9a087c3d490a78d0223b4852c8e11161428e39a86af0f3d4286170836aa13f0bb40f6509d879a10943a483f2a13723ac47450998b0a1cbc1bd50978b0a19a627284e70065199e33380910cd1) (ReplayFast.packedGroup 6 0x20be3478035242624e4911804512de1d0445486b1105e268450b8ad9043e0ac61d282b0905f1a3c49c9223006a22a490981b7105e286c4c689af074624ea50dca1b23d520be3478939244600d445489890d1e484c8f5882f13c147ae02191e9836e4012454c04512de22a48f5896c91531d049098939007e01d400d804301061aa445481e9240a47a44a7898d135e269c169827507461b2410e88e8a3d324e49038a1b87420e9c51248a9807e010c8f492131272481c914882f874a281201ac939244601144b780750036020c1cf803503d248144548985139226d44e885e5044a0b844178364915301d4041801b1272488c01a81e9240a0e7c022896f2442286c4d08a171592087c85b85e7105f07743af86cb10aa230441788a90da60a1c9078614943724e4911803524420b741cf81b71436489c4c64a1b9272488c01a9221036e006c358874100ea020c0f4839f043e286c85b884f11d61b4c9084a1b836e481402191ef143547a68f4894ea457077430a5229807e010c8f48954a44700fc021837f11f227f44da838712a923e6169827a806b24e4911803513650ac636688e8806b1ac41cf804512de00d43b8874113c227dc47c8989044a0b7c85b85e5036e213c4758897104220e42fd85fd04a20bfc1818205083a0ac40a79120a44f08841b2884f11d63fdc4cb52259416166c50747c78f8e213a911c03f008648848f48950a4430e7c903c939007e010c8f48741008a25bc4a7895512da42dc354916e9273481c49c521fa26e0a1a90ec8e7216124ee02190049273010c01f9215122224e44828387121524e6022896f1272020c00d8075008600fc90a81e9240a241448581b71275486e2f28897107217ec17f862b06721e2a7fbc73d0d52179444b88390bfa13ec181493b8086241c49d81dd071e3fda90cc73d242f1aa43cf52058bda481290ac2d3046209d2909c7631d95210646a8841066948462f28897104217ec128920f8c560abc37e51538ec6454a41ec83d104b2304412520da0063dfc17d9044a41706dc7fe5209807e0114263847ca40f0e4c02080430e96433a85bc225216d4816328876514c1480e1578286a4031b4c25e8700a253194436786fc91d31e7c89488e8a3ff169c3d351fd808200fc0c9516fa2de213a28ac5150e6147ee11283a106c947a616991e8a3f3010402191f0a3ef010402182e707260c828fac2ff113b2274460883ca3e700fc02182c5045a09d28f8c35107320c628f7c1dd1ff147b644d88d5104547ae1698043007e47a61cd827aa3cf1a4c38051e5a24e2152463c8d509a6231a8f1c5af0bbd20a64758828a3af06dc72651c383ea39c276ed1d700e53b4e03991d701793b2e36887b69d3b23ac42783649c0300fc02186fd0d2609d25f3c6d3097a1bea530c6cf0c4528663b385530f11268e36a82cb0df925be2f587490cb2181a347c68f12de12d43cb8a190f2e166c4d14a3d9182227250cca370b1a12f451e496f8d1e00fc02287970d3211dc4b789a39456164c530496f8f2e22262cd8591146d1f7e02488d90fbe03423e6c8cd0f9a01ca407c87b032e217c4074727895a1c768e180728d1f1c5450c89a30cca1a3c393870112de2f9c328862b0be61ca4392869b0dc61dc47698e4501da1c743c382d7012615640ae81611c0200e474e8ecb08263b7416982cb03ae222487281b09d7301cc75c81b89dbb1cf435485e5063e0c740d9837f0bf61e7c75fc89b11aa238a74ece01007203b42068031079a3afc20c82cb1113386c0258e9d02a607ac73b832d03f2448238eced30e2a1c7472280ed0ee21e3476e841f02aa174c2568875119a22242a7854d0a02478c20683cd09ea3afa8f1c6990d1e3b2c2838e1b02b6024c079849aa3c3056c04951df910a1fd646c87f4943b157404948c591c2231438849d39c360cb473b472792de268c50c84c10e4d262e50e838313a51c9e38e871513161e3437c872721b91f3e3e780729dc7065c4cdcee30ff11c9e76e8e8b0e4e1c7434d868f00a6014402a80571c36379473b82a71d9614c414185071335477644387eb91b61faa5f2c38317c9476e5ed838317d9476620d854ea3af2f5c3e551d59016067a4c5c4c11315474e2c691d293171e1c37c86650be61dc425a83f51d3a3a2c75f898b040600f4049814302ba058470d8e01020213ec09187eb11b6211c1a4834b065a0bcc17d8e770646397269fcd5d0b3634fa8e9c5930b2234aa4c5c68f00a21a6c02a82a700a63a747458e1b1bca39dc1968283131547460808134a39f057409d47d7832a05ce0b987d6a39b103425051cb899e024a8e4c8ef238f235442051c58e8a470646a88c7918e1c428ddc8cd111146e640390ff91b21f7a874c19711123b8e466880a98fb466c42a4be78d321a3c54f4bd791b61f5a54fc05100ae126a4d1c96f14321a3c37e86fb1346010c0228ee31cba17d475f49fd870a0e0c4a849a381f61c5438e878b042e2f9c3ca87250d1e1e6404990ff0046015c311835107720b4c1db89a3153e287457489d313fa25d40db838307463ffa54fcee31cee184c765496f94321c9438e868f0e2a46e44b786590dfa1bec303878b0c12085c07d80450126008c4d1c21706a20b4c0e7496f94321a3c4b789a3042e199437e4a198e3a1a3c38a86630df627362198788934725bc4d18a190f32)) (q (ReplayFast.packedGroup 6 0x490e32586210c4e1a0c36d9151a2a2490c0f4524b8c5614dc3ba5249a2721e7a923c6db0c4149160be838f212d490e0d28608a4831b5c3b48429086e188291fc55b0caa1e2291ec86307c148ee10781e8a4730f7c91bc85f00e548d6057849aa467225446746078cbe181a918c8c511d948be19c831aa45b02ac06c522b8f8a2342914c11302b604ea913c4bf0bbd488e10d866aa4431cdc3178776a43708c41bd466f843619ba155c39306f50aa615482ab046a07b290bc1fb0f99485611b8374a4273fd47f887731fa920de3e5883705794236355908ca42312cc2218496a41f0b2416380928dbf0eb436f87baa1bf1dac86f5209889a15fa903c6dd0b661ed28e8c76b0b7623e28d5c21103ad44be10c866aa2570b441678092a21f044c09d51078e72150c3ba42bf8f9620dc15f44e38a5a14ac271813aa1a716a4863c4df0afd42361ee85f89da708643374a1b8ec623e224cc691093127268128613211926861e6840c91f31b743da48eb8a761dd2470c7452435236e01b8ed291b31e5c8d540af80a202ba46ac5eb1435113e00f844e8cd31e5c33446078bd6181a469c057220d23361d190d29197179c86348c982722722461c04b23a1230635b88f8917f1adc90a48b78ece268245ac6bd225d22ae1d0912a9147144c88745f98bca17e2090c039024106ee01d81ba837b00ec0de41b9807606e21f0c03d07c10f7e01e83de87c700f41f140b9806e02e205dc037017502f601b80bc826f012c09b4135809604d2099c04b0265049601c812481a7012406940d18092034206ac04901a9078602681e083c701340f141df809a077a093c039024d0f9601e83e4837f00ec0df41e5809a0792091c03902450fee02783fa87fb013c1fe43f9809e0fe230ac5e70c29226647088988fa323ac3e8489591d6228a440c8eb1101219645b8864902f22dc40b47db916e1f6a41ac8b710691f9645b87e490ef22dc43b486b916e21aa00ac8cd0029218646688aa903b233440e47f9919a1fe23f6c8cd0fd9209e430882690ff225443f48b3918222ca456c8c1117d226e46a88d29077235441d487d91aa21f2433c8d51135217e42f8866911b217c446487b90be21ea437c85f10dd224e44988ac906f224c41b481f9126207a40cc89310311f0646d87c090c7236c431485991b621623dfc8d90f7d206e46c881a8e23232c38847d391921c423e8c8c30e211a0645a868080e71f4c03947cb8fa201ca3e4c7cb00e51f0e3e48072802b1f0c00a47c18f8200528f9c1b30bf9451636185e7228917ee2f285fa8bfb17942fe51cf80a6473a8f8c79524253b2e3ca8eca94c317b45304973896a25ca427c6b5109d45ae35e916aa3df1ad490451658f2a45928bac79522e946b62dc91ac875f1b7c1d751718f2a45c214bc20b052d45462f59150a2470104891456380a6158a889c79922253fae1048feaa1ef083c87b50df8f2a437a0f4c05503d107ae02a81ea83db01540f641f180aa07c2206c05708191ee63ca87b88f6f1e543db47bb8f2a1eea3dac7950f691ef63ca87bc83df01540f741d1808607422c1c7970b0516063cb858086fb1e641be45878f2e161a2bfc7970afd16163cb8584836317c40d843d78bde0f5a314c5ed0c5104f6029813c8283014c0a0413f80a604fa06cc05101b1033601f80cc825f0104097413b80a604ea304c5eb0c1118362f5860c8c4f17b431346258bda1892311c5ed0c4518862f68620839f010c0e741d78086075a0e9c04303a5075602181d487e301141f843ef808a0fba1f9c04507e50fd602283f486eb1e641ba43778f320dda1bcc79906f10dee3cc837a8c1717ac305460f8bd6183a4b6c04312d925be359896ea31f1e5c8c7514f80aa453a84ec0452139092e12582471df947ae1c783b08f7f1efc00a40af81b202b4057869ea3d310342f783d30e61473627084e30065456e7ed90690ba641b2873c193031e029406650c78d921852856c7170e3e1e22850c05100aa0a9a84fc7490cb21e2250ec6ad036e094250dc5f10d2e074c13a47939e960a0c80d46078e92431c303444f8056113c8e647918f221c4c3c949d1936a17824e4c4e3134126d62ad8a1c9343156429849738da6110c24e496d80f6008c0e9484f8da612d438040358d1e020c0218075008200d44d186511342213c1bf922312a30d4418c484f8082010c8f8868f010601d401a89a30ca22684871804512de2544358884f142e27244fb8ac915b208843a083a31369213e03f80830102268c328808521ce01d416586d51342438c4e882a5043a1a7448b8a1b109e26cc1d1896c909f1cf42f286b1036e0b7c4b99211074623ac4fd884f11861d5c1b5871102ce15cc269858513dd286e39e85e50d6228144ee8ae705ba1d7c0db921111d6213c46190a10e22059c2b984d30b0a2aca4e8c73d0d62268c32886d521c60e7c4e8891692db1ac439e896d13a308844b989dd13a226d636488e892e708840db82df1d3a48424b6c04323d226d24a8c68f010601d401a89a30ca2268487191f312a225cc4aa89810e82254c1d1915b008a25bc90b896c93430b2c36a823707520a9484f90ac806b010402191f1006924ee1d283a1140924e64a9894f07422552417c5e70d961d7c91540358d1e24e4022896f244600d4909882f130a27244da89dd0d5222a639e82250561) (ReplayFast.packedGroup 6 0x67440487eb0241017e7a9804d1e6a013c7a78a910c22186c30f939b00be3d5a08bc84923a9017e6f18de5022a4e640268f35009e3d3c02d805d00c2017c08b8f410ee62a0409e808f02b23c6c0ce84f910163d3443083cd0c8a17cc1f9411782b64c7409e82eb022e1cc2548cf53009a3cd40278f4f13423d349d090ed21ee3cbc3068f570bea29b4548853b15a94e8687b93a102b61e429d0c13d21ee00b43c8939f841a07b29cec10b02b204f29cdc61b0c3e1e229ccc04f1e9e174c2e48f51090a3d52891c15922454e5e0d281ce8c4f082c10c8626a72b074c19182150c450bb6176823b06e948ee314923b0c414e4e307821521994e4635c83eb0c1d4e3e35e8278a6871cdc9a1538d8ec64dc29c5c0f701f611da9c4c6f70de21a7a9c3c4470b0545263979148a70b1a7411d823d0cd14e0e1d59164a703437404986650f214dfe3ad87a8a66b4cd4467537d805a074a9bdc6cf0ca21bea9bcc6a90c5e48ba402c7e510094dde92487a6a6eb4dd43c8855b0aba1c168d787038e0a1a0c3815375899e175426690dd0f214dce35a84c70df54dc61d587b6a6df0b743b087d0a6db239445686e8a293161c2299148a6d7137c295536988161db429551ff8eb247fa9b3c7cd23a94d9631d8774a6c723bc44d8774a6c316a4855535f8b524962419c0e7057602e45eb8832a6834d043ba535d8f5219ec1b244ef9076226c8e0830109de1de29adc777113622f29acc6490d9e1bea9abc6d122e14d5645987d2a58b4b143d453538b664942929d25307de0f3429547b58b5a1ed29a8c21503ad4d3e21883f4a69b0b743e8534b84420d929a4c62b055e1baa996c6c50e9e18ec99687a8a30f12cc8c3522f91e223bc51e889b0bf61ddc0d9922ea68f1c8c18d5339a67223c29a2c1cd0d7609ca45dc89911754b5696a88eea68718ec2fc53419132234299fc6e90b9a1dd2955ca3d25554cf6175812b06394cee31685f8a67322b437553378e421e3a99ad09b0f4d4cce3a083830f3d4cc689f87a6932726444c99265189947ce1ec91f2a65f059c1b6528b8d764a2a996d13f0dd142ce8598da6a6534ca45fbc5970b1a2fda995c665006a024a994cbf90b22303297bd2f707dd4c9e3c0877b0e6114be0168027027214ba992c0df03294a7e17d81b8a20344042064115822e0454398486f88861b8494f47e790de1f9a94bc66b252e19c223ec47d0d1211d2407c0ed101e12a2991c2ed04760dea990c121263f0d143f8c84d0fe14c3620883c702464c341ef41e18c26078298ec15b041a0d6298dc7f502654c662ff846b07e14c5e345869d08f14c56874854aa6270c3c09753118e9a183a24fc86f0ffd126624c849e90bf0f7c42f87dca12b03ec26849c993924252987d30709a10046099801103bd3026341869108f1300660085430a7e2fd2600cc010a72302294fc6bd253d4c3642f87f28fbf026c3ef530b882e1f32984c6890d3a09ca983c46708de1a7a982c1ff0076012c0a49182a607068c034806b103e213440c81e3068e18bc0de5301888611e297fd19b0fa54b6607892d8a5fb180c1f952fb8482074208cc1190e614be60808122a5db040497641a98352074a97bc4b30ac14bd610481e8a5e714042b052f18206048a977c64f21314bb646192eb8fee1fac09152e9801602ea973c3cd1342192c1f9470f812e1c3a3f0cbd70fc14af609092bd02694b961968b28a5c7025c069470f81a21c3c3f04803821205bc09a87f910051c3e5eb80ba8e171c2c38792e18f524b7e85e8364a5bb08440e952bba2ba4aea84cc04521311c9e20f85d301da1c9a96dc60307e94b6605180cca5af110c92752d591361dda969c7d1119d4b4675f85f8a59f04240994fd181c2037c7e852cd81360342965c0ed01c63c92964c7f90265224e01c803d00763daa43cc89310f139b67618e6d0c263b5a963c4f702454736358873f0f3d330e8e68cc30e8e36028e6c7390e763262297d1cd0a5d268621289a0a58b226c47752c3834606e2960c26303a14afe09092bd8fd61fda95dc6d90d3d4ae636687aea56f20ec18052b58402460a959c3ab071e0ddc1bc87230d261eda958c74f0f554abe089813ca55b0b7419a51338d9a44ca955c1b30bf54aa636c876d08161882953c1b70e8a17ea952c38f077d4a8e1c190b6a4bf0e3492f52a18ea2470294fc22d0d3d4a7607280bca50f0e4c943529b8dba1eea938c7b90f761c8c93852558966110c36c9254a5331d3486652438e92490a94bc7650c5131a63668c68a52b0ea494252938ec64a3a948c53b0a1d4a3e3a583510f194a360ac813aa5170734304519d83ba20bc8ce8332a513179c3af91c0a50f0b9c1bb4327864e4702942c23722254a0e44d8778a503032c35e822d058609da93fc85b0fda048293ec7d111b949ee157916aa30b46140ca5279812202342b352778dba1eda864c74b219149d61708366827f057409f5273841a07ba938c69306e949be33c87a6a4db021c268526b85ce0c7290dc395243549a60e686bb0c1d499e35c83f2a4cb05f484b5263888e493a930c17d2195497e1188374a4bb0b9c398471d8e3a12aa92dc23122254966223857ea4af12cc2ee52438eca490a92ac40b092d444e1c59112a4a70f441f752518ed21b5c3da521587524852927c6bd019611e2926c3510f150fde31583f70c41))) (q (q (ReplayFast.packedGroup 6 0x4ccaa26c73526ed512e11288cca5f3051497c488ba306222c2a6544989322684a0f84430db21272a23c6b30c11511623680cca88711b41f75441a7e2103208cc11b023150fe231943b812e50eaa1ec7670acd50ee06e80baa8731ae4304425d84ba1a7aa1bc03d0832460a3efc1970fbe201aa1ac0210032058421980929b4f369c05d54338852024a9fcc14727f150c63bf8785021d1f763ee887b90f612a2a17c45501751bce22a83ee84f710d435d86f30ce109c6138868b04f550b643483f8a857127c1fe54298ff621ac1fc4115822a152aa13c43107e550960e7805d03a5508e0b18787086e15926d0cda103295086a038120a83f0f3421283eea83b10bc2b0446181d2118405d541b813202eaa01c14d280550663b585bb0f71505e2b78b969dc7051c7718134a82b086c049541382660d2442687fca8230374387540f812e0374068540d8cb21acc37e540b832a46041a454098246501e3f5940590120652a01c1012781500610a90f4a7fb2f5c43193fca7ff25344a58092a7fb11941ef800f01754c2e027930a8623005c00f8092860b0c4418287308fe31fc4093485f8026002c232885f01754fee23280baa7f3012c8c253f7879e0fc2189c04f078e48e2183c12f060e0c4c39853f5897e26d29f9c9a127e31b6431153ef896614ca978c14d25e1029e05380a90d3d4fb628e93e2a7d710cc0ae851d0ac14fa630183f09e4f03b40718f26a5fb10c497e539784124e5a9f3c80b03291f3e01c87cea7cb0f1c30983faa7c7057495753e18906123c34f53df8932110c24b8c0927631b849d853dd8e6a1e7a69fd1d31a7d2f9e3598be69a7f34fc2cb85991a514f6e148829d0d3d4f6608184fb2619119e07c8467015203329ebc10305f604826a7c1f91a9d4f562e784f726294f4e0ae851d02794f4602693cf8f964f364268344a79700c401683f3011e04ba9e4c14702123b8c09951dd824647742a553c78226473a86cc08b21b14f162268584a78707d40d181bca5db051497653c1832e445c09150db81f6436a9dfc03d0836460a9dec09b01a522962838e16913317ec44c88a4a77702ac8a153b78d2e4eda9dccdf51c963a3417e8df29bbf037c6ef53b784f24e9c13b53a58c6635ba9cac46101d202f26aac2f9029e04826a8c145020204ca6a7c329068932d62f68cb5272a0f746aa862d1aa132d631d862f1a9e0f746bb4cb38bd617b46588cb50c6632ca8e1d3a5238639629dac2fd25854ece07893b1814603629d7c043007e09e29d6d1830ee6212c1a553ab81ca4ea604c80b8a74f17ac2f892dc997f05842b34cbb997e32ea6fad3a71bea0bdc6f653a785f20bec72653a5840207ec7234eb983463ae29d0d3a10f914e8e07280ed1b954e863f581269d0b0c3c4e04e5f9cbe3a140fb8e709cbf08140fd8e5e8a3310a428c53998df2488a996c6a326594e562f585ed1afa35e66b9862d1af14c766998d2f0c5e34b28efc13523be152a65fc62d197d4a2e87f80d29b4f05cc0cb4da1a636201a4e0c5eb0be227026cfcda11b3e18ec6d34da18c5e18cc6d051d5a1aa20e271cc5f51c7145f60a381349dab013c0258e0e9d9b03ac15f4e158ba2173c7664d098bd617c410a81d295ab17ac2f783f291ab01fc04480f901f6235228cc5ed0bde14642064a9197ae02e2540cedb1da2174c721464580821912536ce591bfa0bec74b4a5b885a0fca4ebc42d01f211b426849cd8cc61bea4e5c71f0e2e10d44e649c18426074a430ce371c620bec6f547f39d8a3b542838e148c8b043405291428c3b17ac2f6808f011a19aa30cc17b02ee00ca300c6c50e9e1ea22e3c74d251514a62d385a31a15049668485a51a21002602580091e41017e30c854a80bb1aec866405988521592004c05f009e3d3c02c85211ea6171c3228f1b00123d3484e83cd0c3e1d34300861d1ead00263228f1b009e3d3c02c85211ea6149c7aa850100be013479a84f90012270402e85290be60c8c79785f505f63d5c7a08783263901762e48f2a801313e42808009000a017403082f3024a1fbc3f98865111a0f7c2cc854a8c8b171c0278f4f00b214847a9805f009a3cd4891831706261d2c3a68f2f1e82187c7a686451eae083c8be46458ee617d456a461f879a0fca2e3c04f1e9e01642908f530a4e3d54280804d1e6a100c2158427084a43b47ab8f511e9a3cbc2e385f509ea14a6004805d00c2152c1f1811590ca222a02cc05f009a3cd40278f4f00b243dc7ab81151ea6187c0478091084a04f47a6802d0226042c0f68f231e3614a427c8a8114b61dcc29f8f41263a0bcc88c8f2a8c3f04547a9804f1e9e013479a90f71eae187c09e815902b63c6c7a087910ee613dc540461f80be013c7a7802f005a042c2068f1b0a5218743a683f31e9a13e45408a6d0ee617d47a083111e5d187602f804d1e6a4c747a087731502275c27c82fb1e9a3cbc30283f28a53013c7a7804d1e6a1874389874b213a1d249ca8f4d1e5e13e42fa8a6c822b013c7a7804d1e6a43dc7ab805f02ba10a409e856502161d2c84e87850e923c6c7a68f4106463cbc17d85f51395017e0268f35009e3d3c6f28de300be05742908429027a00bc08a861f0819017e02f8f2a8a4b113424e405f809a3cd40278f4f1bca378c02f85250a521cc408a81ad0c8a07b4046813a8c8b013c2058f4e8c37) (ReplayFast.packedGroup 6 0x44dc30a41c781963ddc0e3551f8dae1da431144ef8e7213baa8ec42f07dd3dde1ce812d2a053dd67bb8f74838f1af43498c09271e4ebc0e390e0aa3716cc3dc55198d121a7413c54dfa9be0602a8bc043007e09c2a8ac0c901860362a89c1d90c455436988950d0c1154461e8950ca5231d4c94854f3a8ca53caa87c68f0b8e543621883eeaa1712cc9805509805e0602a83c119030143e635a90f8aa0b03dc066504983060c3c1384f7789ee13ec8244f759eea13d47bb55038196064a919c1dd2465540631986eaa70b08dc1bc5149a70a45241bd54ff8b02160c397869d06f543163a690c4a9fb1c842c3446988d211c434f54fb8d4618ec9a188bb91761baaa7cc68329ef1a4423954f5885e0fcaa79c1c5063553c63b28622a9df064c07b90e6a18b1ae486690c50c1153b60e2803290f70f3c1f7407390f601ca212c7490c96490c304860d084a0f3435c83eea9d71d4c29d8778a9d3058409754e781221592a72c4a308f922e644a88b8a46b1a4c34b869d2469532ea65857ea9c718cc6d654e18db6079c0d893510c450f561ea84e8a22344448e78534a4671d4436186330c2a48cc3bb54df805613a2862c1c521894e4e3079393039d356e3a787591ab54aae31d87370d464ce430082af11e24aac13954dd85a61adc38054db844a0b840ee884386660a1c8938842a68f1c4c9a354afa67252bca6054d987462d0a123ca3d115a17ec12386eaa9af032c0c854d58daa0b1435b86fd04e618ac0d9914b8d521cf42fd42eb8e5e0bac8a58586a9a7534430c85810b06139c2298032a9a31394228857ea99f111c06594cd8d7a11ea1e9c03107a6529a53ac5ed14ea450aa65c72b0d3d5326173921aa62f131c065931708fa47cc45a50e189924382a63c6a30c7628f4456934308be1ba2a62c45108a6186401990fd8256063a15bd4c50e5e15fa15ac319261209c40c1858485174ce430082b5056e23c487e9127009a012414554c58b0615fc38c84e50636070430c50fd8c0223c451e934311de226c99c863b0e9e53043ba8157277e212c87e54c38da616ac24e54c18c764b5696a8600a43f077490f94b2a6731b1435186010c764ce2a5fc62f105d3a7635483830e820b7c90c924911ba19ec74e54bd845a1adc34f54bb89664b5a9afc4df26bd4b7635e938f25ba09da9add35b0dd52266351862d113252caa5cc387043e0acc8588a1d296f209c4735249a4921ea28e5c4cd239552d69999197254552ce316882ea6970b7c1c0934aa9630b0c1698c56a95f0abc19c83bca74b18ec9d2532b867a1d543bb530f81f24c3a95dc66326551a662f692ba81671a6405954a58d4a5292a3ac14d28e94f560aa93d486271044189430782be0c1a9e0c14d27814bde21392f6a643053c990472782aa1c9a8f4c05723d143463ad90d084670e74119470f81ba1c3a771c1091dc551363a7944ca7fb03949fe54ad8b8a500a294c147032d049629481248a5f0204297532582a64c92385c6790e15446601c9118a9530b84a5454a78dae529a9bfc6c526fd520e10c9482a8fb108ca3e5477829e51daa37c42d28dd4f5e0a793d6a957038c966549381c603429f2c41d27c94ed60fa93b4a8ff053409141e183f6078294fc1ff253d4b9e21892e6a47f1d9491f52578b56495a910c75124414fae0ae9492a7d30854a3f5319886a4c629dbc5d527d54d6621893e8a58707d496148d58d0a23529a1c6a326854c4e34293b6a5c7057c98952cb8d664d62960c0dd25c54a2e10892c09fa3038c7e8528181de4b2a465c39b250123263ab88ca91871d9c46448a3828a230a418c3d111450af607082bd251620c29d8c0f12761002602480088c3f109430f5269885e2b52347c74d24d11a1e343868e9fd7010c7f550d18746434489654a984420e8c1b254a78ed248ea853c5e7214e4562059c11901660602a32c2eb28c9469e8a391a702ea0deaa52d24926fd47760a891dca353032c2f5844711b211ec34f817702f60fac8d454a382ce2362119c74d039a22d49c88233045e00cc175812b06415286a5086b117f152863528d6b05a61abc4278d2a8ce719cc33b92e0a93f10dc2b3549d905e35a28d9c2172365526e36d862487e30fc401580cca93308440e75497886a1be4a4ac2190ce1524e291813c822b173408a543987de50e41f9549188661592a47c6e124595236048808b04c64b0401480cca917024404781e9005a04f2a44c04b02961f3294cc1cf25320742a43c1a3037552163a48608a9071bd413282d8a9031b8424d52db88624b6aa3fc60303a54b1e0818151258d51f60ab87730a9d51ee079922ca8f30004001816ea8ef0bec093470f88ca1c3aa3ac4fb278151ce0e8803125f951c6341869304e551be02280f908da024c01283f0906b20d4406544581f25112a36c46d283d436e10c90daa8d702cc058869ea8d311fc34f546781f6086437c82d8a8cb0ba401954638062074297ac1a525e90f7e36984430d6a1a7a08ac41909ea117c08a83dea8c31dac765525d8f324972881d21b2206517e0bc8175228525ce35a844312e651769ed945b81e602baa2cc7190e421e32a2bd0ff0fea0344005813291e723cc3d6527591da42ec93a54558ca21e42933d26708f111d623a84790d72187a99dc6a32675514e26f85b70afd514635a82190df24264239544f8d4a)) (q (ReplayFast.packedGroup 6 0xe7c5ae82e12ba22c1496b92538b362dba69cc59b1a7145ee17095d0a2d701e409750b9842e443283dc08705b13a06a0f95c924a5363e169916a9b130d3c1a691af0126132c38043798b220de2202c40507ad13ae95b88e286f32e5c275838f02fa0ddc39783789b0f0e9cabf437982fa563c1bc4d0b858627ca326c64f0c9a024a385c33d07460b843a7935d0e1654f2674c3a305c215fc2c2859f02ce4da43d54ce7ab721802288c6330eaa229c44d953906521dda275c4eb16ba144466dc591172d066e3aa853b29d60cac2874199833201a40cd4511a35a1442562c5e719b514465a4877119ce14cc39c875505c20e8c6c484d50a7614446d58ed90d4a470496988e30c5618ecace93331b4a30642e38cae8a230e8c1d08c6305961444561d59d0b3630644658d4a8a231b8c29d84d507462b1456183a105c21d5439c88e511c62094441889b238253ac47585e50cfa19d4740832b06820cfc19e862b1b4a144465785c70d66105c3a68c19106e18241c280e70366095a673d56f16920e8c5d54ce5896a45ea66dc63325a52a6e4558c7d105d13ae2758d0b21862a6a666c387249113ae2758a9a98eb056c09e470d8d6656d2275d1ad0e1a1ce43b890c30a66336c3aa8c751d6a41ec29d8d871b124dfc47784eb238131d6ad887710a665744ab4907a8817137c2da840b217127d636a90f893e708b49a2470d8e721c3417082df13e627d463a83991b1e55bc675905f070a2f846738ce9295e33941198ccc99cf0b846c7956f19ce33aa6c7c2e119b71dc429995a719b5339e17082df18ea0e644fa89f30e1a1e5c39c8ccd1b1e339c2f686cf21f2559c3d587a90b3e1b34a6982351879559e35a879711e223b451e87c52b3a2f84ab394cf01961aa48f94d8f873227d44f9915911e223b451e87c52b3a2f840658233118233940d9862f22952a6eaba8d8f2ba2164474f8c0d2b622a6a74fc59119c1342e3b885332b4e342a6c7c5911a220b846704a9bab961d546888d910d4a57446068a9b0736329419e838326663a7cac24a9b95363642276c7390c7613b254dc3992ba2303454d8a9d0e7234fcae682332b9e363c27584f12681574611083852b3a465c1b253418c764d049a155cf8d4a2a6c54e87390fa647044628a3d11c62344ace8c0d0466363c31d9558ab9b2a6c54e85e51d3e363c1c282331819572e1709574a6d342f41b6440b8eda102c9b495c9a78e14d2ae3c20f03dd57160ee9538ab871d3c8bc55c18d8a47faadfc2cb109d4b4e39c84d525a556f62f686671dc156ee35182b3254e47b68f68a1ca6ab0abc19c83c2913b06dc953889d0605475616f8221036e0dac8ea8302a2ef0b2c8bb52e1874a1b3411292e0a26b4d548e0856d226956e631d85e50e9e1ce447888ef147a226c27691c0ab6f435444b55b58c921bf2ad9c1b71fed08e636a87970d6a08e2ad8c39b05a60f02ad7c69304ed56b635990ccab57554447755a98d625132ad3c53b20f556960bd84530b0d492e954924b26d1568e8d482d30d2645a2ad0c62f254d0ac61c282210d620ac2acfc5a7171547ce8f988c08a1b111ca2943f78ea614ec26a8883113614341fb88eaa543226c39c87510c664a842758774ab3b0e148e6527d85be49f4999559b8d6252d2accc20b05b1565e0be921aab2b08b48c6432386460a9a8b8d4530d2245c29abc5b726ad564e3b5873086d3465c1b44ccd8b363332a76d50d29d9564626f85b70b0d563e34e8584ab1b05f485c558b8086010419055898b721ee2ac3c6cd24915616a9e88e29163179c36581dd1161560e36984b50dfd560687f80d4aaff1b343d4557d8d8a1a94924557b8c764d0c27a8774a6bb214c9ae55798e161c448e0885726bb23bc9ae470b8cfa1c2aabbd06d20c613e47bf55758b223442a5ec6d5297955ce217856692e725cc4275571a8d60602943c17d250d55be3b585b70f7155b62dc88f8aad713bc47155698a76301a8b8c5b722e1559e5f089f513e646a467242c5873a0b1211cc4472196463c27284e704721a7a980c6b5096a4c02a97c5bb171511de25a844308ed0b16162822d22d14b5e25a92d6a2070e741738231220622d40e091a6984704040a2952e983b30743178c22aacb546423d534d8eaa4d32ab1c6d70c414b4e3a992d311d5558628d8532aa1b0114021860ea9db53b4a86555f80ee00ca948c4d5252155762238478aab705f411b82aaaab31dd427a85f8a543179c9504d478b3616446a342eb85d6555e34a87309117108c44542eb85d20baaaaac6d90c41554ea328730aaa31cfca90c4d52a410f862fa83e0aa9f00fc020818caa9b10849b353938e924e4a99bc719266d0aae17382aaaa9710843e65549984218b461255478eca1882aa2c71b0e461e3aaa1c4eb0ef113b63ba84ed2685550602a80570c5154063619500aa7f16445ce553d8eaa0b74277553b834a07aaa9cc6c30c661d4430a553787264992a9ad1b9032d54ce0a3880e9b4f02640728da6aa631ae4866552fa57e04ca30dc103029a186a88bd117032d54862f39520aa5b11342d58582847308e411a8032aa57114c22894650066070418d5523888e548aa94c12b063123ae39c88eaaa4f1b8422685ab29a608d4a6554eb8e7253aa8c6c6e1231954961ee9342aa4712cc2d586e1092d23ae3a988eaaa431d748e05137850e) (q (ReplayFast.packedGroup 6 0x2f4c2f287370d5653cc6428d5d17f21e5c16986b729ee23c44778a3d2382134ca578c53045a09cc0d985fb0c5e35a42f6918ca9ef1e5c8ac8d871ad2314c2f69594a9e72f441ad84cf26ca2e0aa57c225254210ec674536597a20d6c267935c8bbf12f42ef535d9a7a2dea5e9cbd106b6133c95687a11ae2359c5fd897905a656c41c183c519260ec41a78bd28aef15dc8e052ad870a25e2950c6cd044a22ca91cd4af10a5129e39d932a87930e8c30088f1147a23bc3aa82e10bca1cdc99c94c1265a4d0c8e080ef06820cfc25383c9247145ae39b93649d6b1cdc1234d898aca352e35a84c7086e10bca7b93729a7b12f43394d3b869e2a2a672c34f2395321615a8d6a983b131ca794c1b8d3a0a9a5e8c37f12f31d5439a84f092c31b4c672470b844253f2339c5ab0bb913c617083a30ce61e7c6a58d88899f133c89690c305c20e8cae8870b0f421dc427889791a7654f41e295250b3e468c477889b0b3625824bcc7a10eaa1ce436286a50c0223c4477859b115a226c4b082af0dda128c2f085370ef20ce41df83b105862bda4b0c3c507820ce4a758bd122d63212278c7a10eaa1ce43b884f115160ce41a7834d2a4a167c8fe91a311de226ca7587790b3614dc2f084c71466472a278c3a305c21d5439c877112c213c419c9525076e167c75a91a311de226caa191c089e32584157877105c20e8cae887a10eaa1ce41df83b105860b1c149828f053634f4223935d0b3e47f48d188f111de23b4456889b217613c44bc85e10a6e159402c877500fa10dc956949b183a339c9508c1a92f3128c87089790d8a45fa278c4470f2e01e40968193031e02940b3817722860db434f867d08e2470427984f11f0934f617083a32ba2166c57e4bf1810204b4a7749618ee20b841d195d10f421d5439c83c507820ce41a7834d2a4a0ec42cf91fd234623c447788ad113653ac3bc859b0a6e17845f888cb12c243825f8c2e1074657443aa8d3d0d4a339c5f8553d85aa0b4c54583590102058c0af85e1098e53baa92d2ff02c6176aa7ec6c521a14d7692c92ff0bb61c64397935ca9e71ad48bb52ff8bb652442ee523d84b2099434f47c78f8e095269bc3b107812f4e11695170d6e1b548bb89a304e642845e946538ca61dda267c4cf29d931362d78c1097a708548e54bc58946514a2f4c3c522360efa267d12d05c20e8c267870b2ba22f4c2f494fd195125a608694e88bd30b4c35b9200899f17a426749678d9e4dca267c4cf1a6d1516467909b0b36361c62644cfa25a133c17083a32ba21e843aa873915160ec419c834f069a3f841e095b1247a0abc4b4896312ca259c5e2877923961b3411285450a8e41e442180ed03b64d9a267c2e1074657443aa87390daa0b2c1e28339069e0d3491e87770c56268c381868b0d6e133426790a112ca024a91ec3a3119e426c2cd87ab0b3e30445b651198b3635126c1c5e725fe20ba329c62b23961c0a201c6530eda1b3c20186209823131c2ee4a8b878a0efc43ec2cb076117a617983a305c21d5489687390d8a339c30088ef10fa5744352859b1822360c545864109aa14ec8e0867d0bd239044669119033213fc91e880898231ce41d186a50eaa360c31583a305c2166c6738c110b8e52ec6a04c118746166c17095d118222fca6c1c60111e222b436292d50dd60ce415783c49a6f0e8c17095d11826166ca798d4495172a2c5468d83180a08cc69b54fd87460b8430088ed21765744385859b17a6321c46580cb186216040c84c118746180447782e12542574492a8c10a9e7232ca6b8c5f298b059ca254d3b8e162ce25f8c6c517e234eca8785c709ca11443158ce90dd608741579344a8971b34a2553098d121a749d7869105864c2485081c1298949562d79254a9db16445ad54538186112423c517b8d72451c8bd8032a6d305f4a96535d869e058418e52ad8e9a4cf435c847908e6030c1f594f3006545ee1f58472a2d7232c1d8512d856a2d22740c33d255936ae359874d29d913b644d87390bca13b26c4c6732491352e46e867b21aa44b2276c4ed2381352610f82b304a525ce3698972856b164415a4d398e7255ea67ec02122d5336e0be954f0322425c03b80cc856b0ad41c78b97126224d493246698da219a2627c2d322d21a4c3344ac38b721134a7e956c8e1b1adc37e466f8d9e1c3215ac2b519b519a635b82d30dfa537421a839b1b120f122c0c16711550de6389956c856b4d741bc839f0ee245ec1cd8ac3075a2d741708cfd0b022e9c3528669189e171c0e6950f0d1e10c401884e5079a529c3378ed3056919a65d185e50c764b4c69c458186f20e7c26f876b0b6e56945d386a50b0219a4627cb1f296a2cca334c4df0b8e543c3478431003a009401884511d0219a22c0cc4f1a921b1c11286a50b6e137c2f294530b0210ec0b3868110ae22aa67ec379075a1d541cf8739088e533ca29804507b22e9c3528935163e2e2ca5a853b16664d041198ba2958745ec1cd935d0f2e0de41d8822d11960b0c67e93691b56352c56188e5147a54946d285eb0d7646329b4c37919fa0b841d8822d26d24d145d38379073e4dfcadc8d498b363522a9cc6c52949544e36b87692a25091e31d8246a6d34da45ae54af90760bfa9b4cb330e170e0c3854cfd8b3633f28bdc379073e2d748bd8b04989f166c627535d86f2) (ReplayFast.packedGroup 6 0x874112934505a631421b6c36112f20e0c19a811486c308a4115812b12f20e0c08a8bd10196533c0228361039a08cc460859714f50d861b0944b02ce535a1b0d4cf008a232c3cb86bb186e261cad14229845604ac4bc83830e6a04545e8875506c208a46948c870a86171c685862b0a8a1dd2114c6bb019608a43a681cd2a1a23045558232858b20d40ca422b822a166411586a90bca04ac39a811517a21d54170836d079e115c8d182c511e223bc46394ae88af16942cb90c31a4d0b161708755022a08ac5e8873502560db41e785e5234623bc2cb91c1296234c45158a2f1892134c35b82c4879f16fc69f436d86da111c93194cf085a0fcc1e88ce9043a08948b4859729610db635e80cb11961aa42c685e506da361c4788a3d254210ec2cb847b23e6358a1b6c58d25ae317a115c1150b320d8408a87550b2e08aa1b0c58d02290cd62cb8c82858b08b44f94229a5ae32a2095c97907061cd408a8bd107461d5436286010d4a23c4477858d0b32165c456889b02564cfc31586c50452171c115c4cf1a5a357c112844724c6533c674842d09ca0fca114c9bf191e320c64989c30f2e498c35e84a323521bb434982af22d105a63cb918c82571804477889b265a17348b5411587460b1430088ed0f8a513c08a812b056a4ab45fc411587460b1417087550c0223bc8e3864f02560ad408a859d0d4a23c445686c517a205a40b38d5d14d229946488d670d764c24349869d11b105a61d182c505c21d5430088ef238e193c09582b5022a167435288ed217623c445686c517a20db410e8c912612359a08ac2e10eaa0e8c39a82c50d4a54e409582b50d8a2f4408a83610ae644d42f28169008229a464891d30466359a0b4c167031d045617083a30e6a164c16286a502560ad430088ed217623c445686c517a2512c1b6821d02d24c2408a41699866232c644412b85c21d541d182c50c0223bc8e3889b079e2244114816902560cf439d932b066a1de4320834109b20e0cabc412b845608a40b38891079e0e8c16286c517a21cd4a9c92ad0d4a164c1b08575214e06440c7954f08ae257c5e78bef17fa04ac09680c30192193486243418296477a115c3cf0452059c44882e107460b1430088ef11da1f145e887350d4a4ccc2c985730322063c94480cb018e115c6418a2f1a5e171c347812d25dd08a611482e107460b1430088ed21760db433b821d289622441e787c511e222b43628bd12666164c22b93091906232c616422985c20e8c162860111da42ec1b68221045208ac33e867711220f3c47787550e6a164c8e084dd09b613643aa860111de471c327895917de2fd43e08887068218cc92a8bfc86831804477889b11e222b436287550dd21dd496a841f0682152a448c591079d193e026804b066d115e1e783a3058a18044778bd10eaa0b8422b87350b22164c08a81670ae606448e080cb0bca34b208ac3a30c0223b485d88ef113623c451e875505c2512c1b6867d2382136c26c84cf29824cb49a1916b06820452267cd2d1196315222bc3cf058a16449568bfb12ba25645e943cf97a20d6c26783a3058a180447687c50eaa1cd4a9c86a5266622446958e9d02ce0d840c8818f0196031c22b8d2919061a3ca8783cf07a233a222bc735074654e41b086a50c0223c445686c50eaa4ce42e3868f2a1e04b43158025079e0f4484c86e919d2193c22b90a71ac14ce61d181670d4a180447687c5266654b46474e9d8746180447690bb11e222b43628bd105c2512c1b6821d1d3a4c262e3934926893a7635d93af191e270c61687972a4d34ae44882c507462f441ad84cf0c0223c43628d2b02ce06440658e9d298e28b42ce4e9d82ce54b46af4d2b91221cd416283a30d4a180447687c526662f441ad84cf217623bc47886c50eaa0b84a25836d043a19f48e08d2b298e167495586bd145934ae2698c931abe31549848d2a91234ab45e8835b099e2bfa2cec7350c0223bc44d88f1147a1b143aa933929824cb49a1916b298e03bc1a0833f277e22442ce4d2b8b5615fa5e9c3a30c0223bc44d88f1147a1d5417085e50e6e4ce4a60932d268645ac8e080ef06820cfc20d84d900bd27ce13b80c10ca71e5c226918d0b0a05dc8a145fb86720d341a786528aef12f42ee42c5858a15dc4f985fb14f229ec4bc92ad0b260e0c5ff8bd31a6117ee4f98577058a4ab42fd8a6914ca2fe44bc8593070634ac1198c908bf72f443aa873512f20e0c2c994a311de226c57f82d30bf527ce2c88577858a2f441d1875506b6133c2bb8c851aba25e495686b307062fe464882d329ee171c4f988f10c561924629919b29392f4e1198c948bf70f1419c87770c56171c38184c7190515de9ae8b82858b2f441d1875505c24ab42fd8bd326ca3214a508bf91ace1cd474e859305a617946488d2b22d20b1410e8c530d9a361ca2588f111de15dc459536597a21d542c993650e6e53145ff94bb1a6153162f283a305c21aa4a5188f111de23b451e91c1217615cca25836d043a531498b94d5189153165f78c1d1785528e8d1859f18222da29b2cd2d1ae22fec26380cb181253725e9c5910bf74ab45e8835b099e17ec5e98c851aba29a45328bf91a560b4c35b88cb088e45a462986932946512a5e9cbd106b6133c9b28bff1a62232ca6b94c518ad17ee5e8835b099e4ab41d1875505c2))))) (q (q (q (ReplayFast.packedGroup 6 0x11048e082e305c9005633f8223044e15e426d84dd002905fe57f838b0e361c640bf824716f635de2c98b68848f091c6a684cd16f9091e94a8ce9079e1aa43a787331ae61e9ca2688f1048e2e0a6b9c6c50d9a315a6b8c393046222d498b804314f6333a6a6cd4d0b2e3586491892516ae1634a9b8b7a9a9b33a408a8d3b8b2e2d0a674c74b19d22e12685d1390f5913c61c284f0899b307426386b50e9a1c5c38a83df109e0b5c91a861f230d0c163a6874b0e321c5c38a87130d6e0b4ca8b83c5060a0d341a78d0b28e2472c26686fd2a8219b2267d35f099d19ee3d687ab0cf6466269cc17d0b0d34ae2c885931a651f0635b82d3072e1f02693c3ab1d95347e25a84431a271ad42394d0b8d6e51c43804cff8202051495f4ced8e2e1c541ef4ce999d21d2c5cf85970e9632245d447398e2e1c54667873899d31d2c64fc5911709322e36287ac98cb165c5c24c1f8206303e0a69420879f0f3c3a5874d19da1d2c1e7874d1ae6303c2c88d96981f1d2c1e7874d1916347c6b9871919d236c46078c652896059c8658c9e981f1d341e7874b1916347c1708ce91b6235cc1d195d1183e1c5c6074ce98e960f3c3a68d730e3216e492c8c9f8b363532645c3cf0e9a1d2c6458d971ae61c642cd92611a99322e1e7874d0e9616446b94c2f8eb613c2607cad70b2e166c2c88da31a9a30bc6cb43cf8e9a0f3c5bf43178732032c93194cf085a064c18b812d225609c21e7cca1193e1d341e788dd2136322c8b08b4a89931ccc38c924a879f1c6486083ce8987498ca678f7709861324022861f07e600940e380930c52083c31043cf99d21d341e785911a26567460743cf99d2166c3a694bb079d333e35e8cce99d31d341c9859b0e3216445cc926102fa290c520909686d30da4ace4ce58dea1a7a66dc3990789333e0e3910282ff05fc9308cda85cb0b9400a4c9f993e1d345d84ca987320efa650c59722591ce60e38738993f1c4c2cb92072259323e36887b4991b1c4c9034c2f873a30ba645cc8b0e9a4a545af82b51695322e3a68b2099131c648604c3391e223bc51e889b18650f3e67f83cf199d320e2d5925898ab33bc15a8d2098a31baca7d88bd09ea226c8b54c4f9ae235f43178d76986f4e946bc4c2b8e921b443b18c2a98671d3c69c4c2f838e270a616c429081930ae3598659281a427c30386fb23421e2a5fed46b2a0d2fee055818097ef10d4a0a4bf58b4a2fbe3ac917882d308d40b448c585ba1d1c462481d886a488a146c20b03560a340f447f983ea3ae2008c7f9103a00425e9cc0b26be30525e8c4b508e5041e08384f327812f0e11b918a8c731ad431c4ac58d5a56824fac5eb2b790f8620e83e093e716cca9749c38f2e43ea4dec79721f126e625e94c28a5f01e42974987872e342a23bc6b508ed25e63a1908c92bf1ab4953495d8e7a4de24acc737245d233601d93d088af0d3422b48c787360b0c1e248918d5a4a9c0db91f4910f18bc6d74835878a0b4c87347c1878a1c041a68ce48f3b164488c47398736032c35e950303220434ab846758ed2558a222c4c708f211f46048445284e4dca31cc4c70e0115ce1d08b26899f131c2b98d890bc1115e10a8318856b0ad41708755099e0f3c3ce8639067a115a31cc53b09aa1ce43b8867488af1e7426a8457079e133c39c81150eaa1dc417087c10b22166c64389bd137216b492886df25fe322c615808d028655445628d830742089436581dd03de20b431b86392ba20a1c7668fcc8f83166c646479d899e115c347c59b16d5115e22b82b48ceb53ac46888c51d323b640b194e706b1115e22b84d50e721d54170867524ae16441e78b3088af1a3c1e784cf0e72164422b833d171216b492886df18222e3c58d92331721115e3aa82e1193616b492886df24b2304464f8c2f09a6115c650468f856a1a3c26a87390eaa0b843ce8675867a53ac46887c5118a19d4999479d8b220f3c08a925719551a3e267811517290f3e15a83cf099e1dc42c8859b0d1e1e742d68b6c8f3b0e642ed92ff2a4a02040438161078a064c18c826321cd1a3e3b884cf079e16cc1cc86df0bba4bfca928c11099202347bb867d85b20f121e7c1150b362ddc08a84cf079e0e648fe87390eaa0b845ca84d50a76253433e8b0f299e15d411983d917724d045d8467dab3a0e144718eab238119e62dc92088c9f1da4ab6464d84220f122cec4c70bc1133e86184ce8aeb0e646274573873234ea2a2c6490c15133e8e883ce88af18cc6c143cf8b220f2608a8ba0856b165c15a436d85c247ea1b0d0d506d508e608092bc845708941b242298da6126a095c0e52309045608a92ad025608a42cc859717dd08a6095897907064ab439a811507461d5417082290f3a165c1b08bcf0e9a0db4115895f0d725434223867d0bce19e44668ce917fa059c390864904724544530436d92be1ae43a6950d0bd61e5c2df877117fe1b1430088f111de22b444d933f0c56182486681c507d6534c30c90cb09a61cbc26f91c12ac2300476c43618e6a4ab422a897907461d543ce859712ba2fec4ac85e507922ffc115c22b234645642d28bfd08162fd2115c95b12be111c3cb82e111e223bc8e084d3219633a4a57817b02ee08745e1914313e908a608a92ad17ee04ae08a8599045604ac5e8875504520d841b6868f1a16543c1e8845119d2) (ReplayFast.packedGroup 6 0x3614263937308f218e406494510aaa1672266cced0d3a1ad467483d91942131c2394317888e11ca111c4471a2505fe0bf83cf19d218bc00a82231aa6166c6bd4223844600545c3422382fe166c205417f99d215e418b8223079e18bc3158015099a35946cd82b51a2e4a540bf8c608af30c5c1118015099a338a0bfc17f25523612266c01519d232842c68d6c862f18ac18b8967062e005467483cf0c7618ac6bf84cd18da05fc9548d8c899b4a541934317879e33a431780150c7613346d9422399d20f3c317863b002a1c6418b8db30af249841114579879e33a43178015062e35ec2cb8da8864f33cc15a8d22862f1c4c315955519d20f3c31d801517721d3430f844d0d6a2f420bfc317064e0f3c6748753002a0e642bc85910b2e2ad4559912d199e305426d817f1b3915e600a85438b22345a18bc32704fa0c5a26dc6a90c761b1c1598c50862f33a43a9853b002a0f3c26188eb22d618ac00a87190e2e1c4c93090cb02f6289c5128d23062e1b3c53091091379130e46887c524320dfc4a68b6712964992193c3cf002a33a43a68713056a1644671832711a21f1490c959d0b2e0dfc5f184c322590c9e67487530a7600541e788eb22d618ac67984b5064d102e5b4840b19d22d5415a8b408817005438c871305561b5c9b842ab9a6a0aac6a34015802a430c26d401589b600542cf87190af2150c2cd840a8af3136c205801519d21c642d290c12259150e92c8b6a89b7102c2c88b47079e1aa42a1840b19d21d3c3998b1d22c223c44778a3d2336226ca5f85970b362e6c8968c332ab2136c5b64543a52a2d6c6748115168d102e2058d610bf633a2205c0150a860f3c674857909ba1d3c5be8b4322c223c4477919b113652fc2058b808af315e458c454399d21c645a181150a8515e667485790bf704545a14579a52a2d5a172c2e51a09150e1558b5689bb2dec2d38b78899f1b4c24b44c984ae039c128444182660fde9e687fc864f1ad438b87130d9e29844de828d0dfd0c162a1912c848f28f44bc417f898e1ad43a687170e2a0f7ca858443230e08dca8a861f045100566748015079e1ccc0bf86a90e9e18bc8c888f111de28f40cdc89b2ab105fe0bf8719048e110412383f704fa0f3c674874f03361eac47687c524320dfc39980150d5223c451e88ef113655643158c330b3605fc6a6912d0f421c64182832709920aac1d843278e321c4c19386cf12ce550467c8a3124c90c9e1558d0c860b33a43a787ab11de226c4418015079e1ccc619859102fe17943898326848f33a43a78d4d002a44b42c8819b0e660f3c354859b0f5630cc47888ef11360fdc26788ed0f8a48641bf8a3d2ab218ac38984dd0f3a28e451b8a61060a091c0ec8bf3055e087c89944dd99d21d3c6a68015225a16440cd8733079e1aa42cd87ab186623c4477889b099e28f4aac84db8c56259c5ce44cf9b3213346a143f7802a066c2c8817f0e320fdc5b082ab252a31721fbc3cf19d21d3c3d588ed0f8a48641bf8733002a1aa44788a3d11de226caac862b110630cc2cd859102fe353489687a10bca1c4c26d84cf064f140426a929129d60c9c1fb44db89b64a5462f89671325136e6218cfb183a3452267c59b0e26136c267935f0b52434c34895410c46137494a81e71416534a26ec9930761133e26786cf26e6312caad8cf889b7132426786cf26e64a1c67c44cf98b64a5468644c98b5241f20cdc01519d21d3c2c8817f1a9a44b438c839f033623bc3d386cd218213720cdc01519d216440bf8d4d225a0f3c38984db0b3630cc267819b0991133e1cf83a7167e4a1c5a3419b873e066c26784dd96b64a1458e44cfa6be4d840be8b548337226c44183f7099e13540cd43f7969e1b3caa083f719b233144f5924489b7226c00a8ce90e9e05fc6a6912d0e261e9c36086cd09920fdc674840b099f2d6494a8b1a89932d8494a8b2288832d84155c17d2b1e0aaa205c5af099105fe6748015022a16440bf83cf0d525134364921911c6226c20586c506b61e841cc844088170ce4a758b47168a102c5a6444195162d3a21fc153033e46041a2435d873234da145c44d137105fe1bf8ce9022a353400a912d079e16441c2828b06ba2be40bf8c89060a2e72145cce9002a0dfc6a6912d05160c141458ce9002a1d3c1e787ab1866166c2c8837f1a9a44b421f8d4515562aa439c443f99d200546a682e3991244b2145cce90e9e1eac00a83cf1866166c1c285911a9a44b438c828b2182304a145cc89099a2fca111c74b099d05feadc95c2802b088c57f8733079e33a43a7801502fe0b8c08a82f329b21eac478843f1ae6045461d8cd5044a0a2a21fcce9079e335436294c71196332a171c01506fe33a46a6811504460b8c67482e5822a334a171c30517bd088e1118014848f17ec66d4015802a2d5a111cce9079e1d3c1c2817fa432237484d94d90f55005667483cf1a9a1d3c94a838b02fe496c118839f0f5623c400a8c5304460c1462b42238d8a4aaca6386bd189100560bf871b2b2e0f3c674874f02fe496c1cf87ab11da1f1490c888f11e228f447794c902ce08c41c586a906b6353439980150d7a4aac1118d8f1ae23212111c6a91ae2334a00ac6cd048233a41e786a90e9e179417987331a7e005469494c7060a358a00ac5930712216c6658a29145a00544598571087e)) (q (ReplayFast.packedGroup 6 0x17c410d81ed054a207467585eb1b4a210c31583390e5a0d441dc82c3195e0dd460c82dd0e8a3ae44484d0d8bd617b4686481d903a2352686c4352731207642187870bda17c410d81ed0d1a1a5c2f5868506ae20741db90a1054e2a0407a84352576488a40ec5ed0be2086c0f6868d0d2e17ac1528ecd0596207246ac8430f0e17b42f8821b03da17ac686835106ae34246d48ecd086a488c73288d521f23ada46ac5eb18ce26bc46a8e5aa1f317ac2f6843524461be4866c2811d1139962f685f1043607b473a4da98e5a17ac2f68da91b4a318c6758caf03ba399472383a1036e346c92f8c189a1b210c31583390d2e17ac3428351076e0ecc68482731a1a43346d28ceb195e306416e8745070e2242866c84306a234241ab87870bda17c410d81ed0bd643345408e751cb610d40ee922318ce26bc46a50cd8bd633bc42186970d0a0d441db83b31a1231dc1398e5b036e2f8a686c5eb0bda36b465e8d0d18493b364218787150130a675c8eac91ab30e44d881b7270223545e4419b98522fb40cd8c02908717b42f586670436332c3368ecd086e0ce434686970e5a1a14a6e870122ee0abc1db8a8106ea17845d48c191b52346c6318ceb0ea20b8411086cb03ba0e8442150a7904e095a84bc95f2b6e4d2a513c9df107a289a846c41f095d361e21b82190e9930862f585ed1b0e308276cc5eb0be2344a766c68d0d0a0ee43804ecb8d1a1a148de4eb9a3b632061c3838519013a764d789b128bd38c66df8e35049238c2733c5f10bde01fcaaf41eb841e07aa724c4370e9938e60ff82031c91368e34686850df936762f590b1070e237472690d5036e4d2c6904d9b8e3e1c5c3c64d99872e0f126cbc5ed0bde14842064d8f9c8e17d47334d358b2e166469a4d8d8bda2ed26c4c38723ad361e614862f18493616858933317d92bce574862f15e535f66bd862f1b0135e6a2f837a9ae738e47184d718e5a130c34b85eb0d0a17c438b839906364cf42a19143018209da6b0c5eb0bda35826b2c03b03fe4d9a3fcc6950d0a1fe26a2c5f10bde35126b1c6c70d8631aa6b0ccb70c5a32f26abc2df07060bfa6a9ce5b1d1209246e84d4d9cb63a6c17d8dfe9a8f17ac2f6866b811602243354d398bda34e26a2c619231d350e2f585ed2a9134e669c863b0c5a36d269cc5eb0bda538c6d84d298dce3a2268ac5eb0be20984689c21103a1343e0db8c269a1b06dc72d483d85be1d1411081b7143a20f417f4d03801651fa67dd33d0182450a67cc62f13e933b63c68437225d33a608993ba99c71c7c2f585ed0e2e199c107878d19b310dc3354c8999122ea266ac21f2b75332e21a874c998b18cc5da4ca181ca32360a68194991344b46b64c85886646d2630cfc71df609247e94c5fa25a2ea262ec6b127b929968968a6498b717442e7908e8f6b1d8c3da4c578cc619940494c5389661262628c4df24b12bbe3b584df15dd312e03e80790ac13126369805700a2110c8c44c438c5a2d8261dc6d70ed25502609c6d30d12120437d4bf38ca2551a5b5c0432801083610681e894632d8cac68a3095df014c02b853494632dac5b18a3115de2e442d28ba695df4da45b14a318b3e2bbc5768a3097a71c8c8884b6b96c60eac5b1859f0f7211343908d38890f121ca344aab82164a32530c057286528de221846d079a126a518c17d071e4522516c15b255d153e8dd854e937b110c259849a93730eac4c9c5b3253525e636586fe92cf0e1411083a5129b1b34383494b842e0b62123c24711e123a6213840c911f0eb48d847098e121e7a229c0150f2e1a5422995528b0f1e5caab858685d700543cb84df0b6e1dac17595908f5f1d5c3d74883828e46123fcc0c308f51e9e2f286a9229a48623ced16f06d51d362f685eb0cd91c1e47487070e124b7a383c7a90e0e23a23a5c3a326fd1ce6352879e8dff0e841b681dd23ca0a1a360d34b0cff215c90e46238d4a52d22a3c2df25460e0c3a092388a8708540e844ed87d611ea26dc6c526ed13360528032898700540218041063d102e9548b4487b72d6415a8b4485c70b6c17142ab96b60ad45a34015802a32346748ca105550f3e02687f885c7089499742ab85560b8c5bd4379aada340a155c58d05562df2193c6bd2ac90b8e1bc80148557323400a417f890a0f5a00ac01502fe2e1a0cdc2b5070a2f8a0bfc4cd02fe005467483cf0e32166c0cd85970b2244b419382e3056a0f6c20582ab1a01102e9af840b24c2343a205c4c311d50f6e3aa921906fe165c89685911a8e2ad45598543199e305426d929518c10b8e2c8801519c633a42cb82e2864f005467487191aae36749308326833733a40cd875507b605fc471889b11d6005467487190b22165c896840b21823612205c01526be338a0cdc3cf0d5205fc39988e5147a33a40cd88e287b70f3c354817f0e66239451e85f907b6452c471889b115a466c2cd84cd002a33a41798d570816354c3a886c3228a48843ba84ed0dd61ba419281f50a8e03bc46644cd99d2165c8968c89099a00546a344cd896a13322bcc1a7047d133626683d919da1a7468944cd99d2328426684c726be15a40bf801519d20f3c39987190d5217e44338a3d11c6235c90c88eb24c2498c687838517a51336676869d0d261ad40bf801519d20f3c3998591156a1aa426685f9147a235c2cb88eb225a) (ReplayFast.packedGroup 6 0x74c677881d0d1a1a5c39686850e2e0afc0ea86fd0e02332c10a827306362f8c6c48c76857f17b40e98cf10bd633bc67a862f13ea074c67a86ff0d1a1a143718da30e020a8466581f3042a22741bf85eb19de1cdc2f68cf10c5e280c503881d1d123a6c72d8e751c863b6c07581530d5248644728a3d0bf2106c46681b7057d22761bf85ed03a633c43a885eb19de1cdc31785370eea23443e292188dff074c37f8837940a282440e871f0e5a17ac2f88717106e1e2c3c684f30432198c16982d7012607440b0831b277231da41bc7170bd6207439685f11d5a075416982d517c607441c3831b18ed07562f68cf10bd633bc67c8cf483a7074c0ea86ff876a3ada279c71f0bd617b438b8ced0f1507b62f685f1041607b20eac1d303aa0e6459e41d58dfe20dc16e82f303a60dfc40e871f0bc617ac2f685f10e2e0e3c1cd8b611a4207545f687410ebe1aa40db8e4b067a20cc69288e1113a1f442798d06910f01042f885ef0156043401948378dfe20cc2f581d307362c3c84b8bb09067207438f86850e2e18ac4d1878b110d1bfe0e9839b0dfe2f242f58c6703a61a34342838f0732311c61c90970c5618c637e8c6a854317b42f8820f03d9074e37f8d8d11763a8440e872d0e2e0a8470681d315560c7215ec0df01a7277c06941d383a62cf2150c1d3103a3a3439685eb0bda17c438b804b065a052473181ed03e20a8487590ed03e6083c6ed8e7b06363aa407089db196e3584318883683a72074746896d0bda17c419d81d31cc607b40f882a121d643b41078ddb1cf639349dc8ea9057a38943228dc70492025c41942bd8bd6026c15e862d1761074e40e8e8d067a0bcc2f585f1065a3834579813b011a05640e98df495e70bcc40e8e8d0e3e17ac2f88717021637d468481d31d5202443098ea31b2e1e3c5dd4ae781be4ef44efd0ff1307201c0ca496d80a601544c148bb903a17ac45d8ae7004201e44b689df025e4ee2573c8bb0dfe1cb4579931315ce485459e86850d2e4ebc0658c250706340434a872b0b0a3082612c5f10bde18641c18d011843345c2c78d0695cf1a5c3968c3907062b9c6234af38d2e1cb475c921515cf3a741bd48bb8dfe20743968717063622ec26149b19c0e385c3098e0e8987130c38b881d0e5a0c6c76c83c489871c5c40e872d063606cc34b8685107a09dc39684c30e2e33ea41ec5eb0bda0abc16182d318ce31b463586a91ac620f245dc5ed21da1a3434b85eb0be201ec02889b103a20b0c153483d9176452a37fc5ed0be209f40f88e750dfe07741c785ed15ce09f457488428dff1bfc2f685f104fa07c441e8e74930738341968e628dff260c17085ed0bd61bfc1bf822b10aa215c8cd88e7105e48646d646ff903a0f1438b871f103a2bcc3c5878d086e260c112835b0bda1cb42f582af225e0b4c76c831b18421b2c75c86fe984317ac2f68dad184a425c65e4af384fa17b45798c6f056a3692579c5ed0be209f40f88e74930717b42f8827d03e239d438f8717103a18ac3c5898295b746040ca498384fa17b463782b51af923561d0883d96c20774623481d903a3b846e88db1103a1a3434b85eb0d0a17b4614883d13061bf44438db319e60d440ee89c11c8e09cc46a4983907a30a46e883390d2e1cb42f682af076e0dd457989831b6633cc6918a278ebe1b2c1d094da9307085c610816306b21cb46e88697076e0dd41578685103a0ce434685eb0df60b4c16b8035086646bc56d89831902289a579c2171ba230840b1881d0d1a1cb42f586850bda1c5c1a8958b110e1bec16b8433235e2bcc56d483d985237446108163103a1a3439686850e2e310c10b883d06a2562c44386fb13460b5c21989b1012520f63968dd10d2e0edc1ba8217055e30840b183390bd60d6462a8daf18da348c66082c3070620f46134c558d0a308440e868d0df6268c16b8035086626c486e4c4398521a146e88db1103a1a3434b85eb0be21bf44438c6d06aa0d4462a81d31982348c139838311aa3932614c6851ba236c434686970bd617c43718d3906aa0d440e98d61188631ac62a8c29054a09cc1cf8d9d1a8530a61618c28988734e41a88d610be217ac1aa81d31ba21a5c39685ed1b6a0edc1ba8ebb0706310c6904ebb9ba23ab26dac6970d0a09cc6a18db5070e39ea6e8c81d1dc236c46e883b3077220747658c6b1ccb39d48668eb69b6b0acc6a14c6b8bd617b46358c6d0c5a319a610c81d0e3e1c5c3c48c211cc931be6da8cf503ba31ba6e8c68d0d2e0ee41d982a498ab1a3434b872d242a0ea41dc82a4984317c42f5881d0d0a1a3437e82d505a607443968ecb0d2e0edc1ba87170df61c7c3c48e5b1dc230846be8ead049a374462a8eb9069e51bc6874e65910e3b82728ce511c75221e69c85eb0bda2edc4438db29ca338cc3098e3e9af335e47704db18bda17c49cf4c5598aa36c26d4cebb0bea39426bec5eb0bda35f46ba4d799cea184c7644ae994122ba40ee89b09a1f3b8475e85f51cb534366b98e3e91ab36bc6878cc090871a5c3968d78903b235442185eb0bda488c21a881d0f0e178246ac8430d0a23546868a9f06ae0b5c95d4a9f8d1a1a5454f4da59af6077466b48d5903a1a14900481d9b520e7c2f5881d1b4a2354421862b0d2e1a141a883b707660ea46848caf1a3609cc84b8c189b531a3446a86970bda))) (q (q (ReplayFast.packedGroup 6 0x3b40ea8c43119a39ac4d183d9106e3a942f885eb2516394c034806b0e5a17b438b8e9306360bdc65893c31026211c1a28d4f03ba3ac414c8c34813f01a403687f280b7037c6f1848903aa016c0c389a300a219143958695091a15fc266803f0146450c07f88cd17a217c42f5928b01be01a438f85ed0a6a027c0508de71bf637b46f78df70bea184c2858d8a814301a403689a30bd613ec09187e90fde21a443280a11abe164c1f240a193460f646d493e51b1d027e70b8e59197a37f47548ec70a160bf411c405b8986014401f80a3228603fc0ea88cd17a217c42f5928b00b601a4036806b01b6268c01e871f0d1a178c246848918aa04e47638e171ce238b472c83c712da32040d18dfd0f7a3acc0e987a30f4a078409087e90fde21a440087bf102e0fe4050809f21de4f0c28485a7116617dc0b883630fa507866fe85f10bd64a2c72c82fd14da0ee475441398be207542f5928b0146123424480db027223344d1871f0d1a1a5c39685ed1c42387c71493e503463204309886d0f7a0df47138b61103e074c1d281e0827317c40ea85eb25162f4405184c3091a122462a872d0e2e1c7c3958587119a01ac06d89a307b21a3434b85ed136232043de837d03a6036413e81391b1e17d46d493e51c9e184c4368b61103e0e8c0f2413989121234028803f0146450c38f872b0bd62e642d385a3171a2e8c29581390966321416092d89363268c2f585ed1c0a26c42fa856f1b2931560ea88cd134617ac2f68e6f1cae3b1476f85f50c262eb25e8c43517a1130e0ea80a300a200fc8a180ff119a01a403689a3091a12242618e6f1cd20f1c28587f3a85204d2261c72b0e5a04c408e80ff03aa01a406d84c322fa04cc3f9832d286a085c74a850b1d21130e0ea806d0ff61fd4435880709863b142e28198898704c44d183c707f24f9428587f31dbe10cc5e841d581d6315426180ed1cfe0754028803f0146450c07f8cc1091a3a0a660c5c50332201c3fa917d0a02142c46a8e7c83ab014401f80a32286075470484cd1c46330466592f119db1fac668c8090331332e028803f0146450c0ea84fb1345330624685c51d0532f66f0848d1dbd32ee5eb87eb1a0602ea65cc103278132de20991829967105c8c14c818532036263bd117024d268e75e9269134531be2f585f11cbe4a2c8e1489981e62262636cdb1188d31ae08187ce98cf086c84c4ad58bd617b431d8633159525b6029896c93473af42f585ef284e3af456a89a298ab03ac0728dc480bf141c02f49a39346390a623c04f009a39a24d1ce150d1a1a142f090ad17521bec4d18ee0988703b46ef4c419ad218bc6b348a59dae22947634c278bda32cc61382bf0c7632e21a0c109068130e610d910c98530c546844c278bda32ec65948a98d5a0e144544c258ade142c4014c218d1a1a5424d4bd18bd617b45e84ad5885a2b525e8c6f9225d2bce7708d291da11fce3f98af30a0614147074af39d86142c70944cd80a6044c2664ae9812e503c3f080b8958b1a54346849c8fbb1f74a1d4a07940e28762cd8a098b262dea503cb6d0b222da2501c71f0e56014c02b853093b7051c0848da093071fd44c149a38bd617b46cf496d8216450a474c6950d0a2f42470c10b27a514a62e28528910f014444348d58bda17bc474454d8a960c142a644cd8be217bc01f84cc919b082c14a914e9177026407380b88a8717ac2f88543072e342244ec0970171226614c922c907b0bf409048378d2a1a14133847325b120ce2ea856090471404451481d81da065a37fc04d03f61f22318c72d0e2e345418e93a68ae7054c88a42c5849a4b0a15dc15301d60b1415d44c381be03ac6ec42bf8c5e18b45db42a5a3920cda0f8c33d17d50756704810b1be1074e2f581d303aa130c5d881f1073e207459e8b670ae60a943188b0f036e20cc15f463183a60e7c0f881d509862d9c2b982a50d2e1a1416191308987074c1cf86970e5a42ba152c68d0d2e17b487693a7054907c62f685f1104607c440e81d503a60e7c34686970bd61a148898837107a226426183970a8618c2261c8230bda17c40f8869703a60e7c88981d50dfe0ca41958e0700a6130c44cc1d503a60e845b3483d836607540e985eb0bda3b64169883d07422d846908d230e7a226237fc83703661a5c0e9839f222617b42f8882303e220740ea8e6111aa1bfc41e8ed88dff208c2f6869703a60e7c88981d50be207c440e8e6111aa1a34342889d0c6318c437f489d8bda208c2f881f1103a39845748d70906f20743968717106d208e0e9839f103a1a3434b872d0bda1c5c41182a521da20de1cc831a9047207416584f3106627d239bc6eb22821ce237fce97065239c215fce4b1cb20ca41508e4683ab0afc41b81d5073231da0eac73718820afc0ea82d317c6087c41b837f055e17b467885eb19de207438f8717036e2874411886722962b1431586fe8e6f0afc16581d5857e207427981d48dff1e2c67a42bf83a60e7c2f685f1057e07c47328c40857f20740e9839f0e3e1a3434b86850e2e0a94150878b0dfa07520e9c1d30dfe1a3434282bf0e021cdc25a8cd08e6f166c66b42bf8bd6074c37f82bf0e6e0dfc38f8717103a1e2c34a86850bde33cc44e8cd7284e166c2398cd0913b17b467886c30bd633bc354862b09464db490c4737903a0f1215fc6ff0bd6) (ReplayFast.packedGroup 6 0x1914535407f803a005c35286c5007e01148b088f1115a539437640418472241c00b801d06c21f4c22c86a50d8a01044f489bf0eb60e9c3d24041802e1b8c00e836108b20acc1c7807f0472020c16c8041008a11747b884fb2059117600e83610fa611641c7803f070e1644261819088b3005c35286c50472253c4a9895b0eb60e9c39f858724910d8601f804304620e349c7401d88ba0d841d3801c86c311643e984ef002e0d843a0859b08ee27a2277c0171456279439f84778b0e54e222ec23908b9116611c845908bb26442cd899688b70e6c16c4459a44a005c35283a5296a11644f289bb022a47e4528445986c2166c4f491f9022a29fa1b0c59b137d01d61d2881e803b27942cd89e8802f005c41b4019870e1abc2f281b7003242d422c8465214e1a0200cc3870d5e225c45088af104e117412b401788ee1abc1b08239008a21b400b84ef003225bc4df8a7f132e256c1c3874f0d9a49241d389e880330d8411c899710da0d844ad801706c229ac1b08019070e26fa00cc21f0d9a11dc1b092190f4e239451e801908b642d44df4019a432237484d916111ca209423b821f0d5e095c0db89b2802f0d84436847708aa005c3e98239132e256c53588a9141d005e03a8019002e00746d5486d807e010c1cd88c090d31d642d2937688ef0d8423b8836907b1b3c5f9483786c229e240fc22512991c1e1c287068f4b1d046664477807e011423b8a2a89df1d044df436186c21e9427745458d6615123d2c03f008a14d62cd853489df27fc1b0c239008a1e9427789a906c22edc08a9161143e23b43e987c513aa166c8588a4b299e25da1b0c23909de26a4020803f22c223b43e2859b06c248641bf81928fe701144b780350d6a1adc3df822b21aa166c3f9881f2b6629023dfc04100860dfc4a889fc8f7b010c02286b30c161514315882f15c113be11c875b0f7a1efc4d58115131a08e44d5873f010200fc0218045010622fc4a787d306b226148588387067a238c27792828a8b010c02285448f7f08e401a86b50b3626423dec7a50b361efc3de881f806a1ad48fc89ba8f7b1e943df916111da1f142cd803f008a1ef423b89ba8f7b166c39f8041008600543de84f1239a165c1bf8c5f23de433c50547bfa2c223b43e2859b0eb60204022808305e642c440f83590f7e2944a67897a903f458447687c50b3642c401a87f38d6a1adc4ab47bf91de226c39f8041008a0cf43bc85371ee91e9611c803f00861efc3d287f30b22267c4e28aaf22c204544768a110f8a22fc85889648fe700d435a88888fd30e54a8b47d3802a47da3dfd1f90f7a1ac43df81150b222aba3dfc75b0e7e08e43df837f071626341d395868f7f00540208043219e164450847bd802a010401f80430f7a04543df90cf12aa230450f47bf872e0e2c4aa47bd807e010c5db897b072e230211cc239125a164449147a58b222aa21b0cacd14961d243224239a2da08e4482891706c2248c39f84f112211e8e00a924c89e31d6c27846458086011435c860e8c271b1437545f78752178e1c783c08b0f0dfc8fe453588ee2792295c59b141514268588387067a0b74ab544ef90760cf416e84ef060213e474744cd94d627dc15a8a16898705f44e2449f8d8a1a949bb437d8bca47121b0c37d21c60d821fed20714290d8654283e513ba0df41fe849f15b21644559954f036e0e1c0b3817d144a0b7c11083611fed127e1fe8241003601149c986b90b3629521fec98104730e6c11c43e5a3f20df61b18923128a245c15a891086c7010401f838f03250b065028a8515e20ad451242ad92be0e048f642398586545a0f2c05500a21a7434882ac83c303ccacc41d581c650da0e9c05b1c8504e634a868508f502868618d3e80b701b44d180e501be075402d93a31b6e2f444668dcf1b8612246e483c70c2602846dd81391b7a04240e983fd093e45f20e9c4891b92142c2468dcc8273268c2448dc9078e221c2468db91b9a142ca1588a28143039402d81d527462f446e780df1b6e23346e184891b92184c09c805119d2028209cc9a30bd617b402181d31591028602d80e503aa037c6db88cd1b864e8c5e88dcf09123724309805113461c7c39585eb0bda04e40208159273a12342958c85042202820e9c5f51b8104e6072805b03aa037c6db88cd1b864e8c5e88dcf0912372430989a30bd617b40c58d15014337042fa8bac80b7075407680db13460f6434b872d0bd617c438b803f2516016c62188371ca6014405188cd1d4a39ac09c81d31c560dec050896d19020c846fc8eb105fa0d7c59541d38be217ac9458e5313460f6434a86850c8a37e49da824108e60332050c0ed00b638440ea89a30be217ac9458e53014217d476782191886014401f80a32286036c395872d023a074c3fa8807033204a404984371c29074e076805b03aa310c028803f0146450c07f88cd1cd601a406d813306623204758413981da016c4d185f103aa17ac9458e53188623347358051007e028c8a180ff07b220dc0348811102e1fbc09c8e112636074c1968eb1076e3a4a09ccea5007e0782050c0ed0be207542f5928b00b6394c62188cd1cd6014401f80a3228603fc4d183d9106e3a9403480a11d6204e440888170fde074c70881e192da20f46fc41d380d20cc498d4139834601ac9e18387037502860ea83b700b6)) (q (ReplayFast.packedGroup 6 0x472a15bc017056d263600b91a68467005c1194989802e51924c2c0172365260600b91a892f7005c9fa4979802e49124bbc01724c9186600b861892cb005c86d495f802e4dd234cc0170d31257600b920e92b7005c8734959802e44aa4abc01713a1255600b89b491b3005c46c4953802e46ba4a8c01722b9253e00b9146929b005c8a14945802e43d2019c0170065024e00b809280bf052c02f493f9e12092480148a1894e2284467493b8f2a564a49cc393063524c66858738925f005c219919e925b052409946ad8d5a3ad241bc04f106d1eee19887ba9247039465d452981ca14a245fc72f17a50f3e01d83ce85cb44b4172469b8d3622fa2a3c04f0a8d135e93484d6922f1e645e141d580920752156c221055922a61c088a890bf051442f439185ce0e420f0c29503c1138606f93bc880b13842024911802a49aa485c01524b90c6e00a831a86430054190431d802a0c72483c5b715dd24160af81610f21240e00a895c91d300544ac44458d6a1112460c23529c122fe3459234915f1b0c90f48918e8a2242454c74523a9228639d934c91130e7482448878f2e532a0e3c39d038d02ce34a80b2862700f4189486d996a268a435c3cd25ed172ea4985cb2a69217e0808120906f03b465b46778f8a42ec16f93330cee0d92413c5971249207e48f8593125d1fce2c6859714c51fa6341868909351f9627d8101028a4c323e9c7130e3214c23e3c11512351efe259921109324ec460447bd93460f6447447bb850207dc008431f802a0c7a3d3c51d027d1e96874854c8a731e941828ba90a722e4a3d2cb7d16f214fc5c2477382aa173c0cb47338d6a48142f6868722524dec146844327111a0600b90dc8cdb005c5fb46458a163b8a2c3c0f3245a110c9ed4547882e0d622a2cf031e2e1dcc78943f98fca21ac068800f07f10f8e1e3841107c514d60d193c30c5e078a295c213061e4df497144ef82c204bc00a92e3085e1594a11877f28720f4418344d782c210bc2b385610f0a1dfc3c39431060e4b8c2709438899b03940768f1089931cd43a08c9689870394a0d44778832108484043fd8b561ae4a8595232a2a314a1f2c89b238e1d5419e84a7066618aca8943039aea1ab4120835b0606257c43388e31b090c0e6ba86ad04820d6c5438d850702088416f81b70e8a1ab447288e311ba28f4412883b21aa42d412884c91aae0c0c1b5841d0406053c6354391802a0e4418d436397562d241d18b5c86b300ec95a42db829604d2160c017012646cc10c878a8473005c07d90db23661e2a042c01700a64782041c0e301a902061958d50808700ac224945314b611ea00dc2210f8e0db200bc3e5002d00661b691972145005e4858019002e006c5768363144a513c00b8239003626bc1b18a251216237486a893b2545006e11c89070086020400d82af05661fa448240818086242c11c89070d4a244448b807f874252d2022c39f0081010e00c893e8037006449f890b0086006c02286a5073e52d43b183ab2ada0ff42c68a10808b08e4483401b8d4a010c4858239008a006c1d58989131a0ad44cb401b8d4a0e7c3a094b50d8e08e400d8083075607a44f0833d0eaa48cc9ad8b610c56547a022c39f047226aca5a83ab1441010e36e80430b661eea021c0450ec646b402182da808b5624a8d89310087163449640418ec61eda01fc2fb1f8900d63b19206803300fc01a86b7121647f411c838f0032253c4a9893912b6255416e87f28033020c11c801b03d2481401a86b70d6a01144b78041141e265c5398a6b145601fc00c4041808247c41cf80350d6a08e4295859b05be1fcc4c84041802e08e44d78a05144a0b7449d87f2807f47f41c7803f121647f41bf80170102010c022808306b2010404289f7140228144f086b30a8a182c9ab82df13d227ec31589eb0bce4b4a042c04105ba135c19e84cd0eaa005c04080850d66543416084c30e26323c2b3830520a10106020847709af08e44d58a2115a60db463e87bc88ef1d0416e833d0eaa11dc261c239008601145358a0f132e1acc2a2860b074229cc315919c88ef1d5411c8043008a0ad4266898d14221acc2a2860b16c2135c3158d82808327bc2c889e8807f00fc02280410a6a27a2020c90b0e8a17cc8fe837f002e08e400d8083010a0b740f48041135e26ac368833d0986224423b894e8987005c11c89af0c5618bca8f89a68083020c040835912160b743a285f323fa0dfc00b84ef15e2240c51086a9098608941b683a112f6215442990d5008206dc51e882510763fdc2fe83030a8e095c264841d029e0cec42f87ce89df005c2778a250d5224eca5a44ef867a010c261920b0d5208e449c94b512a9130e36885f30472006c041808508ef1adca6e82d31c0219b43b4923b08bb121492840198d96006222cc33d20890d868178f01049a3fea16dca6515810ac6112897880ff08e41128221129d01065698a21212e25ea00ec2df25c1005e00e8361002e010416d845905620acc03f89e088b30b6c020801d06c208e44c684f113110b6e00e8239008a0b6c4cb894f0b22533c4cf42db8082007400b86a50086011422c89e113d2254c1d28075296a1af41bf89b326220054ac591f913ee0b6c6738a0088b300741b080170d8a00fc02183a700fe5294157837f04e2255408a87bf12f50d86399873f0e7a) (q (ReplayFast.packedGroup 6 0x29ce103954a94e3082c0f448bf85de22fa536cc5f1ad522862538cad094e441c64a46998db21e641ba86990e4655022f3c5e70c6622821c0c2df07020ab49aa8890927f0f5c4c4436183fe080c7fd424b86c2092c49f4a6b8c5619d232fc65f0cc2024a4a7c351077d028e02892d90146253c1eb8032929703dc4a54709870a0884358870906c929962f586bb0d3d1c1e110870692cf1ac44b34a6184420e1486849dd80a2277252fc42d2129296e0d381ce94b3081c01c814f26152956301946326b12946025945701a200043e14a4f82aa4c5214bc1a5052e015421886031fd648f44a793f6949704048be4a49969e0cf45db4a45811a41ea4f6c2f10d3d279e4f389ec94832ccc5ae8b05212e2e8a4ffcfe508ca3be2206d1e913fe103250fcfad0656414a2d1c7a10b42287c60645a18b42168c2d28c048b4330542d08c0a8eaf1d6c3ab875919b928d62e98fbe93db27b45f64a1181e6024a020c6dd0081282e5058a11175528ae30193509453110c36c849a85e306bc11f802705e1134e2d784d2944b015410780929447075c9a883550f2128860c0802905e1287e2d38c06942f285c2d185a51935285e65285a7193928566578cab0b42328a508d59f172d045e08b834a941f022c04882d8941b3edc7df86e71f850c0e64c8c030606341a505ca0b174216845ca4a0b8b4a168c5c449ed97820e9c5ee49e793ce27b2502ca051a3633ac1d08c62940b281462283a7198d28161d283a3187928061d18b2693ff00bc01882f093fb10449fc49fb89d24c9a4fcc091011a15824f7c29f09061a7a4f6cbe307422f224f3c3a507462efa3dec7bd12e5278e3a08383185d273e17481d092770d44654493989be24ea229c2e7127111462288452934f49d43a549a5867a1d543bc499d897a17824cac39b0315263e047926c859b130416680d712ff1fa43804971873243224b1d54115c50df616f837c8d931b243628c68929310c41e883f282231614088812e92870c6c17481e88f771eec9f3493782023552495c03701ce460a493c14b082a141c2a6419d865606744cd892c8cef0e0c33b416f821205ba490c6bb290924760b0941c92030374a9a92c091ff0e9495c48fd8eca192c47dc7490f151ebe36487ae91eb055c9e7489f98be2df2104c2092a75225e05380cc912b10d4268487f9342126a3aec0cb2a32493a382c32d13b51aae4e38383142517de32c86fa8b531d8c3c644ff9de23c4c2838f0e87fb03dc16c425787fa095c01a894889c7306ca40428b821e53a212bc257125624842cd92571239095e1fe828b126e095c2cf84d30b4e249a269c7490aa61d9c3c4878d0cc20d5c26992271289134e3b3855309c5095e1fe828b126e00dc01c892104ae16442cd8a350b5654b47c481831e29095e269825724ae164455342578d721cfc12b86c90eae1a948bc93770b2223c41bf8825230e542c1f692570d4a12cc47e94bb019217844b186810aba28041e2895d1339134e32c8be687fb0ff453e8a970b222ab49af859b149d0ff653e83fd0b222ab21fec28b15a2134c52784b30d72140418b89a107f90a2e27f828b09a7166c53e428b89fe0a2c2c9859b14b2297c23fc5530ece434c2d4936b08fe175a145c59b13ce095c39e86ab0516166c3ae8593112e179c52f88fb2182134c4bc87d105c2283227fc943007a00e4354873d0516227c43f85f711fe1c1444a85370aa613fc26a8926912b1aa41458591112e225412b859d11ea25c4a2c890119062672480c7910c5651644178c8313d923d612b88f5120252cc47b497186ae0d544d485e08e0b1aa41458897112a17cc12b89950e0a29dca5989e68e0b23ec22284c7019216744aa855d0ab6199438249178f0e0f1247fc8ff146a164451448ff8bee263c354828b112e225412b8d3d149252cc4f1486786a2336a2fbc91d04ae30742fb862d24ae2a9c2c88a768bef307487186a90516219c45e8897213617f41bf85f712022bac8c8859f11fe0b1c16489550bb517de1bf90e30d861bac15788ff119625fc2fb8385144523fe84d9159073e0f022fec6a924323afc145425794e2095c2c88aa2851700ec01e873d0bf9095e538879704ae2b7447f859b0b2e291455d86b526020a2c4d393b284af095c522859b14e1095e352891716c2095c4fd897084af00dc01d838504ad245e01e89a30f32245c47289fd0e7227bc4d2886f12e20e1c94a89ce93df245c4788443007a268c4f78971227a1b74572916113f127be48b88e513fa1ce44f789ff1545245e4fe88ad104a28f422186a5007a268c01d85fd158e1ae448b89a50d8e28044b8927b0d4a1bb42518a710b22498c5514a01806e00ec6a449ff8b2229c24fec73f14e1095e1108257104a23948e68a7093f752ec55d859714e127de2cf8c5093df23fc1c38385139e26cc5b049eb821205b24f4c32d184522ee07381f71dba22ea4f2d3b505fa205c4f0c7ef10bd25b617c9320802f005c4b649dd802e3212421c0171085275600b8d4493a3005c62b42eb802e0baa229c01708a5271600b8a60937f005c6154705802e1c124ddc017199d1f0600b87c0906b005c41a4653802e194a2bac0170ae919a600b8668936b005c8bd49b3802e54da4d8c0172a5526be00b90c49357005ca7749a9802e43824d3c0172a4d267e00b94d2932f005c53a4991802e) (ReplayFast.packedGroup 6 0x53d433a81ef0cea2b449948c61150a31543c79185056618d458c8f8b09f6421a08cc7630f2a1e2c5fe81192216288414490f081fb1c5c30e878a816700fc37180b30f0e0ae44fc90d901fa061c871867c81fb02cc01f87950dc610dc2b0861d05721e1c12a87b3030e03f41e2857d0d0503f63d987630f021e5408c80a5086e06048a9837101fa4ecc99391e907aa126a15cc6e3007e1d8c05987870f0210dc2b0861d04aa0eac3ca811905124c9c0d790e3148a0f142dc839914410a262bd94de84ab438c3c383bf07860e6c52240fd8ec61e043ca811922a60dc499383d309d102ce665804121b227e407e85b908860eac3d98763007e1e5437180b3030e493c3c28ce7078903f62dc80fc83d3494c5be40fd807e1d8c93b80fd07561d2462994f508fa34fa07ec7630f160d5401f879524ee1b741d583b701662bcc62b80fc81671e2c0598163138a126c44c8bfb15e604620d7c39b032500fe2d9803e81c311dc9b38c8318d103167ea8f93065a3f3201fcccd0f2a1b8c2998c4b13f243643b180e1094610cc9db84850ac22b0c36e8443091a050c0b1816124ee27a405b89d708de438c9c68a0d078a03140618399023a4c3c0d7821d03d2296ca428893150a19d41e2837f073e2b449948b230d4e00fc15982b9182a2cd458f91850c7a33ca01fc893150a2b44611803f04aa46144108c4501be20a41448b20941b13cc16c825b261d0316062811d19f527a607084330ac205840c641e9835607a2070c5330ec643644fc8c4b199a1e5437190e319f2032c16c8cbd01c21e141a88681051610bca7c818f07661eda070c6e30a66438c86c89f919f2333406582d92566110c9d9813f0ec61e541e183c5073e1ecc0c48399029e126c21489e90c561e0487b840d0c96075c52080e1196e174460a49e981c21e2c65a8a0d0e9242740ca81d7100e203487f92cd1ea22f4c3738f56807f00fc4f44cfb8d7a097c34f4cf999f233324fdc443290106be11f8031005a06bc4fd49e99f1e3f3c7e489e91ec533e623e891d03192c8e36186c7164533ce90c88e5115a1ba4361858d1735318e6318acd81d62b32678c14702a63e7a575cfaf1f3a1b9c7d440e195d60382677c331065a411a194cfa31f360ca47cf4ceb86a20c6a674c78b021e0c1a673c3ad05b1337607b82c0999f333c7b94cd98b6614ca667cf8b0dce3e1a60acf931ed23f547e68c151f8d33362d98ccb8b7234fa186c015061a1e2a663c203230933067b984fb206d134621984d0997b1b8c2f685eb19b22bca65dc0f3058132de7f78fa91f7e4084382904e8caf195c0494cb5a1e63f4a659c0a5019932c69348cac889311f4015844924cd32be2e8954c927f27542be893e995b1a1434a8472939f0c744e783189953183435f411d8e5a1cac08e4ca593120c72651c7530eaa1d4466e493f82f615ec49f873095a3012c5684c8388ee320c9b34c9d81223272043c08b010e159264ec08d0ac92eb6a688c528c6b18d431e8bac993708645084c218a32308264bc443299932560a9911e95e31a1434b82788d07096c134869e84db1a0cad7414f95e2053a12ec26d04b9323e1c18afa990b0e0c5f54c83883a105c83f4c81a78e063a01fcf63007e3f3a63ec6a526da31de3a0873898d7054ca054c35809e01340248f30983b00a461a41a9a84a06a460e4c69a11210448414ad1809e2b42631c48d15c9053e0a78f5902923d9262bc11917f5315601c803b006e3bb2629c02b2a113146221849a988b03ac06f8f2d1e7a17d479c4b35960e2cd45908b4b16be1a9c03f4c438656276a61ec23f186b00b40c0494d8136277a08ec11d129906b60d6803288ef03b40cb880b101a1f3441b8476983700f40768c1a95d703ac57540e181c22baa578c14d15e1038607780e0985744548dc940e9523509401881a52881034e04b911501a620241598a909847308c81a84112071308e20e8417206530762f88730983710649b347f185f21fc260ac2fb13d1303602a820b0125302e24a903a980b25c4391928e97ef4abc7db4bf381d203747a84bed80724e82554c20715512f9e07480ed1df52f8e0f2948095db03b4576414f829e05340a28f9097a73c7479e8f371e5a3ce420e930497933c4444e8f5097874e5405c80971e9928460288a1086230c440664bc1a1fe4b021a3c32d068d1e3e79f94111e010d4e00a83530f1d2b965728f2501ba3bd25dfcbbf178203a40718ee497833be406e8f28977f039407680df1dd12e368f4849a95e3054c0a38f5c95df0144078809295db037c7a84aeb9fa24a0479d4abb885a2aea572c0e501be3b9a570c5d120791cde35287350e6d2aee07c8aba95bb486439e92d095b3035c07e47f1829e1fc41a540e181c23ca2569c6bf112d1eee0a387ba95a3012478f4acd81c2039c7724ac9804e0332563d581100d04de080813680bf012c02f4ac1931200cc0d2832093bf277c0684abb86225112559c5f10d0a1cb494c831e955f013c6594aad829a31da554c42327592a9e07c84d08283149c0a04a17829e4c7c09347d7829a1f5a50aca171429208e3fa88230ac12a8e22f93d8952f43fca554309802a0c243984a8784c65412542ca85150e08140fb9010950f2a1480581fb20512a160fc82070406403253fc1a5223529f617c838894f34c1c0664a7782a6359253ac15d1389)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160c2cf819112f21e5c06088d900ba0974019868b08a206c41a8927305520e7c622875114c9034e239844d131e1e5c0bb817b01a6318c1e083bf0af61234245896514be05fc1ea833513561dec00a92e3046a32a432943d5877e0f04117869f04d2064c09783510a721c4a0bfc44d133e18642bd817e845b064c971827081a708b406941e796f20f6c5c940d398c6079c350819308e625e41d88177066a00544c7813d0f2e1214069829312ca0edc52f949b0f221dbc49f40d387aa0f1422792e3049630047f88fab1ea63c4c81f80d317f9055e0ab8aa88d4303e46594335931e32ec0978323954e064a0f3c1e7045b123463141e782f605dc239844d0f2e296c16186e1045a1a7c15386a103ce318c2bd88c71112064c56086b7154d079e37082c3045a0a9c2268797073e25e419189d7154e109c86b859f0af60f5c30c81e71a6a0cd4532c7570f55296e4bc83b08f5b1b243d6433591da0cd43e293330b2e296a3bdca0f21290c8e161822d04e2299419147139ea63c4c387908488e725e4239401d8706007235bc42d084e0f5a239c6b718b508fe1ef86d30d6a11cc9d980a7047e1a6c51b88d3220a187c324877b0e2650e235bc4b50d6d2a161c2838718f11ade35b8c5a8af31ac4542445186364d1c39784510b09029e34f80a70af12a2e83b85d11fbd1ade545819101f21e5c22686d30b0a139c35b88970dee33cc1e246b78da6113435b88d899ef12ec260868119961e42545ca8b18b532f62cb859916d11d462cb85990ea1323e1c38c8e951732f40bb8a8b19e712ec260895b19b3057c886834d025d1d466968d330ea234ba665c6f9078932f63cb844d297a0ec4ad843358b320cd260bcc1716560e1c57d4c1787060e1457b47778e9e4cd43bb4c0796e234fa5f0cedb0b9e390a3a1cc17180e2fe45838be1191613543ac85e50e860b8491848a996ce2ec459e88a9161d32ee045808f025e256a65bd545063532d638c87210f11132e4e88788898b132c2628092991b069c108929898b7316c7f885cd1fdd31a63cb917298c7318c634494d81be2532641c0f9112d31a67f985cf2125318e2e085c51fe1318683685cf1fb5315e6c985911ad904960928d1a98ab2d8c08a8b4e988b2eec5b38b53056a2e1a611c6b722bd308608a82b51afd305658c8b13056a2c52604c6890d221c025fec5970b3234c25e9c9a307b2396c73a8d4d1a1e4f0a568c6d3096a2b444274b979346119422f8dca96e3268c1ec80cb02712cd607c8a7896471ac4110879c96433c841418f9a95fb0584ab94ae5886e10cc3814449885e1122534c9a3083a10447634a3f94d22ae41ee8a3e95bb0ee42794ad1a8ba126a479c85711e52b36028805709312b16115836504422bd254ec6b52b0523fe85e88fe950b1aa45834a5b8b3233da52acd7915951f86a1d87e12581292e0288cba9483037c4ed4a298b863fbc2e290908b87170c2e88ff28f270a3c14d869e8dab1b54142c3a716290a063c98281050a3cd2510c4132309266e4cd8a4a941b503c79f43f991460fe43fd47e78fce0342500c80710121fd45eb92e9026927fe5eb84c293db04248be47298e5227b24fcc9a307b232b44f7c9d51a7d26ee06f81968b9703b42e549318d8a24c2021c0c3008513be93484ee81d3104c074439d873a26ea4f4c6a915b91b561d08a00859b1b54166498198422b1209bc145026d241e10a8a54920710b4a21444b83ea521a175c90705d5072633081c8880b112c2024239886608e215bc39d056d1f7635d89808ea31d44481453583f614d2074c0e90fb926c600a89b0931b1a744c6490b9de609247d948fba186224e44988f9972e16445be48938b2e16345bd47f38fe61a0243fc4b701251fce3f98a690b222a72172cba905ca3222414d0311f3a0cac815481d8fea201c646477ba20206aca20416f813605ba2d1c5d11039168621b877b0ac90a8e2d185a118310a7e1ec89a305460a7c2344821a27644fc309447788ee27fa3dbc17d0b7919f61b883b08cf328a433c4407842219f20e4c1c9124106b602b93f1080e06b23d9c6c50eae1e3e99886ec8d4f1a8c3538b068f0b2cf457b8b2b12ce2c4233ec9cf03ad19e62218c0910fe11f231acafd16822c5c5b88b55070a0ac2227c3510789034e0a380d281674b6422780cc807f02cc01f863527de1774299460f8386183a31ec3ab071a49c231ac03f11f21c8433c8a068c3b27bc05744e983fe07e47fc44d1a9ea4bf447d43d5959a2b9215cc14d028e3d7a0c0c14d02a63de2059ca1b007f00fc059818307aa02cc0b081810aca524415c418187aa00fc059810d02c204bc0c0891d0ac21126219847c83031d8c2d685d50ab611f42248cb11062242c0c043d599b200fc059810d07aa02ac2dc85b317f643648a980d887ab02cc01f810d02c204bc00a87630f2a1b8c36e85b90b6627e486c856109a2271421b8c2109360f54674447788c6117c77b43d393120c8215cc42f08f902ce2d985330b6602ca07ec9a326ce306c2088ec0816702cc21980fd0513058c2b040fd807e02cc07e86e308661b740c380f90f2a438c1e289f914190956778832d1dfd046606f80e51dd503f601f86e3016643642dc86dd271a314c8718763086615840b180fd0f6e4fb4246848509a211540a189f903260e6c1da839918c604643a4878103ae) (ReplayFast.packedGroup 6 0xec4335823e811f01740b3826d02ee03040d5889f08d653444cf81e9011e1ae40b482b703060444abb42b780ba03041368177133e059c0f4846b113e06ac04786b902d211342bf84e7032604bc52283c1073e2d741b48b048223240c9d99448811f267c226857f29a20adcabb84e70e421cbc226812f0306023c046815f08f64cdc088910b078223041d842b78c3e0fcc04584b127bd05de060805d113e0d4c1a8817713620ada1a9c05d0182227c226857f0e32267c117835307ce07a21a9c1c306a6248445a951087cf032ca6793cb032509b602e80c107ce11342bf84e70da61e5c44f8cf70a4a25cc13692d903250f9e634822f133d0f4e31d88e887771e443c68749269d030606089790b790d4e35d860e818303042de93c509ce0174172818f04db1c84a2c928f06ae04ba11fc2d90775030606085bc845b3a7c669417f9a22164468240c182fe064c08687b7045a059c2cf805d0afa05ec136812d06a62df462f835103d203041dd83d306c62df41f3823e87a726bc35c896508f1030602e87b703260d4c5be8c5f06a204b41d880c1113210e416484e50f21030602e87b7073e167c0b3835316fa030411fc3d31a3608fc68c43d386d2214460c40c180ba1edc0c9835307620e7c2cf8b7d18be0d44096817b021a0f4c56c80c107cd0f4e2cf84b70962024c1e983e796ba0e143a18c1887a719844d7435386a6253c172435385ca0ec4165844e84db05fc0c9810d0f6e08b402e846b025e050c0af81e908aa4c0413683bb148a09f41b18fd720b23c141a980e5033e1234406905710ee107c25443539fae3c144808f4284db1edc0c9810d025e167c98083d3011a023c2be879707621b841a9889905261e4c13689050d72121494b435383260434097815f078909b623a8678845b16f402e8797045a21bc0f4422d82fe064c136812d0f6e0174116895903d212c4931422d876208b2136c5bd02fe064c08687b70b3e01743cb812f04da0b4c1e981e924c6533c24583d90fba0c4c482862b13d22e8a136c05d04da08b41d889c303d108fe39f893082ff16f40bf8183014a01740bb86c9047e2df462f835112e20d4c4e782e9136a07a211fc6c902fe08fc2be81830f6e167c02e83d303d211ac5be957707ce1b84206cb5d17562c144b38b1e87cf03243cb846907ce103434d446b88d60e1c5f243e781921e5c23881690c3228dc1f38587053e1a041dd446b98f60e145ea440da5ce11c430f80a729090f4e6448c5f0992356c53694a10d6e136a11fc57d0f2e1edc052805d0da653741e980c92b7e08fa1e9c6d329ba060c0b3865f07a6126c4ad808b081a3014172440d881a317c0d5cd0517f208840d5440d8e060f14328877d0f0610321e9c0f125b252f4916431396ba0e0c599417f82fe16f20d5d4a11a0a324435b874105be1e720bfc0f9091a060c052805d0f2e15f42bd848b090a1a9c4eb817f07ae1b243508a79034e06ac1e98c3506262df462f84f509ee11ac78c8f6b1f063d9c7ba80df082a29da189c1ab034e1154242848d0e263f647a2906520023dec830901701be053427d81f506251c4e3db8c168d93017406581e88d6f34141c18c908d4f33dc44f465f81ee1a0c659465384c6101a001d45714a21f0c3f180032591183600091848b0b037c17c8c1e89cb08644a289fb05b111ce37b82d31905115e522812e80bb01746314353a192115c391835287f3141c1fc405d80ba16f2237c147032908b61dd8193021a08b2235c4b709621a0221cc9650f21017602e8c5a87ff0e0c5b343e9969e0e8c5b143db97d20e1c63f43d5870a2d9a19ac3351771034e54585cd0b9e3f72060c65f196e07140e5861901260fa41ff843880bb11cc02e80c12196063c0c884e70192034c0af812f069a12c404940d3a196139c0c880c309ca00cc23780c9031e111ca6b8797078a0efc3c98a0f148a161409740c180ba11cc3cb80c101f6034c10b8c63091612c4886819313ae032c983817f046a252a069c0d318c50446390872f129244bca6788c11489034e0698193023e030407d82af02ee059c02e8447094625e4239859f09161214258846b0062161430683bf073e0f5404683f3299e11ec8d58a450d160a4c0d888a9252e1894aa2811087ab0efc1cf80fb055e128c4b28959181a25743c8862518c20f541ed8eb88c1b111c3cb86b90fba1a7c097823514891616174812d06360844049446b80ba030422389790f2e05fc23585848c17515c4034585877e1e4c1d843db8d921eb447888ad22fd0f568598bb71392173c909433598aa2eda088c75714ca23bc44d833521662edc5a78c2111420afc68e40d3818205ec02e897908e61e5c4eb818302fe00c46528c6308de032c4eb84a3091612149838235034e06aca33860b0c4a167c06582af077e0e7c6308eb90d921eb447888ad01a61a9c37640d38222034a19ac6a70f6504462cb8a848183017425b84b10182064c0bb8cd90789034e2cb8bfe8183318c02e847313ae25e43cb848b02fe4c1c11a8d3680bb11cc226898f0f2e034c0c781910b0616149ce811113ae2a9c07c848b091a121438c872109ce024421a862100ba0304a8280950f122b4c30692e30a723fc47a98cf10553037c4ef40c184d2236202ec58509ce1c640c8818f08e61e5c02e83c515a64b8c306405d8b0a1394273872f0e32)) (q (ReplayFast.packedGroup 6 0x1a5405a801703a6012468a87870fc607b407e41a99346104420c8ec081fb268c01e887f26cd02fe003846b0e3e1c5c05f8cb117a246da05fc46b100a02fc38f8717035203f4765878a8543074c4d1803d26ce099e0a681471bcd03f62358007029e157438f87170ab6292c2df85ed0bde201461680491a2a268c01e878717a203a45df872503da21fc07e41a995ba001a0a7c55b0aba1c7c38b826719ba007ca8240ef831204e2003c14f08d6201400380ef086605842b0414f88d603bc2198007100a312c2b0815d029e268c1ec8139030e1fe408e414f88d6201400380be81df001c23589a307b232b440280bf989627ba003c71f0e2e001c05f878b03123a1413a40bf88d6001c0c285bf0bda17bc4028c2d134600f43c38c290dc2062445c839922461f8c76a82a1017e38d471d8e1d1b7e38c47198411117502fe76a89a3007a4d9c2088e0f1d2238a43828e68800f11ac2df85ed0bde201461689a307b21c7c2f58717000e1e2c0d48a6918da36c472f8dff09f62304059c9a3007a016c0a69366800f11ac00386850ab620143c392010a8617542df85ed0bde30b46a38ce3188e12cc370872d063e1a54395857f0bda17bc61689a30d1a0e3c1cd84db0166063445c93e317f6053c07f80bf1bd6218471884fb179d02fe4d1803d26ce067c20888091bee1fac27d947e800f001c38f87170f1606a405f818704e902fe235868d0d0a1c044d183d9195a001c57983dd0e3e1c5c3c580ef0ab615742df818d06aa1a0457780bf1cce03fc72189a3033251d44038de91bf22a5c6ea43dd934617ac53d8a4d07ba2b3a003c5dd0d1a1a14380846b0aba16fc40287870a86351c67185ed0bde30b462386e101de268c1ec803d073622849f68187029e2e5c07e8fe31c7a38c400348a193460f64656803d031a0334013813d029e03f471e8deb1c3a2a8c71d48058aa623ea392c14d02a637ca13ac6970d0a09d44d183d90bd6201223bc8fb051111ae23b8d9a809301244668c4686170d4423541a993460f6438f872b0e4a17ac38b8213061606a23c4c5cf1dad11de5f088a908ee17ac38f87170f1217b44e5922317a2213c45048c19a1a39446b748b980b638d40738dbe915311dc4d183d9195a2a04450c9a30bd628fc4f7488993460f6434285f104264a62077c05b1c7a03bc71a4887934617ac5198a5d07ba2a4a23bc71f0e2e1e342f0871f0bd61a142f687170f12272c5e89201244503a64d183d91c7a36fc23b8e3b01d2375a43fce5b03ea39d2370c6e11c7207f47254049809e01246ee487989ea4762370ce391cf1138e37084e2814f0974053486f975244b462048518a66010a421cba9157218bc55e48059a1e354c583474d80fa01ec3a647e38fc638dc0a48e028fc7051c0a98e0a8f871ad43dbc4930da61234a2e87008f671bbc67246e985aa1312194c32906561ba23d6c14902a63e4a3cec6b31a251e4e16b86930d16254c1b586fb085a56b23c1c7830eaa1d6c5dd478396a21d3c5a943e787ce3f023bed01b19de3e8a3bdca4916711dbe01883ee8ea323ec01f474395f62c3c57c811516191cee21c8c45074e0e9459f47378e9e4b143bc471d83f62aba389c039007a3e12374c3312025147e08c847b1df509be34591e684bf097c137869e8a2b147c28a4657883e10647f34007895201cc43a804d0096001c40a8f951eb64a7c7cc45578ab2155c04946558caa195a364c53f134908ae1d288f304551afe39d89a48d7712d48ad46b788261c722fbc6b30bed1a9e21b85608cd71d643354689a8ce1e4233fc3d9267519ae3ad866a8cf31cd43ba466b8e9e337a330c62b094631f232fc74f2afd139e26a84e68cb722e4a8043e585ba0f92328c0b708f1191e45c86e88c1f1b64a7845878e461e322bed06d1f421414837457b8c661cda273c74124f912be210864710f212ba272c3a511fe42da26dc68d11aa1282264c6890d221bea25bc015063a125e391878a89171c64390878a8907304c114420d841a17a223dc11901ba3caa23acb5b07062cc2239c3cd26b102c60588c3c8873305459243e7946a3ec21b5c65d0cb6024a0d3c1a71a25026604c809b1dd50da624186f70de251721a9c6d30ca22e32189c497291e126215bc43114490a8e2cb8599145d09b614c83b0847f0b2ca3d417f81f61be444a412182a204820bbca8704c600a4a4c41698de211ca092c16f100a4b32088c0f70d06225a021c1110086210c0928a0b0b7a3a9c603817e824b2f84021411193aa010a02ec9791125010e021897900ba23e2060d3011a7d010e02180c100ba224c9c381e8811f21dc8464043811e010c0b4823f05460174092811118be05dc2c88c571b221b145308ce0847f0304837805d0086023c0bfd329070a05fa0bbc351180a1e441e2812d0cc6254a0b4c043011e059c02e846b02d2049450a82a305be088433f836a82d30174021846b018241ac0b48455011e05dc7be81ab89ee2df20bbc10d03062fec78394111e8d05a60478d3e822335646b685a71ab9010e0478c53183a044469f80cb0d7a08cc0c98043021a00ca088c08f1416030402e8d3f11960d8c1d8831320b5023e06094d100ba09b40bb808f113e0d44226857f0e5e4cdc864831b25fa11342bf872f063608544cf8183025a07140d381110d7e11f421a887e8223113444381690db2) (ReplayFast.packedGroup 6 0x1e00387b28bdb001c3e14515800e145212fc00704bd0446003811086d3001c1b44309800e0c220b4c00702d117ae0038ad08b0f001c3414543800e320a28dc0071845029e00380a68a33001c59a44f3800e1ca226dc0070c3912860038ce884bb001c12e449b800e29e2243c00712710a5e00382968907001c44b428b800e0a2a234c00708d111ee003923c88d7001c243445b800e45521efc00728b50f7600394bc868f001c1ef4323800e4f82183c007060d0c7e0039430861b001c9c442ed800e440215fc007264d0aee0039306815f001c057410f800e043a155c0070a350a8e003869e8543001c398427785562e7a133c0070da61a2c34e826684eb1a2c34986fa84e72d6408a8b4484cf1edc24d422b844a087c57d4217968e0e9c58e421398e6077465341ed96b62c745a38a27173507a62fd8b5683a733145dd41b58eb2139a0d6cb3d17760cf45a941a98e36161a0d3c6cd045506762418498829f051c0ce41398f2e1f7208ec0b708f5037606e8ae880bf024402f40498292012207ec0eb0f7503be12c81a681d305543d240bf85da1a6205ac203057502ce65e81e881171c8c0d6405f8116116a02dc6b10e0d01260fc8346800f001c4d183d90bd617b42f8804900b601ec02a80570e9a017c7288e3f157a2b2c6b981d10b322dc4523405f80b6001c3a6807900f601f402489a307b217ac34285ed0be2017c42185cf01662dc494c8567000e1d3402b8055134617ac2f68e551cda17d456540b380b6001c2f680490bd6017c42180bf0b2a02ca02fc05b000e1d340298e1700a237840a3805500ae29a40e98047134600f43878dcf18de461202dc049000e268c1ec85eb0d0a17c405a805f195a10cc5b88cbf00b649e42b38deb01d24a640b184fb1c7e2acc6b988611925016e02f89a307b21fe45b880b5195a10cc09c84550092001c34285f100b649e42b3862b2532058c0ae8ab3023a061c9dc8d1f184d016e02d8007134649e42b380e902ba37f470b84fb295a1f9476f85191d8d03a60038e48816b012400385ed0bd602d45f0886e816b02d402489a3007a17ac71f8ed700b61e2420d84f502aa359c53389d5180e4ca49b385eb0be207cc0da81d11cb102d600389a307b217ac2f686671a3e017e4f7804981d2017c024868d00ae1a5402885d509410126003874d00ae014c2df8a030092131c05a8887114a166c059c021003e001c2f58997150618bc5374049800e1d3402b805500a6268c1ec871f0d1a053c07e813918de01240598ad509ea39b44b1404994d2074c4d1803d1dae385c0248ec681d32a7c02f40bf800e17ac2f68a53148e18bc52140b580ae014c003874d1406221c45280550bda294c52381a90a7639b202fc213016a017c05f86850d1a1bf4074843312a6058431881ed01dd02fe4d183d90d0a461c2ea86950e5615fc00380be8427001c2f685eb0cce1a1402f8d87240102d605a868d0d0a1bec4d183d9195a001c4ea80bf817e27d205ac05f000e361c05a41a9800e17ac2f6931c817f001c2f580b310da166c2c88d4080bf178425e89a300be001c05f414f80a6015c003874d1406221c45285eb01fa2b544368ad681fb280c003874d00ae014c2f585ed152a2b3c56f82bf114903be4d1803d1c863b8473a8bd300b61c9420e88130dfd03a607d84331309038621b8cbe817f02cc4fa40b5800e1a342f586850bda1c0433340b3800e17ac2f68c37000e17ac2f68c4e80bf13d476d404989ea017a00bc1ff1929001e024871f0e2e001c3c58bd1002e11ac0288980802f012438f8717000e1e2c5e889f900921c7c38b80070f1611ac21b84f30aba254a003c04908d61c7c38b81630f0e085c0038e85002e03ec6d88239138a268c1ec85eb0bda343c52a401786a2001c00b89a307b232b467e89ee802f11ac3c389a307b2001c742803d0bda17c42f785bf0aa630b4636939f273a470c72181d3002e0382003c3510d0a11ac02482170f0e058c4d1803d07b21a549d38007271632b44e284331b6231b45348085238602cc72140078092001c4d58049274e001c38b846b042e1e1c0b189a30e3e17ac57880f7138a31b453480b5086636c411c80852386390c05f82a3147d02fe2df82a0816b11ac0248007274e2bc416193b3130102ce0e982672309012600383c506a211ac02489a307b232b4219813901f202cc67e8680816711ac02489a307b232b409c80f9086602cc14490c30fe502ce23587871b62397c2f685ef0b7e154c6168c6d14d2390c0598dfe809311ac38f868d0d0a1c5c05f80490dfa1e2c74280e9016a10cc553827481d302fc38f871700921e2c23589a3007a17b42f785bf0aa630b45348c6d1b62397c721805b26ce051c9ce8e18817f001c342846b0d1a02d421980490dfa0c8c235871f0e2e01243c581630d0a02d400386950d2e154c2ea818f03261a8413984db0426277205ac0490e3e1c5c3c58685000e1a5c05a8277111209d205ac46b00921c7c38b878b000e02d41a889c0816b1a1434b827325b22602024c007122e11aa003c9a307b202fc0778006802f051c70c4007800e1c7c38b91b708d6201400b80bf02c21a9a00bc46b017e0584003871f0e2e005c5e88239061a33f200bc71f0e2e001c8db85ed0bde11ac4028c2d035202fc0b0871f0e2e001c2ad8a4b029e16fc07481850d2e))) (q (q (ReplayFast.packedGroup 6 0x1234820424983120f1207fc33704920adc21880b700a2326c633824b1fa6403c815818502a63edc891812f1f3a00bc07f832d07de4c6c22a87d509850cde15b80b71f8e3fe4072833704963fec0c2890b06f23cbc0288c671ffa1c148918f9686f30cdc7fd82b71ff20a0c27087e121fe118c40390070ae63ff467e866c866f086467e909885df2fcc5e48bf317850a8e17c81f917d9070e22d8691072a0a8c11888b5038600c492780cb09620fcc64b42a3872a032c35e827b04624b744c682a302f213b401942a381960e540c8427b85de05d490d42798d8e18cc32395c4848f1be42f042258b5e154c2ef41cd95422a9453182470f5d05ae52b8a890b1e2ad2060c59d018225843328c4901922552060c9610cb21112058c4631b4d029e27b854a806b01b40cb401b806a006a043d171112500d63b1803507bd006e00d82d3039a029c04391d1007e2e0c15a8bb6810f029c1d683ab087208940e682af073e05ac87582f10ebe02c431580c1010e474429c416b876a0eb43b4839f0756029c0e6801b02d6481c115cc5b113d05ae16782d3055e08ac0b582f12a3e09ec151416b88720894170875f0d9607745138287105a20ac8e388a721760cdc30b88ab0292059c06091d11586079c29c82770a163f2c0b5902305521234799422b8f2a439497a828d0dae08ac9a986a081631b2c0ee9136810f547c34182f0803709e4043889f23a214cc29c83ad0756073405385f1076a0e7c6318c5b0f6203eca33801b148a283c6738485181a189c4e482f08037227c2998c5b016212d45f8801a816312ec4a94087814e0eb41d58279087208948e881cd0be20abc1cf80c1193a021c16c86d101620584a48856525fe199c9208d4b0b5a15e41788635087a09da058c3ad04f247440608087193a0b641d583b50da210e40e680a7076e20d40c78c1126e6059c2d6862b01622a6c1784279a3a217c41db83b5075a12041bc855d007e156c4a98b8304f254fa240c76307bf55b444943538b2e2dfa178cbb3056a2e0215dcf35065a3c82060c5b30bb5006e60b82af0036456c15d84b502fe4944242867480372c7c58283850d62006c05b861101810aee1708ac510ae239c15d82b11766317458442bb964a317457a42798ec61ed42d686910bb617742bf855d0e3208e20e6c611039a08b62c68b46839b07341ef8b48839b073444f845d169d08ae35e822c839b18442f883b7076a0eb411581cd169e11745a4422d857609e20e6c2d305ae0b540e6822c8457184405385f1076e0ed41d683ab0b7e47442408b4f05a60b5c16a822b05e2198c4b08d3e85e30b4c2da83850b7e1d8c8ba879512a6161c8ad8161135625841a384430bda1e0417883528b0f12d469f44818b7e1d8c3ca86e3007e1e343c886dd14361d2410c8c5b090212142fd817f086a11ec2c386bd252e0a3413c46118b7255b422687210afd16d62cb8bde88bb47442d9843a88b347445a240a78756029c59f422b937e1d8c115443b807e176a1efc4bd0b6617721bcc5fb0bc1029e05383ab006a1d8c1bc859716b90de65be858d06f108ae00a9293139e1e2c0b089d0839b25542fd8956814f0eac5b280a716c21da40e682d505ae0b4c36883b7076a0eb411586432a3e18a43248945025a273a115cb2b182e1162053c1cd05a61b441db83b5075a0eac3ca82af073e18448758b65162a245448c822b15f6077436585b50d6240647e69013105a22c460b8153067e229c21d8015297e20bc5af862b0c6e1acca23918507be029c08c41cd8be20edc1da83ad07560e7c0e642a38dae49443ca845d294e08bc24082a2839b0abc5b28b1516c61d5439a86a50cb62d8436b87690c2a22f444d83e51656190ca8f86290c5608642158775292a1a5c18c81cd07fa064a34bc537155603142e78b5d025a25942f0464384161a5a30ac2af162a1a9432d8b610ed21b5c92886150d8e246448a86eb0dda18ac32186410cea547c10585e925ea250c0168b2b02820cf47cf8fd51e4e220a32dc65b2b891a9e2b1818e8d43425421a84270ce908368968b7c81630b4c9288795183a02c4a53820d2a3e1244003461581e6036424a8029247517c61d5891b076e0ed41d683ab073e1a9c4898c3b00fa0abc30a8383070a1a8411286c315c627644be85f1176e3b4c45785c715ad1b0e15a89248d4326b415a89988c2b24241c283830ec60894350875f03ba1b2c2da882d114e1854315878b002a2432350cc3b131625d494985f10d422b7a353c3ad055e244c4848c3b056224f2091c10109f6048a2f5c5e1091a176a128c6b10d2a52dc12845b5877e0f141cf9202844712d435a844726f61ef42f582230b6a2682350d1d1007d1a7e01f929285cb0e7c02041c1872e0ba40e08ceb05c915ee361857a8d3346448594697a5ea250a275c74121620e1c27546958d621e7a342c6851771156600a876706a24a3c3c5855913a11556259941e8aa3224c86580b28297052c08088a309ee4baa153c5510aaa254a137c26f054d149629284990db230b2346c3bf11320f122d3c5a7165d1a163428b908d130f143c38aea8d0b169c5ce468383ba4092333c6b306d61bea318cb83056a2d8a317c2b51651017e3a4805f225d09de13b8b7a8c3b1d5474045fb8d120f1221ec43d116117d65aa8b41056a2dd22f8c2d31b3117be1db83b906e9) (ReplayFast.packedGroup 6 0x346048903f01123edc745808d024a430c9f18f9d03063dcc0c393b3000a40f457080ed0782500c660829f016502360448fb703063dcc79f80df012240fc0dd800501aa410404685c5100e43fc068800b2782224c66094d12186003c29240d581123edc0c18f3f01be024481f81bb000a4fb47ce812502fa042c007903d15c2168c5ae88070c2243fca2b8bab28960352085cf7301be06ec0854125800a224a085d037280e048a04fcafd100a2472044c09f01123cfa04fc1670376001405984550886224c2c1848d207a2b8410d880e81230244107810b1ee6027c7db81030b9e13dc9e0409f813e042c7b98091041e173c27b940324523e72085c091000a042c0928fb68217042c048820f0a6e06ec00281670626173c3b989351752202c8dd8879206e02cc2a880c908e21c84a2c8cb51292181c61c412583060c4a04fc09f0789042e00283050b9e2df204fc091041e0494085809f1f6e06247b985cf19710496085818909ee3dca085c09f01220014189818c813f00140c281ab1ee5024682085c90376024428085032076027c0cb88090fd614147ce939d1ee614dc15b92c71f6d027e07680df013e40f2048c537208217240028091171500d63ff87f5111a201c01a854c8123410400282b72156505c7db408981123e740a3894c811304947e98e8b021602440aa8153207e40ac9f5808918e904967b98fd3029a2532078c32d0157051c9674091929a3f4a007c00513ae1b4c0484005800a003c81f81551fa5003e002800f1f3a3a2c7e98153029a40ac7b9810b015600147e9800f1f3a05347b9810b028604f2055c5230113145c1834005801e3e74002903f01124f1c7db40898112059ca9684b3140d02267e9903d0b46201c87f85bf01623c0407685dd02ce001481f800f1f3a3a2c9668f3f0926086c47093b1101e063c22a825f25b100160078f9d015614dc0078f9d0b7e13dc002815b1fa6176c2f0820f03d64f049ea810301110016078902b09ee00e429b85bf1fa6176c2f0947f041e07ac0938005032e4d9c07cc80b0686153a078c5370b7e1fac4048fd30bb6083c0cb40898a022fda007cfd3001e03c42ea8089207e40dc2d7848504ba40ec7b98507029503c607885e0811300f40078fd3028e012c2df85d5207e13d420d80891e7e037ca018197149e4d9c7b988091016141c0f98337237640ec78091d900ae109c07c8183221a3edc815833f27910226246800f9fa6051c02585bf2082176c2ee800f024a3cfc07a8089206e00f40b78f7302c2060c0c289dd1e0207cc072852908ca4d9c404841d08222f5c821903b253a2dac125416f828e33b40914089824a3cfc0b785bf011206644cd8f7282df142c11b4089824a3cfc0a381610306277478081f3006e0394294880d0aaa40ec2858aaf140202248214125828e023440390ff024a503c7804125828e023440387f501be060c7b994ad11463304285946d207503c67e981470b7e3a1c81e85dd01da168c4038809101a1fd45eb87eb01e23edc0928f3f287e3c040c181871ee640bc01c8101020e500c42f88a31aa2355466082f50a021d848159423085e23140b1883f0aca0f043bf839f03f60cca092c21b028e168c406887701da16fc25484631e02060c7b9859b280503c60b380f10ad2281c7e98147207a168c4068877100e43fc07685dd0b7e115425492cd04363cfa078cfd3028e003c81e85a3100e20042df8fb701da4f240588f01101a1774025816f28f205c479f805101e2086c8c181f312ae16ac2d983c9173d003e7e98fb70baa41042df856f001e1914092903b013f122479f400f8212051c06f8f3f091240ec2858c25001e027a12ec5cf04ba3c0423681831f6e121481d84150a0e1a3c1a043138b9e0c4c5558f9c866f106c27a93fc8627055478080e5032e202c8dd89272076201c87f849514190ade81f85cf02aa41042ed82b71f3a14145c5814b0a5a3dcc0c281831e02039429480e9100e2024500842308361fd45eb8455208640dc8be84730016092c05c42b78156176c81f81ab8b9e06aa12ec1550b9e03940cb880721fe12345064237891240ea117c823100d07ee82181d903f64fcc557903a8437104c605420f81da037c81e848d1e7d07ae20a8485207506ee0a3814d1f3a02ae5558f72812311b4216887b08da10b41fa8e8b01f211b421680910a3608bc12e8ffb04be40bc1ee870d048217cc337865d03d6403c225881121fe02ac84c8aef00a63cfc7ce89e51ee6060c7e98fb701ff037c96640ab9d1603e4236842d01223a2c12e8ffb04be40bc386824101563dcc4f28f9d02b6332a055ce8b04be1c340af8cca8123120c35983f0811b17144dd408988aa086410d902b042a3fec107900f011240dc22f8465207a3c0415b808d10263342046d2d90482068c046929f1ee5022622a8091011203fc2f983f4811b4b640c48241205e0bdc96140898432086c8158e8b042a3fec046808900f6024440b88190fde0fd42ff836b03760cdc7b982fb27ae217c7db8f9d10f6507c1f780ab27da2eb41898323046e036219bc21904360234a8e802f19b604ba0ddc219043640ac0a982151ff600ec107900f009a07cc044903f0bd6225481e841f01da1f2a07fc219043640ac10a8ffb041e403c0d181f3011a02240dd81bd04820bcc17d92d91ee603fc78042b78b8a)) (q (ReplayFast.packedGroup 6 0x14462840bd817a244a068c5ab0b5e2a545468c490b2628ca05ec07900ee01ec03e87c727fd02660c88969032502463a793630c01021e999922b0d7d02163a3952080bb0df44774045870a2f2a018c687044616f200ec03116ba2df444f873f003a438c0228b05070a017444980b3174e1e5c1114045803a232c059401d810a01145d2801d163e00c45ae8091010e2cca048c01d0122006c433889e8123007444f8085008a2e9458f803116ba021c49d8b32810f2df416f92a310a6021caa88b8a810b227c172801c808b007444f86d7008a02cc00e86d7163e227c0188b5d126a0244599809910aa23943848b0504662e8c90c808511262e9c286869e81332c7c00e86d701222ccc5be803116ba28f405e8b050132224a05ed5d105c22d2204ccb7d0e7e24d411994cf17460f6430f86a914d617e2048cb7d00622d7449a82df296a57443548893160a04e45d1401d80622d7458f8b7d1756024459982df0706166c5b7801d0eb22e2c0d389f71125024644f835107322eac58f8031081a07040488ba705a60ec41de409180622d741d280911746227c00a8b7d0e7e24d404c8ba50eca0e9444980b30f2e533c931899f085a167c1f98c8b07a223b42a882a121760b8a04cd159112602cc47894cf147a19fa048c935046602ca042c03116ba24d41c28669160901765a483632a722eaa018c93500b9000e02580e30005007e00f80911e91007e795837f003e00c467e81928063007c0188f2f00f6008c0e780551e6a032c131800503ee03ac06880531e42051c02b8f4f001200e40428f4d08224612042c02500fa0fba018c01f00a63c840a380571e9e015479a807900f600ec0fa80311e9a021467e8f1b13ca023412087ef157620dc7a8408580aa3cd400f80531e423bac12689e501a100c602a8f3503ea014c790814700ae3d3c004841100623bac08c824d08ca236a018c0311e36007c67e403180aa3cd40298f2100ae3d3c03c807700f601f44f28241062211543f2401f80ae3d3c02a8f3500a63c8403c807700f601f404c8f1b006204640758aed000a007c79789e504822aec0428310803f015c7a780531e4201e400f807b04c62a1c55d808588aa1f947a6403185e6014c79080991e36217c3f788650fb61fac01c814700ae3d3c02a8f35004a002438e8f57017a3cbc06a87c925fa3d3401885f309f60f8a018c0551e6a07dc00280851e82015c7a7802300f6074494582411dd60bbc01894970f0e3d4a06ac0571e9e00942088106817b0bcc0298f2101323c6c42f87ef102e00e40a380571e9e015479a807900f600240fa81a3058a06f441b91831dd617cc7a8841128de3d3204cc2f300a63c840a380851e82015c7a780551e6a009403e830f1e5e026406a8eeb049a0b141e7881508221f647a686f30179035604c80551e6a02147a0830f1e5e07d401d80531e42051c02b8f4f004a00245108f51120627f47a6409981d6001402980851e82015479a8f21076e3d2c198891281233cac0428f4100aa3cd40298f2107660ee47a580fd0009021602a80531e420aec06a80990122021478d40918132035402a805305763cd40fc8f21029202440c18f2b1e460fdc4f640919dd600dc06a80571e9e009408e80e7082e10447ab8f4d25fa509c79785f30121039e04c805500a60aec79a81f91e42052400493ce81330ce4011807b05e6026479781cf01ce09ac13183c481cf01ec179802301323cbc0e780d500aa014c15d8f3503f23c840a480571e9e0024775803702163c6c09b82f90ff63d24130800501ce24ac55784111eae4fa47a6410b85e633f204cc0d500a63c840a482fb05ee3c6c7a48189030a3cac77581191e46026477189ed10061fdc2c589fe81ab014c79080571e9e01e403e85010a0e142c7a98f551066014c79080571e9e141c7a9850100aa0aec79a81f9029201e403e80d5109615943b88348820f4bf47a640d580ae3d3c7a8805500a60aec47b8f211e6a07e40a488371e55034667e8f1a8123015479a81f500a63c840a482bb01223c6c67e82f32786204c423834481230bec042ccff026d00c621a81f3006207dc7a0800501f60214790850709ee10d407d808525da3c82018c4151e56053408e8037001207e48c187c90fde2f5c409809109f23d340188f2f05f64f0c09085f3001650bc9a74031842a180c96d92fd08aa00c497d88da8123002408e8f2b029a00dc3e4886317ae460c3f794770f9e2fb44918f2f00160bcc22a82150172090448381d71e9a17cc1f1408d85fa217a044c04d242d00160028fd2801f15a4449400581122b840468089207a003c7808091207e00142318b6f089211da046c089207a003c78080e5006e06ec002902b0b462b84231880b12662dbc539847d07b20f141bf89e917461ae4aae8892811302242e29041091a3cfc0078f0101a25042044c0891f6e024481f8433001e3c0407281bb000a065c0468f7302c24f1c7ce80d125e62802068c00508aa02ca046c00f01123edc048903f0866001408f8193011a3e749f18805113d02361bf800f1e02039408381bb032e20243f588070fea02247db8091207e001474381310202500c117813322fa217c27e81630ec20b7481588290e22053c1b7885706ce2d72007c0891f6e024481f808d03063dcc09290c327c63e74068848d001e410481b85c502dd) (q (ReplayFast.packedGroup 6 0x67c07c8aac816302c4801401395563dfc28e906d0a4e419c20a8fdb02aa140410184f7014e477444280132859080e28e8c6083fb107c08fc48520d102d67a48fdb208a025c05b800502a603ac0ca82bd101209f41418bd7203202e497a824a81034b64757825b04d20c8a008c11f208a054c75782f3241a004482f80810fea201c237911501b603b407580df1e1241a48178f4904c6029414e82910935004613e8153016a406419681f90022202c23780eb01be40bc44c8f48816b09f49cb8293048202d20d2c1a5272e4bd488d824104fa02d605a80048163411475781f90406081c80c902f044641c200bc03b085e3f6c11c8eaf009609741289069123a05842df85650ee202c47dd810d09de04bc82282f3002d02c60a3804b007602c49b38f0903e607f402380f7205d094612e90691fb6051c025803b04720944a1190710402083a128cf7f0366094212ec1b3085e3f6c11c85d5123a0a247bf8251a08a483498289e0847303b406f9069091a3d2211bc4150836419c1e6906280e703b4209807284670d34326831a845f11544834227842a180ca394223a5fa00bc14b421d8eca1db42b2421ba87a158203dc21900f5076e47e864b06a2076a107c0ed195d07ee35183d282e32cf40db8b0e818316442f980c1060605c44658c591a0e3264354807f19ad030664c81fb18060e1c0db87990e8a05c466b821b018218ac10740c185ba0e1c448858d067a35b40608d80843732640fd8cd705ba300c1c38d7f043633544488c5906720e3c1d483be843735fc64c81fb180618ac316863b1af636043b294b918b2491c1c79193242a05d40bc808a841f2a741a382af043a09420fdc00102e1072e25c803e82e316446bb41218b4e2cc206bc1490982035c16690f704dd03561cc8015069a072c0b89391063605ec06a40c982420c5caae83ed0192011a0fbc5b9143507d65958115165107ae2c48595190d07962de8527045103d607a84da83b71d243b2923f11fa2864212924306aa507c54841d7897a478a0e8c7030bc20b5c16a8054839f0e141108250839b12ec023414382860002011c5b10ed6008a0e1c2d70291000600081c2838f00042ac41c180020a9a0dec0010f2506ee00086e88357000442841a7800219520ccc0010aad063600090b8830f000426540438002010a0c2c001098905c6000845082df0004652416b800224ba0adc0010581053e0008238829300044e8414380020e7209ec0010f8104e60008574826f00044da4131800226ca092c001135d048600089a8823b00040e3410b800225da07ec00113210386000898c81ab00044c440bf8002261205ec00112f5027600089788127000430c40838002259203ec00112bd01ee000909880f300044ae40778002256202bc00112ad0156000895480a700044a9405180022542019c0010065011e0008092807f0004340402588b234ec00e85b30a0200fc30885d7168e12cc2c98b4080470eac3dc40218d8a1e3a000c021000212cc07e4021904e007200fc5a517ea1a62001d019065a4112000c02312820144029801f004200040018f931f522bb404190ff100e06540cc82b919e205542df83b3076e3eac575868901c1000e010800100a2007c001805700aa0144029890909c60edc062891280072bb4563846e8003008406a8acd0b3e014400f807900ee015c02a807b00fa0094000901f20424ffc07184131ce61b1c1cf8c8b11e223b4893919b0006001413f86e70dca232485283cb013a1f9c1fd4003873e0abc1438fcd044e042a000c02500a2007c02b805500a60a0c00283b700023fb47f780c51faa104c0fc814900050006028801f00ae011c5768147032a0aa4403800128ae076c1969185209a104c827402580a2007c02b8055008e014c7d48f9b1f4e2c840718413000a0edc7c98f9f19e207e430682a88043008406a807900ee01ec03e93fe8043009402880570fd20354011807700aa01ec08e8281000a0b641cd869b1226015402b8021074e406c0ee893d0db202fc31480bd0eca251a08ec0251211042e0a382a881ab008c02b80510932250408585bb007e007402b80530dba0354494891f094a422c7d48507211d042e2d98acc81a30acc002402580ae01445f1402381a2008c0128455021645942dc881e821701e403b805700a201ec03e822903ca4ffc48483a712250096624891e804703443718057004a014403e801f20f241d420980231f02042c22a845f07de41ca011c02305e6034483c805720ea104c028801f01c6014c7d186e310be1fbc43b84ad0b3212aa011c0d120f2015c83a841300a2007c07180552036014c7d186e3008e008c03d8cfd1f0200e40a2811d09561adc43981f703ea2f5c00290052876073c1318f0a823b015c83a841300a2007c07186e3023a21d42cc84ac823b014c7d187ed0b364be2085c0e3095621c443990ff17ae4b34a1d8fbd03063c2a068c05700a203442cf8498820f006c38040d181a2014402b8229089a31240b5805100ae1b4c00d897e81a3041c371839f159a31240288057033a18ac114844d01a22a0c558858f14a50346958874f0e6a23bc44d877501a228bc2c98a6281a323bc44d830511d60342083cc4900ae20f41cf8051033a08a43158659089a041c51c8591145d041e2c981cc81fb247c2cd892481cf166c5be40d580ae) (ReplayFast.packedGroup 6 0x456c0248f49000641b40098fa1002e3dfc027802f07f2419a017c011000641b4242802e809f0044001906d002e3dfc0098fa10a7a15049764049800641b4008802f0022000c02740119fb600440098fa1002e500c7bf4011800641b400b82028007004c7d080171efe04040a28eab002216fc7ed808100064f040cb880710121fd43f588a31aa2217c28084d50e8e0b7419d936f208a20e4a1182ff040241c2001c0111fb602042df80131f42005c7bf8101028a00e4025819726ce201c00187f520d2228c2ea906f0a1651d4833855520c5000e0088fdb010216fc0098fa1002e3dfc0a284130842419c8388197100e1fd44518d510a02000a008c011009241a40098fa1002e3dfc7ed80ed02020514a044011802e3dfc008842f01410046024906900263e8400b8f7f028a3f6c07680591f76168c40387f51146140400840599fb6005c7bf804920d203b40098fa10202051402c8501103a04d202ccfdb009241a407680131f420a244ed80131f423f6c00b8f7f20d203b48228c4320be0cb480c8c1f05e6069490640498092005c0c740498092140400b8f7f00263e847ed92ed00e60164784846d014313ec831405980263e8400b8f7f02020162039c0a1009301247ed823908660046144904500263e8400b8f7f0202303c237920d0022201c3fa8d51065a4bd480c4059a2fa1fd44038ca0809341bc7ed80358b8a0072017c5c120dd005e02c80131f423f6c00b906d005e3eec01a85bf01023b8c2839067090a178201acfdb002e00bc7dd80131f4241b40a385cf16fa13d462f9063009200d44f64049a0da004c7d085010a0e07f4833402f802e41b47ed802f0b9e0072017cfdb010216fc00b805900263e840a385e1091a3d240cb880721fe060ca078f08802f02d4831842f00b201cc2ea90691fb602042df816100263e840a38eaf00923eec77181970a02202c2b288490ee203a400b94230f024114058828b05e60d2a00bcfdb02c201cc02c85d520d202d483180e9085e02042df80131f423b8c2808565028e065c406804b1d5e41c4210835920060854268848b005e005c09740e9885e02042df80131f423b8c28085650ee2051c02585a1043a1dfc83882570162083a024c0b520c610bc02c80730baa41a47ed808102c2004c7d0814700963abc0c1810d10623c2404c803705e603a42778565208a02c43b880170b4208749a3907121da108480c87cb109a012200bc42f02c2159400a80131f423abc250830925ce400c8338413002d03a602c85d520d2060c78484631fb602042df850101d102d602c80730baa41a47ed85bf08be106400995331f4101ce05a8b7d18be058402c80131f423f6c0a3804b1d5e047c83480ed00e61c6439085130ac224742078429086e418c83390710f1600f41e3845f042a400c100923707c101ce05a8b7d18be3abc0399045063e1dfc1834073823e41a405a816100263e847ed8147009604cc2b0891d085210dc831906720e200f422f820700e504ce7ed811f20d203b405a80131f4214047718fbb03063c2423180e8823f02d45be8c5f225a058402c80131f423f6c0a38eaf0866158410d8513023e411409994e9021a1542099c16105e60054184814f000a0d840758116816b058402c8fdb1d5e174483484330ac2086c2b38513016a047e18f8306816b05847ed85d120d210cc10d80590ace047c7848099091a00540a780b4823f01640b084330ac2144c0c1855080b33f6c83785c500b20072074c0131f42051c0cb8ee314023eec0c18f0880b33f6c04080e902c2004c7d0906f028e065c40388090fea2f5c08f85010a16419c02c93c902663eec00581830bba3c249fd886b20c50166074811f0a0241bc0098fa10a16419c1028fdb028e02040cb880d009605fc9b3816100263e840258eaf00b2000c838820706b241148018215863e4b8a102c161007a418c43585dc82ff05840019071083a1084831886b20d1000e0098fa1284643dc001411f80263e847ed81470102065c4048bd7100e1fd40748ee322fa3eec00581831e124fec500906308aa5474a688a1c81d3176c009857d20da3f6c83780131f42051c08f803520d20b6c4f6800b1f76060c784852901ca202450080e917ae11542328423046e02e4831907126b205fc125408181da0204834420389ee3dfa0fec9a1213a4b9c9cd860e80273f6c009906f0b8a007400985db15563202040c0eb01ca037c8178f091e9212cc040411f81da107c07440f981c6047a027c48d22b5004e7ed80130f4e173c836401380263f6c11c804f20ce03e45168fbb092a3d243ef814d273a3dfa07cc04f20ce12540279067040641b40fe8fdb002608e4004939d01f1080e7ed904502a6013c833823927da3eec0cb880721fe12549668f4883e712547a4404f83e6411410193ed1f76088c7bf8fdb029a00e40ae804f0472186c0cb920d100e202c87f8a59276e41c48348437042a104ca558047198e3d24079902e83e7080c9f68fbb04463dfc7ed814d007205740098239032e201c40690ff276e508c8349071295620dc38e82051e9207cc80c902f14220a54a45422380264e72101c013273a41b420a8fdb02aa013c00982391efe03e45168fbb032e20243f592c681f33dfc01c8fdb20da055407c957726ce02c682281ff016103e67ed803902aa4d9c8228fdb02aa))))) (q (q (q (ReplayFast.packedGroup 6 0x31945d440138026043c59d813102362e12009cb850026046e2c88b9e80272d9422e810f16760e640018385161a2e1400981178b362dd2087c10f08ba2eec5b289e316a1043e9b48b9f00ce0e1c58681431a55004e1cc809d0f2e111c465811d1eee0d7423d8012821b098c1fe40cb81960e6c0c8404f809e2d3a085c677107e187207ec437086a1762077c41f2911039e131821108ce0ff40b4830d0dee11b4646409f829a260c6a840998c622d3a033c38f0005018e033809900c6039a033c06715ca026417380630e06302400a8799013e0c74a1182ab0a2a133a04fc161293e05842b282ab0bb9019e04f812d01de027c173831b05ae026494a8063002a019c1bd922d00a6039a077c2d70132027c03182e7031a17bc13a843701cf1784115409f85ce005418e83210bde0d3c033c1bd01dd01961a7834d008d018e26082e7046607341a7812d122100e601c803b006e019c03180650e263bbc7b6809f138e03f42f986031f16039c22a846d1f0e2df410687470b2212bc54c86e7019625ac04e81cf142503f655b809f16fa17f42c8837f0d56042c54c409f813e039e0738a3a813f027c01c803b00ca3db401b8eef0e26032c2368227199e03f204fcb7d006e00e40328eef00763db4131896b055e1cfc2c881cf153204c45094065806e045c04f82f3021e3c0c10680651df5027e086803b006e045c77e803d1e1a043c515809f0f2215145d4410d821e00dc08b8f0300763bf408682c325ea2aac12a89f0822f045c0c4800316fa1aac08585911531045e00a82f3021e043407b803d025a227c3b8811b20963fa4032c06300ca019c08b411b80f61e443c5842f0435043e0878b7d225a0d445d4410f938e043c0af8189025e000c355838704f625aa087c037007600f47868efd1ba6135c187852b25c6227c08d8605021e1d9c547411b8a02448c44f81fd09fd04360318065006e00f408689c7023609247868f031df6067c1e283c307360e3c405809f073e28ac4b58a1323763c4c78b82df2ba251f208dc0370076092477e410d849200dc01d8efd062a0f1207ec703157d03e65a7863b169503b69af85ab089a1e5c35c938724b2461c3df84b308f25344052811b07da0bb409b9449046a4eca06bca310d09034e555819280a70584029843705aa05ac16b89c5033903361788b60815f49fc1c4407d933a02bc00383c50aee01f41e18089044a157436980d723d502be112835706aa02bc07e94230bc10326a3d8190815f0d5c07e81d08153316c2f0801c814f1b4c0574099800e0e2c227408981121d8c66691748113213c003c007003647c2040c10112d9016638d849680a31ae4064404382a2029a019c3a3134d00c60a2812280571d54284401785763d02003c007002e00ac019805105ae0b5404c8059106a0b4c02180310102101c4b7846d0111020616b82d5002e010c003802b0066014404c8059031e0efc16583b1106a00c41b9867d05a6020434381b101c20c34044ca290039016616b82d302c253a40448ac880a3005c01582d705aa00cc02180070d0e0b4c00a805102c2247402981c300b22714044896f091612842649347291a0644346822880a3273c32c84b680570b5c16982cb000e0144040920500661a1c06980cd25b205a401580a9185a08a2069cd1f08da447435a8399071e1a1c36989610bee13cc4a482be81131ad416a805300b210bca7c89cc810329c487280290e66033202ac41d01110146980801705ae0b5402180b280670b5c16a801700861e4437c8032808701541238790802f0b5416b801700ae005c16b803f0772001c169804300a20204659818e8103198c13a8687068d010e1ab83510d0e04bc18f804280a30ee40c9401785ae12ec01f40078d0e0b5416982d7038e1d9c0cc8007077200fc1ab8187002e1bdc3788185084e150c3e991230325005e3b382d705aa06640038357030e1c6c165803f080643943318cb5076e0ee484f82d3038e288c112850104ea0dd400b805107ce034c8ad8eb9008a0d7c14240518ee2281418590571fae41647ff901520ba0554076803b040201344454017a45210042984007800e0b5416b81990f221be43158767213e071c11282cb05a60abc028801d002e034c36a808113ce2cfc1c08b4a80a3001c952403398b60072003c2d705aa06643c8814928aa0b2cae386f50df21bbc0d48767213e0b4c0e38a230d0e00cc29780af000e1a7424e403385aa0b5c0cc945505961e44ae3814903521d9c84f82d3038e288c34380f9118621f40198373000f001c0d8805080670b5c16a81990f220524a2c80f9116e21f446186f50d0e1bbc16580af076a1be40d48767044a0dec991869d047a079401983d724c20eea07cc2d505ae06643c88687059605243b3909f0a4e059430f8491080a0ec4003823b047a04a401940c181822ec2022c045070e0e0c5ee40f5800234fa074cb3f070a2be205ac0b5165101160228c70816b0e0c59f40b18b2e2cb2050c3ff1679020659583a5162101ce50f907c80b3020c0b58790809f0ca43be40498b2e2d5a017cf97049a3bc200bcb6717622c3c1568b3c8027032c138875d064e10b403b4011891e03d2001c00320da004c7d080170afa141c83381f3000641b40098fa1002e141c833857d01f2004200bc00320da004c7d0801702963dfa008c0030022) (ReplayFast.packedGroup 6 0x44405b8f03021a3d0406f8195100e43fc406880b20a600d41db815d1faa04347a080df022201dc08180c30bba0064a2280830416412c82a9013007a015203bc15d01ee0edc167826300ee29d47fe80fd209a151c82a410381ee32cc04dc0ff1f71010e1db8fd520a2010c82985c90bb60072021c3b71faa044405b8f03021a3d0406f8195100e200400d80431f722b9c04d827d07620d6c0b68aab02063de2021c3b720a23f5408880b71e0604347a080df032a202c8dd85cf0085043614c93b28087044c2b18aab028214047bc904d082a010a05bc3b702623e7c05b83b51556048c086818a82630edc7ea8111222a201c400801b02463d040798899053209b406c8fb906b602544f54123876e3f54615811183022aac678410d91323d02048c211021901ce34e86930d1611b4088402195563da200fc09102460e3c039801f00420b2c16980070b3e04c45e38399074a051a098c0070596167c1bf896701aa30fa048c0730e9e048c1c7801f05960b4c02780210b3e0dfc1cc878509ca0242091c38f00e6007c010837f0b3e001c16982cb162a1b3457d95a916c901ce1c78399009e2d9c00f82d3009e2c3c027801f05962cf40038cc306fe1a5446e90d50e764d2a00fc04f003a055403981290042167c00e812302621a941dc82af02c6239446e88ad2136184c00f91910c562e3c402879082c700741bf8c770b2e0e6459641318b2e2e0a091c07302520ee447e81230d4a1aa45d741238736048c1dc8073025223f400e80210b3e0abc1bf813102c605c490c838f16bd05c647288dd115a426c309855f17ea18ac2054163871e2d8a098c123077201cc09488fd06fe04c439e8b07175e1c2c5a5413186fe048c039812906b60ee447e801d0042167c157879f185e239446e88ad2136435433d839902c6184c31592a90261058e59c8b0b175e06dc0e7413187d22fd45a2412380e604a4027837f077223f45d8921911ba43545a98123071a0b0c1cb8b6706da0242091c3b9055e048c1c78b6682472c3c47e8bb10e7a073c1cc817080e7013c00e8771071e0cd402fc58d0115013e8e8837f055e0ed48d2804f00420e641dc801d07360e3c02f8131024601ca098cb390af62cda091c753003a14fc39a837f02461de482888d10ea204c2091c7710ef60cf42bd8b4c80bf1dc48d282af111e16e4116858d0245013e02782cb21c604a2027c3b5234a0abc1bf804f000e04d45928b5117660ac45b2404f82520ed48d283b900be20143a8813f21ca013a02fc5a900be1e420a6c4692a0900861da929b004101ce5c8857b171d008600e8c6302c605ec0b18021003a04fc6314021803a058c1dc83b5055e05342e28073169e2d4c5a286a50eb2170c010414d9fc23e4c7ea814d1fe505ee003853282af3f547f881571fe9058e0b1889282f300740aac597170d023e0aa8197011e20320bacc9f016905be1c28b22816b02d4083cd3d143902d669e8b6d020e31345d08b8902de1d3c263873512c218ac60885e10b3e14dc3ba8b7b119e135484d8881016a143c3d5832f168d041e5b684c70d6a041a0b7cd3d173d05ae2ce89aa82d30e64003844e820f041c4c941658526446c99183b0828f2fac0a38b3a82c71134863415f82ea43f20a8c1f9087d053e75c8115008905361958b530b4a2d120a4c765034e1e2a0a3c67711da0e0c33d9197217d05161c3800281934ecc064413d876a001209bc5b9232904d608f8d268267006c4c941318f8a42c45854129821e2eda091c1ed16620cf45cf411f8756264c39183ab071e0ddc0be8892823b18cc35295c504f2466c46b85cd0cf101c603882f90fe215245564117831a0b4c4ad41078da2041a07cc43702c6011a04ccb5716862cb44f18b8681232c545938b1313c62c4203fc3ad0871008e0488b2a8033176c0b585dc802700640118013176d008e002801900fe03e401191d1022e0acc580863d03cd008e5c880230131045e58d83af03cd03e62df89f280ff140400c85b301f210ec04c40198da218e408b811d16d201fc9c1801880ff16b4504401996ae1abc3688b430dbe10e403f8019165a0e1409e8afe823b047c9c1811c823f1b4431c8ccc823b1b4431c859b0235045e3688639022e2e1208dc5f516d103360668b4c81f30eac2f140ed8716018a070c1dd16c101963ca8961068e12d442787bd04ce0b5c00d842b00ca0efa06ac3a3295242f48b140b5a13649bc3e84091967618bc596408b81162e8404e8c4481171e0c08787350d4a1b140488b47022a2d6c4498b7b140e022c1c781430e722c0c1c38b31002a4a5410b8b1d0f520acc10f88f11866208441288ad173218ac37686b90c12128c0d981c504a603843284091821e1e0c048809d03d21cec2cd8597023617d400e88cb0e8603b4362873501aa19e446b88d10f8a1ce4ace86ad16bd024604e810f0e6a02d404880d58dc618ec07c811516bd02d63c186c50f5223b43e288ef11361a940878735249202d431580918122046c0f440b586fe1b1408787350d4a02d460b801503d2165c2cd811b003a17d439b953107d603540288339025a05bc0bd818e816b171c0fa80b526661afc5ab811b8a76430c139408b91ba426c300839f2b86167c471889b0e6a0e3c46f8217168e4a149c292150a222cc40bc81750e462e6c25386db0c56022c310410f8026)) (q (ReplayFast.packedGroup 6 0xc418d82e706323f1c57c82e90bd23f349a3801903fe0bdc00d839f1fea1e8c016834515561eb2016c1a3108a211c40d881303c6077c29a86cb1992016c67a402180320ed400180271f8e0bdc018801b076e0e7c157802117b62f2c03b875b06b6053c05b800717b21a94410862b0f22006c1db83b105920b1c1498199027e0312010c021076a000c0138fc7049a3bec00c82f71c8a00c41db810d1e56038c7f78c17075200b401e80c5165100861da8003070a009c7e3824f00320bdc01d803100360edc1cf82af00423ae402289b70eb621f41d883db05262084062862b155632040ab4021804e3f1c1da8003049a3bec00c82f700360edc1cf82af07520434004809d004232ac2c88c988043000c7e382f7048607fc3cd824f00763904017859100421d6c5889161215223bc2b8856d23820c948994021a79e285c01087ac805f31cc61886cd22c223c4893828703b2084c062915715561a9a013c019076a000c01382f7008600d40ff81530062006c1cf82af032a2024405881310920d141a587710eaa2cf457b8c170d621cd412183a9162201a4366916103b24f0c19288f111de00bc2f291c1116605f42b88b3080870ed41db831b05ce006c02183b0805f0ed40018031005e0ea460b80438532002401a8019004e07fc01d8153076a0edc18c9185081e04b403c402f80360ed41db83b1005e0b9c18d402f80320ed4001802705ee00bc7da8055008500be00c83b50006009c17b802f02a60edc02c8b29129a005a02cc3b500ab2aac0c74043a5ca3e32017c01b07620d6c01a8019076a000c01380f3021a036404a808d049a3bfc779818b0e0a2aac017403580320ed4001802705ee00c400d83b701b6039401a8899053209b408680d902ca0d6c3cc84cd015a0da424694670912123c1bd94ff1e2a3c5c45f862505ce016406b812103a500f6233820b051a0c341fe403581be00c41da800300360edc01a83b101d2305c1499529063204b409d8016806b147c0188aed08ce037c6f280db00320ed4001802705ee006c1db83a9005a519c7908f57006a05947918f35002e03c498187fc806b37941b98371061a0c6c5078a451652303400b402d8752119c1da8aab031e0dcc887830d148900364098bd705ee093400680b8804f00b40188019076a000c00d83b7073e0abc01e84e91ff2009c16583a90532026c7978043015e3e5c0ac8054804f00f47fc801909d200b401883b50006006c1d8809b01860b5c0768027006a3e5c1968387165100d60768007013600f47fc804d0032054c01883b500062aac7b682f9167600d49e3900902d60c1403882a2804f1b8c0268e5d113204341b480d91f663bf480380270e0a00dc7cb8727239e4022061c39f055e29140578f2f01e6226406c8fb3004e1c1409d8f96815f033c0218f971556443c01a4043809a054c1968b4f16a6243c63586b10e9e03f48c2403d8032054c01883b504160a4c538803d26462264797804307fa30ac77e4043876a0a4c1db864303b200b400c800300360e7c0038043055e01a60d683871622197c3668068807b0ed414983b70c860764016801902a600c4001801b073e0abc75c80450eb600f40038043029e2c54366957f00d3087c8924043870e2cea01ec20b03b20abc0f083fd05b23cbc77e80fb012e091480382bd0b9644ca016c031076a000c00d83b700860d6c057820b0526250c538814f005a02dc003806903c20ff47b681190fae00f205bcc851675026e06f809b021a3cba057cff9003200c457c832d1f2e010c1ad8031076a000c1db8aab00ab0c6460b4043806200641da800300360edc0218ff915f20cb47cb805507522aac18c8f6d05f22f3202acaf9065a3e5c00183b108a62aac7b682f915ed010e1db820b076a0a4c4a181d90032054c018800300360e7c57c8a71005a010c7b68069015e4c8c44c8055016d02be0f88bcc80d3001c22b404385f202bc5de8bdb020204148b0875b054900c600c83b50006006c1db82af04820b3c169803106b60e441188069001201dc05b815301be010c061816500aa3db417c8a7d10b6216445a817d0fda202409381eb033d015606f80548187037c0a9800900060e7c2748ff901860be47b68aab1f2e0cb46358b4f16a6243c8c2874f0d4a03f6320882081870d6c12080030712216440493248087000c01d82f703fe0e2442d8849102a1f341a58043037e4b0c20787710c7e06842f986710bd2409a05bc0031e5e0bdc1c4885b102a010c96181a10bd23cd203bc0031f8e0bdc1c4885b102a010c96181a10bd23f32034c031076e0d6c16882c3048200641da80030036226406c810d02ca0254274807700d2026c17b8389132a216c5558849102a0d1496180c501ca3bfa04dcfc701ca3bf203bc077011a3f1c0a99404811b0bdc1c4885b10ba20543ed92c301723bfa03bcbd710b202e41c482f71df901560c1819502e600f2021c2f703fe06e201ecf2f113a3bf201acfb31e5e16147b640318586006c1d84019876e02dc7818fd5076a000c088810d1e82037c0ca8807101243fc3f580191f3e00c41318ffd011a3de40c1809a80630edc00c8f9f1faa044405b8f03021a3d0406f819510121fac40390ff01ee0ed400180ff1f72060c6598f7910be00c404682f3191e412c7fe83a914562584048401980861e9c02183b71faa) (q (ReplayFast.packedGroup 6 0x9e00f80218382075a00dc38f0732001c0114019847e064200bc2d505ae002407c83be801b154c2d785da80170f54587400980120ed4001801b076e002c9e3800d06e219f40d4887d066a0b0c3a18385011600462c88b56801b00241da8aab001a0edc18e801104c6034a008c009076a003400593c70006305c3cc83a901a600f4054400b80b20026013800d0012098c161824100321eb41db80110a3e002c77d80dd1e55002e131824108de201c0058eeb28ae0cb4016400b90122f5c40387f50172002c04b892d25ea005a008c00d001209941318021005203942668dd3002100a6006800904c600845f3825904ca39141918fee80432264013800d0012098c161824100320edc01480211df63ec408493a9237e24b2014c0291de61c14016d2f51dfd00a6237880917ae201c3fa80b92756002c496832d25ea3ed2013c00d0012098c12080190f5a3e4c77880e5032a20245eb80b92756025c7c688991e4100260138e1b005a003410880091e4203cc16c80d9014e00a43ce4009804e3e4c0048ef100321eb46154027805a003497a8019005e07e4103806b004e00b4004800d204e3bfca33902100623cd4237809710122f5c23080bb045e4072018c019005e07e40168207204e39dc006821101e60b64a4180a6805f009c016800900321eb40068211076a000c0178a45141e0b6450880db006a11bc405884900620d1201ac7ad065a4bd477f8c2b1e6900be013804b005a002400c87ad001a08441da800305ae00bc19692f51dfe00dc072846f0256202420787eb008e24dc7b78161204a107c211902128ce409a017c027001200643d6802f0a3e00d456d8344806b0ed40018031870e2be2017c00d00320ed40018899005e0d14179949926460112017c84510921fd440580ab222a3bca013c02d001200643d6800d04220edc7228021005e03cc44c82d91f62042401380310d66029a018d1ab05e61102013c1f9004e3fac7e6402f801a006401781f925ea3f32017cefb006e147c0178fef1e56025c025800d00320ed400180811ed200c47fa8035082610647f68fe9079a4bf201ac0370f924f3c5eb82f308c228ac7f440319fde3bec79580970a3e00dc0068019076e18ac2108a7322424f3c3ec921305e650ec2308053293211547f48a0f0edd00be025800d042200641da8003076e03eca3382d91fea081c0408f6900a63fc49098423224100b600480190f5a00341da8003076e09f41d48293053200bc01680211df63f34795804503f20bcc1a28bc1108900b63d6802d002e03a2017c7ad1f263c847788097057900b607482bd065a025c77f400980321eb41da8003076e00b4017827d07520a6c1478293053200c400b80df006a00241968ae7191e0af47da800b0306303c7b7400980121eb47cd8fa903f2386c06f8195057a203404a9437029a3e9201ac7ad0072386c01a4039865a39dc01ac2bd012a1462017c02d001a00641da8003076e0244086802f006a4bd400b803913a600f201cc0df000e00ec196902108de202440587eb126e3dbc02985e1204a174c01c8ba9067e03ba01dc0090f5a3e6c7d481f90ba23ea43598c1b1f4a180c8b34035801a0244086802f000e00b400c83b5000600d47908e1b01be00f496582091f3607e401d843f05e60be40bb8f5f00a6167444f403b8ba23ea201ac00d012200b400c802f006a02940c1803b28ce00f4a2287152b5900ee3d68aed013e11bc3058f1a806b024401d803d15da276c01a809f00a63d8201acaed13b63efc04886e3006a0bcc7e083e702ee1154047403da8ce039a01dcde5148238ba01acaed2596276c1048fb507ce0542017c007076a0edc8d584071a26014c0148a870b3a04b444f81bb18b500b600c87ad001a0edc7c9802100620244086802f1e5600b40c18fb1021224b43fe884d006a46ac7f582f31f9a07e41a24035803224b43fd800d076e009ca0992130c06519c7f481d51fdd00b6006809100320ed400183b7005900c61da8003075203a2017c00d00320ed400183b701220434029802d9ed2194c080896d004f081c0fc8ff51f9a1924104402194fe0312006c019076a000c00d83b70062009c7228fc705ee07fc010806d00de003477d802d1ed200d40178f9302024c84062820b052629c414681ef007a0ff401486cf1fde053420c8fe8806b009c1db83b500360064018802100da01bc0068efb00c2000c7e382f7007639147f88157083e106c20a8fef1fd23fb403983cd263211aa017c3b5190200b601383b7076a006c00c8031004201b4037800d1df603dc2078e45005e00b4062820b052629c414681ef007a30341fe80290d9e3fbc0b0814d0cad00b601383b50032000c7e382f71652009c1db83b500360064018802100da01bc0068efb01ee103c18d82e90bd200bc062802d025a0864023402f804e0edc1da801b003200c4010806d00de003477d80f700c2103c0018fc705ee00ec9ce8159008e08647fa8157082e14847f6400d9f8e07fc00182f7049a0034423834506961dc403b835b022a066a010c3b5004e0edc010831b06320ba42f4802f15560312017c027076a0edc010831b05d217a47e6804d0e5e0c64a9480191f8e07fc00182f7007600c457c812d049a3bec07b802d0432020c4a2807b008e3fbc05184371e563fc407188f4805b009c1da8003076e) (ReplayFast.packedGroup 5 0x2bec5ac90b124561b22012c7350cee234436486c11601008e19e82dd0e6a008c56286770216214c468883b0d7e1b240a5830080470cf416e8755002e2c5457d90b111c6471c1f280e10665001600b8c17073e00241d68003000a0ecc011875505ba0cf474c8fd5022203ac0ca88090fd6009457d90b1005613ac47192f91081009619e82dd0e6a2b1415a810b10a64be495b4023967e2be4acd8b12802b2cec5b292a31649003e003804d002e003c011839b003a000c1c18048801f00740218007009a005c1cd80030b1a11d2005c0c11741001e0198007001e002c01e8b6680170d6c003800f006600741cc8003001600bc69a4007801e0074003802d006a005c2cc811a801f0164012800f00aa043c00a8ca300b2005c00e859711262e0408e807f23590056449864f00b1003e02c801700aa0074007805b04ee1dac00a82eb090e16dc02982e90812024a02dc017021e50640128755019a047403f405980aa017c00e4055806623ec34f8178809b00740198154808700cc0fb8178806700742cb8b4300aa00cc1c2804315fe1d2c47690bb0166232c0658581163100ce449804d09be010c02a8b430066059c2a8404d803a015402186a500ea1b14026805916f221a439e8b19130e0d4a02cc01d00aa01645a14043803a34ec02a801d022a010c026405980b21cfc5bc8aff0b4a0e1406a405989e2165c57f40438086319202ac893013a012400e404d809a00742cb87a10131014e26f95c926d50136029809d009a00742c6838f028a2c0a029c09d01e9013e2c68b30809b02c400e404b8e821cfc5964047968a57045a3404589ba26e45c34031976a2e540428b868053001c0148030803f041c00f404382d2007a01ec0ed003d001e003801e807702d400f403980fa007a01bc063003d00d6044801e806318e400f402f8272007a016c84f003d00a6369801e804f05d409440218726057a00fcb830b2e007a00dc01b0789007e00e85910b362e7492b8b728033219c004893a802f047c1d59276800f00640038021113e005c25a8c5a802f008400f8019002e2582010c02100321ad416582d7004e007c26385dd0bc2514c06c86b50da625844de918711a60f3432494f4804f000c00c82d700120dfc1df8027098e17846a580be804f0dfc01380070355009e00c82d3000e00244c9804f28c2227c29986bb026a019460b401b80120efa00cc027003600241df8007113e0b5c08b84bb00360b4c4d58c5b00a64b6400c4027897a006c16982cb1356178406480528037002400f89930036041c5bb401b800e0b2c1bf801f071e006c01385770b3e00a433584e5020e2c5a014c10716a9)))) (q (q (ReplayFast.packedGroup 4 0xe1c0064003801200140058019002a0e3c001801b070e0d541ab800d04f604bc0d780c70396015a006caff0b222c0a005c019001a002400280390d4a0054005801d002e008e5ac89e3168900765cc8b5b16f62e242f281b4802f1b143ac859109b247fc5ab805d16fd005659685911661003600680048013001423f8008801f4304339866109150026002809d0032012c01c86a50132002486085ab0ce61c6439085db097e12e42ae815b007e05241e1801b0eae0e7c1bf957c80132ec45ca8b3d16ce2d4c2f2876109cd001e92b81da800b0074003804d001e00140118741002e00240208b65161a0b7c0b78167026e16345cf40098046005c1cf83ad00122c3457a8afb0c4600d2004c3ad00120e7c00b90b111ba435400a934b006a034458a4023802e305c59d8af7006a438c0208b1100060acc09e4005809a005c003800f182e007439a800516522cac57b82e10d2a08840b788dd02ce43541b2839f026e013a002c735003a003c0268017000e00140118b3f15f20b7c0b781670b1a04dc5a34023800e0134007801d000a005c60b802b00465064012402380460e8457a86b1010e14fca0c8b1a805700740268017001e437c01282b5005642c457f402b809a437c3b888e3113614e435f40258e6a00aa011c735002e008c86f80250057) (ReplayFast.packedGroup 3 0x492003c005007616441cc803703d1000e0028001001615a4045803a800300640038015000e00040018383002211d2001c00d000e012c0008003185e53b404c4003801a001c001800509a6001401c804b0e72237484d8046801b001c005cb870b222e82003c04b0002000c00280392186002c59e80a116ce1ce416f88e3000e00c2005c0052186012c01c800b001a1ce446e909b0046001401c86c517de167c00786730bb60d5405e400d800a0dfc60b8383003607245ab835700a2166c5aa400b800a00e45968b2b165e2ca4003874b05c256ac59b4001813a00340058001140d00361a8838b0035002e00a80670013)) (q (ReplayFast.packedGroup 2 0x9c39a8591165a2d0c19e8007170218cc2f3856b0eed001e2c88003165a0014000802703d215a43a78735140e52ec92a8009008a127a001c0050002009c0018007011615a436286a50e9e00142c88a07073207a45a1802105ce4a540a18b1915fe45841d382b311e207ec41088ad16fe18ac37686b9178a) (q (ReplayFast.packedGroup 1 0x11740024003800a000409980350025000600280030052001400080030076164400f8b68800700040018b870b22022a001c00101161b1400180050002) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30801 : (runProg 6 (evenMask 217) (s30801,get4 s30801 0) p30801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h62 h64 h78 h79 h80 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s30801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,Z7526,(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R Z4358 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1796 103),(R Z5154 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2600,(R (R Z6168 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z165 68),Z3716,Z7801,(R u68 Z165 68)⟩,⟨Z1134,(R Z4579 u106 106),Z1134,Z1134⟩,⟨(R u103 Z2005 103),Z5339,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6473,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z3958,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1311,(R (R Z4912 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2189,Z5531,Z2189,Z2189⟩,⟨(R Z2909 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4186,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1505,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1505,Z1505⟩,⟨(R Z2344 u110 110),(R Z5787 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3092,(R (R Z7144 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3527,(R (R Z7622 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z4410,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),Z5182,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z6242,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z193 1),Z3783,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1172,Z4628,Z1172,Z1172⟩,⟨(R u103 Z2029 103),Z5386,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2753,Z6534,Z2753,Z2753⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4081 u15 15) u79 79) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1339,(R (R Z4931 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2224,Z5576,Z2224,Z2224⟩,⟨(R u121 Z2937 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z811,Z4230,Z811,Z811⟩,⟨Z1564,(R (R Z5035 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2402,Z5839,Z2402,Z2402⟩,⟨Z3211,(R (R Z7256 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3575,(R (R Z7686 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,Z4490,Z1076,Z1076⟩,⟨(R u53 Z1891 53),(R Z5221 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2683,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z262 78),Z3830,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1209,Z4662,Z1209,Z1209⟩,⟨(R u103 Z2066 103),Z5414,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2806,Z6630,Z2806,Z2806⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4108 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1404,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1404,Z1404⟩,⟨Z2253,Z5681,Z2253,Z2253⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z6991 u64 64) u128 128),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z895,(R Z4275 u106 106),Z895,Z895⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5059,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u46 Z2455 46),Z5974,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3319,(R (R Z7391 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3620,Z7743,(R u4 Z147 4)⟩,⟨Z1113,(R Z4558 u106 106),Z1113,Z1113⟩,⟨Z1937,Z5291,Z1937,Z1937⟩,⟨Z2707,Z6406,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),Z4698,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5481 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z6710 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4156,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1455,(R (R Z4974 u15 15) u79 79),Z1455,Z1455⟩,⟨(R Z2290 u106 106),(R Z5763 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z940,(R Z4314 u91 91),Z940,Z940⟩,⟨Z1735,(R Z5095 u91 91),Z1735,Z1735⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6094,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3384,(R (R (R Z7460 u64 64) u80 80) u128 128),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R (R Z7560 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R Z4368 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,Z5162,Z1805,Z1805⟩,⟨Z2608,Z6186,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z169 68),Z3727,Z7821,(R u68 Z169 68)⟩,⟨Z1153,(R Z4588 u106 106),Z1153,Z1153⟩,⟨(R u103 Z2010 103),Z5356,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2740 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4056 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R (R Z4916 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2200,Z5551,Z2200,Z2200⟩,⟨(R u57 Z2918 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4194 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5021 u15 15) u79 79),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u46 Z2349 46),Z5801,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3099 u128 128),(R (R Z7171 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7641,(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R Z4473 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),Z5191,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,Z6266,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,Z4634,Z1179,Z1179⟩,⟨(R Z2052 u39 39),Z5393,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6562,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4088 u15 15) u79 79),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1346,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1346,Z1346⟩,⟨Z2235,(R Z5664 u106 106),Z2235,Z2235⟩,⟨(R u121 Z2941 121),(R Z6940 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4238,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1581 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2428,Z5846,Z2428,Z2428⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7282 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3583,Z7707,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,Z4497,Z1088,Z1088⟩,⟨(R u117 Z1907 117),(R Z5248 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2693,Z6354,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z269 78),Z3839,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1216 96),Z4674,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2071,(R Z5428 u91 91),Z2071,Z2071⟩,⟨(R u53 Z2817 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4117 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),(R (R (R Z4959 u15 15) u79 79) u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2259,Z5687,Z2259,Z2259⟩,⟨(R u121 Z2974 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z903,Z4290,Z903,Z903⟩,⟨(R u1 Z1668 1),Z5072,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2461,Z6002,Z2461,Z2461⟩,⟨Z3351,(R Z7411 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,(R (R Z7758 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1118,(R Z4564 u106 106),Z1118,Z1118⟩,⟨Z1957,Z5303,Z1957,Z1957⟩,⟨Z2714,Z6422,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z347 4),Z3880,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z4708,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),(R Z5490 u91 91),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2880 u64 64),Z6725,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,⟨(R Z1471 u61 61),(R (R (R Z4992 u15 15) u79 79) u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2295,(R Z5769 u106 106),Z2295,Z2295⟩,⟨(R u121 Z3036 121),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4330 u91 91) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1741,Z5111,Z1741,Z1741⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6106,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3412,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z7586,(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),Z4390,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z5167,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z6210,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z173 68),Z3746,(R (R Z7841 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1158,Z4599,Z1158,Z1158⟩,⟨(R u103 Z2014 103),(R Z5375 u106 106),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2744 117),Z6506,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,(R (R Z4921 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2213,Z5559,Z2213,Z2213⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6873 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4206,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1531,(R (R Z5025 u15 15) u79 79),Z1531,Z1531⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5819,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R Z3103 u128 128),(R Z7191 u80 80),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R (R Z7659 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z4478,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),Z5200,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2669,(R Z6294 u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1185,Z4640,Z1185,Z1185⟩,⟨(R u103 Z2057 103),Z5403,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6578,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z493,(R (R Z4094 u15 15) u79 79),Z493,Z493⟩,⟨Z1358,(R (R Z4944 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2239,(R Z5668 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2945 121),Z6964,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z859,Z4252,Z859,Z859⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5046 u15 15) u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2433,Z5861,Z2433,Z2433⟩,⟨Z3256,(R (R (R Z7306 u64 64) u80 80) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3591,(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z4502,Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z5254,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2697,Z6374,Z2697,Z2697⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3859,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1222 96),Z4681,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2082,(R Z5453 u91 91),Z2082,Z2082⟩,⟨(R u117 Z2834 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4126,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1433 96),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2273,Z5699,Z2273,Z2273⟩,⟨(R u57 Z3001 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z913,Z4294,Z913,Z913⟩,⟨(R u65 Z1694 65),Z5079,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2469 46),(R (R Z6026 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3357,(R Z7428 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3689,(R (R Z7768 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1123,(R Z4569 u106 106),Z1123,Z1123⟩,⟨Z1969,(R Z5313 u91 91),Z1969,Z1969⟩,⟨Z2718,Z6442,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z361 68),Z3884,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),Z4726,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2141 46),(R Z5502 u91 91),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2895,(R (R Z6763 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4169,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1485,(R (R Z4997 u15 15) u79 79),Z1485,Z1485⟩,⟨(R u46 Z2300 46),(R Z5775 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3052,Z7108,Z3052,Z3052⟩⟩,⟨⟨(R Z969 u91 91),(R Z4341 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1761,Z5129,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6122,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R Z7596 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),Z4400,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z5177,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2646,(R (R Z6230 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,Z4621,Z1163,Z1163⟩,⟨(R u103 Z2025 103),(R Z5381 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2749 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4067 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1335,Z1335⟩,⟨Z2220,Z5568,Z2220,Z2220⟩,⟨(R u121 Z2933 121),Z6893,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4216 u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5030 u15 15) u79 79),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5828,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7216,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3563,Z7671,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z4484,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1865,Z5207,Z1865,Z1865⟩,⟨Z2675,(R Z6318 u80 80),Z2675,Z2675⟩⟩,⟨⟨(R Z249 u14 14),Z3826,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1198,Z4652,Z1198,Z1198⟩,⟨(R u103 Z2061 103),Z5408,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2785 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z523,(R (R Z4098 u15 15) u79 79),Z523,Z523⟩,⟨Z1394,(R (R Z4948 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2243,Z5673,Z2243,Z2243⟩,⟨(R u57 Z2949 57),Z6974,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z885,Z4265,Z885,Z885⟩,⟨(R u96 Z1643 96),(R (R Z5053 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u103 Z2441 103),Z5958,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3260 u128 128),(R (R Z7352 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3599,Z7736,(R u4 Z143 4)⟩,⟨Z1103,(R Z4553 u106 106),Z1103,Z1103⟩,⟨(R u46 Z1929 46),(R Z5276 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2703,Z6394,Z2703,Z2703⟩⟩,⟨⟨(R Z328 u79 79),Z3866,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1231,Z4690,Z1231,Z1231⟩,⟨(R u57 Z2095 57),(R Z5473 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6685 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4149 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1444 u91 91),(R (R Z4970 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2278,(R Z5754 u106 106),Z2278,Z2278⟩,⟨(R u57 Z3011 57),(R Z7038 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z917,Z4304,Z917,Z917⟩,⟨Z1712,Z5084,Z1712,Z1712⟩,⟨(R (R Z2502 u80 80) u110 110),Z6054,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3375,(R Z7448 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3694,(R (R Z7786 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1127,(R Z4574 u106 106),Z1127,Z1127⟩,⟨(R Z1974 u110 110),(R Z5330 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2726 53),Z6450,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3915 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1300,Z1300⟩,⟨Z2151,Z5523,Z2151,Z2151⟩,⟨Z2904,(R Z6787 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z633 78),Z4176,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1497,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1497,Z1497⟩,⟨(R Z2321 u61 61),(R Z5780 u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3075 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4349 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1787 u39 39),(R Z5150 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2581,Z6146,Z2581,Z2581⟩,⟨Z3425,(R (R Z7500 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R (R Z7530 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4365 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,(R Z5156 u106 106),Z1799,Z1799⟩,⟨Z2602,(R Z6174 u80 80),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z166 68),Z3719,Z7806,(R u68 Z166 68)⟩,⟨Z1135,(R Z4580 u106 106),Z1135,Z1135⟩,⟨(R u103 Z2007 103),(R Z5353 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2737 117),Z6482,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3963,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,(R (R Z4913 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2194,(R Z5543 u106 106),Z2194,Z2194⟩,⟨(R Z2910 u128 128),(R (R Z6838 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4188,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u62 Z1507 62),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2345 u110 110),Z5790,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3093,Z7145,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3530,Z7624,(R u65 Z26 65)⟩,⟨(R u53 Z1036 53),Z4417,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1838 4),Z5183,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,Z6246,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1175,Z4629,Z1175,Z1175⟩,⟨Z2030,Z5389,Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z6542,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1340,(R (R Z4932 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2225,Z5583,Z2225,Z2225⟩,⟨(R u121 Z2938 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4232,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,(R (R Z5036 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2404,Z5840,Z2404,Z2404⟩,⟨Z3230,(R (R Z7264 u64 64) u128 128),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3577,(R (R Z7687 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1081,Z4492,Z1081,Z1081⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5227,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2684,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u78 Z263 78),Z3833,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1210 96),Z4669,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2067,Z5416,Z2067,Z2067⟩,⟨(R u53 Z2807 53),Z6634,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,(R (R Z4109 u15 15) u79 79),Z546,Z546⟩,⟨Z1409,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1409,Z1409⟩,⟨Z2254,Z5682,Z2254,Z2254⟩,⟨(R u57 Z2954 57),Z6992,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z897,(R Z4276 u106 106),Z897,Z897⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5063 u106 106),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u46 Z2456 46),Z5978,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3321,(R (R Z7397 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3633,(R (R Z7747 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1114,(R Z4560 u106 106),Z1114,Z1114⟩,⟨(R u46 Z1939 46),Z5297,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2709,Z6410,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1250 57),Z4700,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),(R Z5487 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,(R (R Z6712 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z592 68),Z4157,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1459,(R (R Z4975 u15 15) u79 79),Z1459,Z1459⟩,⟨(R Z2291 u106 106),(R Z5764 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3026 121),(R Z7070 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z941,(R Z4321 u91 91),Z941,Z941⟩,⟨Z1736,(R Z5101 u91 91),Z1736,Z1736⟩,⟨Z2507,(R (R Z6098 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3385,(R Z7461 u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,Z7567,(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4374,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1808 103),Z5164,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2609,Z6190,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z170 68),Z3729,(R (R Z7822 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1155,Z4590,Z1155,Z1155⟩,⟨(R u103 Z2011 103),Z5358,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2741 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4058 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,(R (R Z4917 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2207,Z5552,Z2207,Z2207⟩,⟨(R u57 Z2920 57),(R (R Z6855 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4196 u91 91),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 Z1527 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2350 46),Z5802,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3100 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R (R Z7642 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R Z4474 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),Z5196,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,Z6270,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3795,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,Z4636,Z1180,Z1180⟩,⟨(R Z2053 u39 39),Z5396,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2759 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4089 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1347,(R (R Z4938 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2236,(R Z5665 u106 106),Z2236,Z2236⟩,⟨(R u121 Z2942 121),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4242,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1583 96),(R (R Z5041 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2429 103),Z5849,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3585,(R (R Z7711 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,Z4498,Z1090,Z1090⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5249,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2694,Z6358,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z274 78),Z3841,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1217 96),Z4676,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2072,(R (R Z5444 u91 91) u106 106),Z2072,Z2072⟩,⟨(R u53 Z2819 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4118 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),(R (R (R Z4960 u15 15) u79 79) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2264,Z5692,Z2264,Z2264⟩,⟨(R u121 Z2976 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z905,Z4291,Z905,Z905⟩,⟨(R u1 Z1672 1),(R Z5073 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6006,Z2463,Z2463⟩,⟨Z3352,(R Z7418 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,Z7760,(R u4 Z153 4)⟩,⟨Z1119,(R Z4566 u106 106),Z1119,Z1119⟩,⟨Z1962,Z5306,Z1962,Z1962⟩,⟨Z2715,Z6426,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z351 4),Z3881,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z4717,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2137 46),(R Z5493 u91 91),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R Z2881 u64 64),(R (R Z6730 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,⟨(R Z1472 u61 61),(R (R Z4993 u15 15) u79 79),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u46 Z2296 46),(R Z5770 u106 106),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u121 Z3037 121),Z7087,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z966,(R Z4334 u91 91),Z966,Z966⟩,⟨Z1744,Z5112,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6110 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R Z7468 u80 80),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R (R Z7587 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),Z4393,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z5168,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z6214,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z174 68),Z3756,(R (R Z7847 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1160,Z4600,Z1160,Z1160⟩,⟨(R u103 Z2018 103),(R Z5376 u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2745 117),Z6510,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1330,Z1330⟩,⟨Z2216,Z5560,Z2216,Z2216⟩,⟨(R u121 Z2930 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4208,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u78 Z1532 78),(R (R Z5026 u15 15) u79 79),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5822,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R Z3104 u128 128),(R (R (R Z7201 u64 64) u80 80) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,Z7660,(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),Z4480,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),Z5201,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,(R Z6298 u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1186,Z4646,Z1186,Z1186⟩,⟨(R u103 Z2058 103),Z5404,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2780 117),Z6594,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4095 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1363,(R (R Z4945 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2240,(R Z5669 u106 106),Z2240,Z2240⟩,⟨Z2946,Z6966,Z2946,Z2946⟩⟩,⟨⟨Z864,(R Z4254 u91 91),Z864,Z864⟩,⟨(R u96 Z1633 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u103 Z2435 103),Z5865,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3257,(R (R Z7319 u64 64) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3593,(R (R Z7731 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,Z4504,Z1099,Z1099⟩,⟨(R u117 Z1917 117),(R Z5270 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2698,Z6378,Z2698,Z2698⟩⟩,⟨⟨(R Z304 u39 39),Z3860,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1223 96),Z4682,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2083,(R (R Z5466 u91 91) u106 106),Z2083,Z2083⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6672 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4130 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1435,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1435,Z1435⟩,⟨Z2274,Z5701,Z2274,Z2274⟩,⟨(R u57 Z3002 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z914,Z4296,Z914,Z914⟩,⟨(R u65 Z1700 65),Z5080,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R (R Z6028 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3359,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,(R (R Z7775 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1124,(R Z4570 u106 106),Z1124,Z1124⟩,⟨(R Z1971 u110 110),(R Z5319 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2721 53),(R (R Z6445 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3886,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,Z4728,Z1288,Z1288⟩,⟨(R u46 Z2143 46),(R Z5505 u91 91),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2897,(R (R Z6778 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4170,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1487,(R (R Z4998 u15 15) u79 79),Z1487,Z1487⟩,⟨(R u46 Z2302 46),(R Z5776 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3072,(R (R Z7117 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z970,(R Z4342 u91 91),Z970,Z970⟩,⟨(R Z1762 u106 106),Z5130,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,Z6126,Z2560,Z2560⟩,⟨Z3420,(R (R (R Z7487 u64 64) u80 80) u128 128),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R (R Z7604 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),Z4402,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z5178,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R (R Z6232 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z186 1),Z3778,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1164,Z4622,Z1164,Z1164⟩,⟨(R u103 Z2026 103),Z5382,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2750 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4068 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R (R Z4928 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2221,Z5571,Z2221,Z2221⟩,⟨(R u121 Z2934 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4220,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5031 u15 15) u79 79),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5831,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R u62 (R u46 Z3177 46) 62),(R (R Z7226 u64 64) u128 128),(R u62 (R u46 Z3177 46) 62),(R u62 (R u46 Z3177 46) 62)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3566,(R (R Z7672 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z4485,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R (R Z5212 u91 91) u106 106),Z1871,Z1871⟩,⟨Z2677,(R Z6322 u80 80),Z2677,Z2677⟩⟩,⟨⟨(R Z250 u14 14),Z3827,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1203 u32 32),Z4653,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2062 103),Z5409,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2786 117),Z6602,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4102 u15 15) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1396,(R (R Z4949 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2245,Z5674,Z2245,Z2245⟩,⟨(R u57 Z2950 57),Z6976,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z887,Z4266,Z887,Z887⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5055 u15 15) u79 79),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u103 Z2444 103),Z5962,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3261 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3601,Z7738,(R u4 Z144 4)⟩,⟨Z1105,(R Z4555 u106 106),Z1105,Z1105⟩,⟨Z1931,Z5281,Z1931,Z1931⟩,⟨Z2704,(R (R Z6398 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨Z1235,Z4692,Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z5474 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2845 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4150 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R (R Z4971 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2285,(R Z5758 u106 106),Z2285,Z2285⟩,⟨(R u57 Z3012 57),Z7040,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z922,Z4309,Z922,Z922⟩,⟨Z1726,Z5087,Z1726,Z1726⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6062,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3376,(R (R (R Z7452 u64 64) u80 80) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,(R (R Z7790 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1128,(R Z4576 u106 106),Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z5333,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2729 53),Z6454,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3934 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,(R (R Z4907 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u46 Z2154 46),Z5524,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z2906 u128 128),(R (R (R Z6792 u64 64) u80 80) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z634 78),Z4178,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1498,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1498,Z1498⟩,⟨Z2334,(R Z5782 u106 106),Z2334,Z2334⟩,⟨Z3086,Z7132,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z980 4),(R Z4350 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1788 u39 39),(R Z5151 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2582,Z6158,Z2582,Z2582⟩,⟨Z3427,(R (R Z7511 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R (R Z7538 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z4366 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1802 103),Z5157,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2606,Z6178,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z167 68),Z3725,(R (R Z7811 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1137,(R Z4586 u106 106),Z1137,Z1137⟩,⟨(R u103 Z2008 103),Z5354,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2738 117),Z6486,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4050 u15 15) u79 79),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1316,(R (R Z4914 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2196,(R Z5544 u106 106),Z2196,Z2196⟩,⟨(R Z2911 u128 128),Z6839,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z684 78),Z4190,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u62 Z1509 62),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2346 u110 110),Z5795,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3094,(R (R Z7151 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,(R (R Z7626 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),Z4418,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z5186,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2662,Z6254,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,Z4632,Z1177,Z1177⟩,⟨Z2044,Z5390,Z2044,Z2044⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6546,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z464,(R (R (R Z4084 u15 15) u79 79) u106 106),Z464,Z464⟩,⟨Z1343,(R (R Z4934 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2230,Z5585,Z2230,Z2230⟩,⟨(R u121 Z2939 121),(R Z6934 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4233,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,(R (R Z5037 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2407,Z5842,Z2407,Z2407⟩,⟨Z3231,(R (R Z7271 u64 64) u128 128),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3581,(R (R Z7696 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1084,Z4493,Z1084,Z1084⟩,⟨(R u117 Z1903 117),Z5228,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z264,Z3835,Z264,Z264⟩,⟨Z1212,Z4671,Z1212,Z1212⟩,⟨Z2068,(R Z5422 u91 91),Z2068,Z2068⟩,⟨(R u53 Z2808 53),Z6642,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4110 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z4957 u15 15) u79 79) u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2256,Z5683,Z2256,Z2256⟩,⟨(R u57 Z2955 57),Z6996,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z899,Z4282,Z899,Z899⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5065,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u46 Z2458 46),Z5982,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3331,(R Z7399 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3637,Z7749,(R u4 Z149 4)⟩,⟨Z1115,(R Z4562 u106 106),Z1115,Z1115⟩,⟨(R u46 Z1942 46),Z5300,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2710,Z6414,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1251 57),Z4705,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2126 121),(R Z5488 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2875,(R Z6716 u80 80),Z2875,Z2875⟩⟩,⟨⟨(R Z595 u80 80),Z4158,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1469 u61 61),(R (R Z4976 u15 15) u79 79),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2292 u106 106),(R Z5767 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3027 121),(R Z7071 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z942,(R Z4322 u91 91),Z942,Z942⟩,⟨Z1738,Z5108,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6100 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3386,(R Z7462 u80 80),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,Z7576,(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R Z4381 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,Z5165,Z1815,Z1815⟩,⟨Z2610,Z6194,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z171 68),Z3732,(R (R Z7826 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1156,Z4592,Z1156,Z1156⟩,⟨(R u103 Z2012 103),Z5362,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2742 117),Z6494,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4060 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,(R (R Z4918 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2210,Z5555,Z2210,Z2210⟩,⟨(R u57 Z2922 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4198,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u96 Z1528 96),(R (R Z5023 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5813,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R Z3101 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7644,(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z4475 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),(R Z5198 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2667,Z6286,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1181,Z4637,Z1181,Z1181⟩,⟨(R Z2055 u39 39),Z5399,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2760 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4090 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1349,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1349,Z1349⟩,⟨Z2237,(R Z5666 u106 106),Z2237,Z2237⟩,⟨(R u121 Z2943 121),Z6947,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4244,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1588 96),(R (R Z5042 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2430,Z5856,Z2430,Z2430⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7291 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3586,(R (R Z7717 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,Z4500,Z1093,Z1093⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5250,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2695,Z6362,Z2695,Z2695⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨Z1218,Z4678,Z1218,Z1218⟩,⟨Z2073,(R Z5447 u91 91),Z2073,Z2073⟩,⟨(R u53 Z2821 53),Z6654,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4120 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2267,Z5695,Z2267,Z2267⟩,⟨(R u121 Z2981 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z908,Z4292,Z908,Z908⟩,⟨(R u65 Z1689 65),Z5074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2465 46),Z6018,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3353,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,(R (R Z7762 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1121,(R Z4567 u106 106),Z1121,Z1121⟩,⟨Z1963,Z5309,Z1963,Z1963⟩,⟨Z2716,Z6430,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z352 4),Z3882,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),Z4718,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,(R Z5496 u91 91),Z2138,Z2138⟩,⟨(R Z2883 u64 64),Z6734,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4166,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1473 u61 61),(R (R Z4994 u15 15) u79 79),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u46 Z2297 46),(R Z5773 u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z3039 121),(R (R Z7094 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4337 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1750,Z5114,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6114,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7588,(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),Z4394,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z5171,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z6222,Z2635,Z2635⟩⟩,⟨⟨Z175,Z3763,(R (R Z7848 u64 64) u128 128),Z175⟩,⟨Z1161,Z4608,Z1161,Z1161⟩,⟨(R u103 Z2021 103),(R Z5378 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2747 117),Z6522,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4065 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,(R (R Z4923 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2217,Z5562,Z2217,Z2217⟩,⟨(R u121 Z2931 121),(R (R Z6882 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4213 u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1534 78),(R (R Z5028 u15 15) u79 79),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u46 Z2359 46),Z5823,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7202,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3548,Z7665,Z35⟩,⟨(R u117 Z1062 117),Z4481,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),Z5202,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2672,(R Z6302 u80 80),Z2672,Z2672⟩⟩,⟨⟨Z225,Z3809,Z225,Z225⟩,⟨Z1189,Z4648,Z1189,Z1189⟩,⟨(R u103 Z2059 103),Z5405,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2782 117),(R (R Z6597 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4096 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1364,(R (R Z4946 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2241,(R Z5671 u106 106),Z2241,Z2241⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z6970 u64 64) u128 128),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z877,Z4258,Z877,Z877⟩,⟨(R u96 Z1634 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u103 Z2438 103),Z5867,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3258 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3594,(R (R Z7732 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,Z4510,Z1100,Z1100⟩,⟨Z1924,(R Z5271 u106 106),Z1924,Z1924⟩,⟨Z2700,Z6382,Z2700,Z2700⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3861,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1226 96),Z4683,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2086 57),(R (R Z5469 u91 91) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2836 117),Z6678,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4134,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1438 96),(R (R Z4967 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2275,Z5702,Z2275,Z2275⟩,⟨(R u57 Z3003 57),(R (R Z7035 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z915,Z4298,Z915,Z915⟩,⟨(R u65 Z1703 65),Z5081,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z6030,Z2485,Z2485⟩,⟨Z3372,(R (R (R Z7443 u64 64) u80 80) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3691,(R (R Z7781 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1125,(R Z4572 u106 106),Z1125,Z1125⟩,⟨(R Z1972 u110 110),(R Z5320 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2722 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3906,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1294,(R (R Z4904 u15 15) u79 79),Z1294,Z1294⟩,⟨(R u46 Z2147 46),(R Z5507 u91 91),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2898,(R Z6781 u80 80),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z631 78),Z4172,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1495,(R (R Z4999 u15 15) u79 79),Z1495,Z1495⟩,⟨(R u46 Z2304 46),(R Z5778 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3073 u64 64),Z7120,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4344 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),(R Z5148 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,Z6130,Z2576,Z2576⟩,⟨Z3422,(R (R (R Z7488 u64 64) u80 80) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R (R Z7611 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1023,Z4404,Z1023,Z1023⟩,⟨(R u4 Z1834 4),Z5179,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,(R Z6234 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z188 1),Z3780,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1165,Z4624,Z1165,Z1165⟩,⟨(R u103 Z2027 103),Z5383,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2751 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,(R (R Z4073 u15 15) u79 79),Z436,Z436⟩,⟨Z1337,(R (R Z4929 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2222,Z5573,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z6905,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4221,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u78 Z1543 78),(R (R Z5032 u15 15) u79 79),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z5834,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨(R u62 (R u46 Z3178 46) 62),(R (R Z7237 u64 64) u128 128),(R u62 (R u46 Z3178 46) 62),(R u62 (R u46 Z3178 46) 62)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3568,(R (R Z7677 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z4486,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),(R Z5215 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2678,(R Z6326 u80 80),Z2678,Z2678⟩⟩,⟨⟨(R Z254 u14 14),Z3828,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1207 u32 32),Z4656,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2064 103),Z5411,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2789 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4104 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1398,(R (R Z4951 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2247,Z5676,Z2247,Z2247⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6980,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z888,Z4267,Z888,Z888⟩,⟨(R (R u96 Z1654 96) u128 128),Z5057,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2450 u79 79),Z5966,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3263,(R (R Z7369 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3602,Z7739,(R u4 Z145 4)⟩,⟨Z1108,(R Z4556 u106 106),Z1108,Z1108⟩,⟨(R u46 Z1933 46),Z5287,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2705,(R (R Z6400 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),Z4693,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),(R Z5476 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6688 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4151 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1448,(R (R Z4972 u15 15) u79 79),Z1448,Z1448⟩,⟨Z2287,(R Z5761 u106 106),Z2287,Z2287⟩,⟨(R u57 Z3013 57),Z7042,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z935,Z4310,Z935,Z935⟩,⟨Z1729,(R Z5088 u91 91),Z1729,Z1729⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6074,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3380,(R Z7455 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3710,(R (R Z7795 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1129,(R Z4577 u106 106),Z1129,Z1129⟩,⟨(R Z1976 u110 110),Z5334,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2732 53),Z6466,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3942,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1305,(R (R Z4909 u15 15) u79 79),Z1305,Z1305⟩,⟨(R u46 Z2155 46),Z5525,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R Z2907 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4180,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1499,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1499,Z1499⟩,⟨Z2336,(R Z5783 u106 106),Z2336,Z2336⟩,⟨Z3087,Z7134,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z982 4),(R Z4352 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,(R Z5152 u106 106),Z1789,Z1789⟩,⟨Z2585,Z6162,Z2585,Z2585⟩,⟨Z3428,(R (R Z7521 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R (R Z7556 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),(R Z4367 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1803 103),Z5158,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2607,Z6182,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z168 68),Z3726,(R (R Z7817 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1151,(R Z4587 u106 106),Z1151,Z1151⟩,⟨(R u103 Z2009 103),Z5355,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2739 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4054 u15 15) u79 79),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1317,(R (R Z4915 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2198,(R Z5550 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2914 57),Z6845,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4192,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u62 Z1518 62),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2347,Z5798,Z2347,Z2347⟩,⟨Z3098,(R (R Z7162 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R (R Z7632 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1039 53),Z4420,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1851 68),Z5189,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2663,Z6258,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,Z4633,Z1178,Z1178⟩,⟨Z2047,Z5392,Z2047,Z2047⟩,⟨(R u53 Z2757 53),Z6558,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4085 u15 15) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1344,(R (R Z4936 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2233,(R Z5663 u106 106),Z2233,Z2233⟩,⟨(R u121 Z2940 121),(R Z6935 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4234,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,(R (R Z5038 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2413,Z5843,Z2413,Z2413⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7277 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R (R Z7704 u64 64) u128 128),Z88⟩,⟨Z1087,Z4496,Z1087,Z1087⟩,⟨(R u117 Z1905 117),Z5234,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2692,Z6350,Z2692,Z2692⟩⟩,⟨⟨(R u78 Z268 78),Z3837,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1213 96),Z4673,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2070,(R Z5424 u91 91),Z2070,Z2070⟩,⟨(R u53 Z2810 53),Z6646,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4112 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1418,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1418,Z1418⟩,⟨Z2258,Z5686,Z2258,Z2258⟩,⟨(R u57 Z2956 57),Z6998,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z901,Z4285,Z901,Z901⟩,⟨(R u1 Z1663 1),Z5070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z5990,Z2459,Z2459⟩,⟨Z3341,(R (R (R Z7410 u64 64) u80 80) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3641,(R (R Z7753 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1116,(R Z4563 u106 106),Z1116,Z1116⟩,⟨Z1954,Z5302,Z1954,Z1954⟩,⟨Z2713,Z6418,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z346 4),Z3879,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z4706,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),(R Z5489 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z6719,Z2878,Z2878⟩⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,⟨(R Z1470 u61 61),(R (R Z4978 u15 15) u79 79),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2294 u106 106),(R Z5768 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3028 121),(R Z7074 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z956,(R (R Z4329 u91 91) u106 106),Z956,Z956⟩,⟨Z1739,Z5109,Z1739,Z1739⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6102,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3390,(R Z7463 u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3475,(R (R Z7577 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R Z4382 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,Z5166,Z1818,Z1818⟩,⟨Z2611,Z6206,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z172 68),Z3735,(R (R Z7836 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1157,Z4593,Z1157,Z1157⟩,⟨(R u103 Z2013 103),(R Z5374 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2743 117),Z6501,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R (R Z4920 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2212,Z5558,Z2212,Z2212⟩,⟨(R u57 Z2927 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4205,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5024 u15 15) u79 79),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u46 Z2353 46),Z5817,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3102,(R Z7190 u80 80),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7651 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z4476 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z5199,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,(R (R Z6292 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,Z4638,Z1182,Z1182⟩,⟨Z2056,Z5402,Z2056,Z2056⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6568 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4092 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1353,(R (R Z4943 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2238,(R Z5667 u106 106),Z2238,Z2238⟩,⟨(R u121 Z2944 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4250,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1594,(R (R Z5043 u15 15) u79 79),Z1594,Z1594⟩,⟨(R u103 Z2432 103),Z5859,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3237 u61 61),(R (R Z7292 u64 64) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1094,Z4501,Z1094,Z1094⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5251,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2696,Z6366,Z2696,Z2696⟩⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨(R u96 Z1219 96),Z4680,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2076,(R Z5448 u91 91),Z2076,Z2076⟩,⟨(R u117 Z2833 117),Z6666,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4122,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2268,Z5698,Z2268,Z2268⟩,⟨(R u57 Z3000 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z911,Z4293,Z911,Z911⟩,⟨(R u65 Z1692 65),(R Z5078 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2467 46),Z6022,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3355,(R Z7423 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,(R (R Z7767 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1122,(R Z4568 u106 106),Z1122,Z1122⟩,⟨Z1966,Z5311,Z1966,Z1966⟩,⟨Z2717,Z6438,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z353 4),Z3883,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z4720,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,(R Z5498 u91 91),Z2140,Z2140⟩,⟨Z2892,(R (R Z6747 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4168,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1476,(R (R Z4995 u15 15) u79 79),Z1476,Z1476⟩,⟨(R u46 Z2299 46),(R Z5774 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3050 u91 91),(R (R Z7106 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4338 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1760 u106 106),(R Z5128 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6118,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7592,(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z4398,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z5174,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,Z6226,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z176 1),Z3775,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1162,Z4609,Z1162,Z1162⟩,⟨(R u103 Z2024 103),(R Z5379 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2748 117),Z6526,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4066 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,(R (R Z4925 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2219,Z5565,Z2219,Z2219⟩,⟨(R u121 Z2932 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4214 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1537 96),(R (R Z5029 u15 15) u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5825,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7214 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3550,(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z4482,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z5204,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2674,(R Z6306 u80 80),Z2674,Z2674⟩⟩,⟨⟨Z228,Z3823,Z228,Z228⟩,⟨Z1192,Z4649,Z1192,Z1192⟩,⟨(R u103 Z2060 103),Z5407,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2783 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z517,(R (R Z4097 u15 15) u79 79),Z517,Z517⟩,⟨Z1367,(R (R Z4947 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2242,Z5672,Z2242,Z2242⟩,⟨(R u57 Z2948 57),Z6971,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z882,Z4259,Z882,Z882⟩,⟨(R u96 Z1637 96),(R (R Z5051 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2439,Z5954,Z2439,Z2439⟩,⟨(R Z3259 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,Z7735,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z4512,Z1101,Z1101⟩,⟨(R u46 Z1926 46),(R Z5273 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2701,Z6390,Z2701,Z2701⟩⟩,⟨⟨(R u103 Z317 103),Z3862,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1228 96),Z4684,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2089 57),(R (R Z5472 u91 91) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2843 117),Z6682,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4142,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1439 96),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2276,Z5704,Z2276,Z2276⟩,⟨(R u57 Z3010 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z916,Z4303,Z916,Z916⟩,⟨Z1706,Z5082,Z1706,Z1706⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6042 u80 80),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3373,(R Z7444 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3692,Z7782,(R u68 Z160 68)⟩,⟨Z1126,(R Z4573 u106 106),Z1126,Z1126⟩,⟨Z1973,(R Z5326 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2725 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3914 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,(R (R Z4905 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u46 Z2149 46),(R Z5522 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2901,(R Z6785 u80 80),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z632 78),Z4174,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1496,(R (R Z5001 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2313,(R Z5779 u106 106),Z2313,Z2313⟩,⟨(R Z3074 u64 64),Z7123,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4346 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z5149 u106 106),Z1765,Z1765⟩,⟨Z2580,Z6142,Z2580,Z2580⟩,⟨Z3424,Z7491,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R (R Z7617 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z4406,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),Z5180,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,Z6238,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z192 1),Z3782,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1169,Z4626,Z1169,Z1169⟩,⟨(R u103 Z2028 103),Z5385,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2752 117),Z6533,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z440,(R (R Z4076 u15 15) u79 79),Z440,Z440⟩,⟨Z1338,(R (R Z4930 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2223,Z5574,Z2223,Z2223⟩,⟨(R u121 Z2936 121),Z6910,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4222,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1553,(R (R Z5033 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2401,Z5838,Z2401,Z2401⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7247 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3574,(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,Z4488,Z1070,Z1070⟩,⟨(R u53 Z1888 53),(R Z5219 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2680,(R Z6342 u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z256 78),Z3829,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1208 u32 32),Z4657,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2065 103),Z5412,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2805 u126 126),(R (R Z6628 u64 64) u128 128),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4106 u15 15) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1403,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1403,Z1403⟩,⟨Z2248,Z5680,Z2248,Z2248⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z6981 u64 64) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z890,(R Z4274 u106 106),Z890,Z890⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5058 u91 91),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2454,(R Z5970 u80 80),Z2454,Z2454⟩,⟨Z3317,(R (R Z7387 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3613,(R (R Z7740 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1110,(R Z4557 u106 106),Z1110,Z1110⟩,⟨(R u46 Z1935 46),Z5288,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2706,Z6402,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z4696,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),(R Z5478 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),Z6702,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4152 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,(R (R Z4973 u15 15) u79 79),Z1450,Z1450⟩,⟨(R Z2289 u106 106),(R Z5762 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3014 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z938,Z4312,Z938,Z938⟩,⟨Z1734,(R (R Z5092 u91 91) u106 106),Z1734,Z1734⟩,⟨(R (R Z2505 u80 80) u128 128),Z6078,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3382,(R Z7456 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3713,Z7797,(R u68 Z164 68)⟩,⟨Z1132,(R Z4578 u106 106),Z1132,Z1132⟩,⟨(R u103 Z2004 103),Z5336,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2735 53),Z6470,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,Z3954,Z387,Z387⟩,⟨Z1310,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1310,Z1310⟩,⟨Z2160,Z5526,Z2160,Z2160⟩,⟨Z2908,(R (R Z6817 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z645,Z4185,Z645,Z645⟩,⟨Z1500,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1500,Z1500⟩,⟨(R Z2342 u110 110),(R Z5785 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3088,(R (R Z7136 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z984 4),(R Z4354 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1792 103),(R Z5153 u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2598,(R (R Z6166 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3430,Z7522,Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30801 ok30801)
