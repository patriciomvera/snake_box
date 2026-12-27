import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 7969840217733447778360) (lf 90117)) (node (lf 8412526037914533249156) (lf 981886979388424220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5033730115) (lf 9150566947541339553850) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 6936669404126758780942) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1384601) (lf 3277145) (lf 1384601) (lf 1384601)) (node (lf 103915728511147) (lf 6862999537914772619308) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 1008919573745631310) (lf 14698520779) (lf 14698520779)) (node (lf 1117020816129425608) (lf 7674638249566820237332) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1543675923) (lf 125353251864604) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 9298140893534214635566) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461298487312) (lf 1135026961187209306) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7583965233) (lf 7674638252865355120666) (lf 7583965233) (lf 7583965233))) (node (node (lf 981886983751221386) (lf 1135026961187028997) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064504365) (lf 1135006070466281524) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117012018962432152) (lf 7674512144379207122956) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1040481) (lf 8117540257918819696672) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1597573) (lf 3359031) (lf 7674701321951836094524) (lf 1597573)) (node (lf 127005875364007) (lf 1008919572671741980) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 9372080998813587701818) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709622460577) (lf 8117360104038119899150) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624369291) (lf 3424613) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 8486529189186280128556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 1135024762163740756) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 8117414150532183326740) (lf 1958125) (lf 1958125))) (node (node (lf 98966046916740) (lf 95663149137925) (lf 98966046916740) (lf 98966046916740)) (node (lf 65424767508503) (lf 819754093865517108) (lf 65424767508503) (lf 65424767508503)) (node (lf 6107603027) (lf 9298194966416557129828) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 8560172040397571784730) (lf 8523817079) (lf 8523817079))) (node (node (lf 51131384602653) (lf 1135033558861054054) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021045) (lf 9298086854736732602422) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555817037) (lf 693631314737446924) (lf 53332555817037) (lf 53332555817037)) (node (lf 3514795) (lf 6789194543922755797030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3178821) (lf 990895278423507004) (lf 1351813)) (node (lf 11342766245) (lf 1117010363385823260) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 9150566957436944203852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241477) (lf 5903651739295679725588) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 9150404811357684154414) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232238784583) (lf 1117019159478976596) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 8559982887014198624278) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253401) (lf 1144013269854748679) (lf 1253401) (lf 1253401)) (node (lf 8120639543) (lf 8265069185507607035956) (lf 8120639543) (lf 8120639543)) (node (lf 65427317923927) (lf 1144052852273938544) (lf 65427317923927) (lf 65427317923927)) (node (lf 13872496543862660726840) (lf 7305703374689027883040) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12819062935) (lf 1144052852273938439) (lf 12819062935) (lf 12819062935)) (node (lf 69823216705583) (lf 9150593966940080570422) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718556701) (lf 7010555458514021908492) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260687) (lf 7674674293757002055728) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3457359) (lf 990910671586295896) (lf 598033)) (node (lf 11745468587) (lf 1117018059967332380) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 963883575726997582) (lf 14027399367) (lf 14027399367)) (node (lf 130857387475110) (lf 7969714097152671875092) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 3288473613) (lf 3473789) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526761) (lf 9150512897748741242926) (lf 97318524526761) (lf 97318524526761)) (node (lf 936862535504150670) (lf 9298194958719975735382) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523735119) (lf 8560226081394077073430) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393365) (lf 1135020364117164037) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 981883682330198068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 855785090914435128) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 7969840204539308245024) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1135002771930857500) (lf 11208532131) (lf 11208532131)) (node (lf 4228259873) (lf 9371864826031473524794) (lf 4228259873) (lf 4228259873)) (node (lf 69825498701903) (lf 8560136003903971360780) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 7305793455477668479024) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 90119) (lf 3522861) (lf 8117423177522647384120) (lf 90119)) (node (lf 88858040197222780681601030) (lf 1135009369000722460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 111063963566275) (lf 9150593969139103825978) (lf 111063963566275) (lf 111063963566275)) (node (lf 53332555800657) (lf 6493974567954688507918) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1006739467) (lf 3391835) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059277) (lf 8412553061706957799468) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 1035941171509903438) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129196200) (lf 6936804515414115024916) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5570224147) (lf 136347495137285) (lf 5570224147) (lf 5570224147)) (node (lf 11363464594523139899412) (lf 9371954891426951331886) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 114912858316945) (lf 9372081016405773746266) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 8117396139432208695322) (lf 974899) (lf 974899))) (node (node (lf 51129505521691) (lf 1135030259721961477) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860061) (lf 837769591886659638) (lf 68723570860061) (lf 68723570860061)) (node (lf 52233044189211) (lf 8559955859918876213260) (lf 52233044189211) (lf 52233044189211)) (node (lf 8389533793) (lf 1044923081460269088) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1335435) (lf 3522871) (lf 8560145037491505184828) (lf 1335435)) (node (lf 8486322024707362447494) (lf 1144027563506122780) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 47834057990211) (lf 9371873843126332932172) (lf 47834057990211) (lf 47834057990211)) (node (lf 123709555343520) (lf 8117414147233648443406) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 42334217805837) (lf 3408231) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 1135001672419770412) (lf 1433647) (lf 1433647)) (node (lf 130306960662733) (lf 1035947767908483156) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 8117423157731438084116) (lf 1958059) (lf 1958059))) (node (node (lf 10256777027746147745798) (lf 95666438012974) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730989123407855638) (lf 8486322028001467220020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 1144039658134306916) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 990876586725834778) (lf 8523800679) (lf 8523800679))) (node (node (lf 51131384569869) (lf 138546787516421) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198964) (lf 1116992771199762486) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718605909) (lf 6936696424625011425292) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 8560081975002093977638) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3342661) (lf 7674737355146901635140) (lf 319495)) (node (lf 11879653541) (lf 119854284357660) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 7010456383720266088468) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105863934074886) (lf 3424627) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 131404458745999) (lf 9297996778346138517550) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104534031) (lf 139646433362004) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980484301) (lf 7305658333195195957270) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 1116992772072472630) (lf 5972893719) (lf 5972893719)) (node (lf 136901614297241) (lf 9371873829932193398836) (lf 136901614297241) (lf 136901614297241)) (node (lf 103367511432038939215151174) (lf 792714904921833492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136904835801273) (lf 8560081971703559094304) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 104464343318678) (lf 819749693805658140) (lf 104464343318678) (lf 104464343318678)) (node (lf 140200551866551) (lf 1035927977370370102) (lf 140200551866551) (lf 140200551866551)) (node (lf 139103053766861) (lf 8117360102938608271372) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227925) (lf 7010609521500759752752) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869320014184452) (lf 3293521) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 1117019159478976540) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 113257214541902) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 6493992585651732906004) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 981880382318870574) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071970524325265550) (lf 1144031961552912470) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 7010483408616565243930) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139161) (lf 126450682986501) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 1008905280094470196) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297584074776) (lf 6493893502061884063756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089198) (lf 7674701306558673305632) (lf 2089198) (lf 2089198))) (node (node (lf 1351717) (lf 1035926877187244060) (lf 1351717) (lf 1351717)) (node (lf 4094107681) (lf 9150512904345811009594) (lf 4094107681) (lf 4094107681)) (node (lf 69825364418639) (lf 8560172032700990390284) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522845) (lf 7674737344151785357360) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 8560172056890246201400) (lf 548875)) (node (lf 96218610196643) (lf 981896874993221660) (lf 96218610196643) (lf 96218610196643)) (node (lf 55531042086981) (lf 1035930176393625658) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321697) (lf 8560009904213916385294) (lf 6510321697) (lf 6510321697))) (node (node (lf 1812062219) (lf 3539291) (lf 1812062219) (lf 1812062219)) (node (lf 130304812916909) (lf 1144008871808499756) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 1135020364117442638) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 7969822183543728963604) (lf 893003) (lf 893003))) (node (node (lf 84672462880915) (lf 1008900883457245228) (lf 84672462880915) (lf 84672462880915)) (node (lf 12416622741) (lf 9298194936729743179822) (lf 12416622741) (lf 12416622741)) (node (lf 123709085556881) (lf 9150621011627589025888) (lf 123709085556881) (lf 123709085556881)) (node (lf 13651140118577370775602) (lf 7674692296060883664922) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 33537051025421) (lf 1117018059967332357) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 9371783759039157452854) (lf 4094009373) (lf 4094009373)) (node (lf 104576584816600607743361050) (lf 5903651734897633214476) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 991345) (lf 8117360116132747804708) (lf 991345) (lf 991345)))) (node (node (node (lf 1597603) (lf 3440955) (lf 7674737350748855124028) (lf 1597603)) (node (lf 3288670247) (lf 126450682986524) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 112157702914124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 7674728318260832927758) (lf 811043) (lf 811043))) (node (node (lf 81000834017453136398098436) (lf 3539303) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 61026049777679) (lf 7896017207143898185774) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 1144034160575987796) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194661) (lf 8560172037099036901396) (lf 7584194661) (lf 7584194661))) (node (node (lf 118207768879251) (lf 1144009971790233646) (lf 118207768879251) (lf 118207768879251)) (node (lf 104465954168998) (lf 8264979113515059462196) (lf 104465954168998) (lf 104465954168998)) (node (lf 12544200349672429731908) (lf 1117019159479058534) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986798647) (lf 6936714450018637217824) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736230924) (lf 139646433361927) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341815) (lf 963870383332311094) (lf 4228341815) (lf 4228341815)) (node (lf 68725718605853) (lf 8117288045344570212364) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 8117414160427787976742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3260743) (lf 8560226106682844512324) (lf 1368199)) (node (lf 15637815465) (lf 1026943867054456860) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 9298194953222417596492) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 693635712783958036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13892968591) (lf 3252619) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959783715651726) (lf 9298077843139431333934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 981902374027870294) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 7674638250666331865110) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 1135009369605242938) (lf 3825475609) (lf 3825475609)) (node (lf 1116994424628740264) (lf 1116991671688134708) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14497276054) (lf 828747000475746330) (lf 14497276054) (lf 14497276054)) (node (lf 1007707) (lf 7969822190140798730272) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 1026915279751708700) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 1144014369366868022) (lf 12819292335) (lf 12819292335)) (node (lf 138553499295962) (lf 7231952416195958210572) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162391) (lf 7969840213335401267248) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3473749) (lf 1646727) (lf 1646727)) (node (lf 12550758539) (lf 139646433361948) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 8043744299713359953998) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 6494001592850987663380) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 1144009971320127534) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 1008926170815397978) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040714415) (lf 720660609083113498) (lf 16040714415) (lf 16040714415))) (node (node (lf 10404224881745549475850) (lf 136348368306260) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 855787295844155546) (lf 8486529193584326639668) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709622509721) (lf 8117206980551277395980) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523849849) (lf 7674728328156437577760) (lf 8523849849) (lf 8523849849))) (node (node (lf 88255274378863047984037892) (lf 1144013269854748700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499745) (lf 102262098264122) (lf 499745) (lf 499745)) (node (lf 12913288357932668993614) (lf 8560280119092047478796) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3277089) (lf 8117504237917893689392) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 972878680890736696) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1135019264605519900) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943860034904068) (lf 1135009369001164858) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510223393) (lf 6936768483318561112078) (lf 6510223393) (lf 6510223393))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 1008900882047959084) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 9372081009808703979598) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811083) (lf 7010609506107596963860) (lf 811083) (lf 811083))) (node (node (lf 83417800140907063963435012) (lf 1116987274514333740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 9298276001523035996206) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229322190992) (lf 1144037459111051360) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2072805) (lf 8560136011600552755226) (lf 2072805) (lf 2072805))) (node (node (lf 33537319477269) (lf 126451354222597) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810925) (lf 927841584434233398) (lf 68723570810925) (lf 68723570810925)) (node (lf 120960977551514) (lf 7010456379322219577356) (lf 120960977551514) (lf 120960977551514)) (node (lf 3195139) (lf 7010609514903689986084) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3350935) (lf 8117504244514963456060) (lf 303109)) (node (lf 7046766629) (lf 139646433132572) (lf 7046766629) (lf 7046766629)) (node (lf 118211393151171) (lf 9298122895628379537484) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134568226422340206660) (lf 6493929535256949604372) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 918813498284261508) (lf 3457387) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 9297969756748374245422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 1035953265466703956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 8560280123490093989908) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429642899) (lf 98963563118597) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 918833285667848244) (lf 1515577) (lf 1515577)) (node (lf 12544200349672429617172) (lf 9372063008604333998182) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8121032793) (lf 8560036935707285307424) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805764239) (lf 1144050653720461432) (lf 10805764239) (lf 10805764239)) (node (lf 8523341879) (lf 9150566945342316298294) (lf 8523341879) (lf 8523341879)) (node (lf 68725987057741) (lf 6494001588452941152268) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326221) (lf 6936804530807277813808) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335877) (lf 3440973) (lf 972891875030270032) (lf 335877)) (node (lf 3959791659) (lf 1135030259721961500) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 1144026463994773580) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 6789122476433113088020) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731791) (lf 3219847) (lf 2214731791) (lf 2214731791)) (node (lf 3288719405) (lf 8043708253324154880046) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 1008923971792142422) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 828744801116946454) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 1117004866700378188) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424494424216) (lf 963869283820683316) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287348821) (lf 936845486160740400) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980484317) (lf 7010609512704666730528) (lf 16980484317) (lf 16980484317))) (node (node (lf 15100813465) (lf 810743593928343580) (lf 15100813465) (lf 15100813465)) (node (lf 1144019321196298414) (lf 7600977394952135344186) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690034767) (lf 7010609501709550452748) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 7674701315354766327856) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646725) (lf 3490135) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 8412499018511429255212) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 981897975981359182) (lf 6107537483) (lf 6107537483)) (node (lf 136904835916005) (lf 6936768486617095995412) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879587985) (lf 112155286536197) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 9298122879135705120814) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 1035947768579670106) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 6789194537325686030362) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14698111123) (lf 1035947767908483077) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 1035926877858742324) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930329) (lf 6789068428839538032652) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523817073) (lf 7969930276531855818784) (lf 8523817073) (lf 8523817073))) (node (node (lf 99517413499043) (lf 100063074762780) (lf 99517413499043) (lf 99517413499043)) (node (lf 401441) (lf 963872582355566650) (lf 401441) (lf 401441)) (node (lf 6510338141) (lf 8117234003248553295886) (lf 6510338141) (lf 6510338141)) (node (lf 3162407) (lf 8560280138883256778800) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 8117414170323392626744) (lf 155653)) (node (lf 8412526040113556504708) (lf 1008908577555300380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 9298140900131284402234) (lf 13356277955) (lf 13356277955)) (node (lf 6510338129) (lf 8117261024846317568014) (lf 6510338129) (lf 6510338129))) (node (node (lf 1646745) (lf 3293529) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 8264952087519248678956) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 9150593980134220103758) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425576) (lf 8117360107336654782484) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1812111379) (lf 126450682527749) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 9371927869829187059758) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461298454544) (lf 1144034160576168026) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111225344864161882050265136) (lf 8117360110635189665818) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 18143888236565) (lf 1026943869269082208) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064504349) (lf 1144013269855240244) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150593986187843141784) (lf 7969660049559096819724) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389599345) (lf 972865486751203360) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1138823) (lf 3408183) (lf 7969849227131725791292) (lf 1138823)) (node (lf 6715398561535624495238) (lf 113257214492700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026932878448541828) (lf 927853679062138956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709823844560) (lf 8560081961807954444302) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7453250302387237781643) (lf 3457381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1026915280557473836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 1144031961552699476) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 846758100114833428) (lf 1941707) (lf 1941707))) (node (node (lf 98966248267908) (lf 95666437783598) (lf 98966248267908) (lf 98966248267908)) (node (lf 34638307581975) (lf 7896026217641687826484) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 9371981942711529554020) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 8560181047596826542106) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537050976269) (lf 1144040757645852677) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 9371873831031705026614) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057755) (lf 8559982881516640485388) (lf 68725987057755) (lf 68725987057755)) (node (lf 3547567) (lf 6936768496512700645414) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3195205) (lf 8560280145480326545468) (lf 1613957)) (node (lf 11879653543) (lf 1135024762163740700) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 9298140910026889052236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 6493947549655459119124) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105904783) (lf 9297978763947629002798) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 1135033558256894036) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 6493974572352735019030) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910037) (lf 1144013270459334708) (lf 1677910037) (lf 1677910037)) (node (lf 8120639541) (lf 927840486801653812) (lf 8120639541) (lf 8120639541)) (node (lf 52232775720983) (lf 9372081032898448162936) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712016089) (lf 7674638256163890004000) (lf 16712016089) (lf 16712016089))) (node (node (lf 12819062927) (lf 1144052852877934716) (lf 12819062927) (lf 12819062927)) (node (lf 69823216672815) (lf 9298167919530025418806) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718491165) (lf 7231916387398939181068) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326223) (lf 8117396151526836600880) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335897) (lf 3490127) (lf 1044956066809102428) (lf 335897)) (node (lf 11611234467) (lf 1135032458745249820) (lf 11611234467) (lf 11611234467)) (node (lf 14564270279) (lf 981897974504915022) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 8117288049742616723476) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 3506557) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 9298086850338686091310) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781587041621250719886) (lf 9371981935014948159574) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735087) (lf 6493974574551758274586) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877013) (lf 1135020364721520718) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 9150566944242804670516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103971162662587912732344344) (lf 990893079735795768) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523735135) (lf 8117414157129253093408) (lf 8523735135) (lf 8523735135))) (node (node (lf 11476967587) (lf 819754091852234780) (lf 11476967587) (lf 11476967587)) (node (lf 516145) (lf 927843783457488954) (lf 516145) (lf 516145)) (node (lf 52232909938767) (lf 7674701295563557027852) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 7674728336952530599984) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548871) (lf 3359023) (lf 855785090578890808) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1144016568389681180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 9298167921729048674362) (lf 1613893) (lf 1613893)) (node (lf 6510321753) (lf 6789122473134578204686) (lf 6510321753) (lf 6510321753))) (node (node (lf 1812045835) (lf 3440987) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511141) (lf 9297996777246626889772) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 9150621001731984375886) (lf 14698504387) (lf 14698504387)) (node (lf 1117020815994978472) (lf 7010591491709087449108) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10134659219) (lf 136348368306204) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172608667668) (lf 9150611976940543574062) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 123709085573321) (lf 1026943867859796064) (lf 123709085573321) (lf 123709085573321)) (node (lf 811091) (lf 828747000140202010) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 1144037459580928096) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 837769593765707830) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961290) (lf 6493929530858903093260) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1024113) (lf 6789194542823244169252) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1597579) (lf 3309881) (lf 7674728343549600366652) (lf 1597579)) (node (lf 8486322024707295297670) (lf 117653516222492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 963882476215369804) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013430876934635680) (lf 846754801579950094) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 1144008871808729132) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 119854284357716) (lf 121510062301325) (lf 121510062301325)) (node (lf 1663147) (lf 855765299369590804) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546404981246148614) (lf 1116988374025961518) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 819754095744565300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133264076821) (lf 9298276031209849946212) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 8560280126788628873242) (lf 8523800663) (lf 8523800663))) (node (node (lf 85837127663781805736280084) (lf 138547391594608) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198956) (lf 1135007169977679926) (lf 138551150198956) (lf 138551150198956)) (node (lf 51133398294557) (lf 7010483400919983849484) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227913) (lf 6936804525309719674918) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3162439) (lf 891820484667686980) (lf 581639)) (node (lf 12416524453) (lf 1117012562409111580) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 9298167931624653324364) (lf 4899528773) (lf 4899528773)) (node (lf 1062977070777794724) (lf 7674539170375017906196) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 9961593105863866925062) (lf 3473779) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7010555477762724118670) (lf 7600977388355065577518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104501263) (lf 1144050653250650196) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484269) (lf 6789194535126662774806) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 1135007169977434117) (lf 2214797333) (lf 2214797333)) (node (lf 136901614280873) (lf 963869282075836468) (lf 136901614280873) (lf 136901614280873)) (node (lf 103367511432038389123694614) (lf 792714906532446228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136904768684216) (lf 6936804522011184791584) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 104464343318670) (lf 837764092583575580) (lf 104464343318670) (lf 104464343318670)) (node (lf 12819325103) (lf 9298194941127789690934) (lf 12819325103) (lf 12819325103)) (node (lf 139103322218701) (lf 792710506539778060) (lf 139103322218701) (lf 139103322218701)) (node (lf 3277077) (lf 7231970450385677025328) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187975) (lf 3342673) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 1135033558256893980) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 1117005965339295822) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 6936714443421567451156) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 97318457409680) (lf 95665028497454) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 9298276023513268551766) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7674566195271317061658) (lf 16040911023) (lf 16040911023))) (node (node (lf 7969822190145161576596) (lf 7516880901) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399583387) (lf 9150593965840568942644) (lf 103916399583387) (lf 103916399583387)) (node (lf 103972048137830297449857048) (lf 6789041407241773760524) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114710206) (lf 8117423164328507850784) (lf 17114710206) (lf 17114710206))) (node (node (lf 55528894308389) (lf 98963563118620) (lf 55528894308389) (lf 55528894308389)) (node (lf 499769) (lf 9298086856935755857978) (lf 499769) (lf 499769)) (node (lf 12913153249393756520526) (lf 8117504218126684389388) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178785) (lf 8117459201921619902512) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3522863) (lf 7969885253729721565240) (lf 286739)) (node (lf 127004935774371) (lf 1008918473160097820) (lf 127004935774371) (lf 127004935774371)) (node (lf 97926090784102505085681668) (lf 9150620990736868098106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288977) (lf 7674584203072756809742) (lf 6510288977) (lf 6510288977))) (node (node (lf 2885804043) (lf 3162463) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577741) (lf 9298122878036193493036) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 1144027563506401358) (lf 51132727140421) (lf 51132727140421)) (node (lf 892971) (lf 8117396136133673811988) (lf 892971) (lf 892971))) (node (node (lf 46731190542357) (lf 1026915281966759980) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056213) (lf 1116988373153480750) (lf 12148056213) (lf 12148056213)) (node (lf 1008921229322191048) (lf 9298194964217533874272) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2072825) (lf 7969840201240773361690) (lf 2072825) (lf 2072825))) (node (node (lf 51129237069837) (lf 1117018060839911524) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107757) (lf 918834387058524214) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825607806998102042) (lf 6493947545257412608012) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 991329) (lf 8560081973902582349860) (lf 991329) (lf 991329)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 8117459208518689669180) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 7516880924) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768226848774) (lf 1117004865827668044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 882783598598979598) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 8043591159733843034158) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132676) (lf 123152819290196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389533805) (lf 8117504222524730900500) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282175639) (lf 819754097153851444) (lf 12282175639) (lf 12282175639)) (node (lf 104465954168982) (lf 837768494254080052) (lf 104465954168982) (lf 104465954168982)) (node (lf 12544200349672429731860) (lf 1135033558256975974) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986667575) (lf 8560027928508030550048) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797015) (lf 1135043453861691397) (lf 10805797015) (lf 10805797015)) (node (lf 4228341807) (lf 9298122883533751631926) (lf 4228341807) (lf 4228341807)) (node (lf 53332555767885) (lf 720652912501719052) (lf 53332555767885) (lf 53332555767885)) (node (lf 3195149) (lf 846767995719483430) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3342663) (lf 990899676470018116) (lf 1630343)) (node (lf 15637881001) (lf 1035951066443415580) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 9371981929517390020684) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 8559982885914686996500) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 9371864819434403758126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 9150566962934502342742) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 8560081966206000955414) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 112157702848517) (lf 5972959257) (lf 5972959257)) (node (lf 1116994424628740248) (lf 1135006070466052148) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 118761685827734) (lf 828750299010629664) (lf 118761685827734) (lf 118761685827734)) (node (lf 1007675) (lf 8117396142730743578656) (lf 1007675) (lf 1007675))) (node (node (lf 2214830105) (lf 1035922479140667420) (lf 2214830105) (lf 2214830105)) (node (lf 140200551833775) (lf 9298276005921082507318) (lf 140200551833775) (lf 140200551833775)) (node (lf 138553297944780) (lf 8117396131735627300876) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211543) (lf 8117414165925346115632) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187973) (lf 3490133) (lf 1187973) (lf 1187973)) (node (lf 1417261) (lf 1135043453861691420) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 963883577471844430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227497) (lf 6789149498030877360148) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10805715085) (lf 95666437472284) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 8043744282121173909550) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434569) (lf 9150593986731289870426) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712428351662) (lf 8560009910810986151962) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10404368996933625331722) (lf 138546787287045) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 103366643761306) (lf 1026919678603984948) (lf 103366643761306) (lf 103366643761306)) (node (lf 136903762043081) (lf 5682263784414951669772) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523849841) (lf 8560172043696106668064) (lf 8523849841) (lf 8523849841))) (node (node (lf 88255274414891845003001860) (lf 100061195714588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 3825606689) (lf 1116994970223018042) (lf 3825606689) (lf 3825606689)) (node (lf 1843297) (lf 6493920524759159963662) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 936845485825196080) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 990893079400251448) (lf 1138821)) (node (lf 100617059360931) (lf 1144026463994478620) (lf 100617059360931) (lf 100617059360931)) (node (lf 125907840344261) (lf 1144016568390123578) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 7231916388498450808846) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624254603) (lf 3342687) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 9150593961442522431532) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 981902372551442516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811051) (lf 7231970434992514236436) (lf 811051) (lf 811051))) (node (node (lf 83418980732527781374738436) (lf 1135001673023848492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772796951) (lf 9372062977818008420398) (lf 31339772796951) (lf 31339772796951)) (node (lf 1008921229322158224) (lf 9298276029010826690656) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2072757) (lf 7305766421785276301338) (lf 2072757) (lf 2072757))) (node (node (lf 51129505521685) (lf 126452763590758) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570810909) (lf 8043708257722201391158) (lf 68723570810909) (lf 68723570810909)) (node (lf 14698496154) (lf 7674539165976971395084) (lf 14698496154) (lf 14698496154)) (node (lf 3416479) (lf 7674692301558441803812) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3408193) (lf 936852082894962748) (lf 565253)) (node (lf 3825606697) (lf 981902372551442460) (lf 3825606697) (lf 3825606697)) (node (lf 127007486173379) (lf 9371909871923351961676) (lf 127007486173379) (lf 127007486173379)) (node (lf 13134568226422340206628) (lf 6789077440436839301140) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 7527046280383705464964) (lf 3506539) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 9371756733043346669614) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1117018059967332436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 6493947550754970746902) (lf 7315693645) (lf 7315693645))) (node (node (lf 118209782145171) (lf 98964972896308) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 9371864822732938641460) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9372081023002843512934) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 6789194540624220913696) (lf 8121032761) (lf 8121032761))) (node (node (lf 12819112087) (lf 1144050653854679160) (lf 12819112087) (lf 12819112087)) (node (lf 8523341871) (lf 9298140897932261146678) (lf 8523341871) (lf 8523341871)) (node (lf 68725987057693) (lf 6936723446222775697420) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162383) (lf 7010591507102250238000) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598021) (lf 3457357) (lf 990906273539784784) (lf 598021)) (node (lf 3959808043) (lf 1144037459110920220) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 9298276018015710412876) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 6936696429023057936404) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473615) (lf 3375485) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688749) (lf 8265069182209072152622) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967695) (lf 9298167937122211463254) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735143) (lf 7674692293861860409366) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 1135019265209892940) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 9150548929844295155764) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 936845487771353136) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980484285) (lf 7231970441589584003104) (lf 16980484285) (lf 16980484285))) (node (node (lf 15100813457) (lf 1008901980485435420) (lf 15100813457) (lf 15100813457)) (node (lf 4228325425) (lf 8265060181606887161914) (lf 4228325425) (lf 4228325425)) (node (lf 69825498701915) (lf 7674692288364302270476) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 8117423173124600873008) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253521) (lf 3178841) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 9150368781461153497132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107553867) (lf 9150566958536455831630) (lf 6107553867) (lf 6107553867)) (node (lf 128108608659625) (lf 7010555462912068419604) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14027071633) (lf 113254932381701) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 9371909855430677545006) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901350691461298487368) (lf 9150621008329054142554) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584161873) (lf 6936768489915630878746) (lf 7584161873) (lf 7584161873))) (node (node (lf 12550627467) (lf 119854284357637) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 9298194940028278063156) (lf 4094124077) (lf 4094124077)) (node (lf 1117015867454570696) (lf 6936642381429482881036) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1040505) (lf 8117504229121800667168) (lf 1040505) (lf 1040505))) (node (node (lf 99517413531813) (lf 1116992771199516700) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806195463340117327904) (lf 9150548933142830039098) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 53332690051105) (lf 6124994650483552600078) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227943) (lf 1044931877553291312) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 846777891324133432) (lf 286725)) (node (lf 1368103) (lf 102262098051100) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 9371927876426256826426) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 8559982882616152113166) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1646761) (lf 3342681) (lf 1646761) (lf 1646761)) (node (lf 103915460059301) (lf 9371756731943835041836) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 9298167932724164952142) (lf 13893198019) (lf 13893198019)) (node (lf 1049465172316979368) (lf 792714904586289172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812127763) (lf 7516422149) (lf 1812127763) (lf 1812127763)) (node (lf 11363464596172608782372) (lf 1008901981559586862) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 101553901350691461164236816) (lf 9298276025712291807322) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 8560081968405024210970) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 1026943869403299936) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860085) (lf 9372062981116543303732) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867454455960) (lf 8117234002149041668108) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389599329) (lf 990879885260718112) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1204359) (lf 3424567) (lf 8117423179721670639676) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1117005965339246620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878649892996) (lf 7896134317226884448332) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709823844512) (lf 7010609502809062080526) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 9371972904725949218860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 1008926169741606996) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 8560136008302017871892) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 981880385204600878) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 8043600170231632674868) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 1117018059967430756) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 8117504225823265783834) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 136348368306288) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971885) (lf 981884780365381686) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555816989) (lf 6493974566855176880140) (lf 53332555816989) (lf 53332555816989)) (node (lf 3383707) (lf 7010555472807673069606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122887) (lf 3227973) (lf 1044938474623057980) (lf 122887)) (node (lf 12416524455) (lf 1008926169741606940) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 9371927886321861476428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 6789095454835348815892) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593089371192508422) (lf 3359091) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015105872015) (lf 837765195719196718) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784527) (lf 136347495825492) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676941) (lf 6789122477532624715798) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 1035927976698888197) (lf 2214797335) (lf 2214797335)) (node (lf 94300641405253634983526424) (lf 9150512901047276126260) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 48934106488855) (lf 792710506875322380) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712016057) (lf 8117360113933724549152) (lf 16712016057) (lf 16712016057))) (node (node (lf 12819030159) (lf 783720896249823260) (lf 12819030159) (lf 12819030159)) (node (lf 105015911309487) (lf 9371954895824997842998) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890977997) (lf 7305703363693911605260) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178773) (lf 828759094768107568) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598041) (lf 3178833) (lf 598041) (lf 598041)) (node (lf 12550774955) (lf 1144039658134208540) (lf 12550774955) (lf 12550774955)) (node (lf 15638012103) (lf 1026933971449708622) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 720657310548230164) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 9371873826633658515502) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074416656526) (lf 1117010363386036310) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449731119) (lf 6789122479731647971354) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458905) (lf 123151745449989) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 9298140896832749518900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297584173080) (lf 990893081346408504) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8523604031) (lf 846764697184600096) (lf 8523604031) (lf 8523604031))) (node (node (lf 11476983971) (lf 837768490630152220) (lf 11476983971) (lf 11476983971)) (node (lf 516129) (lf 8265069188806141919290) (lf 516129) (lf 516129)) (node (lf 69825364451415) (lf 8117423153333391573004) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 8117450194722365145136) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 7969876246530466807864) (lf 155659)) (node (lf 88859811120682653817520134) (lf 927853678659469340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1026922977138868282) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555800609) (lf 6936696425724523053070) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 2885787659) (lf 3473755) (lf 2885787659) (lf 2885787659)) (node (lf 97318390243469) (lf 9371864818334892130348) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 9298194954321929224270) (lf 14698504331) (lf 14698504331)) (node (lf 909421) (lf 7231952420594004721684) (lf 909421) (lf 909421))) (node (node (lf 10403094675) (lf 139646432673797) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 9371972905825460846638) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085573265) (lf 9371972933313251541088) (lf 123709085573265) (lf 123709085573265)) (node (lf 811059) (lf 8560117997202043240474) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 125351842578437) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 9150422830154240180278) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961242) (lf 6936651388628737638412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1024097) (lf 6936768495413189017636) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7969876248729490063420) (lf 1335443)) (node (lf 1384489) (lf 119852807913500) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 981896874993287244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 8560136005003482988558) (lf 827491) (lf 827491))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841409253391) (lf 9372062976718496792620) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 1117012562409111636) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723052202) (lf 8560145015501272629268) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10256777044238889312262) (lf 1135002771930857477) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015777091735) (lf 9297978767246163886132) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 9372063007504822370404) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 6493992592248802672672) (lf 8523800631) (lf 8523800631))) (node (node (lf 85837127663781805736280076) (lf 139646433361925) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150149804) (lf 1144014369366638646) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725718605901) (lf 7674566187574735667212) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 8560118003799113007142) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171591) (lf 3211591) (lf 8560181070686570725444) (lf 1171591)) (node (lf 15637749925) (lf 1135026961187029020) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 9371954907919625748556) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 7969687075554907602964) (lf 1892455) (lf 1892455))) (node (node (lf 13892722831) (lf 3506547) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959783715651750) (lf 8265060175009817395246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 1144052852273938516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 6936768487716607623190) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 102263507779642) (lf 3825410069) (lf 3825410069)) (node (lf 136901614280857) (lf 981883680853753908) (lf 136901614280857) (lf 136901614280857)) (node (lf 119311441649815) (lf 828743701940862996) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 7231952427191074488352) (lf 1024123) (lf 1024123))) (node (node (lf 104464343285902) (lf 927836086473162780) (lf 104464343285902) (lf 104464343285902)) (node (lf 140200551866543) (lf 1116992771199991862) (lf 140200551866543) (lf 140200551866543)) (node (lf 1135030266232520908) (lf 8560081960708442816524) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293461) (lf 7305757426680649449520) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253511) (lf 3375445) (lf 1253511) (lf 1253511)) (node (lf 11745452171) (lf 136347495825436) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 1135020364117213262) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243881) (lf 7674584206371291693076) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 97318457376912) (lf 1116988373153251374) (lf 97318457376912) (lf 97318457376912)) (node (lf 44535523156041) (lf 9372062999808240975958) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 7969714100451206758426) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269787) (lf 8926396500) (lf 1269787) (lf 1269787)) (node (lf 104466222637226) (lf 9298167918430513791028) (lf 104466222637226) (lf 104466222637226)) (node (lf 123709622509769) (lf 6936615359831718608908) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089150) (lf 8560145022098342395936) (lf 2089150) (lf 2089150))) (node (node (lf 55528894341157) (lf 1116991671687872540) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094042145) (lf 963872580610719802) (lf 4094042145) (lf 4094042145)) (node (lf 12913288357932669026390) (lf 8560226075896518934540) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3211553) (lf 891809489551409200) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 891813887597920312) (lf 548883)) (node (lf 100617059377319) (lf 112157702848540) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 9298194943326812946490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 7305658328797149446158) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9597722763) (lf 3244383) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 9371909854331165917228) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 9298276019115222040654) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 828743701605318676) (lf 909387) (lf 909387))) (node (node (lf 46732801155093) (lf 94566926385196) (lf 46732801155093) (lf 46732801155093)) (node (lf 846777897163456660) (lf 1135002771931398190) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8265082710607389065360) (lf 1117015860944175200) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040037) (lf 8117414153830718210074) (lf 2040037) (lf 2040037))) (node (node (lf 51131384569883) (lf 1135032458745249797) (lf 51131384569883) (lf 51131384569883)) (node (lf 8389107741) (lf 9298077847537477845046) (lf 8389107741) (lf 8389107741)) (node (lf 14765744330) (lf 6789095450437302304780) (lf 14765744330) (lf 14765744330)) (node (lf 925793) (lf 6936804524210208047140) (lf 925793) (lf 925793)))) (node (node (node (lf 106501) (lf 3506491) (lf 8560181066288524214332) (lf 106501)) (node (lf 7046766631) (lf 136347495596060) (lf 7046766631) (lf 7046766631)) (node (lf 127007486189767) (lf 1135019264605585484) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 8560226076996030562318) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552868493) (lf 3359083) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 810743597954924590) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 1117015860944044116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 8560226080294565445652) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429659287) (lf 1008905281503756340) (lf 14429659287) (lf 14429659287)) (node (lf 101167352037526) (lf 9297996781644673400884) (lf 101167352037526) (lf 101167352037526)) (node (lf 12544182333624451366932) (lf 1144040757645934694) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2039929) (lf 6494001599448057430048) (lf 2039929) (lf 2039929))) (node (node (lf 10805797007) (lf 1135043454465704056) (lf 10805797007) (lf 10805797007)) (node (lf 8523341883) (lf 9371909859828724056118) (lf 8523341883) (lf 8523341883)) (node (lf 68725987057749) (lf 8560009903114404757516) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244301) (lf 7674701309857208188966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 139271) (lf 3375437) (lf 1044942872669569092) (lf 139271)) (node (lf 8560118009301034123428) (lf 123152819290140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 1117004865827897420) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 6051252713483388846100) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 927837186387722286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 9298140915524447191126) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751535) (lf 7305739397988488773654) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 112159112429644) (lf 5973155865) (lf 5973155865)) (node (lf 9150418326558640242840) (lf 1144013269855010868) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14430027926) (lf 846773493613166640) (lf 14430027926) (lf 14430027926)) (node (lf 2072701) (lf 828750298675085344) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 1135001672419213340) (lf 2214830097) (lf 2214830097)) (node (lf 17114325175) (lf 9372062982216054931510) (lf 17114325175) (lf 17114325175)) (node (lf 138553499295948) (lf 828739303558807564) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227927) (lf 846773493277622320) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253509) (lf 3539285) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 1144050653250650140) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9150548944137946316878) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 6936723450620822208532) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456909) (lf 95666571690012) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 963865985285799982) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192783) (lf 9298167939321234718810) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211049) (lf 6789149501329412243482) (lf 7584211049) (lf 7584211049))) (node (node (lf 10404369013426299748362) (lf 1035945568885194757) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 104466155389082) (lf 9298185932829023305780) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762043033) (lf 5903624713299868942348) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523849825) (lf 7674737335355692335136) (lf 8523849825) (lf 8523849825))) (node (node (lf 88255274414894044227608580) (lf 981884780365135900) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 466993) (lf 1135009369000935482) (lf 466993) (lf 466993)) (node (lf 53332690051161) (lf 6789068429939049660430) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260709) (lf 8560226095687728234544) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 8560280143281303289912) (lf 1204357)) (node (lf 127005338427555) (lf 113255335444508) (lf 127005338427555) (lf 127005338427555)) (node (lf 918844288368394372) (lf 9298276008120105762874) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 7305703364793423233038) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10403045515) (lf 3514795) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 9298167914032467279916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 117655261069396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 7674692292762348781588) (lf 614443) (lf 614443))) (node (node (lf 83418980840614172431630340) (lf 810743599364210734) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 9372080992216517935150) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008921229187940496) (lf 9372063005305799114848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1876149) (lf 8117423161029972967450) (lf 1876149) (lf 1876149))) (node (node (lf 33537319477261) (lf 1117019159478976517) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570745373) (lf 927841586313281590) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810525) (lf 7969687071156861091852) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8560136017098110894116) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155205) (lf 3440961) (lf 8560226102284798001212) (lf 1155205)) (node (lf 7046832169) (lf 1008923970718318620) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 8265123241897275113548) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598382910851810972958756) (lf 6936651393026784149524) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 918828891447050372) (lf 3539307) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 8486322024702932336686) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 1144039658134208596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 6936669408524805292054) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429905047) (lf 1116991672560844852) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813353) (lf 7896134304032744914996) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721043) (lf 1135043453861691504) (lf 52232775721043) (lf 52232775721043)) (node (lf 8120901689) (lf 6936768493214165762080) (lf 8120901689) (lf 8120901689))) (node (node (lf 12819112079) (lf 1144052852273938437) (lf 12819112079) (lf 12819112079)) (node (lf 34638576148527) (lf 9371927874227233570870) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718556749) (lf 6789194529629104635916) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211535) (lf 7231952435987167510576) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204817) (lf 3490125) (lf 8560280156475442823248) (lf 204817)) (node (lf 3154468875) (lf 1035953265466703900) (lf 3154468875) (lf 3154468875)) (node (lf 7047159881) (lf 9372062994310682837068) (lf 7047159881) (lf 7047159881)) (node (lf 130857454854342) (lf 7010483405318030360596) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 5435957263) (lf 3416479) (lf 5435957263) (lf 5435957263)) (node (lf 7583703087) (lf 8486430111093989425198) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 9371972927815693402198) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 8117414151631694954518) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 1035941170838618117) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 9298122882434240004148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 846777891659677752) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980353213) (lf 7305757417884556427296) (lf 16980353213) (lf 16980353213))) (node (node (lf 123156108083344) (lf 95665028186140) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325409) (lf 918836586081779770) (lf 4228325409) (lf 4228325409)) (node (lf 53332690001999) (lf 8117414146134136815628) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162395) (lf 855780692532379696) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384593) (lf 3211609) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 9297942734051098345516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 9298140911126400680014) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 7231916391796985692180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14027202705) (lf 5637373959) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 981880383795314734) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553310987325458780586000) (lf 9298194960918998990938) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161841) (lf 7010555466210603302938) (lf 7584161841) (lf 7584161841))) (node (node (lf 14698111115) (lf 1117012562409111557) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 9371981916323250487348) (lf 4094124061) (lf 4094124061)) (node (lf 1008925627905540248) (lf 7010429357724455305228) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523751521) (lf 936836689732173856) (lf 8523751521) (lf 8523751521))) (node (node (lf 6641602578041397330052) (lf 1135007169977434140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 9298122885732774887482) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 6493929531958414721038) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 7231970454783723536440) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548869) (lf 3506477) (lf 8560136028093227171896) (lf 548869)) (node (lf 56628540203047) (lf 1116994970222805020) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 1008908578629353530) (lf 13624729795) (lf 13624729795)) (node (lf 6510338081) (lf 6125039686479826386958) (lf 6510338081) (lf 6510338081))) (node (node (lf 7379454317793767374980) (lf 3359067) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 8412535047308448284716) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 9371972923417646891086) (lf 14698537163) (lf 14698537163)) (node (lf 9150634525732254580904) (lf 8560081965106489327636) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3422740499) (lf 8926396444) (lf 3422740499) (lf 3422740499)) (node (lf 11363464596172608782356) (lf 9150593962542034059310) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 123709085573325) (lf 9372063002007264231514) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 6936804518712649908250) (lf 974931) (lf 974931))) (node (node (lf 33537319477275) (lf 1035951066443415557) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064438813) (lf 9372080995515052818484) (lf 33539064438813) (lf 33539064438813)) (node (lf 1794139) (lf 666609716973174796) (lf 1794139) (lf 1794139)) (node (lf 1024121) (lf 8560280130087163756576) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1204363) (lf 3473719) (lf 855787289602146364) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1135020364117164060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 8043708269816829296716) (lf 1630279) (lf 1630279)) (node (lf 123709823778976) (lf 7674692289463813898254) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 1116987273641852972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1026940568519524436) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 7674701299961603538964) (lf 1958091) (lf 1958091))) (node (node (lf 10256632912558071889926) (lf 1035923578652311557) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 8264961099116549947444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 1135032458745348196) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 8560226083593100328986) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 136348502524016) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916332548268) (lf 100063075008566) (lf 103916332548268) (lf 103916332548268)) (node (lf 51133398294605) (lf 6789122472035066576908) (lf 51133398294605) (lf 51133398294605)) (node (lf 3178761) (lf 7674638259462424887334) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3260741) (lf 990896377935134782) (lf 188423)) (node (lf 15637749927) (lf 1035947767908483100) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 1008918474234003532) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906676901) (lf 6936669407425293664276) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370723237347941498886) (lf 3391859) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 9150422825756193669166) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 138546787516500) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676909) (lf 8560009908611962896406) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 100064484524086) (lf 3825410071) (lf 3825410071)) (node (lf 136901614297257) (lf 9298086853637220974644) (lf 136901614297257) (lf 136901614297257)) (node (lf 52232641372183) (lf 828739303894351884) (lf 52232641372183) (lf 52232641372183)) (node (lf 16711884985) (lf 792721501656055840) (lf 16711884985) (lf 16711884985))) (node (node (lf 87971266216078) (lf 810742494416699420) (lf 87971266216078) (lf 87971266216078)) (node (lf 12819325111) (lf 9298185933928534933558) (lf 12819325111) (lf 12819325111)) (node (lf 139103322218715) (lf 7674638245168773726220) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195157) (lf 8560118009296671146032) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598057) (lf 3244369) (lf 598057) (lf 598057)) (node (lf 11611234443) (lf 126451354222620) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 1035941170838667342) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 8560009907512451268628) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409704) (lf 963865983540953134) (lf 97318457409704) (lf 97318457409704)) (node (lf 1071971074416623758) (lf 1135024762163953750) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114718439) (lf 6936696432321592819738) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 123151745449991) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559979) (lf 9371927873127721943092) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048106303450790821912) (lf 5903597691702104670220) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 115457101795695841518534718) (lf 8560136014899087638560) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 93469629776035) (lf 1008905279020367900) (lf 93469629776035) (lf 93469629776035)) (node (lf 4094107697) (lf 927843785336537146) (lf 4094107697) (lf 4094107697)) (node (lf 69825364451407) (lf 8560145011103226118156) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 8560172052492199690288) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286731) (lf 3440943) (lf 8117450199120411656248) (lf 286731)) (node (lf 88859811120685952419553286) (lf 112155823800348) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55530505183301) (lf 9298185936127558189114) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555735073) (lf 7674566188674247294990) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5033271307) (lf 3490139) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511117) (lf 9371873825534146887724) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043708269824413548682) (lf 1117005965339525198) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893027) (lf 7674674278363839266836) (lf 893027) (lf 893027))) (node (node (lf 10403111059) (lf 783720902088310828) (lf 10403111059) (lf 10403111059)) (node (lf 12416622757) (lf 1035923579323858990) (lf 12416622757) (lf 12416622757)) (node (lf 123709085556937) (lf 1035951067114553440) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 7010609509406131847194) (lf 679987) (lf 679987))) (node (node (lf 51129237069845) (lf 125353251962980) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107765) (lf 9297996782744185028662) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 8559964867118130970636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121098337) (lf 7674638258362913259556) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1597587) (lf 3391803) (lf 8117450201319434911804) (lf 1597587)) (node (lf 2751782949) (lf 123151745450012) (lf 2751782949) (lf 2751782949)) (node (lf 98531217785703672605851654) (lf 1008918473160163404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843875) (lf 7305793436785970806798) (lf 843875) (lf 843875))) (node (node (lf 81000834017446539126980612) (lf 3506535) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 9372080991117006307372) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 1135026961187029076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8117450179329202356244) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 1135002772535476270) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 9371765743541136310324) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 9372081021903331885156) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 6789140497428692369440) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663780156267462668) (lf 139646903238768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 8486466144289054965814) (lf 1564735) (lf 1564735)) (node (lf 51133398229021) (lf 7969714092754625363980) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293449) (lf 7674692302657953431590) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3227975) (lf 936856480941473860) (lf 1237127)) (node (lf 12416589993) (lf 1144034160575987740) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 9371972922318135263308) (lf 5973286983) (lf 5973286983)) (node (lf 65427989127207) (lf 8117261028144852451348) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13892706443) (lf 3539315) (lf 13892706443) (lf 13892706443)) (node (lf 8781442908838841073806) (lf 9150503890549486485550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 8412697199984778100822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 7231916392896497319958) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5972893717) (lf 1116994970222804997) (lf 5972893717) (lf 5972893717)) (node (lf 833265998702641304) (lf 1008905279020630068) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14497276102) (lf 792716006044074006) (lf 14497276102) (lf 14497276102)) (node (lf 1040507) (lf 7674674284960909033504) (lf 1040507) (lf 1040507))) (node (node (lf 104463940632718) (lf 963864884028997660) (lf 104463940632718) (lf 104463940632718)) (node (lf 17114325179) (lf 1135007169977909302) (lf 17114325179) (lf 17114325179)) (node (lf 123160135155916) (lf 6936804511016068513804) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326229) (lf 7674692308155511570480) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384583) (lf 3424597) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 138546787516444) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 1144027563506171982) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 8117306064141126238228) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 97318323159184) (lf 1135002771931168814) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412365) (lf 9372081014206750490710) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718383) (lf 8117288053041151606810) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738724379) (lf 136347495596037) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222637210) (lf 9371954894725486215220) (lf 104466222637210) (lf 104466222637210)) (node (lf 136904298930391) (lf 7674485122781442850828) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114710206) (lf 7305793446681575456800) (lf 17114710206) (lf 17114710206))) (node (node (lf 88253503491431971867082756) (lf 1135006070465789980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499761) (lf 1008908577555513402) (lf 499761) (lf 499761)) (node (lf 12913288357932669026382) (lf 990868890144440332) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3244321) (lf 8560181059691454447664) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 8117540271112959230008) (lf 548899)) (node (lf 127005338443943) (lf 1117004865827602460) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 1116994970223247418) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510288929) (lf 6789194530728616263694) (lf 6510288929) (lf 6510288929))) (node (node (lf 10403029131) (lf 3277151) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884133) (lf 9371927868729675431980) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458639373) (lf 9372062995410194464846) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 8560117993903508357140) (lf 909355) (lf 909355))) (node (node (lf 46732801187861) (lf 1116987273641295877) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1144009971320356910) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 1135030259722092640) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039989) (lf 846761398649716762) (lf 2039989) (lf 2039989))) (node (node (lf 18143888187405) (lf 1135032459349426276) (lf 18143888187405) (lf 18143888187405)) (node (lf 33538661785629) (lf 9371864823832450269238) (lf 33538661785629) (lf 33538661785629)) (node (lf 14765744282) (lf 6936669403027247153164) (lf 14765744282) (lf 14765744282)) (node (lf 3162371) (lf 7674674287159932289060) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3522875) (lf 7969930291925018607676) (lf 172037)) (node (lf 3825541157) (lf 138546787287068) (lf 3825541157) (lf 3825541157)) (node (lf 127008023060679) (lf 1144026463994544204) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930162274341) (lf 5903633724897170210836) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 774698310208405636) (lf 3391851) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 9150395804158429397038) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 1135030259721961556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 990873288190951444) (lf 7584194605) (lf 7584194605))) (node (node (lf 12282159251) (lf 1035926877187244037) (lf 12282159251) (lf 12282159251)) (node (lf 104465886920854) (lf 9371783757939645825076) (lf 104465886920854) (lf 104465886920854)) (node (lf 12544200348022960848916) (lf 9298276032309361573990) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528440164409) (lf 6789149504627947126816) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12819112091) (lf 1144050653250650117) (lf 12819112091) (lf 12819112091)) (node (lf 4228309039) (lf 981884781841825846) (lf 4228309039) (lf 4228309039)) (node (lf 53332555767837) (lf 6493992581253686394892) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260685) (lf 8560280133385698639910) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204805) (lf 3391821) (lf 8560226107782356140102) (lf 204805)) (node (lf 3154485291) (lf 1117015860944044060) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 1135019264605814860) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 6493974571253223391252) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 7896134300734210031662) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 9371927891819419615318) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 7969822184643240591382) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893333) (lf 1117004865827602437) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424628641944) (lf 8412679166894570913844) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1777753) (lf 846773495223779376) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 8560118000500578123808) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10625756950164750401552) (lf 1144008871808172060) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17114325167) (lf 9372080996614564446262) (lf 17114325167) (lf 17114325167)) (node (lf 53332690034775) (lf 8560117989505461846028) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 8560136023695180660784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384581) (lf 3424599) (lf 1384581) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 1144052852273938460) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302231115) (lf 9371909873022863589454) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 6789194534027151147028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14026940557) (lf 98959536390149) (lf 14026940557) (lf 14026940557)) (node (lf 3691405347) (lf 9150548926545760272430) (lf 3691405347) (lf 3691405347)) (node (lf 62127843434513) (lf 9371972930014716657754) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194665) (lf 6936723453919357091866) (lf 7584194665) (lf 7584194665))) (node (node (lf 12550627475) (lf 1135024762163740677) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 9371972909123995729972) (lf 1548349) (lf 1548349)) (node (lf 136904298930377) (lf 6493920523659648335884) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040509) (lf 8560181050895361425440) (lf 1040509) (lf 1040509))) (node (node (lf 95119098552483) (lf 1008906378532012060) (lf 95119098552483) (lf 95119098552483)) (node (lf 466977) (lf 1144016568389894202) (lf 466977) (lf 466977)) (node (lf 53332690051153) (lf 6936642382528994508814) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309861) (lf 990888681353740336) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 7231979464182001549372) (lf 1335429)) (node (lf 127005875298467) (lf 981897974504865820) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412634141899923931268) (lf 9372062984415078187066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 7674638246268285353998) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11476787339) (lf 3375461) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 9371954890327439704108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301387) (lf 1117010363385823316) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 7969840197942238478356) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83572884127876) (lf 918829990421299246) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772698647) (lf 7600878312461798129716) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (node (lf 138555109966004) (lf 855768597904474138) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 51129505521677) (lf 1135033558256893957) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399665325) (lf 9150512902146787754038) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555817045) (lf 8117261023746805940236) (lf 53332555817045) (lf 53332555817045)) (node (lf 3482023) (lf 8560280132286187012132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1220741) (lf 3547567) (lf 8117540273311982485564) (lf 1220741)) (node (lf 7046897705) (lf 117655261069340) (lf 7046897705) (lf 7046897705)) (node (lf 127008023109831) (lf 981896876469731404) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134568224772871192612) (lf 8559964871516177481748) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 819750797209681966) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 126451354222676) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 7010456384819777716246) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026202252887867526) (lf 1135006071070359604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 8043708256622689763380) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775721031) (lf 1144050653250650224) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 7231916398394055458848) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403111055) (lf 1144052852743716988) (lf 10403111055) (lf 10403111055)) (node (lf 69823216705591) (lf 1008906379606097974) (lf 69823216705591) (lf 69823216705591)) (node (lf 51132995575837) (lf 6936768482219049484300) (lf 51132995575837) (lf 51132995575837)) (node (lf 3244303) (lf 7305739412282139934768) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335889) (lf 3440975) (lf 1044949469739335760) (lf 335889)) (node (lf 3959775243) (lf 125351842578460) (lf 3959775243) (lf 3959775243)) (node (lf 13490512069) (lf 9372081008709192351820) (lf 13490512069) (lf 13490512069)) (node (lf 130857454854310) (lf 7674566191972782178324) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 2214731789) (lf 3441021) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 927837188266770478) (lf 7583703085) (lf 7583703085)) (node (lf 1071971074416656582) (lf 1035945569556414550) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449927727) (lf 846759199626461206) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780629) (lf 113258624057422) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 9371909858729212428340) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603545) (lf 846777893270290488) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104060407996) (lf 7674692299359418548256) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 2617548835) (lf 1116988373152940060) (lf 2617548835) (lf 2617548835)) (node (lf 516153) (lf 9298077849736501100602) (lf 516153) (lf 516153)) (node (lf 69825498701911) (lf 846753702068322316) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 8560145030894435418160) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646737) (lf 3227993) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 9371729710346070769708) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980291) (lf 9371927887421373104206) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 7305703368091958116372) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1204243) (lf 119852807454725) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 9150566940944269787182) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901283135817486237712) (lf 1117012562409291866) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 7305703371390492999706) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698373275) (lf 1117012563281772634) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 1116991671688364084) (lf 8389107771) (lf 8389107771)) (node (lf 1117015867454570648) (lf 7231790286609372577804) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1040497) (lf 8560226086891635212320) (lf 1040497) (lf 1040497))) (node (node (lf 8412490009117514285188) (lf 102260219002908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 981886980865081402) (lf 4765294659) (lf 4765294659)) (node (lf 6510338137) (lf 7305586271203111387150) (lf 6510338137) (lf 6510338137)) (node (lf 3309863) (lf 7674692312553558081592) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p28148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe47dc5033a06619447d8517f880e110a8bec6bd03da09e28bdc3c7220d45e63a8874f1a1145de316862f1a4145d61fb8f44a2db0fd41fc8f548e531ca43958ce086930d248b6517387ee0fe46de81851df144fe0158489227d45966f28ea9032e3daa8a1c16703b9310e2bb91429433459450c8c350b56310a6cfc183032e367a8b8c169069d45be2bc8628a2db0d1c043516ba2d6066c0cf8d86a2d73adc0cb8deea2d336ac72e81a51ed5459e0278051066d45968b285bf0b5e32ba8b2ca370b4e29328b1c34902660cca8b0ce0907ea382a416c62f0dbe1cc410386548f4b1e94416480f901e0ad28afc4d3218120164618804a0d311ec834506b9dc6395c0c58da4a03f096c8704ef584b641aa739cef51ce6060c79b428185021ab27b6c5230bca1632756cead2051218646188609d5b18d480f4de79d5a379c0cb8f6ca2bb456c6d4818b1dcd456e0c181971b2d45460f69150a2b30bcc18251578c3e077288dd11b229d455618288a39146230c40d515384b20dec87051518c5a1af416c8257071618ec13c880391422354401514f85e20cec193514d902220ca845d08b0e21202e473880a85cb01cc03b82e4a2971aa415048ab9156235442f51259186228a3d5c8d10f5601a23f9c86b03ae20e43f945038a06449403451499142235446f5147857a08928a2c1350aa11f4646b87d0a28715e404348c791ba231c388513983ae44e43ea514190fa1f1e46c87c6a19711542b54c2f8b4630ba61ecca50b7a30f2617c5ad0b5230ba625c101025116ce2d990cb1896169c65b50cb8b3e168461a45b399ea310c2d98cae8f67432c3d9513f888a13a289ec3b507662c7289dc3b117ad2cb617982f51659209646a8824919323544648710902f237440b47bb91ae1eea89cc8d10fdd44de1da83b9171d44d64568832a2670ef45eb513191b21eca897c13d066944b61df83c1158544ae07d8086930b21b42994983930626140435129a0da208a893c30d21a11eb603487ad1101449689287aa90ff21fc892c8d110cd448e0788086911f1cac2f285230b1a223c44e883511de0d8434b8766a2430d842c9911f906e20fc448476b8dce1daa43bc8d510ed218e44e8862a1231d4c0b785af2121447641f8836a237209c456c8c31159439634f90e510650ade16c82b6a233420446d50e18ea60ec487050eb8c5e43aa88bc42b0ca544561278358a22711f4259511188d6021a83cd0790ebd1f7646b87dca21f1eb4034482b913220aa886c6590d0d1e963d28800917322e434f510b8b8e16522bfc0d109c90f361e6857e910f239c443457f8dde1dba2bdc3c706dd0bae2bd80830afd0b9e175807d05cd44261e7876ca20f04f419b421184220b52882c489090a00ca32bc62f0cad440e23e90f287a70f4c3b548b58f4a22d434f48b78d3e0ad445b88dd101944063ab90ff8d3e236c47388b4a1fb217444e88068f431e84447488991ba222287dc48308fe00ca28cc519111143e61d186cb053d43de470885b9186216a839c5cb20e543d635b84f108ee02a424d50f38d9a42ca417c5210b4e162a409c0d104d60f2c168479f827a0cca3cdc17f0b35131e317882f10661e6c3cf880d115222e415d8657098e1a7a3d1c7a3102543c61f38326901f203c877c8d5115543b612d82b4a1d710ac32b50e981ea0bb2873c69f111a439646188b8a1c70f1c1b650e185ea0d7286fc25b05ea0d9286ec13d0aa9436e2c5849b110e239c42a50d982d20d6286bc7010df63fea408c8c31021435611186eb044d1eb645f87aca1a7100c22150d1808209040f08200865b0cb41a750cf81f2077205bc03d051e02da866c7c7219723643f650c9807e1c5c09150c788c2135c28b50c5a18a3cec11f8f48a18b08ec11e8f56a18700fc0b08086a157196423290aaa183196c35650bf83c207fa85ec3150e2e1c741268686a177014c203847d088142e6028826104c6089285ac24304820a7a7b8d0b51ee6114c7bf4f6f9ede11342258f709edf3dd42298f6ea16f42dc7bb844b1ee542de22884571edd42d622d84571ee142ce13286aca1631ba4857c47d0d590a6601e8299095a02ea855c051215542b60288245010d42ae1138031088942a60298465010d429e37e87011efd429618783510e2a0802851c295213942861ab8717069d427e84e80b90d9a0a7a84ec03d016d426e15e9096a13301441228227003e021a84bc051048608a284ac01100120004034842d0f4e212e46b884aa127143c04346918e9a20b441a87a50f42236c447858f0d221d5a848c3630e1e164213ec1ed072e09f2847c46f010d1a3e347875711b642363d2882d118a0d7434d87108d1f1a3c349871106ba422e46488d510611e76085812084fb16fc20880a90c5a18fc450879d1006216413e869d0939422603d857ca10f217434f87a11175421637884e882fb05e40be8032a1070d4c2cd848b08854206473882ca0ff06fc19b45198f3623a2289c51300fe146283ec13d039d41ee21c803284fb1b0c13e50798d4a0db283bc13d0aa141d6443852108221e944368530a0e71b243af5071890e1652837c8e920db2374417427d815209f2835c2f306b90d4e243859a86a30d4c0408350a0d31d4429085a90b15419e201845f0e2a1082472c8e711c9419637582210cc11a0e03d808105dd1a0634080850d05) (ReplayFast.packedGroup 6 0x153c09c907aa46f051491581050f7e1f5409451118086444291ac0d107b148ce291851f195d48c684588c0a45f1d443a78d06a45b036c06c8f42a4570244062450181ce037470444fb89f601842804869913221a2914c7a9113219da913c5230a3e32c2625c45f189548960ef81eea4470a340ff522186f20e2c1c689caa43f198c3a5521d84ca0dca90dc163024548666648c59170634a413e8aaaa42f03cc05f52158dd2087c33052138f8e1f4a908c6e30ecd483e40c8306a41b0cec178920b822e0c1a904c239221d465e3c087931a7d0e761ce9196a40f1e0460d51e58d764792902c2f306f20d7a901c07b05d948061e2826b06e947fe23c849ca3fb045c29b47e3910e1f8a8fdc221066d47e68fc8d40a3c71ddc8f151f98eee1e0468b51f787921dba8fac25b11b947ce238868aa3e3045c53851ef83da18ea8f6c69d06c91c26384876687a71bbc1e951eb8e462322168c26105a147a613086aca3cf14842c651e5882218fa8f1c78d1a31478612482eca39f0e240b791cea37f141c23e86e9237d477e1d7876ca3bb1cc43938d30a3b705bc44751d98d7e1d5a3c2c55d0a611dd6398873319bd1dc63ba87850ee234623bacd3f0eea34526cfc6e51b3d475e3d888daa3ab1eac3df51d3810a02042c251d185ea0d7a8e7c69106bd1c4640f8710a39b091411451cb8d421dba8e4c76f0d520db214bc2970d5946b628f91aca38f0dec12c8360a38b09941b651c38132427289fc481227d470628385c50c4d46fe21f84dea37b1b9c3b451bb907e219a8dcd1250c7146de08b81aaa36b1bac32e51b3882214c424c91b190b621c2417c5230aba20ba1cdc39b0ead46be209884900d146b62ae8548a35709ac16a482f882220ba880c477220146a62868628a34f05a42c251a589d613328d1c2530d114686127834ea33f152443b888aa1b709ac1b650918d764242417c5a721b620ba8cec5072337172c313519991d2222441751978d821d5a8cac12b0fa21e6284fc0810aea427c3a551478b42451a8c9c6ef0ed1464631c853110e622928c6c25b2319463e243910aa31b0e243ab911906c1456e430888ca28f11e42c5513f8b8a1652890c6a70ed144063a6825b0712440288bc52121bf11ec2c550db8a624296437888aa13f1c543425091882218e2841c6b90ead3db612d83649deb0944344485f90be21dc2a44d9f84ae22ca270c6a709c1312e201844491cf1bb43b4482f88f220ba263c6e5098d140e025850291bb1d4c89048d98ea2436a347c74d0d1d235e011913e91ab11e4848488f8ea6223a468c03d213d233e3979116919b092c85248cb80a6420a462c19b1b3d230e0cc915a91831d4c77a48bf808e312a45cc051228d229e3a78f6c865b056c196421184d2084244ec3bd21bd20be3a8882e86c31d4c1b046398c5a18e208cc0370231194e317865283e300e40f841f3807207ca0f7c03903dd105601d8414882700ec20944178076105a057c035015d02ae01a80aa815b00d405640b1806a02c2095c047025504a60238128825b011c0964127808e049a08ec0370239030e02280c2818f011406340c5808a0312065c0450195032602280c884170124105420d80920832104c0490411106601d841883eb00e40fa420f8092083a08dc037023510be025842e8863012c218442d809610b2219c04b08651956317865490af237442b47b191ce1ec2428c8e7114d20864738820908f22fc42347fd917e1ff23fac8bf0fe91ede45f87b68f8322fc3e0484f917e2142422c8d110891fee46887fa8fab23443ea47c991a21f2241fc8d1109d20a641f8828903f20fc40f4809907e20223f4c83f0fd121e644e887890e72274439485d913a21723f3c89d0fcd22ce46188b89143230c460481991aa2062437c8d510dd226e46a88a0907320e444d484990722122442c839110921ae41c886a90a720e44294899913222ca3ffc8990ffd1fde44c87f68033236400c484391b2210a3efc8d90fbd1e5e46b87969127235c44947f991ae1fe2388c8cf0e2122f646687109177232c38847b1918a1c4234fc8bd0d3d1ebe45d869e80d31ec403447a98f5e01a23d3c7a900d11e663d3806880331e6400c4837906e20fc478876686bb1d4c1ae43658ea60d921afc75306bd0d8e3a983628eaf1d343ab47678e9e1d9a2c7c7510b1d164e3a885928b171d442c5458d8ea216322c8c7510b2118ee316863a8c7b18b431e463f8c5a18fa13ec6c304f945fe029917ea1ab014486a40b781ea02da869c05321a543e613290f890271bc440950bf848242fa855c24721550a6607b8298a317025c851422380a2088a112c0510449089e028822684570144115444580a61112221c053088511060298440888f014c223422980a208a20ffc04103fd02f601e80bc817300f405c4121807e048208fc03f023d034e02680d28f3b00fc3ce413f809e04fa05dc03d017502fe01e80be824700fc09141fd808207f2100c0410401080e0208202883f010c20f441d80861072211c043084510860218420884b010c21251798e9a45e2833c04320cd462635087688f2f1e5c00c4503889a140a8c3c06902321f1c3d44a7da30e0b7416f8a7ca30f2c5416c8aa8a30b2c6416e8d3ca06f40dc7af86131ec140de30c8617206d460e7d18fb9063e3b328c0d1811e960fd479e518187ee)) (q (ReplayFast.packedGroup 6 0x8dc11f8fa31f1a4cb47eb50a1845a47cc7dc815b21420d3a895c025003a119c8955387882636fc9c2c491270703cc05c51f3847e3f5c116802d04663e8c11386591f9a00bc11b8f8d265a19147e583ff05f219340858e7900ce018c07f91f31fa214b408e87c5109610c49c0c53f1fa947ce11b8f8d047e3f5c11682331f464cb438b864323e54dfe0c18f3ca6f71d1c1aa537982161c749bd8fd70e2e0be473c822d26f21a2a850d37b1fae08b4850832f1f464dd41178f8ca143056c11690a0a6c74d8c70c537d81e642729bdc239047e3e341878fb8a6f3019c03180ff004e01fc232846f08e211ac7e68fcf1fa23f2c296811d0f96211c2738491092a4dde05c8dbea6eb00b41879254a6e7089c7d153718a5a10747e5536f8806117c20e524988d215f22f7c0dd098a17dc2c480c5249217ba9b6c0e3092a02b29b5c08b01594da6226842ca273051489c8128a6cf11a404353658112035c0625363858a3f229b0c61903ad4c4e080807d2626047417c930323014c4e3e287d126260c5c1ab9180a6bf025407580b8a6bb129c05c535b897e13647e683ff0a8e10b29acc24d21514d5e12983588b0711b43108582a64f04349935269809649a29aac01d004a021a9a9c44d098213f2929d13124a54d4603d934f80fe161228ac46d01f614529a6c8c71152195a9a5c00d01594d26257841ca68f012c1ff91aea68b143462153438dd2197a944c14b25114d0604c809b0d594cfe26280c4a67b039c06e8e0a8c8b11ac32252c784824b1a99dc4c301894c3e01b930ea67300dc0a78459261d4cde1ff8651085d4cd60448495015d4b7e075909c987b00f4079808689ab135426d86ac985f112c1ff842d0826210c42645b986f20ecc46045b3985e16cc61e85b50b7230b2617cc2f0b65286637692df0edd16b650c85ad266a17042de8a10a66b16b451685c3185916b62d885a90b5a283a999c44900fe2104273849101714cc62a28128a65f040c180811884ff020404186590d1109de13b869304fd4cb632190d0a65701fc03e842100620802994c02b01a54c9e0b1811ea11301fc8445325845e077c0f95323833643360eb90cd0235423e07e908ea64300ec22a910ea63f119c925531d8122030a98dc31102c1230e4618d73030e35ea98cc71b0e32080298bc29f054a03d405c5315809a01ac16a82ec997319a465c53138202049a988c32f044d4c3e88787cb02354c3606f80ab811602aa0abc1570216047a0fdc08103f6048a985c4ab0171494e3e392528047008c03580b8a613025406953078fae04a2982c8b310660d8a981c07d00f60d62980c083010a0d6297fca35195a05bc5f952fd82be048a65dccbb0cca330297dc10d02414be6334866f14b91ece3d981d6964f0d0459352f7a102205297ac02701714bce0a28128a5e3211c3eb52ef94ce199c52f52ed819a1392975c36323231a742c8511b8d7610448c848f58e620edc4168207223523ce47988f5010d465e3ca9196a5d3045c66552e794c229b43328a6882c3058409152e582d2021c127824b05414b8e25580f70a394b8631a8304a5bf070c27452dd84a60d3a342c08301021a1296dc891223a0d7a96cc77f1a394b5e07e851aa5ab1bb43b7510d88ca44323d6c7ad0ac54b4e0ae854d027d4b460ae854d259f118c2c0510d848e4432966c40308414b2e24384e4a5931fb43e38118a58f07840fe52c584de0db2565c4f909ea2b2a961c6cd05494b0607a80fd096d4afe027804d039d4af624085c50b314aee355859aa57303e48a152ada55a2772952c4112549233e31788cea4e749cc03f9142a55b1e2c95652b78f3605fc355837486e3025c1b852b58902166a959c17f06a54ac61128330a55f16a4956c9e113bf1c4c4ef89dca2b30d0c8ac52ab916a2002954c8b31175277e3c889dea353076c8d452a7a24a2232952c6390932229642e88a4a5470bc43d852a183c2088a889c50722254a7e3328638a53b0f5409f5259a4b2107294dc1310aa14a6618081eea52f10b43e1c8530f854a5606e80ad0f6a20fc261842c859b1bac16644bd8a5a040408e44b58d421a9c25b44b1897a1a8c25a44a38962128c35647f381ce1fcc27e529384de0dca93ac44b07fe046c93a8412a15f108420e86c5215d4a4601a80e30f314a3e06f8035008e04043d387c725154a3635286ab09714a2e0cb811aa513040c0c1811a83d707ac20b528790a61f6a273c52d07fe104a270c4e109cd4a1607e851ca50703dc28d52038102480a009c12700260822940c16503b949fe176824f24fb09443a5527b836e1db293cc6a10d4e12e293bc6cd23d149d642487cea4e7059c2c15271810a01f428d526f8cca1052936c0f905da02040ee526b81e6450a934c4510f55499e07e851b24cb021417652638dd6088432f44ad894212b43565261846e00e40238147221d497e12984710e921a2a92ec14f02021514095405f80ba017c39f8344a4b722b445d52598afa141c22052138236484c45f5257849a00b418992558c860802929c119001a02aa928c6590d09493e29d857ca49b043408f46458c8a1082925c4a5083949263e08896a48f025c05c52458b121f82921c7f70f99490604480c5015a44c43de523f80f6145a063c089018d1f86082817302521f543f0523d8c82108291dc099247303dc05c507b8aa2) (ReplayFast.packedGroup 6 0x3cf40ac830f00c603fc0138025003a0cf49878fcb01aa021c854846f1f9a3f3c93a80e309224dda2eec14d26ea3ee225ec02d005e012c02485dd1f9a3e8c09d84650cb21112206c02f21b207fc7668025003a103425e8fcf08de04be09780868bbb012c0248fcd27323e8a25ec1ff1d9a043c77d8e7901ce135c7e8815d08e212f226bc0e70306052c07f84d6881b39e40ff8ecd021e3bec0c1814b061e03fc03f807b01aa10347e784bd1fa2135e2968615219912f673c814b03fe3b343a1830f1cf200dc031802d25a216047e6853b00964dd47ea879924aa42f4260884b0c9a10ca206c0d500f601fc0878efb0306052c03180ff01e23864022930f0a5a14bc7e88fd30e86186c2c2430f83fe3b340178449232a3f3419e8fcb08aa114c7e88fcf02ba15349aa822f888214342be41ff9cf2018c07f8027003a00bc0928143045e3f34232833d1f960c3c22a84531fa23f3c7ea83551e7a12f4854816927561f643ff81ff1c32136422180d30c9a19641548fa32306083a0ffc14308aa3f4400e80ff08a63f3c7ea846506aa3cf425e90a927561f4c013802d081a36fc14c85dd09a6135c356828703fd177600e90a908ca00bc9d2440d8112103225ec4531f9e01840a180f101ee38646df8197011210343f687bd0fa6075c06285dd25e510360cb806122621f1c056840d25150d560b380fb26a90c3e1178fcd067a3f2c2328e790286011c01b8063004a00b425e93a700f603543cc87ab0fa21ed418793a91e7a30f407d80ed1b7e3f3c70c933504e607fe0fe871d03fd0c3e3a490a1062e0c3c1aa53a78286011c01b8063003a00bc85493ab0fae4e9c88753ab82ce3cf40b493a981fe049497981270a760c5c8559182a74f059c79e846501ce03647e78e1909b24e9622085710a3512f625e8fd0a74701ec61e80fb1b7e12547e7532d895a145a25ec643045e3f3419e8fcb08ca39e40a1812501fe00b410082f9097a1f143e893a3217a19648c1932ca74700b49d0c30f040108be73c802f232a08bc7e8936321b14e7e0718fcea6c7050c07f802d07fe14b497884bd05f208043198417065e2102978c0ff0f8a0cbe3e89330845f46541978e79005a11c419e8fcb109208bc10087170d15212618b8125004a007401680d5010e05a40b38fb923063cf418e822301b24d8a117c63307fe0c5c0a18047024a00dc031802d0f3201a44258849082a1244978939f044e08bc8c1539f88e2193433c84310a761602978c471062e049403d81691f72460c18e822704463f2432682c5085e386425f84c30a2e3f3a8cac44b067a3f2a197ce79028600dc1978fd1232a495e2a38fd4a32b4284238804700c603fc012801d02561f5c88780d5010e059c8c050a188e2011c03180ff02d24d549bc80d50a76465219ec02f0c890cbe016802f21b249743e987c702864bc425e863305f208020f5c143008e018c013846f08d63f3c7e59291266636fa031c02d045a019c1978ecd03d63ee411b823f1f1a3f5c850846508e211ac7e68fd11f96495c73c806305f20cf4100863325e1495e0f58fb9047e3f5c11b92571f194e762608fd4a14307ac7dc823f1fae08dc7c6822d005a428492a52f18a5a0ffc92e92f1082d497e0b38c3ca14307ac7dc823f1fae08b438b871d0d15233614384a3017108be3a4835680c70ffc0338063214212f429686330f96211c20b41eba73a39e446681eb05f208bc7e6832f1d9a00bc38e93191f96428492f8fd0a73b0c440f550a18a8a019c03184bd0a5a1f143e587cf1096211c44285630ace1cd4850539b8df633920f5c22f03d600b49cd874506a14e6e1168fd7046a3e8c86ac22721aa1972117c22f0e8a23329ccc659044d23360f5801d005a3f5c11c88cd1f194b2696481d6a72347cc766422f83d608bc1a851a384463e8a117c30f0e3a3e3411782391f4644347eb464782d20d5a0f5c6471f1a08bc11c8fa31fae07ac32c84650e8a468a0f5c6471f1a08e47eb87451f9a191c7c682391fae0c5c1978ecd00ce018c11680ff005e07ac0b4847126f214ec09587d7247a213c7e583ff08621934343871d26ad07ae7e681eb1fa14286033822d07fe10b421884130c9a13bc343846f1f9d07ae07f832f1d9a0c5c031854502561f4c42187c70c8e3e3411c8fd727224e647e583ff2142019c03184bd0a5a07aa9ccc02f272f11ac91e5395895e36fc9c9c18b26d54e463238f8d04723f5c1978ecd00c600bc17c871d062239e425e8fcb263311ac21050d98c8a3f2a850c1611cf1191e18b832f1d9a018c11680ff005a42847eb830f04021c5498c86330c923f2c323853b025643643ed88850a76019c0318fd127263f4c294915f8e72159a323d0a1005a08b418782010c923f2c31987151fae08d47d18317065e3b34033806301fe43647e893911f9a4cb4016822d040219247e586332632191c0fe8067005e1f4c42193931fa614a420c8493092e3f3c6df8461050e11148af8440a7271f6c44287d310860cbc766806700c64c6c73c852d083212442ea85f31faa150c2b1539187fe151409587d31086105c296931b1cf14e3e0eb938d8c023f529c5c18b1b7e03cc9c4c4af0171428618790a0a6f305a43a484710b014cb609591f38a863f52850c22d005a4952197c22d214247cc7dc832f1f4608d41178fd726ea3e328f9d3790466))) (q (q (ReplayFast.packedGroup 6 0x9400e8463187a021c6df80d501da4a4470c87bb01124cfc7ea420b82ce009400e820b1f9a118c2a6808703b615f2105c0a71fae0d547e780651cf207fe0878efb006e018c9ce81b91c32037493487bf245501960538fd71cf200b40a080650296050c0a7814d1e7a3b347e88fb9021e3bec0ff8dbf0316022c20f8fcb09fe3f341ff820b1f9e0d56236835489ff118c2a684bd8e8e160220fc02f08d21d1c21085810e3a04ec9bd420b892a4db43da8845082a18cc31a93a11f1907fe73c81431d9a05347dc814f1fa2052c79e805d00ca05040538fd7004e00940168c3d08c611a42368fcd1f963f3c9ce938503fe212c43286fb09fd07fe1ff9337085e3e8c3269310814f39e4012841f014e052c0a78f3d21723f42053c41f097a029c73c803700c6009400e81ff04163f4423890b91e7a1824043858101aa03ac07b853b1c323f3c32088bf1d9a043c2a68efb1f9a024422691d5267519063e887eb03ae17cc2c24609804a42e4273c1692301082e0ff841f097a029c73c806301fe0074017874502361f143e587f9108e19043de84910c123f2c22a932109ce10642098fcd0c66005c23290a9221a1a1c7d1864d041608341548b531e7a03640738e191f9e13649844b5382b205948c147bd9cf2029c25e841f005e1d1497a864180c603fc06a80f726723f3a304c0ff005e1d1408d87cf110a12f40318025095e129c7e98fcf2672116430480d501ce158c8888f3d02b24e420ffc41f1cf200bc0ff86411fa21d16296852b1f963f4c23593488c83009432041ff883e00940ff8fd10c8342e43a4918083ff39e40ff8f8d014e03fc08d87cf110a1cd40178640883f029c0ff8f8d1cf203fc0178dbf0f7a42f47e8814f02361f3c442841f0e6a190638b87450e2a1c4c7dc931906023f2c5a9878d2195107e73c80a7097a36fc3de90bd1fa2053c91c80ff02361f2c03191950c824d547e8814f01be038c06b8f3d1f9e107c70c523980c603fc224846f273e4c3a8cac0ff029e046c3e584bd00c60354320d3211f96190434550bd897a018c07f8025003a00bc2388743247a3f2c85e8ecd0286046c3e287d1232a021c2c080d50a764c3c2298fcf06aa4bcc79e51958286018c0b393ab1e7a3f34225928ea17b11c425e806301fe009400e815d010e035485e930f08964b447e650bd821e3bec045801d08e200940ae808700ca052c0a68f3d1f720d549d180ed26f23f3c70c853b0a9a3f341ff9294883f056485e841f1f9942f69788ecc883f00bc26c929b0881103e24884490c66103c20f8fca8f7b39e401787bd1fa214b49cb8fca897b011c25e8ecc8f7b029c0ff8f8d1cf200bc23887bd1fa614bc86c47bd88e200bc3de8ecd02ba1d0c2c281eb25a217cc30d8f3d1f9a3f547e7814b247a13042268fcb092a1fca3dec47100c603fc016812502861ef439a87491f720c0408c87cb0f9a20ac1a283171092460c8c0939924c20d547e6844d1f9d1ef60a18471006e03fc0f58f3d01be1ef408c82f906023ee4850c16926ad1ef6023847100c603fc01787c50f961f4488787bd27563f34225844d1f96492c7e747bd83d63cf43de858083d718740b38584814f07fc73c80a7214242f46df818b034a3bec7e9810f1d9a07ac8ca8fd10c3a059c3a18584a32b07ac017852d21b348f47e550bd804e009407980b921723f44296852b1f9612bc7e950b988e2497a850c113006e018c07f8027005e3cf40c1819703363bec6df8fd3021e1034766804703d607d47e893491f960c3c7e78453221e1f5c979853b26f24602187c0f7095648ec46841f58a5a4dc42578fca814f07fc7c68e79004e0c3c19e8ecd014e3cf40c1819703363bec6df8fd303ea3f4420690a108b211547e78fcb094a48e2850c143008e00dc03180ff221e1f2c44087d7023a049c17c8301062e3ee49c6856b0bbb1cd41a8440d81aa039c92384ab1f9d07d679e8143006e018c013802f0e864d247e5840d1f9a177405c807b03e91ef629d92f28bbb112c24884ab268e039c7e7440d8e86050c07f81f5275605a43e98fb90f8e0c0408e41f582864c4c9aa40a79cf20c3c19e8ecd03fe3e342068dbf034a3f4c053935503ea3f443a187bc83eb03ec7e780d50286011c01b806301fe116488787cb1102047417c83011f72184c2b587352605029e73c81ff061e0cf4766840d1b7e06947e98143008e3e3401b806301fe00b403d816702ca3f447dc8301023a1f2c3e687f51056029c0fa92250c663e8c9788fcd2732443418b87350689029e03180a7221e4c8422c8fcb1f9e0a9e252861f0a390a7614e86a5054d10360a18f8d00c603fc0138025005a30f4079909d02ce059446882731fa23ee41308301023a1f143e587d10fea48947d1822321720c5c32c925d1f990cf6012810f1df6060c0c58f3d1b7e056461e430f80fe1124232846f08e211ac7e68fcf1fa23f2c0a781eb1d9a043c187937f1df507ae2388fd1029e11947e6844901fe0cbc0f5430f806e018c013810f1df6062c6df81b90172386424890bc83ff39e401b8063004e00940ff8ecd021e3bec187840d1e7a05642ee90a1067a062c0c78dbf1fa630f407981b9017212ac9c584651c3212447e78fcb1f9a42f606e9346a143056401786451f9614b42978fd11fa61d0c23887bd8c3a161219ece7903fe3b342ee84bd081a) (ReplayFast.packedGroup 6 0x1cfc9c6856a89cf08bc0878efb01923f4473c802f09ce3cf426b80d91f9e386423084d90881139e11780d502b24d54206c4611f9e037418dc1b91c3108be0538fd701923f440328e7901fe3b34117831b1f9614b48f9845d0e72182218dc22f1d9a029c7eb80c91fa2019473c80ff23e6103479e921308ba149c8f9804709ce0c6a293d1f3008e00dc03180ff08ce3f3c07386150f32443c3e887cb110204ac08c856906760be439a93011f71139e2958fd308ba00dc031802f26e207d424884a51b7e3f3c06f8615252249a4887884b0f6a219c44080ad0a0a15a4008866908610c6e2958fd308ba47cc023803700c603fc0178fcd08be4dbc0fa84a51b7e3f3c06f831b0c2a4a448878fb90fa21f2c440812b023215a418b82f90bb9103611780a71fae03247e8845d00ca39e407f8027004a139c7e6845f081a36fc0799389187a3f4c0b2852b1f721cfc304440d89ce3f3422f822f1d9a011c0538fd701923f4422e80651cf200dc03180ff005e0c6c7dc816526aa035407687a7261e3864898840c86373f3422f845d006e018c07f802f1aae355439f86090a4e4dc42108633063614ac7e78321894a3f4a18dc04701c64a443d487d1113204ac33a867706360c7c19086d32699182608d91410acd139e1178ecd008e029c7eb80c91fa211740328e7900c603fc013802f0c12139c92e87d30fa21f1c08d852b1fa64e246df92911f9e119c252937089cf39e40538fd700ca03247e88ecd008e08bc304845d006e018c01683171092139c6df887d1c32432c7e784c301ba10cc4298068a197009c9ae487d9d9a21f47d18323217b06f47e4487d862e029c213802d21a9139e01680a71fae0c5c76680c91fa2019473c887d0446139c07180d71f9e386489582c502ca2d4e7e4831d863a3ee2273c04708ba00dc03184e70f3121f618b822f1d9a011c0538fd701923f4422e80651cf200dc03180ff23062d4c895834f1f9e0be407191869093193432893728c13117401b806301fe00bc03f80d501e603b4934930f1b7e38643da840da6e20224153c491015908be7668047014e3f5c0648fd108ba019473c803700c603fc016822f1f9a15142068f3d0c123f2c15380d501e603b407d92690f3236fc70c8fcf0f7e212c3e884c3018e10cc09582a90ca20c5c8d1460981923f442a280a71fae11740328e790a5a0ffc9b18f8d0c6a105c421887d22bd0a9e73c80270c123f3c233935d1b7e06941538fd28c13029c7eb80c91fa2019473c804708ba018c01386090a563f4c9c48dbf09ce4a42239c7390ad110367eb8fd108ba009c0cb819b217210346df8fd308e601fc9c4422f9d9a029c7eb80c91fa211740328e79045e118422f8fcf1f9614b48f986088833106417c86330c6a08047c646099faa17f42b1887b09cf1f4445f422f81921544117440d806e018c013802f0306065c0cd90b91df636fc7e98fcf081a07d430a87ac845f3b34117802f0882011c0538fd701923f4422e80651cf200dc0318027004a00743eb87db221e221406a80871faa150c2738fcf2172136479e8e1902ca035c7dc8dbf0e7e02e42b384ab0a563f4a273c45d01ce17f479e856902ca1cfc7dc422f9d9a03247e88065041703fc0fed1f30251032603280a71fae39e401b806301fe00b4017820b1e7a07f47e68463045e3f3c073845b09ce0cf476680470f321eec3e88129024e14ec18b8441088a12fc374865f04460aa406480d11c31139e0538fd7045e3f3c22d820b1e7a039c0fe8fcd08c6019473c803700c600bc2738441097e1824766810f02ba3bec9aa80cd0f7b386402291d52455182601b80631faa107e073841e89cf039c2a68ecd1faa107e3028047058f443c3f881d6845f07f47e6846304163cf40538027004a0074017822f01e21364043844301a605a43758fb90cbe0b141ee8fc8845f39e41058f3d03fa3f342318065004a007470c822f09ce021a14cc41d0922129c9208dbe845f036401390b908c603fc017822f0be6186c28890cd1fa610742978fca845f08bc76680f71b7e022406c802f004e42e423180ff053212fc220853b25e61f4c89880ad0922144a14cc0c50f7e1f54844853b117d08be03d8463005e153411741fd80ca029c7eb8e79006e018c20f8fcf08da07f4766810f02ba3bec9aa80d501e249a470c82878f7e48ac2658fd483fb009c73c820b1e7a107c7e790b908da01940538fd700c603fc012801d005a182406a80df109203640438dbf024e38640b487d90fa63ee43ff87c702320be41808f8d053207f414384d526120aa485e82c70f7942f6236932c8c13082c79e841f1f9e009c73c90b9014e3f5c228804b00ca00dc03180ff0f321f4430450b9832e066c6df8fd3212b03dc98546098c12049a3decfa30ca2083a20fc063014e3f5c0328e79006e082c79e80e724d21fbc20f8ecd021e3bec0c19360883f012c0538fd708a239e401b806500c6082c79e80e70f321f4420f4609862e012c03180a71fae11440328e79006e443c3e580ff02320be419d91711f71107e92b88be84173f5420f8fcd04163b340538fd706aa3f3c22d816700ca39e42a384c10c1211a47e583ff085a214c3ed88be8c1313042a3804700c6009400e8c3d010e36fc06a80ed2522425470c87bb2675107e1058ecd008e029c7eb83551f9e116c0b3806500c6)) (q (ReplayFast.packedGroup 6 0x3b340058f3d028a011c03187ef0fe21eac99084491fa2058c9aa4065800e3f3c004810b1d9a002c79e8145021a3bec013802f263e119c0328fd31fa20624306841d26ba12446df80df054d001e0058f3d0012042c766810d1df6018c07f8027005e039c06480a71b7e07f401d8fcb000e03ac0328fd10c2a05648f9913882b306249c48fd280cb009400e816326cd001e0fe800702be3f5c01780090192002c79e80e702163b340a2810d1df603fc0168e1902b23f340b884c30f7e20fc3ea842f00ca049a0acc1fd00763f2c017845f083a07f401d8fcb08be03fc0318009021a3bec0858ecd00163cf401780c9014e36fc0738145092212bc7e981890c1e1fcc0ac913883fb00bc00480c900163cf4073810b1d9a05140868efb008e018c07f802d0f321eec3e8812702520c5c29d83111f9a07f470c922b263a12fc15484410446020c8c190c906ad07f6004810b1d9a002c79e8145008e00bc06480e700c61e641888fcd01fe043477d80a71b7e009400e80eb03fa3f440b1831388c6021a0fec0ff00c600240858ecd00163cf401780c9028a011c07387990fa207f2188c00902163b3407f800b1e7a05143e89257025105c6048933a82bf00bc00480c900163cf4073810b1d9a0514023806301fe05c43cc87d102be04a47e6853b26623f440b184710e8616020b8c02f007600e47e586451f19057e23280ff00c600240868efb02163b340058f3d005e03240538dbf01ce0514012802d0f761f440938129062e14ec9cc8441230612fc861922b01d63862064c4490621029e0c2808b006a039c0a280470f32443c3d3841f0fa21f743f89131024e04a40b9817103ae4c34056852322a6447c8a3400b80120094017815f00163f3c0539355187a36fc064831188b6114c117d0d91fad03260768e1901aa03220add22b0252056625f853b0881032601a810b1d9a011c0868efb00c63f54262922b0f7e1eac0a3931b1f71029e06480a71fa211c47eb81590e763ee20acc009025f0c4497e40c980fe00240af81dd014e3f442318fcd08e23f5c03f800b1f9e00240858ecd004a0074621856d1faa151c9cd40a78892002c7e7800902163b340538fcd08ca3f5c8f980c8825714a47e940c982163b340a480ff02521f6c4428fd50bfa11ca053c00902163b340a4800b1f9e03fc19780a71f9611ac7eb810b1d9a151421381490aae112403f8047021a3bec031802710ca21ec9488dbf01724e247ea85530b2e124420d8fd3098217f42c484fb0ad219bc66740a787fe042c7668545029203fc7ea84c126624a1c9b4400b8012057c0858ecd004a00741aa80fb22563f440438fcb0292112423784611fae3f342a283ff014e2104005852922ae3f4a053c00902163b3407f802d10961f44218812b00cb0c5c424400b801200b420b86330c6a3e3418982008013018c07f8027004a007473c8037014e3f5c03280c91fa21174117810f1df6056c097815900123f3c07d912b010e3f2c230852d1f9a012c9a3930f0922062c9bb4009845e04bc0ac80c91fa239e4004852d1f96002c02580451f9a386422f80ed26a9002e0138e79045e043c77d812f01923f44004852d1f9614ac7e9938b02b6029c7eb845d00ca00dc031802f0f4e44c4005807f01e64dc46df831b89224daa005ce79004e08bc0878efb025e03247e880090a5a3f2c2958fd300ca029c7eb845d00c6056c01b87990f760564012801d010e4e2422f8dbf1f9a022c99d831a801304bc0ad822f021e3bec0538fd701923f4422e80651cf200dc03180ff004e00b4004833d0316063c03f8dbf1fa64e0c0dc9389092238647e58045221e1e9c3e5884308320472004c22f025e05640ad80a71fae03247e8845d00ca39e403180ff004e009400e930f0236012c022800900161f2c7e68e190f6e211c076808708be3f2c9b69386825f056c117810f1df6029c7eb80c91fa2019473c8f3d025e3f3c20684d71f95103630a810f1df6060c07f90cd0c2a00dc031840d08be3f349ce86fb0a0510362958fd30c2a043c77d8183005e4dc40fa84911b7e0a9e04581318f6602b2097ce79045e043c77d8f3d0306056c0538fd701923f4422e8065006e018c07f802f025e36fc045840d08ce04c43d3930f22620a9c9b84131804a0074017804b008a3f3470c84d901e211040988086881b056c0538fd701923f4422e80651cf2018c07f8fcb0a5a23f4987412f9cf208bc0878efb1e7a060c0ad80a71fae03247e8845d00ca018c07f8025003a03dc2068fcb0a5a4c3c0258fcd08c204ba206c0f72195056e11780c91fa239e4017815b0a5a14ac7e58fd3081a3cf407380df1f9e36fc23381f4881b0354013815922564e24273415b881a3f3406a822f014e3f5c0648fd108ba019473c80ff004a007433a8087067a056c7dc873f2702182233ac22f0cea17767e780e701ba177233ac40d1f9a08bc0538fd701923f4422e8e79004e00b42338fcb07fe19d46df9333109621f42188137109121f60648fd1081a219e9c08fcc8ceb037c06b85dd86363cf2206c22f01923f4473c802f0a4e04e420645278a5a14ac7e58fd308be4dbc0fa84a509cf4e7c6df440d845e043c77d80651cf203fc273811b25120cf42068f3c89cf035411780a71fae03247e8845d00ca009400e87cf110a139c7e5845f010e056c0ac8fb91e7a) (ReplayFast.packedGroup 6 0x7f6004853b000e021404080251fa216040928717024604420b9c0090a76001c042802f048a094c0ac8163a4ae3f320acc44126861112012d1f30011002e04480248013001c07f80091e7a058c7e8814900163ee41298fd708ba04a43ed888508e6020403e85f303b9002e0b18fd1029203fc09481631fa2052400581731cf204340ac8efa82e71f6c44287d30f8e001c07f81fb023a0c047c6824d1fae117439f856682b33f543ed8839110a1f4c3ef81631fa2052400580091e7a001c040807d02b238640ee85f30c3e3f4c2c485ed0eca42f20accfd5000e01f407f8027012205642f9861f1fa6162439e81730aca064c2948dbf26ba3f2a0fdc007010a00bc296852b26e20c847e541f1a61636fa0b1c0091e7a002c3108159800e04be040807d03b9009606b80ac80173f3c00581431cf2051c7dc8009025e3cf2005c047000e01f403180ff004e00bc0058e790192009409487d70fa2443c94880391b7e42740fd8f8c804b00bc0058e790192043477d800700fa018c07f802701c603746df8e19213a4d7c7ea82730d9a124409487d90fa61f6c3fb8843107200947d18241048e42d47c68fd704c2034c25f81631fa64e247e58635082a04ae00b81f0804b03fc06e8e1901c636fc0058e7900123cf409487db10721f5c42787d90fee1ffc0de8fc9000e01f4013909d04e63f540868efb0102018c1918025097e058c7e993891f9601947e684dd119a3e3491282f9024501961ff9368804b001c03e8027213a0214031802f26120aa4130820f11a21934126844302b1002e0048f3d000e01f4042806301fe00bc032802501c603746df8e19261206d40de82a902523bec7ea8fc90fb21f4c3eb87ff10561f1c427800b1f460c8c10782090c9a005c2218fcd014f13049b4400b800e04ac10b800a804b019402388bf0fae00dc0318025221e3f2c0038085005e116c2268fd71f9a110c33d931880cb00dc023800700c600bc05387f500ca00948878fcb08b63f5c123824d04a63e8c7c68fb903be0c040f98633263101960048f3d01ba386403281b51df5019606e8e1901c636fc03080a70fea213c25f80091e7a001c03e80ff004e04a43ec87d30fb620ac3e38839037a3f547e481631fa64e247e580651f46091418e812a80cb001c03e8027213a09cc25f80651f1a09344668fd709ba4cdc7e64065800e01f4031802703be056c0f88fb90c6a01920b1c5f70b1217aa0afc00700fa009c0c7909d119a3f4a0adc301244a09cc84e412b800e021403182450482091c7dc8f8d1fae0c04997834500be063c39a8fd103d63f4a053c7d7117d01961298fd680170c5c040807d010a42641628b528013011c03180ff005e05140048efb021a39e401b800b1f9e039c064910f0fae4bca005c0091df6043473c814501fe009c85c92f30fa61f443e387eb023601940538fcb00163f52053c0070a5a14bc7e88fd30c3649c2032c145004e42e43e887eb0fae213c01b8047000e02040428063005e12fc0328e1901b20a648878fcb08aa115c7e88fd70e861902032c14509b23f547e6800b1f96112c0ad400b800e0214017841d094e12946df8fd301be17ec0eb4009828a011c07f816d25e61f5c42780091c32002c0328fcf025601840af84bf09b2056c7ea8fcd1f9610b40538011248a3f4a0afc0df1b7e0744092800700fa009c06981c905920b0c25680b882b74d6c7ea41599f9a19447eb412b80ca3f3c023814501fe4bcc3eb800b001238640038063227217cc0958fcb0076443c2258fcd09b249c2095c0a71fa617ec7ea40a7800e0214017924a80cb011c0a280ff25e61f5c00587d32262001c0428063005e039c89c860f1fa600947e593491b7e0c6c20e40258076114c887400b800e01f40318027005e06140c48dbf1fa6056405c8fcb095600ec7e780e70015002607f92f30fae0514023800700fa018c013802f01b200240c281891b7e3f4c0ac80b91f9612ac01d8fcf00170324887400981fe056c7ea400780c603fc0178009021a042c77d8ecd008e002c79e8145000e3f3c0538e1901b202440328fd102be03dc6df8035030a00947e6925725e61f8489c87d30fae44c488780ad089616847e5931f1fa500960058f3d0012043477d80071f9e01947e8815f01ee36fc0c281630256029c70c810b1d9a03fc012801d005e3f540ad853b0b0211049a2857c82b7024406c8145246e1f842ec913880cb04ac0058f3d014e386406c80071f9e00240858ecd028a043477d804700c603fc01780651f9a07f47e9931f1f9600ec22a93210f321f5c3dd815a841712fc22041fd81b2051407f802f031218340eb91390fd614ec3dd8441097e48aa032c00b1e7a029c70c80d9000e3f3c004810b1d9a0514023806301fe4cc422787d7221e4c8401a8fcb1b7e03dc032412b80163cf40538e1901b2001c7e7800902163b340a2804700c603fc230846d08ce3f347e88fcb26624c843eb40a7800e3f3c00480f100ca3f2c0af8fd1014e36fc0fe87d31086082c7e683ff26be115424884ab0256104a105c0f1004e00bc23084d926be110c98484a10dd649dc84e41fd8012001c7e780f102be3f440858ecd00163cf40a2820a814f00240038fcf02be3f440858ecd00163cf40a2810d1df6037c0c280a7271d057e012801d02c611b404340a780ca3f2c01d80090216)))) (q (q (q (ReplayFast.packedGroup 6 0x3f417741f3802e291451685b5149907c607d914282e70944847416385e616e497b830682bf0bd4195912906b9056e23b849882b30e6c17891d6823b0b4c35482ca8237350c69d8bd7163a34bc086c67924c5042e240859480ab015425940ff8d624a7a065c0f30193025c84e4017802e167c2d285a3146d02ee5228ca50b8233d2031c0b304ce028a02ac6cd213a12c2012c1ed1f1900660db8598802f005c52c85a9145d005e2d885ab196d00262708c4b26de42ec37484e4800f001c042808100123b340878efb002e14ec00c8fd10b021d0c7eb8055004a018c7ea86210c3a3f3c7e985970df61624655402580323f44003802500fa450c8c04055804a0152031d181004b005c29d8007010a020400c802480ab001c04080170a76021400c8fd10afa16040048ecd021639e4017871508423f2c2978fd30c3a460200cc0170a7604340048ecd021639e401b810f1df6001c0428063005e015400c81fb26e214ac2ac8fcf09223f4c0fa8dbf01c64e4c3da87b90f5621ac02584fd04163f3202ac44f01763f3200cc01710ce005c29d810d00123b340858e79006e043c77d8007010a018c0178441097e006402a87bc80bf1eac3df80c480ab00640178007010a005c29d8441021a0024766810b1cf2018c07f84d91f9e3f542fe805502364c3c3e78049110a3e8c2b58245048e3ee439f8fd680ab0024766810b1cf2043c77d818303723cf200cc0091d9a17740178007010a005c29d84411faa14f42a084d91c32006402a824102b1015600b802f00123b347ea85410a7a00647eb80d91e7a043c77d8091000e021429d8441097e04340858e7901fe3e3402a82451f720c040dd811d1f921f143e687bb1056032c1db805e80ab001c042802f002e14ec0ac4019805e0024766810f1df6024402a8007010a005c29d84450c9a110425f810d021639e401b806301fe355c6aa8247049a094c7d18f8d1f72077c180811d02c61f143e58fcb0f761fe43cb87f501960834200932505620ab418c86372551005e08680091d9a042c73c800701fe005c7e680bb01923f5c126825300323e347dc8fd10602056c08e87cf110a1cf42b3415b800e03247eb82471f46012400b8fcd00323f4405d810d00123b340858e79006e043c77d808500c600bc293874526e21e9c6df849122624e4a064c0171f9a02ec08680091d9a042c73c8037021e3bec003808500c603fc01780c91fa2056c7e5815f02e6092c1208fb91f461cfc02486090a4e4dc429587a709223f4c898939482e7056c7e5815f01923f4400b8fcd017604340048ecd021639e401b810f1df6001c0428063005e3e340b9852726e214ac2488fd3095e36fc9c987b50f921eac99780491f7209147d1417382b63f2c0af80c91fa2005c7e680bb021a0024766810b1cf2001c04280ff005e046c3e788850ac63f542fe85f51f9e492c7e9415f80123b340858e79021e3bec003807d004e063c0c58fd3271236fa0adc0091d9a04e40648fd100123b340858e790a5a198c00b8fcd000e0214017815b02b203247e880091d9a042c73c8007048a09047dc8f8d062a1cfc1808b5a82b700bc0038085002e3f3422084450dd203247e88663017604340048ecd021639e407f87350c12197c0af8717048a3e345a583011f71032633180171f9a0024766810b1cf2001c0408085005e13fc2a68fb90b02110422286e90cbe419c38a871704823f2c7c6863506022d5a05dc0091d9a001c0408085005e03247e780bb1fae117422b8fd11f96153492c40bb805e002476680c91f9e0184086810b1cf2043c77d800700fa018c07f8027048e09341298fa31f1a3ee418080191fa207ec08e87cb0f6e1fd4912932504e6103c9c984551b7e3f2c25380ba80330024766874325a1005e0038085005e005c2258451045d005e08680091d9a042c73c810f1df6001c01380191f4609041238fd7002e060c0c7818b1e7a3f4c6df830f03fe3f3a00bc0091d9a042c73c800700323e8c1228fb904823e34180810d021e3bec0428063005e4cbc3e287cb10961fd47ea815b085a005c1ff81f31f9618cc210415b8096132c0ad8e1882bf0024766810b1cf2043c77d818b02be36fa00cc0191c32012c0adc10d00123b340858e79006e043c77d800701020214031813903723f5479e818302b605cc88787f103ae17cc300857d1fa105ce79e800700fa009c07380df03e23f3a0adc0091d9a043c77d810b1cf23cf40c18fd51fa6165c2c48a3a80330024766810f1df602440ad80d91e7a06ec7ea8fc909960abc00c80cb002e4a5a0adc0091d9a043c77d804b021a042c73c803700c61eac1434019809604340048ecd021639e401b810f1df6001c03e8063004e0064219842d0ca20ffc7eb8fcb049a094c7c68fb902c6443c3d487cb0fee4cbc0ad818b1b7d058e003807d004e037406b816280330024766810f1df60244025810d021639e401b800700fa018c07f8027109a212c00c879907fe037406b8fcb02c73f3c9ae8dbe821b0024766810b1cf2001c0408085029e05347e88fb90e8e04e42c04025897a3f42004c0090a76001c0428081004a3f442c08743001214ec0128fd102e63f5c0b18007005e02140ac824103fa3e340038085005e11147dc80810b02043473c831520ce1c543898301237a3f2c31a8b770eee2dd20b1c1630011) (ReplayFast.packedGroup 6 0x1e1c3c88d1693cf0de41be89e6a2b345641ba51e9879e05fc4074d65a28e231a233c46708490b261d1826505920d448f44cb986fa16ac0b7852105e632e46b251e99d12478e97d8372a3af0e8c8e24b758ea61c9c1d882f516ea3f2a8eac1a31b21473e1ea879e994b450c0b3934e822b045404542c984ca0b2214cc29908e232928e3c7272545469e36591e8a10f11a4212415ba10e056a593c343164d468e98091a6949b147c52650bb830642ea8cac1e10541126642d8498a30f18bc36e847b116504ee09d8110a30718bc8f5517184ae0b6413d5169821a34a2287c4b90a1e12ea869c2f521a545961e392b6a2bf05fc95e515984ca0eb245cc8b906c5455e374865ca2a71d3428f8b4aa28f1a6c386835ca1a7147c86951418ade1542834c5e320d144e67b58fc2a25718d420a51298b5217045275113831636c2888c41102b544360bf859e8f73141c3dc45a187961682885c30d0751440635f86e52201436637288b2a1ab0cec90550d38e661a3a866c16f11f9432e3319262a18701440298660a17f1aac15047fd84121ff43eb50bd884e195a47ec52111f9404e12b827a9ed7404c7ed41318d8e192a045c08b01be061409843db87b60fcc7b550bb8206052c96450b9806e00ec29b50b58d8a192a84fc2df1fa52d2e3178b4a87bb0f740d54b5382de341c0b692bc8fbf17d41a88b531d2605b497e812302421f7c03d92f4a133121c2cc509389e2056a847c4870afd40660b7900ca02f0f448fd501387ba3d12806c3b304b60d826b2c3431ac93f461be825904f60df405491c707c206b27e5c3b123a13bf62088d2e914b229477e4fa386fa0ecc12d8f089f1b14c443988bc91471b0c1bc81ed08224564451863e9e1305bc6678f03a23e0d8277ec5a723fd3b5e2b8816a9d1b04f40e447858a3e1e1265cccb91029370637884870d593596179920a800f001c0c181971df636fc6b1c0970301355e1108330999f05bc3f04cb9910e42049754cab87ce0fcc7b34ca581021a2a3f1c7e10fc606ba158c2b10fc12e260c18f0896eb219c5abc8310b221a644644b539e124bec7494b4b8e5e232253fc6e70cbd29362ae853290cf1d4c44588911192447434d836490cb11a420e47e18b4e1f822fec86710ca17f24eac5210b5623f623d859083f3098c0fc482b88fa20aa46cc47b11b92356020803d0539233e1be837b13a9143e2878420919b141c45fc47d097122e638688b2913b169c3de47f38c5e1fca13dc0a90d8609ea442c4770939220673d8efd0316370243ecea11bba065c7b1486b834606947b148678bfa14ac297900c90cb3a342948e9090930634772484784ca0e7c1b94841873e471241cc47b0b2520ae28384e490474aec1b9480f86ea1aa43b747f99e06062c6e447f59fba162477e47f3840e099a3dec4110f7a1f8629087ce8fbf3c247a981851ba51f6e0cc819d1b111f3e23c85908f9b4d0405c47cb833206746bc47c9a62e025c15247c58a5e3a5a33dc38d0cf518e62d386388f7b4a9c31f47b988fa15fa3dbc0f5017d1ece35086a70965101620284228f2f11a421047458d92444a31cc6b10cde148420884790c724a9c2c8467b822e3a22328c391071a2a12306c60d0ca2066c33d473f8cf2197a1e2c3c521b519ee328818f1dc519d68b291690336067c6be46519c86062472b460d9e8a3a0c0c18f028b6b18342da8aaa8c8b3a4c784818b1ba517d62fa8b8506762f5221ec053087a00ca012c38b0049190612282248c6f03dc06446338cca34ea30ace2309963fba306c2df05b22c5a304cd651ac61ec2300d0191dae151c80945fda02e3a4c296900e8bef16fc2d58c448beb0d0c1a08b2e8bdf013c02681cc8bdb16ac74945eba3e22e0a2eecd07192e178c67645b585ba29fa2d1c7510a42231a2d0c0d10395167e1e383748b1f1c843958c9e8aff1bc42bf458384d60f2c1ba456b88f21a7c459911d111a23522b3c0970179159612d82f5040e158e19382b51022209a2acc559076a0ec45d6455997ee0ee45c44541819a138229ec2690436079a293c21f03cd122e245859483f307e40f34515827a10fc2aa45038a22424a25ec207101e12f2280c753260913fe5f88a3302de32aa27dc38b05b2139e12b917c8883119422044dd8ebe1a8c88544d78e9e1b8c12d83c1116620cc44683650e1e16421b8c2db04ae4aac13d4099817a02641b844bd8cca20b2256c66f197107fe0a581fe88e701bc98a446b88f2236222fc1052271024604885ee88bb16c48e744558106427a085c5c90215113e0a6932e82e303740b8444981ae490211bc2372531107e2d592ae88371e2c8f1428781ea0a1a20cc1670b05018e2418062882711a49a4440f8c421452206c1852619100636e88ce873b0e8c90e40c781ae031a1aac5c107390d161249222867b0374916432f81d21402195c143117d0c8e12188b886431d4c44e431d812a4b7a18dc24125410c6622f92cc862303ac984430f88be434a169c041217d0b2e37880d105a90b261e4836c858b065c74442c38bce163a158d11f06c50a9e28c8766853311c42c2428784920a341774267918e208c193425381ee02fa126c46d0b01058e1bc8162845f011c0a487aa841f021403f82ee841b1a8c272420b81ea03220ffc52f264507f607b84ab248d07c631081f083f71a84354829e83eb)) (q (ReplayFast.packedGroup 6 0x4bf4091812125f6471c8008f4b010601ec0138f070a4a061421280b91ba105060a08793059241cc50d4141862e1cd41a887f302822cec839930482830d041c682f1022e400c6af8e891aba482c90d92fd0246048497d881520023d2c03d8141004e3c1c8e385610116149497093891ff91fce2db82c920e61fca975c0bd0ace09c41b952e19b9e061c6d350df8a46178c86f52d182da160a930c08303b947be0548dcea2331dec65c9118a3071e4c91b5171872245c2895c457225521ae0cb886a919f0dfc467516b8e5649828aac6bd23dd44663c88cc8a14b01f4345500f8d7a47bc0f6915499731e1c19f4c4da2324742433d16b1f0a39940d28db2867f4c14433833f11a646e48de872706820ec43c8837d1a6627645bad1931629276617a90a5203d234e2e3925c867f219c19f877b25be1fcc4f487930b7e0b242e387190916108c4ec84110e361cd418b834106a2403a433c78710ce4b444338c4d06821e4494c919311a5219e290872705ea1d4c65c85a710ce2dd48c1871923731e4453751838f22297a65ccb75067e1e4450a4c4d8ef61d045ba89e98f2229c24ecc7911a51219e316863108221aec8dc47f38f22316234dc79117050cfe3c3930510ce464c3f9869b067e4bcc085879111a7292457e88bd822e058a3f9d3050ea61a6c39385c90a42219c17a91bd23261fcc83989df06ee407c41891830f22299a433c78710ce4bac3bd810b0e831e4468145a38a4218b42d188bd0f62234c43988150e824b8429848678d361dec3c88cb914e11a6e34d8867260a44fc3c88b6090cf4bc4290869b0e4e0bd48de919313b2477c43349d98e4e0bd43a989e913b218bc1038c4d077a1cec13352f18d361dec5ba89f08d371e1c978436391162244464911d0d360d8a978d2f1260b1e4c16452f1a5e2464c38d92f38fe644fc96847f3a37a14843f952f18e364bae3bd92df8f2235023f9c3b10e4e0bd43a983410f221fca968c7911a014b364f885bf16754b2666a85ab14854aee1908b1ca55f29dc2d58d0896e719a43338b72a553148428f8cd6a54f159c05e848d0b354a8e068908482b711dc0ad52a184b60d723f9cb150fe634ca94fc37d06fe29da94cc71b16c10c161bc8304a50f0df4943529786fa0de44f751eda0da22248f644f789ee13328f6d1ed0b254a4631686bb25214a5635384baa5231d4c371825b1165219e0b787530a42219a947c3d9039546668cc87668a3349942f38518a5170b2465944dd8b8e1372167c6f1059d1a5688e88f1106a1e8429185e50ece1a542c952898cd21002943c16f23a10b3e06882cea4ef05bc3e7c5af0f9d46e645d8739237149a66b288e88563096c15850cd8b564332932c6e10bce1d9a930c6e10bd21d9a7c6c6e31f19496e0e08554a4b3098416752558c4a09343134f8d8dc22b8a626c62f24b620b2318c62d08223e3217bc63105ee1ec25abd2550ed1219e2d5886716ae3132907c4f11d1d464612d9190a3f71bc48d351f38c5a1aec45951f1822e0e0c183519186ba446688c8756a26b045c75b510d808600f425d50d9a41e237a852c2071062209419345c98b5617221c3c1170f620e1a68cc59b1a32165a845c669064244d44164d1989021752685c5c10712434a3b8c7350f061dc234ec25b0d3931360b7919106c922e697d836e870f20541834259870e096435b88b8978b025c9c1430985e609640f6836325ee0c225b7c1ed072e39aa4c2c7250a3e15743d88984961314cc852858a8d3b1b9423b88b48d3311ec86c45c98a42045c179816f070617242c8869d0d32422c1b14a9f81a2073240dc6a905451726179888b11221e844378819223a14cc18383630e6e1a6c45e42c98e6a17248fd881b0f221dec54f8b2723d634645b482c914a92a7e2e4881b04ca44348f942c9871a045c164481ba3e21e443bd881b23263462451d2f706bd206e8fd879116d22c141a18163022e29522e4d261153e49848fd8d0b164e228c1d383770b9249643bd8b6f189a2f14178920d022e02a42df87271036205440e880510421f9c8b881af03622c240b681d107ca0ca409283cb0391496692c9261a3f6228c1d391f30eda1da41b492558d4e166a685c8a323f60e9c8ff8a9f114647ec1d683a723fe1c642e48d0aa47305fc2cb50ff8c5e1b7487f48a391461e4491c48a3a4aa228a92ed1210b2949663bd8a5a953f1dec54f4d0d91ca2002685c77b189a343452d827d16dd311e0c18e9e91471e448f58c070e321e442e48a99188e342c451871b16d1495e17c8350a3e71dec3c891f31a3149561e791c8916f18bc36f8207116d41f61e8907c95072a0c598838f1815492e0bf8582a48b179c88b4d658ea641b46b2524182de16ac447523d8f2234622e4c7910b91146628c90de8b93172491cc77b1a312a760e681c9013a034a541c37f06f22db21c5ca8316da0e2c54e4a83871e0e4c54152378ef61e1c68f522d8112035c057522588d21612911c311038d17263c891f309021e1c68b85c90b29487603f9264a4270f543b651f3a3f647cc3c88b6919e2301c52a838d0ea214848ff8bbf241a20548e3862f237a343a8ffc3c90ed947ee3c387910e36345a8f9d1f30f2233c45df8a5516eb14840b7837d0b562dd28f9c3d30f2233c452a8b0502de0df42d5900d106a1e8486688e7190147c63c88c06a3d7) (ReplayFast.packedGroup 6 0x14841c3443f8c861ddc69e8b13179a0f0c371872d023e33fc3a885270b3a172c6628c5514da14848cc84790a3217946478ce50cf62a9c17382d904ae1b0c9769171015234c440086e9087e22d424480bd1a8919ee5368cc5179a1c6c1d1826516fe0d448f1833b0cf5149e58987191a4a2c1c62a869f0a4e2a9a34fc6bb023e33fc23c862d0ea2095c34f880922e229b2583cb13179a047c67f871b20e629b45bf8351074633142d5833b154e0b9c16c8fc28c8734fc1e78a56823f047c2e38d3d0c8647a45834643823e29b42e38d3d182e0e243bb811f0b8e34f42e28c550d7e16743ab88db21021d9c69f45278d960e8c3af411fa4ba34fc08f810b19e5047e2cb817f182e269c4d2848b02fa05b4536925d1a7e315468890710b2a047c69e86bf0b8634f435386ab189a2f3483b90dd097a118c8bf871f043e149c321865e823f34442ca8c550b2e05e45368719198a349420284bd023e16fc2088b7f1a2b045c7574d11a0e2165c0bf8c1714da497469f8ce5191e17a462a8cc50b7e34440db83b5208d3446312862724aa11b491f4cf38eee34f2641c33103820cd21afc37d06bd31263b08a56981311ec86f915b09a12dae0cb8dd8960f1ddc69f4767a42647a45e68c172326407c58943658bca148c34a91ed06ca23a434b8766910f236c44387ce94af1db469f48398a4620e2407cd1525b2464c5838d150db2203c604825b1aa2346c52b8cf30ea647bc5b585b9223a042c8de8c491a221ad43178c830d3d4536230844493b32a6c1fa89d8a1d71cbc8754d1d8182134265ac477252223b25e0c73113b1295e52b92ea8913122406784e894af34743d0880f181232d452b816f13aa2f02347c70b0e0a1c3434742b58db220b410386fd056934768e38d1525b220d44078c090e362dac2dc9193160d320e23b8bc08f5f18b435d84770f5d2f064738c828883198432f840708812a6e1de901f040e453415a426f84de0dd2407d2eb15360f3c4074a9ba53e34741e7929f1a3a472465a8bc11536354468d929f1a3a345416f8a5725c20e845b592fb079a045c1738e7aa5db095c16c88b6a5c34b84975d29f1a394b869708b070dde0ebc3b750eb8dba43aa970c3bb23be3472161c47b05854b362e186bf07352f065e083a3238d4a7e3bf8d14978347bc5b58a57196a045c132837325f6295c8f78b6b04ca0e348718bc106a20cec74451ef8e36471e6a88d1a9edb1b8c1dd8766906f1c3c38383c1106e3db289ac5ab226940b60188085084102760e4809d0399282e94f8a0b072a3082284c50925d93ab674f852f205912f625e87871d5a47bc8e384bd0e361e44884920b979e32e460c51ef9d5a0f543b68eac8b7716ec0f951c7897a1e1c8e3871b198d471e3c884bca3771b7c3294d9f8c5a367a34ec7530d39451605284b49d5b3ab425e871b23764b7a2b8c571228946b639291ac867f308419f8bd6a3771e1c25e5101a1964242870c4610c51047e0ab811f0ae21542829c37d2019403e2ce90de9b3f1af46cf4bdda27e2f72756c77b0979374656083bf158d16f62de8a350b8630ca34cc25b0d31370629084110b4e14da6afd13f248e166a6aecead1f311c263a786e108ee22cc41988ed0e120d72452c411114a4792626c389077e3132032c06523764d4a6a9c41120a512f625e8777097a1c5c38d877f1a7935463c58d149a9b19942004d478b864402695c0fd0a2d16f62de85c1142d32ee4738c8e898f16f484891490ead12f638b871b097a34fc3c58d42897b32ec38b871b2326239c884876d237a1da490983af0da212f464a878b191d12f6263878b1632461460e8d3717a6096c25e44c79a7a2c4c60b8d31179a1d3435c837f04b6477410384c721c132ee65d87170e3a34ac3c58d249a571e1c65d443988721552153c5e5054e229a65dc71b0e3a1c5c69587911a4d305636b86d915c912b62568cba9827118c2224c1181f20bba5f0c5af17c1301624392a297c31b0c054846a94cb16c486f4a1b81a215fc842850b088927c61348dc093af059c04384630ff711b427047f398221e2c60a87130f22304a3efc029005a0602009c7d50ff6004a044c08901851ce63bb8a6e8d37460c68d87771a391826147820a8b47369c0d28e588a4b424420888a482831a6c17887bd02820ddc18b873506a20d0488c87270f261e4416485a30e721c642928a0b14ca0e8c80789d68a4b0ddc90588150fbe149429085ab0c1114961bb89f1201e1fcc1d1852493e344fc67b47f3a27e2a5a3efc11706ee1f7c2df8be1189e0e8c8078a8c8e730bc41bb85cb0b8e29c490588151a061d4429087f30f624bf4091812125f635446a9807b004e061405c8d468b4744640a087bd0f22168c1d18c1a8b471e4455587bd0e321ce40a0879305921e44178837706821c9c4f48d2904fa316489f87410ea216ac2d147f38a421d4408b85611a9a1c423dec78725bd149689f8c048283050418b873506a20d0488c878718422e1c1788a77071a045c2b08d5f1aba3a2440a92fb238e0dcc29086ab0f3634220a0d1190a4a2cdc0a08491062e1cd41a8834113e21e4c16487bd150a4bac1c891ee8f7b09943658491259a1c641ce875f16ee05b43e485c70d7607a43de8b668ac30e34905452585e2050424883170e6a0d441a0871913d20e3408b8d5f1aba482c74488152436))) (q (q (ReplayFast.packedGroup 6 0x22d4400917c937f110c2aa46c58082010c362864b0e2a1a22429c78b137d196e4ec89be80d30ffc0348853249e10b2095c635025644aa2c1c24708ca4942227c1770b05027e26c844f01a6196c241809f0d59113e078846109b24ca42214237846e490c2274d3191ce46f42234d25897a486a68fc2832385346e1808ea499ff346c503ccff140d346e3898a090f16281268ac5571a2313ac3114cff8f222812679c6bb254907ce2ea92b50ba102ee05d904f0986412a05dc4cb098a412200bc1f3002e02ea030c61d03b9017602e806119e604a23fec3ff0859049e3fe812699e71f5c427842c99cb151c6504cc5889a443a65dc451221d291e5358a310b52291a657ca2b146210ac50e4a3ba59217042d48a3a80db01b40ee45378a3e14da647c4ab04a5022606b808898ab0a3c1734c4d86d20ea2359c6b30d7234a25fbc78b18350cfe19f8ccc8acb1cc436f83bd0ac92eb60418085069d27565fb8bad2232332a3b8c9d50be61dc2624c7011a8129b620d8a6c898f1ae42634c17848e0892319c6331a5d30366518c6f0bc632c25eec78b14e12f369a88b7f88da146a589d23d101d2c1e3bd880e8bd717ac6644aa994ea4ba45c247938f261e5415c4aa7970a2ddc3338b7c95372e1c53b8117199927564ea92df1a8527563c58787023d1dc654d877113aa48da54dca9b101d27563c78d408b770f1c4ea917b0f3e091409e8aa70b760d62553c9d5078e1db438d87bd8d3617cc553877b0f792a9e553878b023d2a9e6a1877f023d1a6e34d878123062a6e3c68d4284e309c40bd859e8b7705a42a845b788da448a0f9c5bb002e07cc2db8cae94db347c3ca8d4086df45641b74a578062087c221420d8d4208324ecc78b135d27561e3813d0f3e1d1c2a849a785da0a824d2c2d905be24a2410d0d90ead01c603680710b011b8628384e08d4b15fc8a692a288831bac1108441234d1a36245817d0b2d190e29188a9115e222443c90df0c1615222efc04126b10ade12b82b6880b1cb41dc914e873f1a942028643073e1a342ef8ce70bd24acc64845df916205fc37085df0bd20d4c64046e18f0233621cfc39f0d1b35040bf868d247112360a08cc8873f4acc1cf817f247212342f0868d1a2d12360bf92390d1a32421cfc765073d11d63bd82b8873f22c489f874f14de331c0bf879b06a6459495b882308ea12346488bcf07960ddc370872d134a0e7c5c082f10676483440a882106521dec09291410571269658a8c5714de2aa405e82e714fa02a48b886c304ae351495548b18b8e48e2414c04f00a61552404c663212234a2321c4050d4a05fc3bb8643078e0f2c4118bd1162e106c8af8c59199229c435f83770b861d5c47088df100a20648b88aab073e2e0c3d1c2f106761582202c4050d4a306c3bb8c18880b1a9460d87a3080a2fe42f4918f17cd1fd621183190a0e233418e84e08f4b16fc2088eae880b1e8c2e3913f0b2e16545ee8a05097a15c438c8b33249a30345f88405082216fc68a47a3980e481c352cb570eda0f3c1eb8ac507aa2e2c8de87f3040e1cc44738be70dca0ebc35288b11052453c3b3c4bd16651a965c5873121d6195c5fc842724b51a7e2aa856d08851a568b88aa88d1b1d74411467b8f0e0ae2321d2b71835169623090c70a2e134c356431380a60c4a1e9c6e505ea0ec4399820721d622a4458906d0f4620a480f90f121d90e8635586a522190e5e8128de503463aa215cc397182e0ae467f91e9232e047a1cbc11f232e0c9e15c8cff2426464c8de8bcd162634c48ee83270ece16e41bf8396864f0ef410386df05ea20cc4188811104a43b41fa83268573047c8cb811f074229b48ef864316260f4c5e682b9182e05bc94388350f42169215cc2b90c8719ec8848c168b4b047c53685a50c8519ee08f8a6d0b4a05bc1be900d106a1e84321d1e71989149e981928089f740bc750852d207d10fe2dc87a509f50e862ec8cba872f2dfc38d8d3c85730f3458942b385721a5c15942ef85e20cec13342c38dbe2a6a08fc80f023e29b20d6c72b0d29047e1778c17023e33fc0b7837d072e1ddc69e83a1106a1e843f381ad0b5633120d6c11f19fe05bc1618c8f035a31546678cc4835b172c36488cd014a06b40e8919c87430ed4902871b16fd0e5e69f8a5705de305c1be811f19fe05bc1ea83d7179a2c4c17a8321106220641cb8d3d0e362dfc86a8cc4872f0f5c589816f07aa2f3412d83af06fa16c48de918d1a62477434689d885df0e5c1e38c491a7e0bbc55391d719e50bbe1778b13072e0f1c6248d3f0776047c67f83a1191e179c13982d905ce3f721d0ca6d07420e5c2cf8265154e09c41e3826f05de2c4c6248d3f023e33fc4d389a505ce0eec16c8fdd0fea17947ed8ce51d1a187483d43a1872e0f1c6248d3f19e60bbc5898397078e312469f83bb23ae2a9c173839105b23f241d08b7f198a4bec08b8e7a85df0e5c9008a6d02da0f141bb83c7189234fc08f8cff134e26943bb8d3d23ae0e845538b7f05de323c2f3843f11221fa466292fb0b56045c0d780a918aa172c89a443f823e33fc4ea8cc485df48040bb826b078e204c165821b042a441417780fd0afd0e5e21f8397232634fa1cbc39719e512262308516872f10fc1e58a6d179a1cb408f8cff0e36475c5bf8aa705e20e5c1a883b90676358466283878ea2) (ReplayFast.packedGroup 6 0x1aec88842a78e560a9a34cc7510d311b1689492ae808713c4021468b8dc620da284c47d0a110e0635d88a486130e0418446878d76227233cc44b0ff90076231801c8cd3172c3a2465b8daa3052325c4bd0e3d09663a9825886e31adc1b841598e9a056231cc5af0fc513de36b84f68b930bcc8f844e38ea217221edc3db1ed511ce028847288bb0ec4943443f8d6a424a20ec0e719890e860a181010a8e03149834399970a2aa45568a7516de34b2191c6a10d46138a11bc52f0202050c93a41df83be08da062c7c1109e0314008842c860b00d407187a885cb0ff420e42af8c4249c213cc07f00fa1a2205dc7250dae10ac33486531156133203cc0d10de20f2c8d54077a57a4d7a03ac45308b64132039c037006a35d2021c4770dae1332020c6b704ae0b6c13c403f805600bc0c0403d80724822012c4f909e22f92010d287223e1f3a00fc33306460cd200ec54d25a600bc222401b897a007432d801f00ee0c1434380210036198c012892f1356256c81f803d132e246c332843f1342254453f91ff0445009601080250f162552012c03d004a1e2c48a40258f1600f400d8663207e196c039807705da0c1400e8041131e26941d6802480370084182801d0176006c4d58955007a24548a88eaf0cf5006e05d801b00ee0084182801d00f21e2c4ad803d123645444cb86c50cf218e201ec65b00e601dc176801d205e0ea446a401b807a006c32d807300ee0bb4343830500ea00fc02082dd1d0e3e4c1808fc707aa0d3a01ec01b075e196c039807705da0084182801d007a01044d58955207e263c35c9151122a40bc36682a1129a0e84179859d05d1006e32d801d05ca007c03b865b0d0e1dac112804300e60bb400d868b01a60e6416e8e231fbe0abc7d443998cb601cc03b82ed00421a1c182803d008225544c79151122a1dbc366914a8087010402191cb0c950e162f1845c85d30e148c840218d1600844af801d0f16258a172c92f0f1624a2010c0210177196c494801d0cb61e2c4974021803a0b9401089150f16246a010c0730cb601dc17282e900f21a2c24885170d0e006c06980210086095c8de844301760e6442982d91fe6132c7f44853807a01046b78e1304ea387a1ccc6c308ee0c1400e84f1092626ac4cd874d073243fc3ab42e58d0e1da435082e489cf0b6c273468793b21a1a345c9d911ce1a1e4d7801d10a518e63c889b48b730c047964305927600743c5893e823f0bcc2dc92f70609007632d807300ee0bb400e811f0cb6010431c89a50d16009425e868691e71e5445ec7910eab1c4c407468b823e1c6403a807300ee01e44c18795131d1a1e49a8795127518e600e803d00820a7448a811f003a00f4020829d0f2a244200ec4bd003912661d88bc0864f065c0c18d9285cb196c039803d008201dc35489a6803b007c03b865b0c7208941728713003a126403b807506b2473a00ec49900ee01d41ac801d066a4a7419842c384b60b0a172c2e50e261264343894d064e251c65c896c8d0f047c1e4c7910f26203a172c07700ea1c4c1ac84990cb6007c17291f707921b9c95842e5823e01d403981dd0cb60e8c17280770e260d6438c8755007a010402180790c721a1c49986670d163cec7978da71e9a09d431a89128d1701dc03a871306b2196c1d182e5023e01cc0ee80790e3218e434389330cce0fe401f803d0082010c73b8dbd1f7a3e2c0cb86351201199e7ab83f91f8d18e68de84988a4b346c80383031d2d12664ec811f13161e544d7441f840e43aa05dc0bb1c6238cc2608e2e823f1c4c08f871913261c643c8898e823f1c644ec865b00ea01cc01f807700f2047c498892b11e6234c492868b0932247c2e5871b120e248c48e82e9121e107c08b8d611d05126632d892913b224c44698925124619bc358803f008618e4292841103163ac208fc66713b226e4469897f121617cc38c803f008601dc03c811f0d161ac44b885ab117a1c6c49e8117120e256420884791b823ac443886fb0931241e365865b00e600f402080770b960e844d348bd8cce242c4ec89b911a625fc2f9811f12e216ac03b80790e321a2c32d80730082010c174891905b622f44ac85cb20963f9431a8f90917b00f40218d508ccf196c039807705da199c16e82d9117915ae3a8856a917b010448389150e3643e449d894d12da0d0c45e46678cce172c848879112da10444aa50918e3212f4021807500ee01e41ac90910d163f9a333c7190ccd424602080430e763ef431a8f8a8ccf276403b80790d161e444d789072096199c8de899aa09700fc01e8dcd1d0e06947fc49d9a096413a35ec6bd13b1413e3bd8e7aa0971c4c3bf87771355411e2d592449a370bf468d503f8082010c85a502f8cb601cc01e804100ee1b3413289a6a023081c2024eed85e22322757c715131d3aa629085189d2305bc723491392361c644894e6f8a5e40423e2d01d0f8a404232dc65b0eee1dfc73789aa9d1b0fdc1854e6f8e2639bc32d8e7b8efe0ae2737c77b0cb5232631688c89b5f39846d7818b1dd9252679783031e9524ce499893d06762522499c341068624ca6f2c37f252d196e8c9865a8b1b4b6c2c64d459cc6444c777465b9a8a1c4c32d4d61807e00f40208d8504ea39ba6a8c4110152370a6a2d19313721e444d74d3f9af6396c0c28e469a7b054474849d98c5a)) (q (ReplayFast.packedGroup 6 0x37c06c8d68928b0b7453d43ef87de460249fc77f14d924f637590c289f32b2c27c8acc9277036c707427584ea02c249cc2750ca924de0228dfe926b036c0708d669267464c0694931809632ea497c10f027d24ae3808dec8f871c0475a464982ce492211ec77b18f505c626181710f8619e211dc649084908ce02480451c0d08c6119823b047a08c47d6423b84663e8411a8fc6846708cc11f823b1f5124a611a823f1e6d249e79c82331ead0afe15f8243044501761ff805c924b1bcc35648c38556067446149238dfa3b021bdd22113ca0dec4e34191831a06446ba42aba2ba34fa007c2ab001d0e8626583a0923f0fdc1fc8e76923b05140a18e569237276c1e989f69233113426083a0922f36f473b818b1df1125e2978497034a283a48ad19324fd10be265842e921f464c4e7890f13a627244e583d31389244e3df9364921f239c4e6490d81b2389a484c523233e437a482c56f0c51240e45290f291ff0e8c83946c784c21b1c35648fd8dd6469a00dc04d003510be06b83a082a70ffc41f884524de10ba0a7c14f02a6055472c48fb895e491a47cc1670af923de2788be0913f1a4c313489999ba09f461d436582de0d923bac5c70b2d1c463ba871114ce32fc5878b790b924bdc80f471185ea1d4c317849913ba2bac57a8ab50b92147c3884885893228c2441ce491dd2065c6cc487b8312060c75b487585e60bd459748718316061472e40ef81de021a428c8511bde361c0c78da090a3214479481a51ca121460c581931d6d073e95f81cf039203b4043481f8b8e1892401c051048e021a3f0d0750fc11b6636c86d70da62b723ffc1a3033a3992349c50d0a16021a2a3c5471b563d640d18e5c8a8f1a4c0cc85468c33186430b905889f32c142788ada89df13e42778a228fbb295450984f114411e3e6ef8ea3032e3d92012c02517b613d45ec470f8e1e1c0437e8f268e1f3c0437d8f048e0f1bf47f946b98d7240ec3038f5e8d73180c30c8f648d4b0214040857c8c6b18d422b92288d2f2e441788b368d272dac74c46558caa2a943bf8aa28c871ccc103842b0c8643aa32ad1bd1542464c5518a790caa1a4c8848a888d270b741619213150d195e12d83c106c119568848a8906fa274231fc07b069d162e33291548a8f39740ce8d7c8a73068c6d34535815218e20afc15f0a8e195a1eec3bd05d10e0635283d10d5622ac10d82ca84db0884136435d849e092c14e41278ac2045c1ee4013911a224488e8258801f08c400987bf01860034007812686530df480f4277839248d40e3426d8dd2198421d80d107a20b541368269006604dc80b4209878248420d8c4790b5e162a0bacf0311f9016e3c58ce880b311fc2044057a066410a000c27700021e2c02b898d120a016c1ca85b100b1016e01c803b0d7218fa02cd1492105015e02b83951209015e48285b1006a00e401b896b123221d438e87e9103e24e474681b0800b03dc28b400384960d3a000c27700020e541c784bd11ed000613b800100061e2c48240038b82000a000c277000223fc00288fb11ce1ddc4864005800a44fc47c40058d7e221487b8756800309dc3c7800100071e2c4b540018be6000c000805700b600d401d8037070214d447088df11b6238c89288ad10de209484087e7217214e429b81af03621c1c3878569110621ec3ff88990fa21f740948175000a016c02c878b07ee0f9419492a106ba082434986970caa243c33b45358eae1e2c35f895287031e2c89f897a84ef14d4389896f0f1e14d4389887112fa09dc48b803500720e048398377074624244a785ab10a109de438897d006a00e415c82df04ee0e064ab83810e32264213bc035007200ec839871906ee264413b880301fd21c64698e7b136d214601a803702de246c0d7463d8772146229ac9b30c7a26a43c78973007614d4438912501fe1c544ca463d936618f447389bd0efe26a2358c59d1a2118f63c7863d0e2a265433289a88c7b25843c78039007626a438a89950d6218f444f8851120610044bb86dd0e62194c213854e922307640ed80869207252c909877f137914d601d80370aae15bc29a851f12ed1e3e3c7891513451e3e481899d0f1e2662481c9110e26267a3c7c90312f224444cf88d30f1e261a481c91312d216ac4814913920624444cf89130e360e3449b491b8fca148443790b8922700d401b8913035e1f9443789691233148485c49139226257448a88e7134524563bf8998922705b40b787f31226268c48a8945240216ec49389750776148c3958518922b1cb41dc85190a4225a2489c16f22121fca488c78b1331221601a803b1109243e01c803b0c7d217e114822b010a00c422145b78e5e10ac36e85e308f6148c42f84cc8037006c2db431380360c4a346c01b0d19242e00d89d682fb006c0be443d803610f2281c01b0a05241e00d934482e7006c0b9490180364b9246ac01b20f50d2600d8348918f006c62148ab80364412452c01b21f5227600d90ac90a7006c8544033803600ca043c01b010d1b8e37182a6906f112c034448f9ba20f0c1e08b8c8143028424747fd8ade45042a781c10376438446547e384524734123874a8f5318b417888c68edf07648b747458dde1b9c11240078332001a1b8c6d906e11076025841c825708e409542e985e60ba238fc5e318110d9639583648dab) (ReplayFast.packedGroup 6 0x20cc3c58811115a252415a8d129543009412d84f8945728ac4ec4a8b9512253a4edc9db1da12a2649581970f852a1e7e789cf8df61c047eb495b8e2a1e5a180c9cf07f20fdc7e042c780fa0d3a0d1c1a31ed101d603a82c70602256a261c9551eee130c7bf4a3b9e4e38142618f22834f069c0d0818f1dcd28ae380895e93970fdc33344b989621b2438c84b908fe10824abca3b14550e4e46789cb07262822111c1e50445254e4ab8953031a3d9c37d8f5e95031b3414486ac94f73e4c37d8f8e864f0c9c83549cd8ba229ea37fc94f0e1e27340c186fe94ff1e540454a7b802e274a462c8c5055606240cf8d72926b039449a4a799d661c047414a5d834a069c6cb4a318d9a0a8a1c5d1810f2a0e2a49dc6a125290cbe197893a93af48841c88a8093231e544c84131851a04c247cc795217511c647c871308e217362e689d693a30fc41f58f3a934f1e443c58a728c1b183438089a713a1283e1bd9180941b00ac60949638e02258a4aec18703063a92495c95d0dfa24aa4edc6fd1dc125364ed8f7a8f87253437e87c293af16cc4e9c9d713a5276e3808f44892714bc2498a0e939f253c7a1874913b5269e4e789a71cbd27de14787b693af1c044eb49e588da14724e7c9cf13a1276e1fa8f4e93b3387c37e8e3493af1bec7fc49d39fe21bf482e46ff929a1bfc3e142ab855635124e8cf251d66060c7bd49cf8336062472549cd8e1e253c4e681830dfa3ad23eec7dd0dfa18324e6cf011d02060c7a149c987ca0fdc7dd49c79d6637ac0c58f24929f429c4a741a1833606840c48e4682b318b40ac41a39bc6065c753419d8346271c6bb819d1cf1068e79e8da50346395a201c4b1251a11f423490af0806137a4d2c0c9213a009c4d241479d0200dc498400f828e003a4e3c197033236fa4e2d0451e32410c0488e2c937338b42619034936b066478c49a5838e26940e54987930e3ae40cb8df093570e541c88a8a92e725cc4d5819f033635da494c7db125126664c989b51ca50c9e4cc8327030a35da4dac1971b4526be0c181971b3526ae6e481971d0526a60c68eee934f063c77549a582ba4a72393c7250e4e1c8c5d749a39c4e40ec8188edb07423a7218fc28305264302007c31f001d0af615e82ec93430e3c81c4937808e24da180c07506020b1a040c0850101267e03f807b0b011a262388689010302042c0499da43a480c2c0499b82ba24ba1f0c3e120111d160f0874491872dfc25b428185220a02155c8c51c9e06146c2419191860aac0c891d51c8126661938e42932f36540cb8e448fb71f6c6f081971d4926560cc819d1b01264e0c181851b1103be12880ee879b0a3c14a83a904aa0f3411549918f1629624c7cdad034a3dea338c6710cd629724c1cd81033e3aca1c7cde506060e541c789e492e73d144c18e56816b02cc05a8054885f3fcc7408e1f1b8e3fa42178ed092d725cc80383ed1f8d21f674e81831e2121ae435887d0332068475c487da086066c752486b9ece399c0d38f8690371a8440d41a990fa25ac4358d750352398a43ec87d033a06640d08d8490fb21f40cd819f1af521ae0d3886b1b6125ae6d4886b1cb525461e781cc92533d9c73381a31b691f763ee89291e56060c75c49298336062472947dd92d63bcc0c78f8689eb254449444ef8fba13bc27a8a0c931b399c6da818b1de5111e97c92e6852f118c2234285850a0a5a4c5c18b1b59185619d8b9e8b733d047a48f471c1216e42658614930f066c0cf8d888c2b18545a24983834a36924bfc1a51b6925f6316862f1a45078e0f18202928b0b7c4a24949978613d45d0466f8d4642fa30acb730cde2dc2180c45708a2412217fc6151ff50bf64a48e551cb20bf472d404985fe012474e83011f3516e672b85b91e7525ee7be8e0f09963dd217fc04905fe0bf473645b7968e2dec5b285b716b9183e5718af9162216dc58043038fe62ff45f585b7180501267cb8e8f06063ffa022c04b0092011470a403b806e00ec01a8d7e8c0b183c302495ba0ae112c8284937809624da494c9291c6e051c72c460f81ca256a302c95b01d203846d645fb8c0a417c2fd905c8c0b18143079062883b1384231841c926703ac04a893292df011c4b7441d8dda13942708485088901d607381d70fde1fc43d5841d00e925c6023897092eb03940738ff4865f0394197490d81ce24324b5c9751cbd24ee49d832e92a3052c4a8493b81d224ea229c45312d525e64bc8fe708963fba4bcc45708a23f824bbc0d50a3a256a229c45308b63f9a4bace570dfe399a4b9ccab07d23f5a4b8c04b00923b224b7c049008a37ea028c0510486021a4a4c94905fe0c0479846198c0e18624b6c14f1a7908ce7b88233124e1e9a494c14d0296050c76249279252249a077c04d01dd25ae7fa84571fc525a66d686fb1b69038e72586fb1ca5035e06b80e31c3d258e37d8ed292c30924127831492bf387c37d8e2292bb373437d8dc692b7256c06f80e71b8d256e6d280e31e8525664559084928f251c70480d71b49036606c895901c603746b349599b5a035c70740d981be039c06c8d6e92af3bcc37d8eea92ab383c37d8e1092633fd44988fe892a7397c37d8e6692a305440a28e3a867b390c7418e811be60244742432f867a0cbc70f494f9e861bec7a4494d9d0e1bec740494b9d0a37cc2658e7e928f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc04b91bd052e24dc3b683cf242607ec2f985c5030200b43a3822b046212f403a8c4d000e066438082b483f7015c3b683cf0122464c01a88e70622077c25787c3129e0cbc8de829700e2103c4c841df81221da435387130c4e16544e64091806a09240b3805701221064069c58108d21ecc3b44091806a034c079816700ae464c8de87610aae1db447387690e260f3c0db82970d4e006411d87b308d2024414382e705da01441278251051e12f413981fb13421bec323901d1f3e3ae47db81df1e5507ee25e878b03f60c0402485b6860312f437d89b9147637940ca8cfe812300d4473823b0e8602420fdc1fb18da16ac63e423b88da188494140918eda1da43538019237a239c14b81b70e2600d406991930ec2155c38789d30106255c52381fb085602444cb8fe883f7287451385a9143d047e38090d712be3fbc76980dd1231015e01a935f00ae008c9099193006a46f44a881c7248e07f44cf9089083a1cd43b485f3052e000438981c7248e01f40fe80f50452035403f856703f61d241808701023e0fdc48f8e171d963efc48c8fc483f725bc3e1894f029601c40fd8747047608c403a840f8332273c15a4071897a0ea202bc03526be00d4011845108424222011c035049200d406980f302ce464c8de802300e2020434484190b024b3c4ce890b08d2274c3e192470172020c014868d0b5a1c6422383a1092614bc657905680471d0c9099193237a00d407980b9005208ac01180d324d6231c38987690d4e1db40db85990b5a239c2078297079e1d842ab89d313ee25843388cff0f16379402b8a6a8ce32684323c6fb138a3ae40c68f2a88a3491c0e343ef87de26ba210c0f70c4d092630e926a81a7464c0de80a3a5aa0c42041c7c313a6063c3874035814600d4041815d0ed2239c2c084690fb5020e8c980a3133a09248c98035014619c43238451134e46742e58719133e49543b480d3010624ec01584208c8f092405191bd0d12191c1e446718492028c8de80350d12114432386710b96269a338c0a3237a00d4344824908a2191c4a881c7134e042c3648719007e448428746479516186c4b9857d8dfa14064c38f8712fe399a124c0a3083200d412492790ed113e67c48e1109963dda261c46d1a5511c6236899f0a2d114605182ea889b248c75d442f87421bf47f140918df61c0486b80911c4510367fa842f08a23fa206bc0e101ad00d6051899f081a00d48de91932426028c0408689133a191c226894f1516269c38c844712d500d6051899f006a103623688e70a2d00d68de91932426028c04082290d1226743238231089a0bac2f9899f0c4e24ac3e18605129e2a2c01a814b03ae1fb423888d3081a266c26192d503861072261c297153a25c41e78075007e2192206c5f30296075c3f6913122121c3c20688f905f209cc1d344718ba647a41d483ab05f209cc929444da326028c4ce91bd0d12267c040807105d6059c20c861d010e24ac3e189d308d2069424b83a1088e1c644d343a19fce1c048284249814609221c5d0b71d8e3ddc73383a11c21092630e927284671bec1f884c2823f1c047a0844d09f1028e25e811f11ce1da405187db0d52464c173823325860924176871526550dee12d91770dee140416f8665040e2f1a16fcc8d08f633f208fc8e70ed2028c3ed86a70d42464c16f811f094a11c407880d300561c54287411fa212028c3b482df0d521a8411982a311ce047c3b681c30322262a16fc7690d521a8411982a301461db447387db054a047c324838b094a06a4884837b237a239c14b9213121e460416f87491cf23b347e68fd71c323f5438a867107410e2e88480a30ed249e447387db023e0e2c2e2876d054a071c01f895a87171da435486a104660a8c051871311ce1f6c234811f0afa05a41c542338eda0f3c11947db8d4e1a8449d84b70c3611c2324c935128d11c68448b7e854b057494e802f12b508ce38983a8823f1a9c35080d92112192446140d98c3a188493c40a391ce283c3b680a308e207048de829723264874901857d237a1cd400092130eda464c90191a105ce426c1e788e713a2070c3b486a90d421c4c0db84f504e6036449b8c4d054a07a438a8743210e08cc3ed8cff0f160fdc4f7811f13c11f6e3ed86fb132a0ad2119c0d912d23dbc49382330f3244c43dd895526ca48b4278897a941f1db405184712326239c0db921d240634ac313857c93a3186c28944718e8611c24d7c9d1230113e67a38f411c12395c1d08ec288e31c4c238876d01461da435486a1189a0a8c27c85d50c36253c5449109131513e63b486a90d421db40518c4d054611c447381a9132215dc2bc86270a2e01f49099109069e283a238d27b01471da435388e70e26166c051847109f215dc69585cd8ba6189a27cc47123261a9484482ec88e31c4c3b486a70b36028c35486a1237a484c88485d30b5a0ea415584f88223144c2e640a38ed21a9c8de88e7052e1c5484384090e26166c3a186a90eda464c0de80a308e203e4176806f0492090c0f3803303760442238c8e7081e11c430e89a38b5a274a4cbc78b05ba183a4c5d1bd2426243c1bd918105be1d245434949932e06140c18d7889f30a8c4878393213d0d861b08e4b135e3baa1b0c361135e06146c043619316397a15ad0311346112c8154025804a13e4550860306c2) (ReplayFast.packedGroup 6 0xcac3ec87d30fee210c20180d501ca039c4ba8605065e4d7c18e80952712428c095c49104e63f8c0958a7a88070af429d84030e1d0fc6193841d07e21bf44c9441d832e061437e8e52883311341918a7e88270f341fc8d9308071e5422f43f18dfa368a1e6cd8b0dfa363a1c7c7eb07171e540eb4323829638e437e8e3e857b258c4ed42ab85ba0b0a14cd1eb101d0a5e11884b084eb090c15e424d829625b2124c0e104e909063a891868467169c3f0420b90ea1a5a0ffc7492141077e120874483bb07342f7810f0065040e473893e804734941e4802324d615cc08180230716165c29d81dd0ec2239c499802f25060cbc2a6860d002e25341248a7903be052c0eb87eb112617c41fc82aa83bb24fc081cd250e32008c1c583f1237a239c499871326a20a645e6914313a61c3c3e1894f065e00bc08181350b0a077423483a10bf607fa0eec7dd088d008e692802311ce0dec011820b019a08cc14b838b0b2e15d438a81dd0aae024412689d30cc609245178a4514262944290911a8493253430381de841708cc01188e7071613841c784630645008e01182330716165c10585b304922642105c023046649e43b4893e804708cc1c58719046212c438982990046274c10584ef085d08ce1c58403079a08cc473846d064508ce20188e708da02440e48135046616121e6c38b0806104c06681c5079a2792209c38b0806239c236838f0647059c1918584871f239c04881c7071e08ce38982328807100c5e680910e262642207c6a909c9015e4e384c500ad100e23680fb81f6146a1f8c71306f50f3614b84d90aa90e2e1e4838b0eda1c4c25e8c4c871f04d42a687fb0b090e2e191837b8f2a0d5e407877b16250d16389807086471c4c49f431581e22dfa181c46308850c0642f825485d71b3433784ba85c70cac15ac7d30fae44c43e0922d05b60222152c2a5056a28a42ed8a1e856b17642f08a4e855738842658fea854b296c51085e714890a5e93c8402849b1c4c00b424994f2271c38087f8847711f402a4237a1ae1c1c82f423384661e243be8a768467296c3b98a5884631c6423484b9210d082e3e184971255077e7fb870120b5069e24781a7183e0ef45ea41a7891e2c6a0d0cf5507ce3d920cac5dd032a179c2f28c74832b31ec2f48cd2827f0b8c17080868223044409f81951cc6061c727419583420654720413f8222069c0cc89a88223044472d81a11d4104460d38f6303063c52071c0e302223bc40c78e64822321ec0cd8e5081c73ca475b81831f09034e23e83230965028e10581a881230aac46280911b22069472040918326063c6ba407580ea263c72f40759306065c0cd8dea80c32a0431b40579bf235c40c58e028093063c52e404580520794468403587e2034a017d1932445009e8c4875e8047274c49581930e1d001e69288e72326009c4ce91bd004e1a2401a800700c21db4909802300ae464c188832f004e070438787c3129e00bc92b88f8805f001c8c98035062246f414b815d00c21db494e802d242608ac02280490046015c1978027005e104c3e1894f046200dc0a580750be60f22024c027000e00d4030876d0382008c02b91bd0d121bfa013c035000e01843b687690e8e1c4c25e815d253a1d0c0e0802d004e1a9c2cd87150046464c02b91bd0aae484c1e78091016e0d1411980490145034e7b383f7200d012637d80488123001c8c98035062246f414b815d00c21db494e802d242608ac02287470e86008c01784130382015c3e1832f129e1bfc118803702961e5403a4061800e00d4011815d01e60182011d193004626743b683d5000e1db40e080350046464c62a815d253a00b43b487470e2a0d144738091054a1ecc11d8557237a1aa41b986a70b361a843af84bd09d60e3c119878b0b6e0bf40d083f72005024601a802301ea04440034023800e0574048824d00460244003815d01a50246011800702ba00d48de85570eda239c3b4929d03821a9c01787130b321c5425e87470f2e1ecc275823b22120e3c03891808047001c0ae80e3049a038c01180908223057490992f5027d038e00380350eda239c3b481c10d4e1c4c2cc8743022215dc00289a28147254c4ae89b501c5024631382ea80af12ac4e84007a326001c048899d00ad02460b48007242602041ab405781220fbc04880350146015c8de80070d1212448c981df00e2092414b831105d6267c2e586270e36462c38c84a70602247c1fc83f71f863b2c7df8fbd056a08da180d1610b72036c37e838b22d90ad60cd891e849346f496a86ed08fa070c50c84e5182612ac245803e8147464c1e780a312a1077e0488057232600d40e383110dda11f4540831c800f024402b9213232600d48de85570eda239c1e782970db20c440e3816d000e182407a828705da48749018051049e09443898715062a1a9489f823303be13ac255886b0f160e3c30785b706062cb417e837b07ee3eaa0efc31103bd08ce67f878b144e27f44f08a4303f70f4c53541df862a077c024c0490f1616da0efc3150df61e2c0ef8b47046626e20efc525071a3e72003c743006a001c3b488e708da4a0c389857901ee02448c98311038e1a9c3b683cf242626946af8035012e46f40c0802d26aa12f43a383cd07dd001e3a1871300ae00d40ef84af0122464c4738311038e253c3e1814b006e)) (q (ReplayFast.packedGroup 6 0x25615c8c1b22322f42047c08f1cca36cc0c58ef0811f023c72881851b0d023e0cb81831b41022e1ed808b1ea502360b4911481170f6c1f0913880eb34143bd8d0880e70d041a18b1e80d30cfc6a14067809a014c2704065843e00ca02ec5211611012e0b7817480770d14884803a808f1cb431e4041839a0da40e3403d8696021a01dc7130016009620d91f8802341bc104400b80160044012919306f500463898010804b480c90e85848023040c00840238cbe26fa008c03b0046175449f876d075e002c93689f700220ddc49f8991237a484c1e78d2510ce024403a816d004900ee8c9893e8047004400580230ba212043cd8070804724fc3b4919318aa49e2008c00b08da4b5c942847d0022008c236801a80471a0c8fd920280371c4c2c24011801611b408192d680170f243a1800a801b062c387400b8792002c0f88023011a34943e1800b001a00442a684e124d624ac11b81bb03661db438792b503160a92008c00b24d6006c005800d0922349429d892b057a1f0c008840d0df6047a00dc00b003649ac495401b8a76002c69287c3001a0af411b8143008e12441bb80d720ce00444af845306561f4c3eb91310f8248b49b280890d6e095c36b84c5099235646ad8ff5116a00f4400804080231c0417189d8801b03b48a1400b8aea15cc011853b001a1534008808d1a4a253c9718073092212a424f84a50e2a42dc00d8649007636947a48e571e8e3d0479f8e0907fe132c2168c2f02a621343da884300161054089867300cd00ee1f886fd1eee3dcc70884f90cf2213441f91310f7e48b416d80c68037253c18a801b09b612fc01d8f491e823cfc26a83ff0cf22134421912b1e5a12f414281e2807708b403983f101c21bf47338f771ee619e46178067109a053408991311eae09241258f328023008c04684910ae6008c00892e3001a153469283f9011600ec6e68e8701be065c03282ff0892388a01dc0231a4a00342a6857300224b8c24883f9011612944bc87150aea14ec04786490076052c6bb8e7d129637cc0a98912807700ec0258dcb1ad2181c26580c5112e01a2025c04b1296065c1c587eb0fda212c89888430016017470d404b809619b40588433032e212c1c7408f8a9a25e401d85750ae614ec18a801b097e08b4047804b029605443a38e76811f370c6e581530c0e2254034c77f0be1012e02580df221e01a43f88e7d032e0e2a045cdc51cfe3fb406f814b032e181c0eb808b0fda3bfc898800b037e3872032c4a5092215cc9718575062a006c25f822d00ca052c0a887471d2d019601d806700ca37a2033c04b106d019682a8607011606fc790405d87fe49bc218401180463494006854d0ae614ec02e83f9011a08dc3038491095e01947fa89751fde00441d04065892208dc30386fb1fd23f8c02583ff00ca0cbc0df81c50dfe1db47ec876514b5019637d87c3029600dc056838b0dfe0f940e08fd880bb08dc30387c3029624ac3028a8b07161fac3f687f1109644c402e849107f201947fa8fef092a029c17283a080cb1bec0a38fe900ce19b421883fd07fe21947f1405d8116002c38781bf1455005604d859a80231304032400d804634942b9853b001a253c07292e3011a1244252871500e6011c4a780111e92395c48e8f3f0656115c3eb884f002a03543248b7f097e136420140159e9200f48878f2d218a08d418690d11e6900461f886fd1cce3dcc19587d7056a213c7088315097e136433c8f76801b0254011808d094a1c54248857325c634942ce85570a7600441fc800d01aa037c3248b7f1aee370c25f84d9020201746e2400d811e00346e681971d0d00360a28047007602ac6bb8e7d08ae02c488787d7025a04a400680150212041c05740b1846a08e411f8e711cd2449c73b40af88ae35246a580470f5646bc3d387b5108602bc89582731cd20b4c2998e7110da0c943d840ad88ae1fb43f788430f5619cc20a40ab828a011c19581970fae370c22b803d221e36dc11a823f1b72449c6de408f828a0e2c3f5841d0fa20cac6bb408d8e261752008cd2506ee0c8c1e680df07f238e476981970dea0e2c3f587ed0f7644c43e388430022279428980f1097e4d946fe40119a9e124425280ad01623b3c0068011011a023c22b81190d7a105204ac0231a4a1f0c15e8145008e025429d832b0fb21f4c3eb87d10fee210c1fc8105012e02ac06a80e712ea0324923918b271204aa055cd250f8600dc0558747139502ae37d841300ce114c055893088271bec3cc803d046a08fc53d8fa71f820c3414a92c6820b0af429d8d250f860cac3e887eb028a1814545838a815712bc9b74095804634942b9853b012a03944a792e3015636947718e5706561f4c3eb91310f82213c08280d50c9225dc5bf84a5097e136479f84038cf23d02082d3930922279428980f1097e48ac70440ab81561bf477940ab87e2038408280aa87e31bf46da41058dfa36d40c58e6681571bf46da8e6706561f4c3eb91310f824e4c055849105b6279404480f11c21039676386fd1d8502562b980231a4a0254971853b07e2035406f80e50c922dfc28e83cd1b2612fc26c84a5020a371402e8dc287e3008c6928573012a4b8c1f8853b082612442014413882610640a2838b083b1fac3f687d122624d2c094440393ca03c40e34095804614ec15e86ff0f86) (ReplayFast.packedGroup 6 0x1e4469b42418f222f4a0add193237a484c0ad8ce7046b338457c8bb306fa0aaa0add213237a464c0ad8c911a662c541e98bce82b71db41d787690da21a9c90991bd23261d4c003810d0b3a17141be815b16222b0c577872f0a3e0c8c25e8ab882b70df416e815b06520b0c4198831191a330c628885b103213c436a87a31a421c745bd415b84b61d4c5e58ba117562e5431786b509e2056c2088715178d052606e814904820e248c9823484831e2c5fc4235a37a484c3c58cdf15ea0c545d8414981ba05243a69193237a1db490987f3075e18bc397878b17162b145f882070a3e0bbc3b34149823203748c991bd0eda484c1d781490f1608d4120825905ea0e141e98afc84b30e245db8abf0b6205bc2f186912031090667c8bc905ea0e1211ac389173a322418a8ade82931db41d79213237a464c1c4878b029208bc2e08d0b0d1e2afc6a3913f172508be5d38aeb07a632fa0a4cb9d072631a2086c0190c49037606e82d504b203761bd80dd0ee1030e21586dd0e5e18bc29185e308f60c34446888b10c222b443b84d1099a13dc20085490a961be4279866d045e1a6412087bf04be030a06ec37b01ba04346668c991a76350461084bd170e147c3a9872f0c5e0bcc45d88ad1a9a0f2206ec119021a0dec3c5877118360e246498d3508561b7439789ad13621cd41f08d030a4616c42f1847b14ca1c7c484888d11161e8443088ad10ee238c266840121d6152c841845b01ba08d40a4922887c3306c1c48d350e9a33242e0851f07c21d5c35f913f18b10f8646f8b4b07b70bcc1ebc4bd17050f361df836487430efc55f431798f231a456f83c124810436086825905ab016c67742598eee08863bf8ce682371dec64f410d82320dec505810d193230846a086d7023634240b785e308f60c34446889110c2447480c845d04b22c745eb8aaf0dd60f44832822104c2109c68e82d4823704346a087711416333408d85bf062d046e61083a1227e046c35a8c5e8743147c6108c9917ae1ccc1d0885b079a0c5e89f8c5e82371cd464c864d062e44fc62f83cd10b2215444d83d5163a440408d43d5a1020ecc8a3869c879b13c436a83c98e2a34ba1d0c3b105ea1d4c4199147117504365fb8771141604341c7878b1a0616c40b785e314ca1a443d0901908ba238c58b8bd1210645a2086c38f0f1633242e0839317a244fc62c86bf0eae238446d9125210204321c9c3b11a1504361c98b1724c6043440443938766451c6a3438f8f16324a1bdc77706f60cb21c5c77f1a010dee395877f076a3244663916b11d2032425e8b80865b1dfc60c430d8bc60cb2172c52302de178c19f832c855b0e0c00841e3822e261208cc1e311ce078c88480931406288451e81e30232294c3b683d507ae246a049c1e32212078c47380928253203c16487911965024e0498129117a3362094c38b0232078c156880f05922fbc8c98791177e2c140948c80855b1c4c0494119a37a078a049c1e3023247a41e788e70126336468b8cf11966320428f85e320d2223444587a1115a21dc47183550ed62a6468788410e5e10ac8a990eb16d2152c1788205024a0cdc5df409383c604648f4801711ce0c343c58cdb131233d465b923305ca321468986d7222e11ec397842b111a222c484871f10c222b443b855b099a13dc87584010a961be411a822f04821efc04982ad01850c3618681e2823312f40f18a8306f6484c3b683af0232336c6058b6d178632dc399851f064504663c58cb30b8204621c5d21303c50b961728cda86f71d343a98c0a86c73aac1f281aa869b11ec87390de83c7078c01287131625032628f80c883c7078c583434b8b5e476a1a2c523065e229a19fc2f3065f1d4c1b1432d82de20e2192c52324ed0c8e17a87a3211a205218ac49907ea0b0a0afc833115a057a186c3cf0ed50bfe1fa8326843f252410f42e599ea178c64242e38682126216dc2db030e063473342db9ca6066477942d39e3225747b342d187662372166c45b0cee21a428242b593ce2cc2008c3c10022230209fc0d1027d0a9610b82cc824f0bcc0939204850b3db4686917083af075c8b5413f8de204fc168427f876a1462124c88310e236ac0c18d7c847f072c19681c682071c4c0f940b1820602c211bc32722e60fd410fce591b4e062c77242098f2e12ca0f1c7130049054e0a9878e83af41bc32b41a187ea45d20a9c7ff1b6606646c3414b8a12021a0a3c31d0321051671590051dbe3f547d9800f81b6003a0a1c219268504b6096900b07ea3f72096c3e307be3f12082c1051f9104ae7878e9903163762094c3d31a1d047e6e78e8903163c1a006c7c3001a24aa08cccd91a2e301c5df90d31965034e0698a0d0475044e35186a709021f32081c103200a0fcc7ea410988ca09fc40141079fb640941f390088203041c30c8100820f18647c186031ef104166ae8f9912723762081c3ed07d23f12080c6130bfe3df2073c0e709f503b633e84352369039e75685290a563a6a072c779195903860b9874a81bf03dc92340d780fe429206ac77b18b5032617983791ac9031e3bd8cd2815f46c429b40ad815a02ba01ec34d007903161c988cf135502c60d08f46815f02bc2ff86071f0102b62fc80ac815f418430b8f84804b24fc01240ad8c1618447c140ab963a44cc61040a7863a02f4129809b09c9))) (q (q (ReplayFast.packedGroup 6 0x20b458e81058efe2c52069cd330efe34ea060cbd70efe2f3a03dc3a900f502ae30d93270ce9014689680aa8063121c28585070a1a015489e80510e2e0ea41a9927f0e2e037c03d92fb033a07040e18a7d103613a40298445069200c43a58c170669014630d90708013046406e82e900aa014406081db227a034c1ec80090c461f8c2ce838905ea0e4c93f81e1040e3ed47d281331891002689e81db0c3a15dc0828009019e06e40da823b18960d2c0b78f1d1e3e3afc78d85ab19c9041689e85ad07120df4192831505ea0782069c0c1227a07640ed80d30c461c5c2ce85d307524bf40f18105068e214c370837d037a04cc54d8e98820b1c5c97e83a9020a04cc6848a0b15363a420f1c7170e960ce40998b1d1536058c5c340d38182076c03380550c3a15dc1a4838b001206f40dc8332801300240694105836e06cc19940c180aa04143b786270b3a0e2417a8393077a096c1ec829d0182078410386df05762034836832883c3338469d836519f90076270801d038d041602a86270c52174c08287430b3a12f41d48715026634ec6848a0b1a8234bc332816f1e3104ce89e837d06961dfc8ed8ce6820b15dc033803f18261b842a081c3037e0d24199405181ba0464174805500a2076c0ec913d020a0f6409986230b8a078c93f81e106a606d492392cb041a138435482238bbe0a820f1c74b06a6188c2e281db036a491c965820d24fe1aa40f0881b22160a820f0ca7d0756233c7e441338c3a426424581b518261382082d13d03b2076c24380550266188c93f85c5020a1c5c1d492fd03c2214c1a38247066a06cc2cd41e189be138435086a9037a06d49af82a314fa2202082c1330c4617140ed84bd07521d2c38a8353036e06cc0da9247066e4b2c270864103c2206c62588cf020904ce30e907080a3037408c82e9227a01441ec80770ede470414e924d26be0f3203bc1cb0392055c03b824881ab0df432b81e280f7491c97d854680a3015425e83a900f601f41a386290aee1dbc1a98c8300a20fba03dc6292382019c463807f00f603342a081232596083422286a90e2a00ac0188201262e29f417380bd0339015606a80550a0e0e2a02ac1070dd2430c0998055044624420a1c6e9218601d44888107886a19f48ab4055826607640ed80d50dd2430c30e8577118e19fc03a93430cba0f640a1824500a212f483383a9020e11f441580cf00a9041e2d68106826718a406a86e9218615e409983d9053a0334463867f06424d0c15f8245097a0c6e1d483ee853b073449781ca82671ba48618075118e14242e640d58dd2430c06a850b053a2444099429d877e088e33f9343048a1d2a099c0d50a1a141c28583bf0266050c1ec84870dd20bb41eb84d926be1c54330831b04461ab4367807105390f5e0e681cb02ae491c1e6c0710a8d050e89b80aa8267121c37490c3069201d438a8087084a04cc0b583cd09b248542048142879b071c38b92fa877f1ba4861861b120e0c8434640d5890e1ba486184df087610d40a1832112221ba496580cd090e137c861843b02860354190c67f04264d0a0a1c17d0b350356463862880eb19fc0a1406980d201d406a85af06fa05bc3bd832087430ed41b2410f87a203442f781cb021e073210bc2170cfe197a190cceb06422f4a1c5c32507660df41a59019035a0884677434b87163422192c37d163a2be45808ad1076a0d2a0d6c8350f4205bc0d6832518bd0e4e17a8b1d15f20f34580438997662f5c5618bbb07820e160b786e285d3037447382e886f704cc0ec81c886430efc44742e985d21ddc3c58ce918362f441c98cc8860b0f041d042e985d21ddc5fb42e985d20bbe3bb8770821f00fc087838085d30e2406e811905d21ddc17787b90f1634d46748c5919921afc2e1875711be0f6c8a942ef8eee0e2402d878b162e34d41d9862f0e5e332428f81ef07ad0ba606e826d0eee12f43c58b1719922e0c1d985c105d20b7e38a86b28597034409f82610a160b2c2708205217909b649e826c84bf2bfc5dc83d319f5057e5cf8ae119160ca412d86df040e057a12cc30d0f4223bc1da916a84731c2c382870d065e164211ac4110f5e21cc3c241ef8ea60bcc91841e3a3a22b0a0ebc6bf0eae237c43788e110b6449428f84770822131c36a91e50a621274276823903de157c3fb830482b70f040eb414985e6078a086c77b15c1037608c80dd029204340ad8bfd17d63064601800704b211ec2f18c190dae46f490987f3171e10ac10390eb115222bc444886321be1ac4266415b821a056c6488ce71a020c34448911d16ea05bc1909213179d056e8c98235237a484c0ad8ceb19aa2be467082d51765056e12f82df05de0dec94488a911120c344c08bbb077a056a1bdccfd179605bc186911f06410bbe4d98d05018634da16fcc9518fa32345d082d582de422a12fcb0115c624b40618b10846b1cd48de876d242600041d7823502b70df40ad825f05562c040618ae284bf2eec0618ba082b7323416f8cfd1622148c0b785e323e904360ad8bfd1832001c0868259a3262b22120c7911839043660c8beb0ed246f43b692130d4e1fcc0868b8f17ea081c2ce85c521d62f7c45484f110ae205c36a87a3181e1c7459a415b82b6090415c8cc72426482a120d19302b646f4909824115862c6465c8aee84830df416e82410586) (ReplayFast.packedGroup 6 0x5bc2d5834480ef0bcc1d0877b195900b603b8b3e8027004c3a98713057201546648ce91706042c38c851f0e4a15741798c591a5216fc31840218ef62d42009c0110efe00b4389802118ee328c6768cd716be1b5c65c84e302de433423d8bb50e46004c67184411529008600c80d5004203263c88b8480431b5c3a9838301da05bc866847b0b5608e4009814900422ab200ccb55199632c46378383003102be20880af0da900b63bf8713005901ee3c88cec805b01c43c885c7091626ec554868d005a042c38c812118ba34b421187a480e31e44665406998c22cf463a80d318e100f606488e880430c34448911d136e030c22e8d3908822f52008c069002200845728b0315e243340b785ab1116224440c87e9223a0df409381568043008403885ab007a12f4558807786fa0ed48ed403d8b560e0c03b90470e2600f203bc3b500ed01c65798ad9076a1cac8b588e901921c6c559403d8a4216ac0b782f907060bcc197872100f5008656a8ae904b22b9a008c069007a096c008807100421c4c38d907306ee03541d9804b1a05035663b80d518fd0086038837d00423e8c68140d5992e2d2439284e280e331bc6518cb1244e05bc18687a100e230dc389871b20e6332c5aa83770e4a0cfa038cc6f0dca096c3a987af0e3232f2008c25b00d200f41e080710e26035438d907306ee0434008804b8b56012a008c0c70e5617a4008815b8ef62d8a086c58f021a1dec97f40d5878231a46398c7906fa4902069c72109c501c6034803d00e21c6406980d50b5616fc61f40d58782096c06a816f08f6179c345837d11b903561e08c2d1936329c65a916a81a703546328c2318c61aec1be80d281ab16ac2df8c2680e300f4034837d0782096c03880d5009633441e0872b0bd2476c156929881ab01c41e0825b062e056a038c3c104b601c406a8c2b193611dc0b785e70d16237206ac3c10e5617a48ed82ad01a9056e6388f09184904361e0865702b6447464d88f124c901c61e08c63070a3182034c10b007a01a458b80690b8e122c38c84230e260434038877b159e2bdc58585bf0bd2354a038c77b15d901a6034803d00aa096c2e387530e2613742cb871902da05ac0ba86e500e240344198831100a21bc62c847722e205e48f98cdc82f316fc11a8a4d0caa045c1d28b7680e31b9412d875318ba01c4696417598ee325c6148c87201a16fc208883110de1e120b5c25b0ea631bc61b8cbd0dca01c623b86bb0c5a439480640558e2611d201ec071007a1c4c02a877f15f62c6c5818af10e4a138c0abc71b157501ee57b8ab70e560bcc1a240558efe01ec389879100a904ce5568d2d170a2aa418440ed8f22341a03dc37720e500f60388713007a1dfc5728afb15a62c6c5818af10e4a178c271882f15761c74586403d8cb601ec1be803c81bb43f487a407b86fa01ea06ac71b169901ee1e0825b00f61ad406980e501aa1de40ca8cd30e121cac8b5851f0e1a49a206ac77918f5034e0b784790b5e08e426b407b80f6034c0b787790b560f0412d86e302ea31d2069c779188101ee3bc8c32807b008435a807b09e200f42fb85af196100f61ea885504b61c6401e8fa30daa33da01eccb1007a32f203dcc7f1f4631ba03bcad723b62b62038c10b0efe1c4c03480710f222c6a038c7911996317464b85bf0d6a0f54278871910aa1b54696406986ee137202ac25b032a325c6768d0716a60ecc29188d8807b18b42b5402184b630a46228c3b02de148c23d85e305a1006639282e48013037447382e900120cb461040098012239c06e400985d2037408c800900ee1ef43dc80190b5a01a40108cef17ae34240d6845c80631bc4861807a80430d2c0b7837d111e2ecc61c8ca10a42008200cc0550a161bc40688487180a014c018861f00322444108868c806301a402a8c05090e142c28687b900621114245859b0c3600f2034d137227500f606886f100d205b446b80b900a6109c3a980710382034c6778bd71a76282c6a08ccd0e66147c7e586d3064620cc5c388ad007a487c32940d382da014c05580d30e96035492686850d8e1a0c1f740d58e96014c0b5817307dd034e19c803d165a03041c188a30b9103063bf8b8081571dfc6634071953e055c2a3406980a60eac1d4828124b200f4855874a8063015460280530a1a1bc43dc8753042e0efc349803119de2f5c5058ccd0e66147c1d88323097a2e1a018c0d100e213ac89b83d700d200c40e38157032100c6602843b00a61bc40b6817902fa07044f88269043a1abc32f873f059e198c36782d703f22cb4090816b02a60ce43b1835f106620c445088190e0600c2034c0df06a501563dc908f00d21ee406884e1211e174c2bf848500ce189c02a807b8de203b410b891080ef0374004811905d201dc3de87b90a1a09b406886f10a16235c05c83d100f616b42e9810f03b21c5c1d48123072e0ed45058a9b1d4101ee285850d04da0f442438c051436014c24583490c361d2c38a8583066101de08c80dd001209b43dc80d10afe423c27084850ba60156609862280a3068c37d8de6801300243de4031998e17245c040098232037417480090a0e0e2c08c80dd001200c430f90708063046406e80090a16141c28682e900aa00c402883d90bde01dc0b680df015601ec01e874b0cc6030406980d52575034e41988ad01a6)) (q (ReplayFast.packedGroup 6 0x16c06a8047097a35041e580dd19de32645c3804317ae017444588190f46333202eccef1932161c0874043970e010c62f838d0dae178c23d852313860f2c227858724020f140b68593111a222c4488ccd15360174430886f0fd21b1429b8903035e102c37580a51a7612d421591a480871b5c2f1847b0a460aa43a885af036213c435a888d111611ac42d8861103210fc02184cf0896109c214842b011234ec3df9065108a2f5c3998eed0f46105a023c0470e2e1ef2023c05b0442016c00981050026016c01080d50e56148c07290df0a32224406087e9071a1dfc02383e5179e48040b691b70155035625e80d4821f046c86f410d82da0a9a06ac05b0026008406a8c99163a1b9467785e308f6148c5c387511a820e3416e810f155e0eb417386b704ae3554459810d0699043e2c3810f02371b14666410f84ca2e1c1c68cef0bc6437c445889110321fa46668a9b0f462f5c1e3859f02da4bec1b140d580b60354110403d822e00f206ac01300b6041406a410d911a0dc40c98592820b16ac05540d58e56004c291805b01ca14641dd810480b712f4009877700b60354076c78b170503562d8838f14ca1e84471839b05be1dc2009c021023203541a5817f22be4adc1d783cb078e03b4423810d1932333462f8b1d155e0b6412b839100263502086c17f108e4adc1e383cb075e457c7c680e5021a2be461c8ca117662a4c23b85bf22e202a4361872d1002201c142880b10ba0adc262849a821b45ac47688050efe315c34a8b1481db03b46778b87199a317c5eb8a9b02821e8c2df8d43103a21cc38a8efd0a6d03b61ad80ed16ba2be46508bb30f461cb440a88e51eda1dfc1cf40ed81ca45ac47588190efe02ac06087a3179d03963bf8c9081ab008408c80d50eee03940bf915f2496211c1ca878b01da04343608355186e170c3ab410d95222a342e091d881db0e5447088050b6a2c5c62c90131555035601081190eee0354072c78b1a0503761d690da81ab05fc8af92b7078e0e5406a80dd0e9a039459d8b5512822cbc2e186bf0282147c411873301da1d5a072c7870f1603942fa8bd518ba16f455482f10219039607288df259a30dc2e087152106313a072c81901c901a66648bd118b217ac2e08068821b1afc41040d596be328c61d80d5176903b646d8b8505ee0eb413981d70e2a2dda072cbd10f46332206ecb4918de30a45d180d58b82045c034c6bf05e20cec41040118686004202ec53d04360a2c83f811c807b157402e40218002239c004c021001201a4389803c81a71c4c82740818b563fda01ecc1f0f22306a010c00111ce01a4004802119d21c4c03d402180d204640048001007a05bc1be80d30b5600840408ccf111a222c448880510321fa488e81271fa212f45424081804201dc06a402186fa00f4365871b004203542e585070e2619a4466919d00ce188c040846924bd00862d5816f0b0e3e8c667888d1116224445688190fd2447422e812717062cbc4a18abb04da00841e88b7d03b21b4c39782ca81ab3164389879118b9034e034800919921c4c03840698ef601a203bc71b074e41ca034c0090e2639ea02acb8505e631741588b1a807b00f48c780551a0500f625e803d231e01da01ec0690a3e463c389877f0079031e13e8cf68187341c65c8bbc8177267c8d440778efe335a034c713231e0394658402184da043a008cb6306762ee2000c009023200040089193237a484c3f9802100d22f9c5fc8ac517161b74215847b0bc61cbc291820721d622a4457888910c621e486f84cd0a92167468a40698042234c5ff4021a37a1fcc909919311a6001c389802100d216ac03b80bb0f222fea05dc72f0856178c86f8909111a15744568ac7083e2e3203bc79117d101a65f68be317e6178c944847b017622a42758889201e188a010c7911801004600080111836002402a801180020024389877f0f22307a000c009023200448c9921300020084034807702de4334448911d0e260ae465c837d201a2afa03bd1bd11a62bf46688cf907a62eda034d1bd045e3272010c001242646f48c988d318d21c4c034816f0b5614845ce82f519722b846458c75077a0df4398815f0b19000690991bd2326234c3898021000201dc8668891223a11748668891223a2234456816f018e1c9c271871b01864a2459140c7a0a62b02061cabd16520e0c806407780ee32e412f8cd280ef1e445dc400180ee05bc06380d30002422c57389210185000600080c3193d034e3c88cc0818f1e445d4407795d2326c5d283d3195100863899213237a464c469802106fa01dc65c8ae10556322a03bc791173d01a663d8cb91735008656a8c6318d62e6416a8c66802300240088118803330346588ca3152230dc29188f6802312f400840138b7e037413d40118022004c3898021003231dc6518ced19ae2d7c95484e30b56433408b888b10de206429987370b910066913801901aa0df401e816f0b5643342f1888b1122206443b87e9223a049c5c2845d235a2cbc213842b20ca2df201ec75316ce341c17983430e4a158440a87b10c5a1c6467b402180261c4c01080690236031c0b785ab219a00b43bd8b5a805b224488e87e9111620641c181268043004c389872b007a008428f815b0b5609fc016403d80261c4c1c182f300ee034c11e872b076a00f48b540d38e56) (ReplayFast.packedGroup 6 0xcec1a18ba880634a040b282c680331f049b240098032002401885f314d9006600487810061004e1be83951669002603180930012011c02f80d30ca2018c049801320e60024458804700be1c64069801880cb01ac03640638e261e4a02dcfd3001e3ec2028c0cf00c500f66a086b3183635045c18b1707ba2f42009c0130e26413c08c8021002601441bb87130e3222c402f80a7007a02ac02d807b19d1016e23d805b0b561d4486f888d111621bc40c8065019222b408b87a3149a2f5469683c703da367c6a6830b163634e419c8d5680b701c4664403d951e2a442d5803c8033016c05780190bee0262057cc87169230a4547827d18dd00f623d8a9515222ab454285e30079019603282b88157325c3c88c92814f1d0468340198032332204cd21900324aa404c80a721be178c446888b11ee44944028819189e2cec2c584e70f4645546298ad321962e5a053c89916bd02665428a95151a195408b84f1015d01e674a8f0b031e406a03ac07500f2066c0c48e4480f32e2474940759dca3d4c0c78e5880d301a47498f53032e374a034c5a30336067c6bc405f8746099436590e323c6137438c871323ae0e7447f81b702da1f2402e805f02a61dec0ca405fa48e037c4cf862880bb07a41a880ab051a0fba028c0130e36011e08c80130042011c06980bb00d201441e383c50af6026445c85b505ce01e40ce4051817601a438c921900a200742da82e700ba017c0da8177036e41e4962861f00ce22ac207836c80bf007402e92fd0e324a4c10187910e260e6202ec3ef02c20672023c1190042004c03a80d3078e02ec02e83c706ee02ec034804700be01e60ed81d903661c4c19b83332602227202fc0bb00d20ddc02392fb017601a41738271017a1d7403c405b952e2d9c62280c71961011e17385b504e202f41e3805b06f64afc091888107be245c3899357008e1c644be92190f2248bc58d8aad1a0e017c62e40758232008400980bb00d2007403a80d3002501e64b983e300f1007605386e9003901d608c802100260374060406980d201d206ec0bb00a216d4173871306a217d497e8e770bd603563c88aa88183046401080130176014408c8021002602ec2da82e701820da406a83510bea272479d40d58e26004a068ccc918b208cc69440c18e260d442fa8dbd1df2061479d40bb87460994365871323ae0e7447f90e307961f240db80bb06a247841f740ab86a217d404480a5071a2cec5aa868716ed02966e782c51e9502266838bbd028232c203cc09106d219d200ed217063a094c2b3801d0c5101d636485cb0a0e19a445f8c4b063a1b82034c6e90d92172c283882b21620c74946405b8b8e05fc84c401380b6239c009405d84d6204c378847305ce113c03c8215043607d402e405f815211e41b8405d915615fa02dc4bd006101461e580d1102601e4341824318220a72018c7bd00b60464009802100a2017c01883c700ba4adc1b7916700ea05b458a8d01077601a43718ce680d316ac66340318062339c03483cb0f724adc62b8bcf1a6634041b785af07721b6c0864069970200c439492b3162a2f3c6998d012022179441288eb1ed900c63a786e90062339c5c08bcf162a1cac9598d010a4617947b688eb104a3bb42028d27040a1cfa02fc1190042004c02d877f00a335045c3838d1386017c1e3916300ba432403a8b1d05ba01441d682e7153639e2028c05f1386017403a8b1d05ba33bc8b28d090a4634ec39783c706de05b48bc9163219209c45c3838d238a1c54697863300d2317c23e85070d9a333454d86c501121f940d581af03a20fdc1f280a50c5201440ff8e8a81131cbc44d886f21de03fc29991bb081614fc25b80b71d0901a62d787cf111a222c448912511421fa435a8d3b0da634bc31988c901fe1c0c31d849505f606ba02fcb87138226f467784bf17ae1ccc0448d3b00be2c741e5881300f21ee495b8c5f22f201a4684405f8da60cec178838d05ba0edc47a82070cda19ac8a78563104e209412e8811107a0acc1fd81d503a6017a044cb8717ae0cec1788cef0e660e340188b1d05ba4acc8bc8d090a4602241d682e71aaa0e1c666408997ae2c741db86e906760bc41c691030e2a317c697862d0f5223243d8883b111620541fd87cf03060c1a03ac3c706de05dc40986f1078a0e041d68485052242ca034c0dd0a462f5c39982e1044e09bc0b687cf11163bb41e440658bd6293202dc05b05dd00460088b2506822d8a02dc77700b500c637490c3006101768b2805c80b7004c010811900b603b4032878b0f7233a462c852325a201d2032c1190042004c032805b0b620e543a680ed0f1633a469a8b170a461cbc0348bd1078e458c1b790c902da01d462c8507199217ac04483ad05ce16d473c4089a206022416f87568113237c471886f0fce47f40d7840b228901d644392cc80d318bc178820706760edc133405b8f16016c5c140658232004c01080ed00ca161c2d8805d0f1633a45e885230e661c5435981591a51017637490c3020e0f1c8b1807502960172032c78b00b7340c8b2805a80bb1ba486183c70286458c03a85d3113d016e1ca8d0322be01a2018c44f0796034403c8031043a072c0bd81dd08762562023c27122ae4d0c0238435043205dc09b81ce808f455c9a1843b00c9010e88480208027008488480210026)))) (q (q (q (ReplayFast.packedGroup 6 0x24e000800902721e7401b83a9002604f429d87bd0ed21db435381c1038a166c0578191022200542e98629019212bc96983f701b900de01b802180420ea201bc00f0002002409a90cf00121e740c4803583821db40124009800200241d49109014600da004c035001e000400491090126028e8a087bc81274ae42a8400980b6003c01a80f90002004c01b91410f7a464c3b488e70eda484c90e82ed0d4e06dc0de8551055e166c0f5800900e6010c00885ab208240e42628e28806f003c01a926d2326009201ac001006a450407d8001006a45040718001006a450402d800f00261ef48c982e7243a239c8a091bd1dea02ac2a8803724ba00fc4df40378c3600dc494818b0df6063415c403781ea23ec098864a806b000401a83a901da038a01ac03511ce009201ac05b001e000401a8111035200940518097050e464c3b4910924ba0a0c1498551262e499c009803f0f661ae43cb8715053100d6010805b09ea003c0008013004a464c8de87690eda484c0559267212e1a8435381c30aa21ae44b782990e6a17542aa830f258212dc3a182ed050e08b401b8093121a0fdc01a8f951ffe3ff437d863481273d9470682fd1ebe13145a040459eaa066474a400f800214ec007812f03b2076c02287350ade450405381950a9e1d2c0d981b90376021433f906711960dbc1d48013012600241ef806c812717cc30f85d302ae1244074812d07be3f2471290232042036c2628092808b03ec02241458bea00440398ea9008501b674c8f0f031e4092022c12f008a005e0dd8016808b038c022404984ca470a022c12f00260514022805b033e165c03687bd2426012202dc0a700010116097819f001e04bc0a292fd0026076c2cb80090f7a464c8de876911ce484c4998011008616ac02d81df008905160978001028a003a0cfc1b7002d065e90987bc82af3ee47838e8920023ffc7fe87010a5a13fa0a2c61d0aa104be000800f07de0ea41d68265028a05fc097856f120a4504312854f0e96174c09a81fd0a221b3411141458002003c053812f0ade24143128015046d04be1f780fb8752038e88487bc81a7165c0ab80e280cb054c0ce87650b69005e3b687bc801f00040698017001e0ea407681b303760dba007c00f00434424012400f802e008409780650002034c0538013004a464c8de876d242608a422a81bb036e06f461e81f3001e0022045c3f500c5005e07d83ef075231340bf85d1002e022a07dc001014e07cc68c8075002e0682069c197025e008434d9193237a239c3b69109242608a407d81bb037a0ea4009814501a6180c14c419b82f217d42ed85e100220d4c03941978d36442418d404b84b6012a08bc117032b153c429874a832703bc0aa418d8e76029200cc5f10032225a0c5ce9d1bb6065c7af418983e604420c3c1f3012104ce0998c1e820f041c6d740c382de030a0c2c101191e02b20c1c7c306560af200ac4ab212a00542e9415593322632076c03b0aa10116022822a801f018c0aa80ed031636346b6800f1b7501c607a80710f9902660f2919480930d44024815b0132391c2c48010830317d42f0807282f32c9c40740ff86a2054c03d80a5814a1f2c07f41559c7a39d46fb800f1cf103960728199109102f605e8e9481ff03fc7a540b186a202c20a6c22b205a08a205dc21f00f6023a01cc0c9007240dc05d41138226166a074c155029a3a7a06dc0db01d2389a0bbd2b5254d05d61c682b482e30a2414d86ac82d7251415c40b5887200ca036cddd00da3c52029c4b1114a02d2023c053086e08644884043808e010c5a8415f90a201ec0adc64502b6064c0c78d7882b736540d28e4482b307dc10981e682af01d403dc07b002105468fd83d8829f04f409a834e8177203c164896512ce02ea03dc0730bce17d2039c07b00e618520a5c0110b5e16ac0238b38804719a43d984b308fe008a0a4c1cd039604e46b141098212196413c41438bde04740f381dd11aa10f42038924820f041c6c181851c99041e0cb81831b3903260648106824f35ac6fa81971c15046e126814f024d04165c5830517a1027604e811a807304147b04037806e00e4735414181ea0b043e64127824e3d4209bcbad1139049e0a681511cc1024e22c84fd10fe024a090c28704ea079a08dc5510272060208cc3d1153d045e2ba8573010d043e188928e821b04f41e89222820f21f47af4105988e3c4a069cfff1db63f3c0698e2681ff14e472c40ed9d7a38040078ef681cb39140c38e5881bb3b9c7068f5b02e23d72069c00f1f5d032606481870332392a064ceeb031a397a009c38d0025016e714805b1db9031e16d82d28183482c66340bd9eaa065c6ea40bb88b21eb2057cf071d12060c7a540ab838e24cc0c840a78246048490d929a812711642b4407f86fa275a021c3411641008603f92608013400c783818f1d110006004804323d200843ca9193237a484c0008b33156a2d645958b7907a6029a021c009008600040048795232646f49098ab501262d645958b7916c2190c053c8e71685026678b8ea30316377a049cb610bae2d6203dc073168901c607a8d1f094501b60c58ea080030024000879300850186250806080d701f431f40639cf236fc0c58efa800300241c688e72326484c8de876d079e00043ca87130f1a2f3c60c833b0e21017e1738236808f) (ReplayFast.packedGroup 6 0x1161ce91d70382154201bc00b000a00248ce871311ce005c3c88037003a00ac38c816d209e04ca01bc001000a239c004800b0e26005c3c886290a1646a48ce918f0d96004401592fb008a013c09a81c1027e069c82785f5006d01162a9809d09a60542015c001000a239c0048713014e087c014d04f0be900469af87cd02921bc41ec4005800200240058713000a22c42e388d30eea03740538595091620a42b886ab02fa005c00881db036615542a88463062605648bf40118b8e1c643ba810b103e189c2b680df0986145c4b980d70af900160058001000a00a40d980110c421542008c0110002001401481b70eda06cc004800b03b2048c38980450b9612c41188550802300040028029036e1db40d980090016076409181db0e262f14065809720e6172c47f80b7051215442aa803f0ada0c4c22182a5002e1e443bf80111552069c745402980020024005800503b2048c0ed871300524424015861f0c42057c02480550aa100ae0048029073a4424005800503b2048c0ed87130056057c2e58045a09e17d4022402ba42e1b24015405583760dd2015d217213a172c01584830e32082431140298012002c00281d902461c4c01480550ed21db40dd81bd00b2036430e81f102b62144039814b00ad01662a8800080ab005c82787910bea2aa46658c1f01863912014c0050002002400587130052464c8de87690eda1a840dd80550ada006c38c83a7052a0a3c34088290aaa0c0492f4055800a000401480438eda00ee0dd855080530004004800b000a076409181db0e2600a430f86210076485c91d86cb0b4a153a01dd07300ee129c1478017209e00443c885fd199500a6004800b000a076409181db0e2600ec30e8719008602e490b809b0d961d7c14780170052413c3c888fd15521a043e140438012002c389800503b2048c30e907300ee0a3c0088017209e1e440448aa90bda332a008c04300f600441fa808080770024005800503b2048c38986230b96005c3c8904f0bea00ea014c0170f220f640d3904f005200de5548e8a80530f6403d83df07d604b44fb9026800b0004004800b000a46f43b69109014e00a401b81c1007e015434f862480ab0004002876d0012002c0538029006e070402a861b0aa1015600080052212002400591bd014e1db40148037007e070434f8628806f02443ae81908053000400291090eda46f40058029038200fc34f8550805300040028009014e1da48de91930e2600a4088807518aa010c00885ab034100a600080090016172c014861b01ee431c2a740298012000405387130eba1c640648681018e1bec15c873b00e100160048713000a4bec01480ff0eba00da022c0390f2200ee64b8aa9241e317201cc2b9091a2f42014c001001600a42b680050012028c3658039007e358c09c809307b200ec313875f01be155403086eb088500ee00480050016028c0008039007e358c09c809307b200a42b685cb014223f44df4039814623fc1d1924701ea0fba01bc06900f6219a019cccb00aa307a014c0090016001497d87130c5218940fe875d01fd0016004800b0e26001490d80d30176172c30d8029073a02fc3db80090e261c6406b86ff005f413c90c40298016002438980d30b964d7c0e5810f002e1d640a086ff0e32035c34086eb0f99005e15c877b01290016000800900161c4c31486250b3a172c007879d01764d7c1298005212a48ec0e586cb073a0214230846f00520ebc08791b50e32089c1008141053e0ddc00b904f0bea025473986670f22193c69c4017828a413c333820b012a02244be8aa7070e12b2007c1c70aa603c4244400b80121c4c0059213001d002e00487130016239c007400b80121c4c00b800b036e1db4007401b8ebe07ac2a8401780121c4c00580090002005c00791bd0eda44240e0875d24ba00fc2a883030aa9005e017935123a6005c8c982ed07dd005e00592fb06ae006c004805906ae002c97d875f03fa1ae400b80450c06181c7a7402f80160004004805925f61d7c2a881c10eda0d5c08081fd003702940c081528017002438980010016003c3b681bb194a1542005c0090016239c070400b801200bc3ce800b043e023c38980e28017006c00080390076002c15c87932515006e0178001027200e4969879d026a013c004803302ee1c4c00d935123860dcc107807f016200dc05740598d421da4007403382221c4c91293510226173c05980590066098c007876d02420fba01cc039005e1e7400487130eba01d40568178807300bc3ce80090e2600e40c2817900e30394057403980121c4c01c8933001d00e6004839d000200bc3ce871302221d6408d853b03960fbc07a80710582044c2e784ab21d20404064822d02f205d499e8038805f0024000802f014e087c0c8808f01da038e0cd8b57006d00be01780e18e26003a03ec5bb0fbe491c03e8515044a44ba06ec8b1074e1372055d37d242e00ac2e586c90cd21c643fa40a38c6e466c2b34093839a03ac9af831120e6098414785710aaa15442318313054a110a01bc01102f2176403940178f0217d2007c79306ad0026000800f0012013c09a8037002e15bc2a7874b04a205cc23289111209005e07180370002002409a804f001e024c07c80170ade49f408b40178012005c049c0370002002409a804f001e024c2b780e11209)) (q (ReplayFast.packedGroup 6 0x1bc1258161001e1c6400b801b002a0e9c2a8875b120219bc88381f104c216540db800c802b000400480050a4e05949ab930106a204f4981889d001e1c6400b801b222a058490985bb002213742a8910703e2005200bc0010012001429383510c3a41da00ac1b707a200360068014802300140048165000203cc293935706a24c0488a813d0b76484c44e81610022044c0078719002e006c9af907d002a15440f8808280371b242a8855503e20c640114017801e000400480f3000a05942938351222a4c0444e80110226058490985bb26ae187c2e5935f20fa00543e1904f01a900568278c591a06306c6648fa3162d00460db910680130044389801b001200540088719000a07fc0b48557000202341a88359027a16ec9098d25049614040d4809112e60e9c0b686fd0aaa19bc2ca831905d6413c00e40158022001400481690672000400b856f0ada0d44981813d0b76484c44e8015227e46748398377220e0ebc1e8904f003e1e445548b1b183e058c5c2401f9a06324c60d8cc900962c5a00dc0110eba00040028009003615bc1a89213002207fc046861b2436172c981813d002a2a2c0b483590e320d74017401b801200143a380052346002200bc747234500569af8450802300140048747001d002600280010012093c0a78550801f00140cb83508013003c3898011000200540088001014e00240c883a9075a09942a881c506e900460078713002218943148001000a029c00480170aa204f409c8135038201ac00181370eda04742a7801b02fe05ec2e984a9028609941b580650a8d006e1d4854707c6067200bc0110c4a18a40008005014e00240c881cb047e0ea41d6824b06ce19bc150859b0952174a00ac1bf0aa100460078713001e004401a80588023000405380090e26061a007c005000241dc1a8400b807a04141e1803d060a2b12004c0050002002483b806b248e002c31484ab0c49002e0048005000241dc1a88713006a1542004c005000241dc1a8800b0c520024312400b800a000402d907706a2002c38980210221002e081835080131c4c00a400580020014004801b000200142dd800f027a0ccc1e883a705ce0fba004c001000a16ec00783a7027a029c0048147038d0026000800500120f443cf40098002002400580050b76003c1d3807f014e01dc90b811f05ce022a007c0050002004400d800b00120004007918f000a16ec00887df027a029c08c919d00fa41dc00b861b00d20fd428a801f12e5005e00580090002003c8c780050b76004409e87df0a2a189c3ae801f07dd004600780010016001405380090276004400b81bd0f3d005e005800100120014007813d014e04ec00881db231e12fc90985bb0e2617cc29d80290056155c30e81f10e32019c28a890b0d0244bc121904f002e01e42f888950faa060c6818c1b02de034200bd04f07ea005c554833c8057000483b8004802304f4365919d0392071c02680cd019e4d7c05a912f04ea0262007c0050002003c008801b836e1e7a008c0090002001400590770ada00442e390dd10521a3452b912e80230004004800b000a003c83b80a70022006c30d80df098625cc1fa80688037003c0008005027a16ec01f833307a2002400580a70022028483b856d02da484c38986270eba15548978443209e0fbc18f80a507d6005c00d401d81a2340a00dc0331a0d005e3c88016801f0004004800b000a04f405380110d96484c389800f03b641dc2b6861d03e2006c2aa879f225e0f440848275008e1bcc8bf817102b6003415c904f002f0d0c5c1400f827a07240e3810d0122087c76b800f0ada186c1b0801705721cec0aa80ef05fd005e38086fb03260c9a007c00f0c51004636585bb027a44fc2e58719105215c42a885550f3e44bc2b6831907a2295c00881b7007e189c22182190a05004609e813b00a61884288809f038d0016004800b0e260014473918f00220764091801702da06dc0da8029178a00ac8eb801c805319a437087190631005e004800b002207640918713000a239c00b80ab0032007682785f500721e445568aa918ba02a46bc40198b961b24466401780020024005801103b2076c3898005231e239c1ce80170f22006401592ff209e030c60f40198d961c4c83985cb0cd201448df85070f721c6441488cd0c4611a40a68681010e428c1478254802300240058713000a463c473919d0032486c014816d0022007482785f5011200e4052879106ee2ab45548ccb0a6a3172008c011005205ec0b680090016006490d8005233a1c4c8c788e70d960e8c1328719262e413c02e4029802200240058019243600148ce839d0b42007402f40118012002c00c921b000a4674389918f11ce00ac0b680290022186c1d381108057005c3c8904f011227545c28c1f18ba333c2fb802c8023002436580010016006490d8005233a463c47380290c361434008809080530064000800511ce09dc09c92d3001600248ce84e126be00aa00cc005001600248ce80010e26463c47384bf0be614ec01b8045003a01240b692fb005206fc82785f5011200e405280bd024e1e441bb80191552332c31c8c5c80530004004800b00924bec002919d006e011400e86290e26239c2a984d9008200a40524049800a002c004919d000200dc022801d0e26029c2d08107043e0b9c39e816b064d) (ReplayFast.packedGroup 5 0x3b6429f8ed48013486c00492fd0c49010e50880071491010622392ef057100e64f5803913d61c4c3c589ee805f1e5400e40258f26007200dc1250035007652a801d1321001e02480030092269c0248007008a01042ce8025237a11dc3c58a6b0e2a00bc53140258f1628da003c78b0f220124539804b000e013452180430049013602480412212484c8c98a09237a27f40fd92ac80972644024c791008e1c4c0208477008a23cc4698a4b0e32298451a85a7005e46f453440478f2200a6389802880831e2c02040458f1613c4020ca270f221c4c5124015947e010400a8713148101063c58a42805b169c31286270aae13ac0164031806227ec018834313c500f638d803d000228ca01ec77f221212f40008a388013486c97e800880731e44015403786f207ba006cc31006e30d4389800c806f1e2c61840358ade003a016c6bb005900ce2aa858080630d0419d802a805f1994679402d8a4211e48d9402b800227b2014ce7b14e9006e00d8600804b15bc31240078ade001a011c0090c49007600e82c90ea9007e38d8000803b00745a787170251007617c8001145d006e2a28543202900461f585648013002400d80112426171c00589f5145a1c4c8848a4b1972280200dc009001600448c989df237a484c2e591090e261db41d7800f140e096c00d8cb90f2227e200dc7510572285c4fd8a6905ba11e435a88b6801f003c51940118016004400bd04f13d229d2008c7130011003e3c88a34801b1e446194009801a44249099193237a002c0078011002e46e40048783140a27e41bf82e2801f002c314800d237a442490991930eda1da400786a9003a1ff42e984ab097a0ea451880c5003633fc00f8a6b13fa0aac537401f80121e2c18a89f8803b00340059109237a464c90988e7255a007400f8a42803b007453589fd144e0f4c504402188c234c200fc78b147d0076004878b144628141e989f8803727843c589dc802f27843c189dc802b1e4451f4013934e19ec5374011934e0ae2007c0fd12290036001800b897a0002004c78b14cd001606082b88007000c5ee8a7680071dfc39c4001801a1c4c000800d014e001400481650006002c2b78551027a06ec0d991a106de004c1d4812b07c6018a005c005001200c4909802480070004002800d014e1cd4004816501e64a042b78551027a06ec0d981b9029e468496e8003026e1db4116811d0e2a153c1b7831900260ea400781130015003e073855900d9002e2f9859d0c3e174c248800b139e40f437e8fce8017002c6ae8fc9204240a406d82cc801b0014004816500020044293935706a24c04981911506b204f42dd9213113a))) (q (q (ReplayFast.packedGroup 4 0x28143178723006d00363c88016801300340008009097a1c4c00f86230eda06ec2a88021242600c41a8801b00290036006800100121c4c38c862102ce1da43b687b303760c642348032801b00044738719003e00040048713001a46f40208681210e12f497e800f000d003600484bd25fa00043898719003e484c8c9803106a24ab48de80270c460ddc23385fd007a27fc44289f280130024006400fa42600c41a887c4801312f400f801100121c4c38c8001237a189c3408041242600c400783511d2e40742538e6e80231c6400088d30022003436490730ed21db43538369007e143a008c019001b189c0088624800f28cc003800c80231c4c00088e70e32007c00088d308e200d40218011142a00b452f401980320a5c315401980321c6438986c9092200a400f8001097a00e42f9802b237a495431280410d0200d4909803106a23a5c7868f57022a375a015c5110ed2189435386ef02ba143c99481c6805312f40044001805212f4000802a805312f43bd8001005100ae0238a70802f001c50b4005800a00463c88017002246f4909919300560be40008a6913f64ab447a8719088d00ae25e802a802f002c00b40118f161ef43b491930dce44249098791230a090469b8b1917a60044161400585721e1c0024031800200c200dc01b0c02) (ReplayFast.packedGroup 2 0x484c8de92ad13f20c545334005803a00bc3c680088007001401140018002000a008c00113f9003e0008a6a801b00045134009800229ba003c0010025001601d80010ade484c1e7800480031c4c00f80250e26000400491bd0b96007c46991930eda239c95683af000e010c38d91090a4200e40068a670572)) (q (ReplayFast.packedGroup 1 0x48848007000a00040048cff00060054006921300210036473800d232646f495683d3001d00260008cff06fe1e2c00440038eda15bc0014009a326) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28148 : (runProg 6 (evenMask 217) (s28148,get4 s28148 0) p28148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h111 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z7692,(R u1 Z4 1)⟩,⟨Z914,(R Z4818 u78 78),Z914,Z914⟩,⟨(R u1 Z1666 1),Z5563,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6922,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z171 68),Z3729,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1104,Z5074,Z1104,Z1104⟩,⟨(R u117 Z1905 117),(R Z5734 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2713 u120 120),Z7112,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4026 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,Z5290,Z1302,Z1302⟩,⟨Z2054,(R Z5833 u120 120),Z2054,Z2054⟩,⟨(R u64 Z2879 64),Z7337,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4641,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1505,(R Z5413 u120 120),Z1505,Z1505⟩,⟨(R Z2292 u106 106),Z6742,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7479,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3572,Z7735,(R u65 Z23 65)⟩,⟨Z961,(R Z4852 u78 78),Z961,Z961⟩,⟨(R Z1762 u106 106),Z5586,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2498,Z6978,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z219 65),Z3778,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,Z5178,Z1125,Z1125⟩,⟨Z1954,(R Z5759 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z7133,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4213 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1351,(R Z5317 u106 106),Z1351,Z1351⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3000 57),Z7375,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z668,Z4702,Z668,Z668⟩,⟨Z1533,Z5462,Z1533,Z1533⟩,⟨Z2350,(R Z6776 u111 111),Z2350,Z2350⟩,⟨Z3337,Z7567,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3632,(R Z7763 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4873 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,Z5684,Z1813,Z1813⟩,⟨(R u122 Z2600 122),Z7053,(R u122 Z2600 122),(R u122 Z2600 122)⟩⟩,⟨⟨Z281,Z3829,Z281,Z281⟩,⟨Z1164,Z5219,Z1164,Z1164⟩,⟨Z1982,(R Z5780 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2762 53),Z7186,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z546,Z4311,Z546,Z546⟩,⟨(R u32 Z1401 32),Z5366,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2195,(R Z5871 u120 120),Z2195,Z2195⟩,⟨(R Z3076 u58 58),Z7427,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u79 Z743 79),Z4731,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1568,Z5491,Z1568,Z1568⟩,⟨Z2367,Z6820,Z2367,Z2367⟩,⟨Z3386,Z7637,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3684,(R Z7843 u111 111),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R Z4891 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),(R Z5708 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7077,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u4 Z346 4),Z3877,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1209,Z5265,Z1209,Z1209⟩,⟨(R Z2025 u111 111),Z5809,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2820 53),Z7281,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4545,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,(R Z5393 u120 120),Z1471,Z1471⟩,⟨Z2254,Z6497,Z2254,Z2254⟩,⟨Z3211,Z7448,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z840 65),(R Z4782 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1614 32),Z5531,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2409,Z6846,Z2409,Z2409⟩,⟨Z3445,Z7660,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3534,Z7701,(R u1 Z8 1)⟩,⟨Z938,(R Z4824 u78 78),Z938,Z938⟩,⟨(R (R Z1706 u105 105) u113 113),Z5569,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2465,Z6934,Z2465,Z2465⟩⟩,⟨⟨(R u1 Z176 1),Z3735,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1110,Z5109,Z1110,Z1110⟩,⟨(R u117 Z1913 117),(R Z5743 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2717 u120 120),Z7118,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4037 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1313 u58 58),Z5297,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2060,Z5837,Z2060,Z2060⟩,⟨(R u57 Z2922 57),Z7349,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z656,Z4665,Z656,Z656⟩,⟨Z1510,(R Z5421 u106 106),Z1510,Z1510⟩,⟨Z2299,Z6746,Z2299,Z2299⟩,⟨(R u64 Z3278 64),(R Z7486 u111 111),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7739,(R u65 Z29 65)⟩,⟨Z968,(R Z4858 u78 78),Z968,Z968⟩,⟨Z1776,Z5662,Z1776,Z1776⟩,⟨(R (R Z2505 u111 111) u128 128),Z6997,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨Z248,Z3786,Z248,Z248⟩,⟨Z1129,(R Z5188 u120 120),Z1129,Z1129⟩,⟨Z1964,(R Z5763 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2745 117),Z7141,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4238 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1364,Z5322,Z1364,Z1364⟩,⟨Z2147,(R Z5859 u120 120),Z2147,Z2147⟩,⟨(R u57 Z3010 57),(R Z7392 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z672,(R Z4713 u120 120),Z672,Z672⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5470 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2354,Z6783,Z2354,Z2354⟩,⟨Z3352,Z7576,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,Z7797,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4879 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z5690,Z1818,Z1818⟩,⟨(R u122 Z2606 122),Z7059,(R u122 Z2606 122),(R u122 Z2606 122)⟩⟩,⟨⟨(R Z306 u15 15),Z3837,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1175,Z5233,Z1175,Z1175⟩,⟨Z1992,(R (R Z5785 u106 106) u120 120),Z1992,Z1992⟩,⟨(R u117 Z2787 117),Z7220,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4358,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1430,Z5372,Z1430,Z1430⟩,⟨Z2210,Z6121,Z2210,Z2210⟩,⟨Z3098,Z7432,Z3098,Z3098⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4753 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1592,(R Z5499 u120 120),Z1592,Z1592⟩,⟨Z2382,Z6825,Z2382,Z2382⟩,⟨Z3415,Z7643,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3694,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),(R Z4895 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R (R Z5713 u106 106) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z7083,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1231 u120 120),(R Z5269 u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2029 u111 111),(R Z5813 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2844 117),Z7298,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4569 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,(R Z5399 u120 120),Z1476,Z1476⟩,⟨Z2267,Z6719,Z2267,Z2267⟩,⟨(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z7455,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z864,(R Z4794 u78 78),Z864,Z864⟩,⟨(R u32 Z1618 32),Z5539,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2418,Z6861,Z2418,Z2418⟩,⟨Z3458,Z7667,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,Z7710,(R u1 Z14 1)⟩,⟨Z944,(R Z4841 u78 78),Z944,Z944⟩,⟨Z1729,(R Z5577 u120 120),Z1729,Z1729⟩,⟨(R u64 Z2470 64),Z6944,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3741,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1117,(R Z5156 u106 106),Z1117,Z1117⟩,⟨Z1924,(R Z5748 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z7123,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4162,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u122 Z1330 122),Z5305,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2071,Z5844,Z2071,Z2071⟩,⟨(R (R u57 Z2929 57) u58 58),Z7356,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨Z660,Z4681,Z660,Z660⟩,⟨(R u32 Z1514 32),Z5430,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2320,Z6764,Z2320,Z2320⟩,⟨(R u64 (R u32 Z3282 32) 64),Z7508,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,Z7748,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z4863 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1789,(R (R Z5668 u106 106) u120 120),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7010,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z254,Z3792,Z254,Z254⟩,⟨Z1148,Z5199,Z1148,Z1148⟩,⟨Z1970,(R Z5767 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2754 53),Z7150,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z523,Z4250,Z523,Z523⟩,⟨(R (R Z1389 u89 89) u123 123),Z5333,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R Z2157 u58 58),(R Z5863 u120 120),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3014 57),Z7401,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z678,(R Z4719 u120 120),Z678,Z678⟩,⟨(R u32 Z1554 32),(R Z5477 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2358,Z6789,Z2358,Z2358⟩,⟨Z3359,Z7593,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,Z7806,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4883 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z5700,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,(R Z7065 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R u79 Z327 79),Z3854,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1179,Z5256,Z1179,Z1179⟩,⟨Z2003,(R Z5792 u120 120),Z2003,Z2003⟩,⟨Z2806,Z7232,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z4414,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1442 u96 96),(R Z5379 u106 106),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R (R (R Z2238 u105 105) u111 111) u123 123),Z6249,(R (R (R Z2238 u105 105) u111 111) u123 123),(R (R (R Z2238 u105 105) u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7439,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,(R Z4762 u78 78),Z758,Z758⟩,⟨(R u79 Z1596 79),(R Z5505 u120 120),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6831,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3422,Z7647,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3712,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R Z4900 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),Z5717,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z7095,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R Z5276 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,(R Z5819 u120 120),Z2033,Z2033⟩,⟨(R u117 Z2848 117),(R Z7304 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4578 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1497 u125 125),Z5403,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2275,Z6727,Z2275,Z2275⟩,⟨(R u64 Z3265 64),Z7462,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z887,(R Z4798 u78 78),Z887,Z887⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5547 u106 106) u120 120),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R Z2426 u15 15),Z6879,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3472,Z7674,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R Z7724 u111 111),(R u1 Z18 1)⟩,⟨Z952,(R Z4847 u78 78),Z952,Z952⟩,⟨Z1738,(R Z5582 u120 120),Z1738,Z1738⟩,⟨(R u64 Z2474 64),Z6972,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3756,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1121,(R Z5174 u120 120),Z1121,Z1121⟩,⟨Z1945,Z5752,Z1945,Z1945⟩,⟨(R u53 Z2731 53),Z7128,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z461,Z4178,Z461,Z461⟩,⟨Z1343,Z5310,Z1343,Z1343⟩,⟨(R Z2080 u120 120),(R Z5849 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u122 (R u121 Z2977 121) 122),Z7360,(R u122 (R u121 Z2977 121) 122),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨Z664,(R Z4693 u120 120),Z664,Z664⟩,⟨Z1518,(R Z5454 u106 106),Z1518,Z1518⟩,⟨(R (R Z2345 u111 111) u125 125),Z6770,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3319,Z7522,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,Z7755,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4867 u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1802,Z5678,Z1802,Z1802⟩,⟨(R Z2581 u58 58),Z7041,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R Z276 u78 78),Z3806,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1154,Z5206,Z1154,Z1154⟩,⟨Z1974,(R Z5774 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2758 53),Z7168,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4297 u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1394,(R Z5353 u106 106),Z1394,Z1394⟩,⟨(R Z2162 u58 58),Z5867,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u64 Z3069 64),Z7421,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4726,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1560 32),Z5485,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2362,Z6806,Z2362,Z2362⟩,⟨Z3380,Z7633,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3674,(R Z7834 u111 111),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),(R Z4887 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R Z5704 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z7071,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z339 4),Z3868,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),Z5260,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2010,(R Z5798 u120 120),Z2010,Z2010⟩,⟨(R u53 Z2810 53),(R Z7245 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4502,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1446 u96 96),(R Z5386 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2243,Z6469,Z2243,Z2243⟩,⟨(R u122 Z3201 122),Z7444,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4768 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1601 u96 96),Z5521,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2403,Z6839,Z2403,Z2403⟩,⟨Z3428,Z7654,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3722,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,Z5067,Z1098,Z1098⟩,⟨(R u53 Z1879 53),(R Z5728 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2694,Z7108,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z377 68),(R Z4001 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,Z5283,Z1288,Z1288⟩,⟨Z2044,(R Z5828 u120 120),Z2044,Z2044⟩,⟨Z2871,Z7332,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z638 79),Z4629,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1501 32),(R Z5408 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2287,Z6737,Z2287,Z2287⟩,⟨(R u64 Z3269 64),Z7474,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z895,(R (R Z4809 u78 78) u120 120),Z895,Z895⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5555 u120 120),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u64 Z2457 64),Z6897,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3498,Z7683,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,Z7693,(R u1 Z5 1)⟩,⟨Z915,(R Z4819 u78 78),Z915,Z915⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2462 64),Z6928,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3730,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,Z5081,Z1105,Z1105⟩,⟨(R u117 Z1907 117),Z5735,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2714 u120 120),Z7114,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4029 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,Z5291,Z1305,Z1305⟩,⟨Z2055,(R Z5834 u120 120),Z2055,Z2055⟩,⟨Z2882,Z7339,Z2882,Z2882⟩⟩,⟨⟨Z653,Z4650,Z653,Z653⟩,⟨Z1506,(R Z5414 u120 120),Z1506,Z1506⟩,⟨Z2293,Z6743,Z2293,Z2293⟩,⟨(R u64 Z3275 64),(R Z7480 u111 111),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3574,Z7736,(R u65 Z24 65)⟩,⟨Z964,(R (R Z4855 u78 78) u120 120),Z964,Z964⟩,⟨(R Z1763 u106 106),(R Z5653 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6980,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨Z225,Z3780,Z225,Z225⟩,⟨Z1126,(R Z5179 u120 120),Z1126,Z1126⟩,⟨Z1959,(R Z5760 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2740 117),(R Z7134 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4214 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1358,Z5318,Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z5856,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3001 57),Z7381,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z669,Z4705,Z669,Z669⟩,⟨Z1535,Z5463,Z1535,Z1535⟩,⟨Z2351,Z6777,Z2351,Z2351⟩,⟨Z3339,Z7568,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3633,Z7764,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4874 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨(R u122 Z2601 122),Z7056,(R u122 Z2601 122),(R u122 Z2601 122)⟩⟩,⟨⟨(R Z302 u15 15),Z3830,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1169,Z5220,Z1169,Z1169⟩,⟨Z1984,(R Z5781 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2763 53),Z7190,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4312,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1407 32),(R Z5369 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2196,Z5872,Z2196,Z2196⟩,⟨(R u122 Z3092 122),Z7428,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u79 Z745 79),Z4732,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1571,Z5492,Z1571,Z1571⟩,⟨Z2368,Z6821,Z2368,Z2368⟩,⟨Z3390,Z7639,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3686,(R Z7849 u111 111),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R Z4892 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),(R Z5709 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z7078,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z347 4),Z3878,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,Z5266,Z1211,Z1211⟩,⟨Z2026,Z5810,Z2026,Z2026⟩,⟨(R u53 Z2821 53),Z7295,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4546,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,Z5394,Z1472,Z1472⟩,⟨Z2264,Z6517,Z2264,Z2264⟩,⟨(R u64 Z3219 64),Z7449,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4784 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5532 u106 106),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2412,Z6850,Z2412,Z2412⟩,⟨Z3451,Z7661,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R Z7702 u111 111),(R u1 Z11 1)⟩,⟨Z940,(R Z4825 u78 78),Z940,Z940⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R u64 Z2466 64),Z6935,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3737,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1113,Z5113,Z1113,Z1113⟩,⟨(R u117 Z1914 117),Z5744,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2718 u120 120),Z7119,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4038 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1314 u58 58),Z5300,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2061,(R Z5839 u120 120),Z2061,Z2061⟩,⟨(R u57 Z2926 57),(R Z7350 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z657,Z4670,Z657,Z657⟩,⟨(R u32 Z1511 32),(R Z5427 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2316,Z6752,Z2316,Z2316⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7501,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,Z7742,(R u65 Z30 65)⟩,⟨Z969,(R (R Z4859 u78 78) u106 106),Z969,Z969⟩,⟨Z1782,(R Z5663 u106 106),Z1782,Z1782⟩,⟨(R Z2506 u128 128),(R Z6998 u111 111),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z249,Z3787,Z249,Z249⟩,⟨Z1135,(R Z5189 u120 120),Z1135,Z1135⟩,⟨Z1965,(R (R Z5764 u106 106) u120 120),Z1965,Z1965⟩,⟨(R u117 Z2751 117),(R Z7142 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z517,Z4242,Z517,Z517⟩,⟨Z1367,(R Z5323 u120 120),Z1367,Z1367⟩,⟨Z2149,Z5860,Z2149,Z2149⟩,⟨(R u57 Z3011 57),Z7393,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z675,(R Z4714 u120 120),Z675,Z675⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5471 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2355,Z6784,Z2355,Z2355⟩,⟨Z3353,Z7578,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,(R Z7800 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4880 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z5691,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2609 u113 113),Z7062,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R Z307 u15 15),Z3839,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1176,Z5247,Z1176,Z1176⟩,⟨Z1995,(R Z5787 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2788 117),Z7227,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4361,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1435,(R Z5373 u106 106),Z1435,Z1435⟩,⟨Z2215,Z6123,Z2215,Z2215⟩,⟨(R (R Z3103 u123 123) u128 128),Z7434,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4754 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u79 Z1593 79),Z5501,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2388,(R Z6826 u111 111),Z2388,Z2388⟩,⟨Z3417,Z7644,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),(R Z4896 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R Z5714 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,Z7085,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5273 u106 106) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2030,Z5814,Z2030,Z2030⟩,⟨(R u117 Z2845 117),Z7301,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z595,(R (R Z4573 u106 106) u120 120),Z595,Z595⟩,⟨Z1481,Z5400,Z1481,Z1481⟩,⟨Z2268,Z6720,Z2268,Z2268⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7457,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z879,(R (R Z4795 u78 78) u120 120),Z879,Z879⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5540,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R Z2423 u15 15),Z6870,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3469,Z7669,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,Z7713,(R u1 Z15 1)⟩,⟨Z947,(R Z4842 u78 78),Z947,Z947⟩,⟨Z1734,Z5578,Z1734,Z1734⟩,⟨(R u64 Z2471 64),Z6953,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u1 Z187 1),Z3750,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1118,Z5163,Z1118,Z1118⟩,⟨Z1935,(R Z5749 u120 120),Z1935,Z1935⟩,⟨(R u53 Z2725 53),Z7124,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z453,Z4166,Z453,Z453⟩,⟨(R u122 Z1334 122),(R Z5307 u120 120),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R Z2077 u120 120),Z5845,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u122 (R u121 Z2973 121) 122),Z7357,(R u122 (R u121 Z2973 121) 122),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨Z661,Z4682,Z661,Z661⟩,⟨(R u32 Z1515 32),(R Z5450 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2321,Z6767,Z2321,Z2321⟩,⟨(R u64 (R u32 Z3283 32) 64),Z7510,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7750,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1790,(R Z5669 u106 106),Z1790,Z1790⟩,⟨Z2560,(R Z7013 u111 111),Z2560,Z2560⟩⟩,⟨⟨Z264,Z3799,Z264,Z264⟩,⟨Z1150,Z5200,Z1150,Z1150⟩,⟨Z1971,(R (R Z5770 u106 106) u120 120),Z1971,Z1971⟩,⟨(R u53 Z2755 53),Z7159,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z525 79),Z4254,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z5336 u120 120),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R Z2159 u58 58),(R Z5864 u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3015 57),Z7409,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4721,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1555 32),Z5479,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2359,(R Z6790 u111 111),Z2359,Z2359⟩,⟨Z3373,(R Z7594 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,(R Z7812 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4884 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z5701,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,Z7066,Z2634,Z2634⟩⟩,⟨⟨Z330,Z3859,Z330,Z330⟩,⟨Z1180,Z5257,Z1180,Z1180⟩,⟨Z2004,Z5793,Z2004,Z2004⟩,⟨(R u53 Z2807 53),Z7236,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4497 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1443 u96 96),(R Z5380 u106 106),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6305,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7440,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4763 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1597,Z5506,Z1597,Z1597⟩,⟨(R (R Z2399 u78 78) u106 106),Z6835,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3424,Z7648,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3713,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1076,(R Z4901 u78 78),Z1076,Z1076⟩,⟨Z1865,(R Z5721 u120 120),Z1865,Z1865⟩,⟨Z2679,Z7096,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z371 68),(R Z3982 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),Z5277,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2036,Z5820,Z2036,Z2036⟩,⟨(R Z2857 u120 120),Z7305,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4581 u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5404 u120 120),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2276,Z6732,Z2276,Z2276⟩,⟨(R u64 Z3266 64),Z7466,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z888,(R (R Z4803 u78 78) u106 106),Z888,Z888⟩,⟨(R u32 Z1623 32),(R Z5548 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3475,(R Z7675 u111 111),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R Z7727 u111 111),(R u65 Z20 65)⟩,⟨Z954,(R Z4848 u78 78),Z954,Z954⟩,⟨Z1750,(R Z5583 u120 120),Z1750,Z1750⟩,⟨Z2491,Z6974,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z208 65),Z3757,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1122,Z5175,Z1122,Z1122⟩,⟨Z1948,(R Z5753 u106 106),Z1948,Z1948⟩,⟨(R u53 Z2732 53),Z7129,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z462,Z4182,Z462,Z462⟩,⟨Z1344,Z5311,Z1344,Z1344⟩,⟨(R Z2081 u120 120),Z5850,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u122 (R u121 Z2979 121) 122),Z7363,(R u122 (R u121 Z2979 121) 122),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨Z665,(R Z4694 u120 120),Z665,Z665⟩,⟨Z1519,Z5456,Z1519,Z1519⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z6773,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,⟨Z3331,Z7525,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3615,(R Z7756 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z4868 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1803,Z5679,Z1803,Z1803⟩,⟨(R Z2582 u58 58),Z7042,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨Z277,Z3808,Z277,Z277⟩,⟨Z1155,Z5207,Z1155,Z1155⟩,⟨Z1975,(R Z5776 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z7176,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z535,(R Z4298 u120 120),Z535,Z535⟩,⟨(R u32 Z1395 32),Z5362,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨(R u64 Z3070 64),Z7423,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4728,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1562 32),Z5486,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2364,Z6808,Z2364,Z2364⟩,⟨Z3382,Z7634,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3675,(R Z7837 u111 111),(R u4 Z151 4)⟩,⟨(R u53 Z1038 53),(R Z4888 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),Z5705,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z7072,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z340 4),Z3873,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1186,Z5261,Z1186,Z1186⟩,⟨Z2013,Z5800,Z2013,Z2013⟩,⟨(R u53 Z2817 53),Z7251,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4506,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z5387,Z1447,Z1447⟩,⟨Z2244,Z6471,Z2244,Z2244⟩,⟨(R u122 Z3202 122),Z7445,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4777 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u32 Z1611 32),Z5525,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2404,Z6842,Z2404,Z2404⟩,⟨Z3430,Z7656,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3725,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,Z5070,Z1100,Z1100⟩,⟨(R u53 Z1885 53),Z5729,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2696,Z7109,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z378 68),(R Z4005 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1296,Z5284,Z1296,Z1296⟩,⟨Z2051,Z5829,Z2051,Z2051⟩,⟨(R u64 Z2876 64),Z7333,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4633 u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1502 32),Z5410,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2289 u106 106),Z6738,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 (R u32 Z3271 32) 64),Z7475,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨Z901,(R Z4810 u78 78),Z901,Z901⟩,⟨(R u32 Z1627 32),Z5556,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2458,Z6904,Z2458,Z2458⟩,⟨Z3501,(R Z7685 u111 111),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R Z7694 u111 111),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4822 u78 78) u120 120),Z917,Z917⟩,⟨(R u65 Z1692 65),Z5565,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6930,Z2463,Z2463⟩⟩,⟨⟨(R u68 Z173 68),Z3732,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1107,Z5087,Z1107,Z1107⟩,⟨(R u117 Z1909 117),Z5736,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2715 u120 120),(R Z7115 u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4033 u78 78) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1310 u58 58),(R Z5294 u120 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2056,Z5835,Z2056,Z2056⟩,⟨(R u57 Z2920 57),Z7341,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z654,Z4652,Z654,Z654⟩,⟨Z1507,Z5416,Z1507,Z1507⟩,⟨(R Z2294 u106 106),Z6744,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3276 64),(R Z7483 u111 111),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,Z7737,(R u65 Z25 65)⟩,⟨Z966,(R Z4856 u78 78),Z966,Z966⟩,⟨(R Z1764 u106 106),Z5654,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6992,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z228,Z3782,Z228,Z228⟩,⟨Z1127,Z5182,Z1127,Z1127⟩,⟨Z1961,(R Z5761 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z7135,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z4222,Z493,Z493⟩,⟨Z1361,Z5319,Z1361,Z1361⟩,⟨Z2138,(R Z5857 u120 120),Z2138,Z2138⟩,⟨(R u57 Z3002 57),Z7384,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z670,(R Z4710 u120 120),Z670,Z670⟩,⟨Z1544,(R Z5465 u106 106),Z1544,Z1544⟩,⟨Z2352,Z6781,Z2352,Z2352⟩,⟨Z3341,Z7569,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,(R Z7766 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4876 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,Z5686,Z1815,Z1815⟩,⟨Z2602,Z7057,Z2602,Z2602⟩⟩,⟨⟨(R Z303 u15 15),Z3833,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1172,(R Z5231 u120 120),Z1172,Z1172⟩,⟨Z1986,(R (R Z5783 u106 106) u120 120),Z1986,Z1986⟩,⟨(R u117 Z2785 117),Z7191,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4349,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1418,Z5370,Z1418,Z1418⟩,⟨Z2198,Z5981,Z2198,Z2198⟩,⟨(R u122 Z3093 122),Z7430,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4751 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1590,Z5493,Z1590,Z1590⟩,⟨Z2376,Z6822,Z2376,Z2376⟩,⟨Z3412,(R Z7640 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3689,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R Z4893 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),(R Z5711 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,(R Z7079 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),Z5267,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2027 u111 111),(R Z5811 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2822 53),Z7296,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4561 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,Z5395,Z1473,Z1473⟩,⟨Z2265,Z6519,Z2265,Z2265⟩,⟨(R u64 Z3221 64),(R Z7450 u111 111),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4785 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5535,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2413,Z6852,Z2413,Z2413⟩,⟨Z3454,Z7663,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,Z7707,(R u1 Z12 1)⟩,⟨Z941,(R Z4838 u78 78),Z941,Z941⟩,⟨Z1723,(R Z5573 u120 120),Z1723,Z1723⟩,⟨Z2467,Z6936,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z181 1),Z3738,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1114,Z5137,Z1114,Z1114⟩,⟨(R u117 Z1917 117),Z5745,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2721 53),Z7120,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4045 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,Z5302,Z1325,Z1325⟩,⟨Z2065,Z5842,Z2065,Z2065⟩,⟨(R u57 Z2927 57),Z7351,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z658,(R Z4677 u120 120),Z658,Z658⟩,⟨(R u32 Z1512 32),Z5428,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2318,Z6754,Z2318,Z2318⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7502,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7743,(R u65 Z31 65)⟩,⟨Z970,(R (R Z4860 u78 78) u106 106),Z970,Z970⟩,⟨Z1787,(R Z5664 u106 106),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6999,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z250,Z3789,Z250,Z250⟩,⟨Z1141,Z5191,Z1141,Z1141⟩,⟨Z1966,(R Z5765 u106 106),Z1966,Z1966⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7143,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R Z518 u15 15),Z4245,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1373,Z5325,Z1373,Z1373⟩,⟨Z2151,Z5861,Z2151,Z2151⟩,⟨(R u57 Z3012 57),Z7399,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z676,(R Z4717 u120 120),Z676,Z676⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5472 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2356,Z6787,Z2356,Z2356⟩,⟨Z3355,Z7586,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,Z7801,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4881 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z5692,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z7063,Z2613,Z2613⟩⟩,⟨⟨(R u79 Z316 79),Z3840,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1177,Z5251,Z1177,Z1177⟩,⟨Z1998,(R Z5788 u106 106),Z1998,Z1998⟩,⟨(R u117 Z2789 117),Z7228,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4406 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1436,(R Z5374 u106 106),Z1436,Z1436⟩,⟨Z2224,Z6125,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7436,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4757 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1594,(R Z5503 u120 120),Z1594,Z1594⟩,⟨(R Z2395 u106 106),Z6827,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3418,Z7645,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3707,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),(R (R Z4898 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R Z5715 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2673,Z7089,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5274 u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2031,Z5815,Z2031,Z2031⟩,⟨(R u117 Z2846 117),Z7302,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z599,(R (R Z4574 u106 106) u120 120),Z599,Z599⟩,⟨(R (R Z1495 u89 89) u125 125),Z5401,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2273,Z6721,Z2273,Z2273⟩,⟨(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z7459,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z882,(R Z4796 u78 78),Z882,Z882⟩,⟨(R u32 Z1620 32),(R Z5542 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2424 u15 15),Z6872,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3470,(R Z7670 u111 111),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R Z7715 u111 111),(R u1 Z16 1)⟩,⟨Z948,(R (R Z4845 u78 78) u120 120),Z948,Z948⟩,⟨Z1735,Z5579,Z1735,Z1735⟩,⟨Z2472,Z6964,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z202 65),Z3753,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,Z5164,Z1119,Z1119⟩,⟨Z1937,Z5750,Z1937,Z1937⟩,⟨(R u53 Z2728 53),(R Z7125 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z456,(R Z4174 u120 120),Z456,Z456⟩,⟨(R Z1335 u89 89),(R Z5308 u120 120),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2078,(R Z5847 u120 120),Z2078,Z2078⟩,⟨(R u122 (R u121 Z2974 121) 122),Z7358,(R u122 (R u121 Z2974 121) 122),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨Z662,Z4685,Z662,Z662⟩,⟨(R u32 Z1516 32),Z5452,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z6768,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,⟨(R u64 (R u32 Z3284 32) 64),Z7512,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3595,Z7752,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4865 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1797,(R Z5670 u106 106),Z1797,Z1797⟩,⟨Z2576,Z7025,Z2576,Z2576⟩⟩,⟨⟨Z270,Z3801,Z270,Z270⟩,⟨Z1151,(R Z5204 u120 120),Z1151,Z1151⟩,⟨Z1972,(R Z5771 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2756 53),Z7161,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z526 79),Z4286,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1391 u89 89) u123 123),Z5338,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R Z2160 u58 58),(R Z5865 u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3052,Z7411,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z733 79),Z4722,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1557 32),Z5480,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2360,Z6791,Z2360,Z2360⟩,⟨Z3375,Z7599,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3671,(R Z7815 u111 111),(R u4 Z144 4)⟩,⟨Z1018,(R (R Z4885 u78 78) u120 120),Z1018,Z1018⟩,⟨(R u4 Z1833 4),(R Z5702 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,Z7068,Z2635,Z2635⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z1181,(R Z5258 u106 106),Z1181,Z1181⟩,⟨Z2007,Z5794,Z2007,Z2007⟩,⟨(R u53 Z2808 53),Z7241,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4498 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1444,(R Z5381 u106 106),Z1444,Z1444⟩,⟨(R (R (R Z2241 u105 105) u111 111) u123 123),Z6453,(R (R (R Z2241 u105 105) u111 111) u123 123),(R (R (R Z2241 u105 105) u111 111) u123 123)⟩,⟨Z3158,(R Z7441 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u32 Z772 32),(R Z4766 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u79 Z1598 79),Z5507,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6836 u111 111),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3425,(R Z7649 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3715,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,(R Z4902 u78 78),Z1088,Z1088⟩,⟨Z1871,Z5722,Z1871,Z1871⟩,⟨Z2690,Z7097,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z372 68),(R Z3984 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R Z5281 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2038,Z5821,Z2038,Z2038⟩,⟨(R u64 Z2864 64),Z7321,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R Z625 u15 15),Z4601,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5406,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2278,Z6733,Z2278,Z2278⟩,⟨(R u64 Z3267 64),Z7468,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z890,(R Z4805 u78 78),Z890,Z890⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5549 u106 106),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2455,Z6890,Z2455,Z2455⟩,⟨Z3493,Z7676,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,Z7728,(R u65 Z21 65)⟩,⟨Z956,(R (R Z4849 u78 78) u106 106),Z956,Z956⟩,⟨(R Z1760 u106 106),Z5584,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2493,Z6975,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z212 65),Z3763,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,Z5176,Z1123,Z1123⟩,⟨Z1949,(R (R Z5757 u106 106) u120 120),Z1949,Z1949⟩,⟨(R u53 Z2735 53),Z7131,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z464,Z4190,Z464,Z464⟩,⟨Z1347,Z5312,Z1347,Z1347⟩,⟨(R Z2082 u120 120),Z5851,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u122 (R u121 Z2981 121) 122),Z7366,(R u122 (R u121 Z2981 121) 122),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨Z666,Z4697,Z666,Z666⟩,⟨Z1520,(R Z5460 u120 120),Z1520,Z1520⟩,⟨Z2348,Z6774,Z2348,Z2348⟩,⟨Z3333,Z7529,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3616,Z7757,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4869 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,Z5680,Z1805,Z1805⟩,⟨Z2583,Z7043,Z2583,Z2583⟩⟩,⟨⟨(R Z279 u78 78),Z3809,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1160,Z5217,Z1160,Z1160⟩,⟨Z1976,(R Z5778 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2760 53),Z7178,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z538 79),Z4302,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1396,Z5364,Z1396,Z1396⟩,⟨Z2190,(R Z5869 u120 120),Z2190,Z2190⟩,⟨(R u64 Z3071 64),Z7424,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u79 Z739 79),Z4729,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1564,Z5487,Z1564,Z1564⟩,⟨Z2365,Z6818,Z2365,Z2365⟩,⟨Z3384,Z7635,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3677,Z7838,(R u4 Z152 4)⟩,⟨(R u53 Z1039 53),(R Z4889 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1838 4),Z5706,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7073,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3875,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),Z5263,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2022,Z5806,Z2022,Z2022⟩,⟨(R u53 Z2818 53),Z7253,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4533,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,Z5388,Z1469,Z1469⟩,⟨Z2245,Z6493,Z2245,Z2245⟩,⟨(R u122 Z3203 122),Z7446,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4780 u78 78) u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1612 32),(R Z5528 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2406,Z6844,Z2406,Z2406⟩,⟨Z3441,(R Z7657 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3726,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,Z5071,Z1101,Z1101⟩,⟨(R u117 Z1900 117),Z5730,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2700,Z7110,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4011 u78 78) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,(R Z5288 u120 120),Z1299,Z1299⟩,⟨Z2052,Z5830,Z2052,Z2052⟩,⟨(R u64 Z2877 64),Z7334,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4637,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1503 32),Z5411,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2290 u106 106),Z6739,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3272 64),(R Z7476 u111 111),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z911,(R Z4811 u78 78),Z911,Z911⟩,⟨Z1659,Z5557,Z1659,Z1659⟩,⟨Z2459,Z6905,Z2459,Z2459⟩,⟨Z3503,Z7689,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3533,Z7695,(R u1 Z7 1)⟩,⟨Z935,(R Z4823 u78 78),Z935,Z935⟩,⟨(R u65 Z1698 65),(R Z5568 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2464 64),Z6933,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3733,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1108,Z5096,Z1108,Z1108⟩,⟨(R u117 Z1911 117),Z5742,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2716,Z7116,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4034 u78 78) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1311 u58 58),Z5295,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2058,Z5836,Z2058,Z2058⟩,⟨(R u57 Z2921 57),Z7343,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z655,Z4653,Z655,Z655⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨Z2295,(R Z6745 u111 111),Z2295,Z2295⟩,⟨(R u64 (R u32 Z3277 32) 64),Z7484,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R Z7738 u111 111),(R u65 Z28 65)⟩,⟨Z967,(R Z4857 u78 78),Z967,Z967⟩,⟨Z1765,Z5655,Z1765,Z1765⟩,⟨(R (R Z2504 u111 111) u128 128),Z6995,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨Z242,Z3784,Z242,Z242⟩,⟨Z1128,(R Z5187 u120 120),Z1128,Z1128⟩,⟨Z1963,(R Z5762 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z7139,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z514 u15 15),Z4233,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1363,Z5320,Z1363,Z1363⟩,⟨Z2140,(R Z5858 u120 120),Z2140,Z2140⟩,⟨(R u57 Z3003 57),Z7386,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z671,(R Z4712 u120 120),Z671,Z671⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5469 u106 106) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2353,Z6782,Z2353,Z2353⟩,⟨Z3351,Z7572,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3637,(R Z7791 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4878 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,(R Z5689 u120 120),Z1816,Z1816⟩,⟨(R u122 Z2604 122),Z7058,(R u122 Z2604 122),(R u122 Z2604 122)⟩⟩,⟨⟨Z304,Z3835,Z304,Z304⟩,⟨Z1174,Z5232,Z1174,Z1174⟩,⟨Z1990,(R (R Z5784 u106 106) u120 120),Z1990,Z1990⟩,⟨(R u117 Z2786 117),Z7200,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4354 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1429,Z5371,Z1429,Z1429⟩,⟨Z2207,Z5985,Z2207,Z2207⟩,⟨(R u122 Z3094 122),(R Z7431 u111 111),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4752 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u79 Z1591 79),Z5497,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2377,Z6823,Z2377,Z2377⟩,⟨Z3413,Z7641,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3691,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),(R Z5712 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z7080,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5268 u106 106),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2028 u111 111),(R Z5812 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2843 117),Z7297,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4563 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1475,Z5396,Z1475,Z1475⟩,⟨Z2266,Z6716,Z2266,Z2266⟩,⟨Z3237,Z7451,Z3237,Z3237⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z4792 u78 78),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u32 Z1617 32),(R Z5538 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2415,Z6854,Z2415,Z2415⟩,⟨Z3456,Z7665,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3539,Z7708,(R u1 Z13 1)⟩,⟨Z942,(R (R Z4839 u78 78) u106 106),Z942,Z942⟩,⟨Z1724,Z5575,Z1724,Z1724⟩,⟨Z2469,Z6940,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z182 1),Z3739,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1116,Z5147,Z1116,Z1116⟩,⟨Z1919,(R Z5747 u120 120),Z1919,Z1919⟩,⟨(R u53 Z2722 53),Z7122,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4122,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u122 Z1329 122),(R Z5303 u120 120),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2067,(R Z5843 u120 120),Z2067,Z2067⟩,⟨(R u57 Z2928 57),Z7353,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z659,(R Z4678 u120 120),Z659,Z659⟩,⟨(R u32 Z1513 32),Z5429,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2319,Z6762,Z2319,Z2319⟩,⟨(R u64 Z3281 64),Z7506,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7744,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z4861 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1788,(R Z5665 u106 106),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7009,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z251,Z3791,Z251,Z251⟩,⟨Z1146,Z5192,Z1146,Z1146⟩,⟨Z1968,(R Z5766 u106 106),Z1968,Z1968⟩,⟨Z2753,Z7148,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z520 79),Z4246,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1375,Z5326,Z1375,Z1375⟩,⟨Z2154,Z5862,Z2154,Z2154⟩,⟨(R u57 Z3013 57),Z7400,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z677,(R Z4718 u120 120),Z677,Z677⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨Z2357,Z6788,Z2357,Z2357⟩,⟨Z3357,Z7591,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,(R Z7805 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4882 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z5697,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2622,Z7064,Z2622,Z2622⟩⟩,⟨⟨(R u79 Z322 79),Z3841,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1178,Z5255,Z1178,Z1178⟩,⟨Z2001,Z5790,Z2001,Z2001⟩,⟨(R Z2805 u120 120),Z7230,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z561 4),Z4409,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1441 u96 96),(R Z5375 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R (R Z2236 u105 105) u111 111) u123 123),Z6187,(R (R (R Z2236 u105 105) u111 111) u123 123),(R (R (R Z2236 u105 105) u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7438,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4759 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u79 Z1595 79),(R Z5504 u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6829,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3420,Z7646,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3710,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R Z4899 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R Z5716 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z7091,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5275 u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2032,Z5816,Z2032,Z2032⟩,⟨(R u117 Z2847 117),Z7303,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z609,(R Z4577 u106 106),Z609,Z609⟩,⟨(R (R Z1496 u89 89) u125 125),Z5402,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2274,Z6725,Z2274,Z2274⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),Z7461,(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨Z885,(R Z4797 u78 78),Z885,Z885⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5544 u106 106),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R Z2425 u15 15),(R Z6878 u111 111),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3471,Z7671,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,Z7723,(R u1 Z17 1)⟩,⟨Z950,(R Z4846 u78 78),Z950,Z950⟩,⟨Z1736,(R Z5581 u120 120),Z1736,Z1736⟩,⟨(R u64 Z2473 64),Z6971,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3754,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1120,Z5171,Z1120,Z1120⟩,⟨Z1942,Z5751,Z1942,Z1942⟩,⟨(R u53 Z2729 53),Z7126,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z459,Z4177,Z459,Z459⟩,⟨Z1341,(R Z5309 u120 120),Z1341,Z1341⟩,⟨(R Z2079 u120 120),(R Z5848 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u122 (R u121 Z2976 121) 122),(R Z7359 u111 111),(R u122 (R u121 Z2976 121) 122),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨Z663,Z4686,Z663,Z663⟩,⟨Z1517,Z5453,Z1517,Z1517⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z6769,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,⟨Z3317,Z7516,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3596,Z7754,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4866 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1799,(R Z5671 u106 106),Z1799,Z1799⟩,⟨Z2579,Z7038,Z2579,Z2579⟩⟩,⟨⟨(R Z275 u78 78),Z3803,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1153,Z5205,Z1153,Z1153⟩,⟨Z1973,(R Z5772 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2757 53),(R Z7167 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z531 79),Z4293,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1393 u89 89) u123 123),Z5339,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R Z2161 u58 58),Z5866,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3062,Z7412,Z3062,Z3062⟩⟩,⟨⟨(R u79 Z734 79),Z4725,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1558 32),(R Z5484 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2361,Z6794,Z2361,Z2361⟩,⟨Z3376,Z7628,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3672,Z7821,(R u4 Z149 4)⟩,⟨(R u53 Z1027 53),(R Z4886 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z5703 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z7070,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z5259,Z1182,Z1182⟩,⟨Z2009,Z5795,Z2009,Z2009⟩,⟨(R u53 Z2809 53),Z7243,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4501,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1445 u96 96),Z5384,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2242,Z6455,Z2242,Z2242⟩,⟨(R Z3183 u58 58),Z7442,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4767 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u79 Z1599 79),Z5508,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2402,Z6837,Z2402,Z2402⟩,⟨Z3427,Z7650,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3719,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1097,(R Z4903 u78 78),Z1097,Z1097⟩,⟨(R u53 Z1874 53),Z5724,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2692,Z7107,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z373 68),(R Z3985 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1250 57),Z5282,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2040,Z5827,Z2040,Z2040⟩,⟨(R u64 Z2870 64),Z7322,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4613,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1500,Z5407,Z1500,Z1500⟩,⟨Z2285,Z6736,Z2285,Z2285⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7472,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨Z891,(R Z4806 u78 78),Z891,Z891⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5550 u106 106),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2456,Z6891,Z2456,Z2456⟩,⟨Z3495,(R Z7682 u111 111),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,Z7733,(R u65 Z22 65)⟩,⟨Z958,(R Z4851 u78 78),Z958,Z958⟩,⟨Z1761,Z5585,Z1761,Z1761⟩,⟨Z2495,Z6976,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z213 65),Z3775,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,Z5177,Z1124,Z1124⟩,⟨Z1952,(R Z5758 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2736 53),Z7132,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4206,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1349,Z5316,Z1349,Z1349⟩,⟨(R u57 Z2086 57),Z5852,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 (R Z2998 u106 106) 122),(R Z7367 u111 111),(R u122 (R Z2998 u106 106) 122),(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨Z667,Z4701,Z667,Z667⟩,⟨Z1531,Z5461,Z1531,Z1531⟩,⟨Z2349,Z6775,Z2349,Z2349⟩,⟨Z3335,Z7562,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3620,Z7759,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4872 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1808,(R Z5683 u120 120),Z1808,Z1808⟩,⟨(R Z2585 u58 58),Z7051,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R Z280 u78 78),Z3823,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1161,(R Z5218 u120 120),Z1161,Z1161⟩,⟨Z1977,(R (R Z5779 u106 106) u120 120),Z1977,Z1977⟩,⟨(R u53 Z2761 53),Z7179,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z543,Z4306,Z543,Z543⟩,⟨Z1398,Z5365,Z1398,Z1398⟩,⟨Z2194,(R Z5870 u120 120),Z2194,Z2194⟩,⟨Z3072,Z7426,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z742 79),Z4730,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1566,(R Z5490 u120 120),Z1566,Z1566⟩,⟨Z2366,Z6819,Z2366,Z2366⟩,⟨Z3385,Z7636,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3683,(R Z7840 u111 111),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R (R Z4890 u78 78) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1848 68),Z5707,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7076,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u4 Z345 4),Z3876,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1197 32),(R Z5264 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2024 u111 111),(R Z5807 u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2819 53),(R Z7254 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4538 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,Z5389,Z1470,Z1470⟩,⟨Z2246,Z6495,Z2246,Z2246⟩,⟨(R (R Z3208 u125 125) u128 128),Z7447,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4781 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5530,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2407,(R Z6845 u111 111),Z2407,Z2407⟩,⟨Z3443,Z7658,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3727,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1102,Z5072,Z1102,Z1102⟩,⟨(R u117 Z1903 117),Z5731,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,Z7111,Z2701,Z2701⟩⟩,⟨⟨Z387,(R Z4017 u78 78),Z387,Z387⟩,⟨Z1300,Z5289,Z1300,Z1300⟩,⟨Z2053,(R Z5832 u120 120),Z2053,Z2053⟩,⟨Z2878,Z7336,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z641 79),Z4638,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1504 32),(R Z5412 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2291 u106 106),Z6740,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7477,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨Z913,(R (R Z4816 u78 78) u106 106),Z913,Z913⟩,⟨(R u1 Z1663 1),(R Z5562 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2460 64),Z6910,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3505,Z7691,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28148 ok28148)
