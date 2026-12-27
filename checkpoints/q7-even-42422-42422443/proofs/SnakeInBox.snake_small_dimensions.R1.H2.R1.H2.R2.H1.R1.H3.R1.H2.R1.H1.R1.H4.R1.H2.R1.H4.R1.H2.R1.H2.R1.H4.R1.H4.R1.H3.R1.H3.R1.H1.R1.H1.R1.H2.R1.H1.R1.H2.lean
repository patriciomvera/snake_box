import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36330 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9187586568371679461560) (lf 1022435875286089788) (lf 286725)) (node (lf 12013854883) (lf 98964972421172) (lf 7969849208440028119066) (lf 12013854883)) (node (lf 69823216705591) (lf 1035951066443415580) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603739) (lf 126459138850916) (lf 17114603739) (lf 17114603739))) (node (node (lf 1138699) (lf 3490079) (lf 7010483400919983849484) (lf 1138699)) (node (lf 11745452171) (lf 15436128358) (lf 108863462883376) (lf 11745452171)) (node (lf 15638012103) (lf 125351037141022) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1144037459110920276) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 3408207) (lf 7674638246268285353998) (lf 14027202705)) (node (lf 62125695688749) (lf 1035947769988956250) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 12080037940) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 1022408384407977998) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738740763) (lf 3441021) (lf 118757188632596) (lf 50031738740763)) (node (lf 1515577) (lf 119852807667740) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 131953878499386) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 1022420480244023328) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335431) (lf 1139548161054703804) (lf 1022435875957178438) (lf 1335431)) (node (lf 8412526040113556504708) (lf 102263507337270) (lf 96767761055776) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 783720896249823262) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 8412643151291691417676) (lf 6510288929) (lf 6510288929))) (node (node (lf 1155085) (lf 3326247) (lf 8560117989505461846028) (lf 1155085)) (node (lf 103915460059277) (lf 112159246417996) (lf 104466221613116) (lf 103915460059277)) (node (lf 13893198019) (lf 1135033558256893982) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404841) (lf 9150611998930776129622) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1220629) (lf 3227993) (lf 127552879132686) (lf 1220629)) (node (lf 1080961229026295952) (lf 1144039658604183652) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573265) (lf 8265060178308352278580) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735143) (lf 1022408384810631188) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537051025421) (lf 8925921308) (lf 7305631311597431685142) (lf 33537051025421)) (node (lf 1116994424494424216) (lf 15301640220) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769431) (lf 9372026955618059157562) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131093) (lf 1022435873675477028) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1351813) (lf 3514795) (lf 5903597691702104670220) (lf 1351813)) (node (lf 2751782949) (lf 131950321729590) (lf 127554087092256) (lf 2751782949)) (node (lf 918844288368394372) (lf 981883680853491742) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 8855446073854818779212) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 25840603750411) (lf 3522869) (lf 7010429358823966933006) (lf 25840603750411)) (node (lf 8707709976289488437388) (lf 963883579015348302) (lf 118760409858116) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 9298122878036193493036) (lf 130306155323589) (lf 130306155323589)) (node (lf 909411) (lf 9371981942711529554020) (lf 909411) (lf 909411))) (node (node (lf 84023517546404981246148614) (lf 3408231) (lf 7010483405318030360596) (lf 84023517546404981246148614)) (node (lf 33538930286613) (lf 102258473943068) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 688182) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 1022408384944848918) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18144022421519) (lf 126452897726492) (lf 7010609507207108591638) (lf 18144022421519)) (node (lf 105015911276699) (lf 1144026463994478620) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570648) (lf 131955220676686) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523817079) (lf 15235072038) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 79791760605869320014184452) (lf 3211535) (lf 5903633720499123699724) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 13690830853) (lf 7674674288259443916838) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 15435874334) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 65427989127239) (lf 8486484171881704013902) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5435957263) (lf 3277117) (lf 7969687072256372719630) (lf 5435957263)) (node (lf 97318524477583) (lf 136348368306260) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 131953073193006) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 1022408384273760268) (lf 1859787) (lf 1859787))) (node (node (lf 5973155865) (lf 3391859) (lf 7010591491709087449108) (lf 5973155865)) (node (lf 103915996881045) (lf 981879282806915100) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385285) (lf 138546787287094) (lf 5973385285) (lf 5973385285)) (node (lf 1085498367919390896) (lf 1022413882771505178) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87046200935750735069642768) (lf 1026915281966759980) (lf 7010483408616565243930) (lf 87046200935750735069642768)) (node (lf 68723570810909) (lf 138546787287068) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107602973) (lf 136353804124246) (lf 6107602973) (lf 6107602973)) (node (lf 1144050661371723990) (lf 1022421581366280248) (lf 1144050661371723990) (lf 1144050661371723990))))) (node (node (node (node (lf 155659) (lf 1024123) (lf 15235252284) (lf 155659)) (node (lf 88253503491431971867082756) (lf 927840488210939956) (lf 108861986488346) (lf 88253503491431971867082756)) (node (lf 34638307647519) (lf 1035953265466703900) (lf 34638307647519) (lf 34638307647519)) (node (lf 14698602703) (lf 139653278580836) (lf 14698602703) (lf 14698602703))) (node (node (lf 5033271307) (lf 3244321) (lf 6789140486433576091660) (lf 5033271307)) (node (lf 26941055131685) (lf 16643981317) (lf 127555160834096) (lf 26941055131685)) (node (lf 14564335817) (lf 138546787287070) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 1144039658134208596) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3178833) (lf 7010591488410552565774) (lf 1812111379)) (node (lf 11216124826914795094032) (lf 1135026961925505114) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 112162266251316) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177901) (lf 936826794463068174) (lf 16175177901) (lf 16175177901))) (node (node (lf 119857170497674) (lf 3383707) (lf 6789095455934860443670) (lf 119857170497674)) (node (lf 66524279136297) (lf 139646432886812) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 7600977394952135344186) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 1022425977802244128) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597579) (lf 2089087) (lf 1022435876628267088) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 112159112134710) (lf 7010609512704666730528) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 837765192095219742) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 1008918473160163404) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000833945388945089052676) (lf 3440943) (lf 104463000387596) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 1026932874152804428) (lf 118759872987196) (lf 103915728511117)) (node (lf 14698504331) (lf 98967589650476) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899593) (lf 8412724223781565628506) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840614172431630340) (lf 3440987) (lf 7010438369321756573716) (lf 83418980840614172431630340)) (node (lf 3959857203) (lf 1117019160485757030) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353741) (lf 1080962874132299828) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735087) (lf 828743703551475732) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537319477269) (lf 229383) (lf 90170020102166) (lf 33537319477269)) (node (lf 34638710399027) (lf 16912449564) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526426865689) (lf 117661435084876) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389566517) (lf 1022413883576811558) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 319495) (lf 3211529) (lf 7674485122781442850828) (lf 319495)) (node (lf 3288670245) (lf 139646903238710) (lf 96768029491236) (lf 3288670245)) (node (lf 1026932878649892996) (lf 123151745204254) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132933) (lf 9150611993433217990732) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 96216999387275) (lf 3522871) (lf 6493929531958414721038) (lf 96216999387275)) (node (lf 34637904994343) (lf 1144027564110495822) (lf 118760544075846) (lf 34637904994343)) (node (lf 1062963875027697860) (lf 11677384750) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811051) (lf 9372063007504822370404) (lf 811051) (lf 811051))) (node (node (lf 117657945956486) (lf 3211625) (lf 6493992585651732906004) (lf 117657945956486)) (node (lf 93091568025198314593337380) (lf 5637390364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 15301640246) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 1022421579084578838) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 34636696870935) (lf 138547525812252) (lf 8560145016600784257046) (lf 34636696870935)) (node (lf 9224227824150619963546) (lf 1026933971449659420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 14630469716) (lf 1794139) (lf 1794139)) (node (lf 8523800679) (lf 1022421580829409328) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1646727) (lf 3195157) (lf 7674521151578461880332) (lf 1646727)) (node (lf 1400875) (lf 13825531982) (lf 103365233573926) (lf 1400875)) (node (lf 5436416071) (lf 17046683678) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 981902372551442516) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 3178821) (lf 6936696425724523053070) (lf 3288604689)) (node (lf 131403519221903) (lf 138547525812308) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 7600977388355065577518) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 1022421578413490188) (lf 1663147) (lf 1663147))) (node (node (lf 14563877015) (lf 3539315) (lf 7010609506107596963860) (lf 14563877015)) (node (lf 9002839869819446395028) (lf 837768490630152220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 1135024762163740726) (lf 7852433429) (lf 7852433429)) (node (lf 958563) (lf 1022421579353014298) (lf 958563) (lf 958563))) (node (node (lf 123156108083344) (lf 95666571755566) (lf 87971265249306) (lf 123156108083344)) (node (lf 139100906021045) (lf 1035945568885194780) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510256205) (lf 125358956118106) (lf 6510256205) (lf 6510256205)) (node (lf 13872496543863466164280) (lf 972878681226281016) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 548899) (lf 2072827) (lf 972881979761164350) (lf 548899)) (node (lf 99517413499043) (lf 1026919680013271092) (lf 7231862355198526914592) (lf 99517413499043)) (node (lf 140200551866543) (lf 1080990361923141660) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465285902542) (lf 139653412798566) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 11476770955) (lf 3195173) (lf 7010555458514021908492) (lf 11476770955)) (node (lf 33538124849165) (lf 16912449543) (lf 8560145035292481929272) (lf 33538124849165)) (node (lf 5302231115) (lf 1035947767908483102) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 1117024657037197396) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013707411) (lf 3342673) (lf 104463134605326) (lf 12013707411)) (node (lf 132503030849709) (lf 1035953267547095140) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553310987325458780586000) (lf 119858847760436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 9530269710) (lf 16980484301) (lf 16980484301))) (node (node (lf 981886983751221386) (lf 3506559) (lf 7969687076654419230742) (lf 981886983751221386)) (node (lf 94300641405253634983526424) (lf 981886979388424220) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16577650887) (lf 8265069188806141919290) (lf 16577650887) (lf 16577650887)) (node (lf 2056371) (lf 15235022880) (lf 2056371) (lf 2056371)))) (node (node (node (lf 7158066364012550996100) (lf 1720444884832075838) (lf 1044959922616074328) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 8926167094) (lf 104464342564896) (lf 127005338443943)) (node (lf 8338874188302428700867) (lf 981880382318559262) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709555343520) (lf 1135019264605585484) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 112711552868493) (lf 3211569) (lf 114358605185036) (lf 112711552868493)) (node (lf 130304812884133) (lf 1080976069681348684) (lf 114361960628286) (lf 130304812884133)) (node (lf 44535388872717) (lf 113261241024556) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 9298239996915272777818) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 83572884127876) (lf 3318163) (lf 6493947549655459119124) (lf 83572884127876)) (node (lf 12148170899) (lf 1135039056419192944) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 8412724202890844700724) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 1022431474555158548) (lf 16175194319) (lf 16175194319))) (node (node (lf 4093911069) (lf 113258757996572) (lf 91269531746326) (lf 4093911069)) (node (lf 94905178124558541550600218) (lf 963882476215304220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297449857048) (lf 131955086458956) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980582645) (lf 1022421580158320678) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1368199) (lf 3326217) (lf 6051198665889813790732) (lf 1368199)) (node (lf 7046832169) (lf 918836587491065914) (lf 103365099356196) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 1135009369000722462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 9298276018015710412876) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 927820697673220230) (lf 3309881) (lf 7231799294908138962958) (lf 927820697673220230)) (node (lf 91277957943850287122169894) (lf 119855827861588) (lf 127557845188696) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 102266258800686) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941731) (lf 9372063008604333998182) (lf 1941731) (lf 1941731))) (node (node (lf 2214797335) (lf 3457387) (lf 6789149498030877360148) (lf 2214797335)) (node (lf 101716973740181) (lf 125351036698652) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 16912449590) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 1022435872735952918) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551816850933027127310) (lf 1105950) (lf 107762206408726) (lf 10551816850933027127310)) (node (lf 33539064504365) (lf 1135020364117164060) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698504347) (lf 16107044948) (lf 14698504347) (lf 14698504347)) (node (lf 7986798647) (lf 1022435874480783408) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1646725) (lf 3326229) (lf 6936669403027247153164) (lf 1646725)) (node (lf 3959775267) (lf 1106004) (lf 7231952435987167510576) (lf 3959775267)) (node (lf 5973286981) (lf 1008918473160097822) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 1008926169741606996) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715087) (lf 3342661) (lf 7969714093854136991758) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 1026938369496236039) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 8265069182209072152622) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389533805) (lf 1022435872064864268) (lf 8389533805) (lf 8389533805))) (node (node (lf 12416458905) (lf 3424633) (lf 8560145015501272629268) (lf 12416458905)) (node (lf 31339772796951) (lf 963869282075574300) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 1117019159478976566) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 1022435873004388378) (lf 974931) (lf 974931))) (node (node (lf 123156108083344) (lf 11677319175) (lf 7010510430214329516058) (lf 123156108083344)) (node (lf 1135011022429913260) (lf 1008926169741606940) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510190621) (lf 138553095848026) (lf 6510190621) (lf 6510190621)) (node (lf 136905775325369) (lf 12348842040) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1022425980218163268) (lf 1335429)) (node (lf 125906229502117) (lf 1116991671687872519) (lf 6936768493214165762080) (lf 125906229502117)) (node (lf 139650796044462) (lf 1135039055815114780) (lf 139650796044462) (lf 139650796044462)) (node (lf 139653010866382) (lf 138555109113976) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 13624270987) (lf 3162407) (lf 6936804511016068513804) (lf 13624270987)) (node (lf 103915728511147) (lf 17046757502) (lf 8560172056890246201400) (lf 103915728511147)) (node (lf 13893214411) (lf 1144037459110920222) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404901) (lf 1144052852273938516) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161207443) (lf 3473751) (lf 7674737325460087685134) (lf 14161207443)) (node (lf 797232803100295312) (lf 1117018059967332359) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595533) (lf 136351522422836) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 1022399588717477908) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214830107) (lf 95666437472284) (lf 6789122477532624715798) (lf 2214830107)) (node (lf 136901614280857) (lf 688156) (lf 136901614280857) (lf 136901614280857)) (node (lf 1777753) (lf 8265123232001670463546) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 1022420480512458788) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 303109) (lf 17114718399) (lf 15571116136) (lf 303109)) (node (lf 1035920284480454790) (lf 123154362794038) (lf 108862389141536) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 1144009971319816222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 8265123241897275113548) (lf 1892579) (lf 1892579))) (node (node (lf 918828891447050372) (lf 3375413) (lf 5682263785514463297550) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 1144026464464650316) (lf 108864805060676) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 123156845821996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579047833768) (lf 8855473106447699329120) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1237015) (lf 3391845) (lf 84672327663636) (lf 1237015)) (node (lf 1482805) (lf 1144050653720461432) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 12482723894) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911023) (lf 16845537300) (lf 16040911023) (lf 16040911023))) (node (node (lf 4093878285) (lf 119855693643804) (lf 6936804516513626652694) (lf 4093878285)) (node (lf 105016045559979) (lf 1035940071326973980) (lf 105016045559979) (lf 105016045559979)) (node (lf 136904298930377) (lf 13825114190) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980549813) (lf 936839988602601510) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 335889) (lf 3260685) (lf 7231790286609372577804) (lf 335889)) (node (lf 12416524455) (lf 981886982274367546) (lf 6789194543922755797030) (lf 12416524455)) (node (lf 127008023109831) (lf 14362001438) (lf 127008023109831) (lf 127008023109831)) (node (lf 8707908163813707907236) (lf 1135020364117213262) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1187857) (lf 3473723) (lf 6789095451536813932558) (lf 1187857)) (node (lf 97318524510375) (lf 125353386082388) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758551622) (lf 117659421818926) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958115) (lf 1022399588180606988) (lf 1958115) (lf 1958115))) (node (node (lf 3825410069) (lf 3441009) (lf 7231916391796985692180) (lf 3825410069)) (node (lf 103916265447573) (lf 138546786844700) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 1144026463994478646) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506789224625) (lf 1022405086678351898) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18144022470673) (lf 94566925910060) (lf 127553416003606) (lf 18144022470673)) (node (lf 68723570860077) (lf 125351037141020) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402715) (lf 119861129461846) (lf 8389402715) (lf 8389402715)) (node (lf 16712130775) (lf 11812167728) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1384601) (lf 3277079) (lf 6125039685380314759180) (lf 1384601)) (node (lf 12550774955) (lf 15033475168) (lf 103365904662576) (lf 12550774955)) (node (lf 7047159881) (lf 1080977167783411742) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 1026943867054456916) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 3293511) (lf 7010510423617259749390) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 1144031962157006934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 1008901980485746734) (lf 13893165199) (lf 13893165199)) (node (lf 7315693645) (lf 1022399588314824718) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269787) (lf 3219847) (lf 8560172037099036901396) (lf 1269787)) (node (lf 34638307581975) (lf 442396) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788998) (lf 119859250413626) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 111830139851395718072385586) (lf 1022407286104293408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11208532131) (lf 963865986829303854) (lf 101165404979226) (lf 11208532131)) (node (lf 138551150149804) (lf 1117012562409111580) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389304349) (lf 131956428636256) (lf 8389304349) (lf 8389304349)) (node (lf 136904835801273) (lf 1022424880169648188) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 90119) (lf 1121531562716496056) (lf 1044959920737026108) (lf 90119)) (node (lf 8338730055520019054755) (lf 12080685108) (lf 8560145018799807512602) (lf 8338730055520019054755)) (node (lf 34638576082975) (lf 1080987063388209180) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101255887) (lf 131956697071716) (lf 15101255887) (lf 15101255887))) (node (node (lf 1006739467) (lf 3522847) (lf 7231844329804901122060) (lf 1006739467)) (node (lf 12550758563) (lf 15436144742) (lf 114361021104176) (lf 12550758563)) (node (lf 14027399365) (lf 126450682986526) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1035953265466703956) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7674638256168252850316) (lf 3440975) (lf 7969786151448175050766) (lf 7674638256168252850316)) (node (lf 62125695672361) (lf 1080983766262743130) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 98961684086836) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177957) (lf 1022413881966198798) (lf 16175177957) (lf 16175177957))) (node (node (lf 120409073868947) (lf 3473789) (lf 127553281785876) (lf 120409073868947)) (node (lf 31339772813353) (lf 126450682740764) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384967) (lf 136351925076026) (lf 14564384967) (lf 14564384967)) (node (lf 2007219) (lf 1130506871300915232) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597575) (lf 139105000128700) (lf 1044959921408114758) (lf 1597575)) (node (lf 8412526040113757855876) (lf 102263641554998) (lf 6936804522011184791584) (lf 8412526040113757855876)) (node (lf 5033730115) (lf 11543085086) (lf 5033730115) (lf 5033730115)) (node (lf 6510223393) (lf 9298086866831360507980) (lf 6510223393) (lf 6510223393))) (node (node (lf 42333143965709) (lf 3375405) (lf 101164465455116) (lf 42333143965709)) (node (lf 103915728511141) (lf 963882479369502796) (lf 107764756545596) (lf 103915728511141)) (node (lf 14698537163) (lf 1135039055815114782) (lf 14698537163) (lf 14698537163)) (node (lf 136904835915977) (lf 9298185951520720978006) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801187861) (lf 3277145) (lf 5682272796012252938260) (lf 46732801187861)) (node (lf 1080961228892078224) (lf 1144039658738401380) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 9298077846437966217268) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927759) (lf 1022413882368851988) (lf 7449927759) (lf 7449927759))) (node (node (lf 1946378253) (lf 102263507337244) (lf 7674566193072293806102) (lf 1946378253)) (node (lf 136351858360472) (lf 15435874332) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332287332425) (lf 9372062984415078187066) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131061) (lf 1044959919126413348) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1613957) (lf 3547567) (lf 6124958620587021942796) (lf 1613957)) (node (lf 3288670247) (lf 131950455947318) (lf 6789194542823244169252) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 442398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 9298167931624653324364) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 43433863667727) (lf 3408183) (lf 81373390077966) (lf 43433863667727)) (node (lf 1433647) (lf 981897977390645326) (lf 127556503011396) (lf 1433647)) (node (lf 114912724033677) (lf 9298140892434703007788) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 9298240002412830916708) (lf 909387) (lf 909387))) (node (node (lf 84023517546408279848181766) (lf 3424615) (lf 7674566191972782178324) (lf 84023517546408279848181766)) (node (lf 31339638464533) (lf 245788) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 14362001462) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 1022413882503069718) (lf 1974385) (lf 1974385))) (node (node (lf 34636831121431) (lf 136348368306204) (lf 103364159832086) (lf 34636831121431)) (node (lf 105015911211163) (lf 113255335444508) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117012018962432152) (lf 136353267253326) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147495) (lf 16845684774) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1187975) (lf 3244303) (lf 6124994649384040972300) (lf 1187975)) (node (lf 12416589993) (lf 13691297868) (lf 8560118003799113007142) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 16107044894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 9298140911126400680014) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3309885) (lf 84671925010446) (lf 2214731789)) (node (lf 131403519221927) (lf 136347495596039) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448523) (lf 136351119769646) (lf 14027448523) (lf 14027448523)) (node (lf 1859755) (lf 1022413881831981068) (lf 1859755) (lf 1859755))) (node (node (lf 10268893333) (lf 3424627) (lf 7231952420594004721684) (lf 10268893333)) (node (lf 6936804533563976614036) (lf 1135001672419213340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385237) (lf 139646433132598) (lf 5973385237) (lf 5973385237)) (node (lf 1085498367650955440) (lf 1022418280818081818) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10625756950164884619280) (lf 1080958477495304236) (lf 7231844337501482516506) (lf 10625756950164884619280)) (node (lf 68723570745373) (lf 139646433132572) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389353549) (lf 138552827412566) (lf 8389353549) (lf 8389353549)) (node (lf 2039929) (lf 882806688678707256) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 286731) (lf 1040507) (lf 12617474108) (lf 286731)) (node (lf 88255274378863047984037892) (lf 98964972666932) (lf 114359544709146) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 1080989262411497500) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114554583) (lf 131956831289446) (lf 17114554583) (lf 17114554583))) (node (node (lf 1812062219) (lf 3277089) (lf 7674584201973245181964) (lf 1812062219)) (node (lf 33538393350181) (lf 16644087928) (lf 7010609525898806263864) (lf 33538393350181)) (node (lf 15638077641) (lf 981902372551442462) (lf 15638077641) (lf 15638077641)) (node (lf 66527500754985) (lf 1080990361923141716) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812127763) (lf 3211601) (lf 101164599672846) (lf 1812127763)) (node (lf 11216124826914660876304) (lf 1035951068658057312) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192781) (lf 113261777895476) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484325) (lf 1022431474152505358) (lf 16980484325) (lf 16980484325))) (node (node (lf 119859250946194) (lf 3408255) (lf 7010456384819777716246) (lf 119859250946194)) (node (lf 66524279136281) (lf 12482723868) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804250415255) (lf 8265060181606887161914) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 1022431475360464928) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335443) (lf 1720444884832141422) (lf 1044959922079203408) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 112159246352438) (lf 103364830920736) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 11677319198) (lf 13624729795) (lf 13624729795)) (node (lf 15101272225) (lf 1026932871938080844) (lf 15101272225) (lf 15101272225))) (node (node (lf 81000834017446539126980612) (lf 3457327) (lf 107761535320076) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 1026932874287022156) (lf 127555966140476) (lf 130304812916909)) (node (lf 8043708269824413548682) (lf 1135001672419295276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899561) (lf 9298167939321234718810) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840616371656237060) (lf 3473755) (lf 7969669061156398088212) (lf 83418980840616371656237060)) (node (lf 3959873587) (lf 1135033558861054054) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 1116991671688134708) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449731119) (lf 1022420479438716948) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214830101) (lf 1105948) (lf 6936723451720333836310) (lf 2214830101)) (node (lf 34638710399003) (lf 17046683676) (lf 34638710399003) (lf 34638710399003)) (node (lf 103971162662587912732344344) (lf 119860458373196) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 1022418281623388198) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 581639) (lf 3227913) (lf 78074720927756) (lf 581639)) (node (lf 3825541157) (lf 139647037456438) (lf 6936804524210208047140) (lf 3825541157)) (node (lf 1630279) (lf 138546787041310) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 8855473095452583051340) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 113811198713999) (lf 3211577) (lf 6789077437138304417806) (lf 113811198713999)) (node (lf 26941189316623) (lf 117656670355540) (lf 127556637229126) (lf 26941189316623)) (node (lf 936861435992506508) (lf 918829986595913774) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 614443) (lf 9298240003512342544486) (lf 614443) (lf 614443))) (node (node (lf 117657878806662) (lf 3309929) (lf 7231862348601457147924) (lf 117657878806662)) (node (lf 93091568025198314593337364) (lf 117653515780124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 15435874358) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510795824) (lf 1022425977131155478) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 34636696870927) (lf 139646903238684) (lf 104463671476246) (lf 34636696870927)) (node (lf 9224218816401005428890) (lf 1035941170838618140) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 15033172052) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523800663) (lf 1022424879364341808) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1187973) (lf 3227925) (lf 82472767504396) (lf 1187973)) (node (lf 3154485291) (lf 688133) (lf 7674701309857208188966) (lf 3154485291)) (node (lf 5973286983) (lf 927853678659469342) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 1026938369496236116) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436088337) (lf 3195205) (lf 7010483402019495477262) (lf 5436088337)) (node (lf 105015105904783) (lf 139646903238740) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 8265060175009817395246) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023323630321834) (lf 1022424876948422668) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780629) (lf 3252619) (lf 103364025614356) (lf 10805780629)) (node (lf 9002857884217955877012) (lf 12080021532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 1135026961187029046) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958547) (lf 1130507970409906202) (lf 958547) (lf 958547))) (node (node (lf 15033704600) (lf 837765197128482862) (lf 7010501423015074758682) (lf 15033704600)) (node (lf 139100906021037) (lf 1117010363385823260) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389402709) (lf 126458467762266) (lf 8389402709) (lf 8389402709)) (node (lf 13872496543863466033208) (lf 1022435875017654328) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 1044959920871243838) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1026919677798285319) (lf 6789149504627947126816) (lf 125905692565667)) (node (lf 12819316910) (lf 1117019159478976540) (lf 12819316910) (lf 12819316910)) (node (lf 123159933796558) (lf 136355548954736) (lf 123159933796558) (lf 123159933796558))) (node (node (lf 13624254603) (lf 3227941) (lf 7231916387398939181068) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 16912539772) (lf 104465953177656) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 1135026961187029022) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642313) (lf 1135039055815114836) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161191059) (lf 3424597) (lf 7674728318260832927758) (lf 14161191059)) (node (lf 132503030849681) (lf 1035953267681312868) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901350691461298454544) (lf 123157382692916) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484269) (lf 15234875406) (lf 16980484269) (lf 16980484269))) (node (node (lf 18143888236565) (lf 3539327) (lf 8559982887014198624278) (lf 18143888236565)) (node (lf 11511308765289750265880) (lf 1008908577555300380) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14430036119) (lf 1008908577555513402) (lf 14430036119) (lf 14430036119)) (node (lf 1859795) (lf 16845635616) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1089541) (lf 14093884496544902529086) (lf 14496325720) (lf 1089541)) (node (lf 127005338427555) (lf 117656804573238) (lf 7674728328156437577760) (lf 127005338427555)) (node (lf 1613893) (lf 1080959575597105182) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 1144026463994544204) (lf 827491) (lf 827491))) (node (node (lf 774698310208405636) (lf 3244337) (lf 118756651761676) (lf 774698310208405636)) (node (lf 130303739076749) (lf 1117004866834595916) (lf 118760007204926) (lf 130303739076749)) (node (lf 5436448781) (lf 11543412780) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052579048063144) (lf 9372063002007264231514) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 810731505810817156) (lf 3440993) (lf 6789095454835348815892) (lf 810731505810817156)) (node (lf 12550824099) (lf 1144046255673950320) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966728) (lf 9150611980239078457396) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194287) (lf 1022435872601735188) (lf 16175194287) (lf 16175194287))) (node (node (lf 33537050976269) (lf 9060384796) (lf 6789194535126662774806) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 981896874993221660) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930391) (lf 136353133035596) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114405) (lf 1130507971215212582) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1630343) (lf 3178765) (lf 6789068428839538032652) (lf 1630343)) (node (lf 7046897705) (lf 927843786745823290) (lf 8560145024297365651492) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 13690830878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705543946405) (lf 9372081008709192351820) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7600842263877932630150) (lf 3359035) (lf 7305586271203111387150) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 123154362794068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027648652) (lf 112161863598126) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056429) (lf 9298276037806919712880) (lf 2056429) (lf 2056429))) (node (node (lf 3825410071) (lf 3285391) (lf 7010510426915794632724) (lf 3825410071)) (node (lf 103915996995749) (lf 126450682544156) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 17046683702) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856721) (lf 1044959918186889238) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551816850382935736334) (lf 112159246352414) (lf 108861718052886) (lf 10551816850382935736334)) (node (lf 33539064504349) (lf 117653516222492) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126020317460381850) (lf 16643981396) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 7986667575) (lf 1044959919931719728) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1253521) (lf 3162391) (lf 7010456379322219577356) (lf 1253521)) (node (lf 3959775243) (lf 14362386518) (lf 7674674293757002055728) (lf 3959775243)) (node (lf 7047028805) (lf 1080976068271767582) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 1026940568519524436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456911) (lf 3162439) (lf 87970459942926) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 1026938371845161046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 9298086850338686091310) (lf 13893198023) (lf 13893198023)) (node (lf 7584194637) (lf 1044959917515800588) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563942553) (lf 3449251) (lf 104463537258516) (lf 14563942553)) (node (lf 34638441930791) (lf 1116991671687872540) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254295) (lf 1135033558256894006) (lf 65426915254295) (lf 65426915254295)) (node (lf 974899) (lf 1044959918455324698) (lf 974899) (lf 974899))) (node (node (lf 1335331) (lf 11678048302) (lf 7010555466210603302938) (lf 1335331)) (node (lf 138551150198964) (lf 1026940568519524380) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389402653) (lf 139652607492186) (lf 8389402653) (lf 8389402653)) (node (lf 136905641238745) (lf 15235219512) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1597573) (lf 8389566525) (lf 15235317828) (lf 1597573)) (node (lf 6641602578041397330052) (lf 1135006071070359604) (lf 7010555469509138186272) (lf 6641602578041397330052)) (node (lf 17047216302) (lf 1135043453861691420) (lf 17047216302) (lf 17047216302)) (node (lf 139652608213198) (lf 139654620758136) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 11476885643) (lf 3227943) (lf 7010591487311040937996) (lf 11476885643)) (node (lf 97318390292621) (lf 927853682350473292) (lf 114361557975096) (lf 97318390292621)) (node (lf 13758980291) (lf 1035953265466703902) (lf 13758980291) (lf 13758980291)) (node (lf 136904835916005) (lf 9298140915524447191126) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013756563) (lf 3490135) (lf 108861181181966) (lf 12013756563)) (node (lf 1080961229026328744) (lf 1117018060974129252) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709085573321) (lf 138550545711156) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523751535) (lf 1022401787740766228) (lf 8523751535) (lf 8523751535))) (node (node (lf 15944730714125) (lf 98964972404764) (lf 6936696430122569564182) (lf 15944730714125)) (node (lf 101716906541208) (lf 14362001436) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 9298140900131284402234) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 1022421580024102948) (lf 2007157) (lf 2007157)))) (node (node (node (lf 565253) (lf 1148555360443678910) (lf 16846225512) (lf 565253)) (node (lf 1035923583082487942) (lf 125353251864630) (lf 8560226086891635212320) (lf 1035923583082487942)) (node (lf 97926681115943860034904068) (lf 837768490630152222) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859779) (lf 8412697194487219961932) (lf 1859779) (lf 1859779))) (node (node (lf 918828891648401540) (lf 3391797) (lf 5903624714399380570126) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 1144026464598868044) (lf 8560226106682844512324) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 138550008840236) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 9372026976508780085344) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 47832447049751) (lf 3424613) (lf 6493974571253223391252) (lf 47832447049751)) (node (lf 31339638579237) (lf 1144052852877934716) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906933904) (lf 1135009369000722486) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718415) (lf 1022401787874983958) (lf 17114718415) (lf 17114718415))) (node (node (lf 18144022454295) (lf 123154362794012) (lf 7674674279463350894614) (lf 18144022454295)) (node (lf 105016045559963) (lf 1080976068271767580) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904298930329) (lf 117661569302606) (lf 136904298930329) (lf 136904298930329)) (node (lf 16443547829) (lf 1022431475763118118) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 598033) (lf 3293453) (lf 7674512144379207122956) (lf 598033)) (node (lf 15637749927) (lf 1026922978548154426) (lf 8560081975002093977638) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 14630469662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003056068993060733092) (lf 9298122896727891165262) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1140973581) (lf 3506491) (lf 7010456380421731205134) (lf 1140973581)) (node (lf 105015240155307) (lf 126452763508820) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364581849158054887438) (lf 119858445107246) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056431) (lf 1022401787203895308) (lf 2056431) (lf 2056431))) (node (node (lf 5972893717) (lf 3457393) (lf 7674638249566820237332) (lf 5972893717)) (node (lf 101716973625493) (lf 139646432690204) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 123151745450038) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919587536) (lf 1130491477735243802) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 53328528793629) (lf 837764097616855084) (lf 6493974574551758274586) (lf 53328528793629)) (node (lf 68723570860061) (lf 126450682986524) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510305309) (lf 123159664394326) (lf 6510305309) (lf 6510305309)) (node (lf 17114783975) (lf 16845766704) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1646745) (lf 3293463) (lf 6493974566855176880140) (lf 1646745)) (node (lf 11611234443) (lf 15033491552) (lf 8560145030894435418160) (lf 11611234443)) (node (lf 13490512069) (lf 117653516222494) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 1035951066443415636) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940557) (lf 3342663) (lf 7674593210272011567118) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 1008926172358901850) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714383) (lf 1144009971320127534) (lf 16040714383) (lf 16040714383)) (node (lf 7315693613) (lf 1022401787338113038) (lf 7315693613) (lf 7315693613))) (node (node (lf 32437673631771) (lf 3375485) (lf 107762072190996) (lf 32437673631771)) (node (lf 93696104730989123407855654) (lf 112155286749212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788950) (lf 123157785346106) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023669) (lf 1022408385615937568) (lf 2023669) (lf 2023669))) (node (node (lf 11476967587) (lf 981880385204600878) (lf 7010609509406131847194) (lf 11476967587)) (node (lf 1564735) (lf 1135026961187029020) (lf 1564735) (lf 1564735)) (node (lf 8389238813) (lf 136354475212896) (lf 8389238813) (lf 8389238813)) (node (lf 1121531563521933528) (lf 1022425979681292348) (lf 1121531563521933528) (lf 1121531563521933528)))))) (node (node (node (node (node (lf 155655) (lf 1121530463204868280) (lf 1130531062436134972) (lf 155655)) (node (lf 1351717) (lf 12080701492) (lf 104463939911706) (lf 1351717)) (node (lf 69823216705583) (lf 1135030259721961500) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603735) (lf 136354743648356) (lf 17114603735) (lf 17114603735))) (node (node (lf 1812045835) (lf 3178785) (lf 7674566187574735667212) (lf 1812045835)) (node (lf 12550758539) (lf 16107217008) (lf 8560262124484747264048) (lf 12550758539)) (node (lf 14564270277) (lf 131948912214046) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 1080989262411497556) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1204243) (lf 3457359) (lf 8560081961807954444302) (lf 1204243)) (node (lf 62125695672337) (lf 1117012563281772634) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 1035926877187260468) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517101) (lf 1022420479036063758) (lf 16980517101) (lf 16980517101))) (node (node (lf 120409073868939) (lf 3539325) (lf 5903651740395191353366) (lf 120409073868939)) (node (lf 31339772813337) (lf 136347495350300) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577667287) (lf 138550948364346) (lf 16577667287) (lf 16577667287)) (node (lf 2056439) (lf 1022421579755667488) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204363) (lf 139105000063164) (lf 15235334214) (lf 1204363)) (node (lf 1368103) (lf 1089590) (lf 7010591498306157215776) (lf 1368103)) (node (lf 13356277955) (lf 1135001672419213342) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 963882476215369804) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 42334217805837) (lf 3440941) (lf 7010609501709550452748) (lf 42334217805837)) (node (lf 97318390243469) (lf 963882479503720524) (lf 108864268189756) (lf 97318390243469)) (node (lf 13893197963) (lf 1144046255204073502) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 9298194958719975735382) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 83417800140907063963435012) (lf 3342681) (lf 5903633724897170210836) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 1080990363332509798) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1008905279020630068) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927727) (lf 828743701940862996) (lf 7449927727) (lf 7449927727))) (node (node (lf 4093878299) (lf 229381) (lf 7969714098252183502870) (lf 4093878299)) (node (lf 1116994424494424216) (lf 16107044892) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769429) (lf 113263388508236) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566565) (lf 15235055652) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 122887) (lf 3383707) (lf 6493893502061884063756) (lf 122887)) (node (lf 3825541159) (lf 136348368306230) (lf 7010555471708161441828) (lf 3825541159)) (node (lf 1026930679425286276) (lf 112155286749214) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280612) (lf 8486529206778466173004) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81604190059559036492267526) (lf 3424567) (lf 5682272792713718054926) (lf 81604190059559036492267526)) (node (lf 26941189349415) (lf 1026933973798649934) (lf 8560226107782356140102) (lf 26941189349415)) (node (lf 130306155323533) (lf 9298167914032467279916) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 9372026978707803340900) (lf 909355) (lf 909355))) (node (node (lf 83573018345606) (lf 3457383) (lf 7969714097152671875092) (lf 83573018345606)) (node (lf 64325255864341) (lf 112155286552604) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933443) (lf 14630469686) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 1022418280549646358) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 34636831121423) (lf 136348502523932) (lf 7674701301061115166742) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 981897974504865820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9150593986187843141784) (lf 138552290541646) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121147479) (lf 1022418282294476848) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1253511) (lf 3260687) (lf 6936651388628737638412) (lf 1253511)) (node (lf 15637815465) (lf 13691314252) (lf 101166210285606) (lf 15637815465)) (node (lf 1646665) (lf 16643981342) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 8412724217184495861838) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 3350935) (lf 6493974567954688507918) (lf 3288473613)) (node (lf 105015240155279) (lf 136348502523988) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300559) (lf 138550143057966) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056395) (lf 1022418279878557708) (lf 2056395) (lf 2056395))) (node (node (lf 10805780631) (lf 3473779) (lf 7969822183543728963604) (lf 10805780631)) (node (lf 9002857885867424759972) (lf 11677319196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 1035945568885194806) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085497268139327664) (lf 1022420479841370138) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10625756950164750401552) (lf 1144008872278605868) (lf 7674566195271317061658) (lf 10625756950164750401552)) (node (lf 11658617006051033448476) (lf 981902372551442460) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6107537437) (lf 139652339056726) (lf 6107537437) (lf 6107537437)) (node (lf 66527500640313) (lf 1022424879901212728) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 548875) (lf 1007707) (lf 16845865020) (lf 548875)) (node (lf 88255274414891845003001860) (lf 963869285229969460) (lf 118757591285786) (lf 88255274414891845003001860)) (node (lf 69823216672799) (lf 1117018059967332380) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114554575) (lf 136354877866086) (lf 17114554575) (lf 17114554575))) (node (node (lf 9597722763) (lf 3326241) (lf 90169349013516) (lf 9597722763)) (node (lf 26941055082509) (lf 16912449541) (lf 103366441533496) (lf 26941055082509)) (node (lf 15638143177) (lf 1117010363385823262) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642341) (lf 1117019159478976596) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 3244369) (lf 103363622961166) (lf 10134659219)) (node (lf 97318524526761) (lf 1135030260460388448) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750395921) (lf 12080283700) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 1022435872199081998) (lf 15906676941) (lf 15906676941))) (node (node (lf 119859250946186) (lf 3441023) (lf 7231817313704694988822) (lf 119859250946186)) (node (lf 66524279119913) (lf 918836583665713180) (lf 66524279119913) (lf 66524279119913)) (node (lf 14430134471) (lf 9298077849736501100602) (lf 14430134471) (lf 14430134471)) (node (lf 2056419) (lf 1022435873407041568) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597587) (lf 14093884496544902529086) (lf 15235416144) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 113258623778870) (lf 7674701306558673305632) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 918829986595848222) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 1035940071327039564) (lf 15101206689) (lf 15101206689))) (node (node (lf 81000834017453136398098436) (lf 3522863) (lf 108861046964236) (lf 81000834017453136398098436)) (node (lf 130304007577741) (lf 1035940073407561804) (lf 107764890763326) (lf 130304007577741)) (node (lf 1679437) (lf 102266124582956) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 9298185953719744233562) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516071190675) (lf 3490139) (lf 82473304375316) (lf 99516071190675)) (node (lf 12550840499) (lf 1135033558995271782) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 8043744285419708792884) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 1022421578950361108) (lf 16175194343) (lf 16175194343))) (node (node (lf 33537319477261) (lf 112159112134684) (lf 7010510428015306260502) (lf 33537319477261)) (node (lf 94905178124558541550665770) (lf 927853678659469340) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048106303450790821912) (lf 123158993305676) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564533) (lf 1022420480646676518) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1171591) (lf 3260681) (lf 5682263784414951669772) (lf 1171591)) (node (lf 7046766629) (lf 12483338298) (lf 7231952429390097743908) (lf 7046766629)) (node (lf 56630687899719) (lf 12482723870) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705812644037) (lf 9150621000632472748108) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 113811198697611) (lf 3227961) (lf 6936651389728249266190) (lf 113811198697611)) (node (lf 34637904994319) (lf 117656804573268) (lf 118761215164496) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 95663149203502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133264657432618) (lf 9372026979807314968678) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1253401) (lf 3359083) (lf 90169885884436) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 119852807471132) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 16107044918) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 1022431474689376278) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636696838159) (lf 139647037456412) (lf 7674728322658879438870) (lf 34636696838159)) (node (lf 9224227823600260169882) (lf 1080977167783411740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14698569931) (lf 15301640276) (lf 14698569931) (lf 14698569931)) (node (lf 8523800631) (lf 1022425978875985968) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1253509) (lf 3277077) (lf 5903651734897633214476) (lf 1253509)) (node (lf 3959791659) (lf 1089620) (lf 104464745218086) (lf 3959791659)) (node (lf 7047028807) (lf 112155823800350) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1035945568885194836) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436219409) (lf 3227973) (lf 7231844330904412749838) (lf 5436219409)) (node (lf 105015105872015) (lf 139647037456468) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730831) (lf 9298077843139431333934) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 1022425976460066828) (lf 1941613) (lf 1941613))) (node (node (lf 12416393365) (lf 3375481) (lf 7305766418486741418004) (lf 12416393365)) (node (lf 9002857885867424645268) (lf 918833285130780700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1080987063388209206) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 1022431474957811738) (lf 958515) (lf 958515))) (node (node (lf 15033704592) (lf 11677319173) (lf 90170288537626) (lf 15033704592)) (node (lf 139100905971885) (lf 1135024762163740700) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510256157) (lf 131956025983066) (lf 6510256157) (lf 6510256157)) (node (lf 136905775456473) (lf 972878682836893752) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1138821) (lf 2056411) (lf 15235268670) (lf 1138821)) (node (lf 125906229436579) (lf 1035926879268028468) (lf 7010510433512864399392) (lf 125906229436579)) (node (lf 139650796044462) (lf 1135033558256893980) (lf 139650796044462) (lf 139650796044462)) (node (lf 139653010899158) (lf 138554572243056) (lf 139653010899158) (lf 139653010899158))) (node (node (lf 10403045515) (lf 3260709) (lf 7674638245168773726220) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 17046683653) (lf 7674728341350577111096) (lf 90673421238057828838834188)) (node (lf 6107553867) (lf 1080987063388209182) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642281) (lf 1135043453861691476) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403111059) (lf 3408215) (lf 7969876223440722624526) (lf 10403111059)) (node (lf 132503030833321) (lf 1080989263955099748) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901350691461164236816) (lf 125356405981236) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906480301) (lf 9530466318) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888236557) (lf 9060139013) (lf 84672461881366) (lf 18143888236557)) (node (lf 11511308765289616048152) (lf 13690830876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16577650839) (lf 1135009369000935482) (lf 16577650839) (lf 16577650839)) (node (lf 1859763) (lf 1022408385884373028) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106501) (lf 17114783983) (lf 15235481688) (lf 106501)) (node (lf 783718705347707014) (lf 119855693643830) (lf 7969876233336327274528) (lf 783718705347707014)) (node (lf 55531042086981) (lf 1116988373152940062) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 8486466156383682871372) (lf 843875) (lf 843875))) (node (node (lf 918813498284261508) (lf 3260721) (lf 127552744914956) (lf 918813498284261508)) (node (lf 130304812884109) (lf 1135019265209892940) (lf 7674737355146901635140) (lf 130304812884109)) (node (lf 7315497029) (lf 117659287601196) (lf 7315497029) (lf 7315497029)) (node (lf 8855486620552901755048) (lf 8486529217773582450784) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 98966046916740) (lf 3514795) (lf 6936669407425293664276) (lf 98966046916740)) (node (lf 12550824083) (lf 1144046255808168048) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 9371972909123995729972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718439) (lf 1044959918052671508) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946329101) (lf 117656670355484) (lf 7010555464011580047382) (lf 1946329101)) (node (lf 94905178124557991190806554) (lf 1008918473160097820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043081) (lf 138552156323916) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114357) (lf 1022424878693253158) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 335879) (lf 3195149) (lf 6936642381429482881036) (lf 335879)) (node (lf 11342766245) (lf 102263507550266) (lf 7674728330355460833316) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 13825064990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 981897974504915022) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 927837190414786694) (lf 3391803) (lf 82472901722126) (lf 927837190414786694)) (node (lf 91277957943850287122137102) (lf 125353251864660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 113261375242286) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 1022395190134030348) (lf 1941707) (lf 1941707))) (node (node (lf 5972893719) (lf 3375473) (lf 6789194534027151147028) (lf 5972893719)) (node (lf 103915996995733) (lf 131948911771676) (lf 103915996995733) (lf 103915996995733)) (node (lf 981902380672499858) (lf 112155823800374) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057856689) (lf 15234940950) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1318945) (lf 9060384798) (lf 114359276273686) (lf 1318945)) (node (lf 68723570860085) (lf 119852807913500) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305365) (lf 16912449620) (lf 6510305365) (lf 6510305365)) (node (lf 17114800375) (lf 11811971120) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1384593) (lf 3211543) (lf 7674539165976971395084) (lf 1384593)) (node (lf 11745468587) (lf 14362402902) (lf 8560118009296671146032) (lf 11745468587)) (node (lf 5973352521) (lf 1135019264605519902) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 1035947767908483156) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940559) (lf 3211591) (lf 90169483231246) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 1080981567373705302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893197967) (lf 963865983540953134) (lf 13893197967) (lf 13893197967)) (node (lf 7584194605) (lf 15234859020) (lf 7584194605) (lf 7584194605))) (node (node (lf 14564139161) (lf 3539321) (lf 7674728321559367811092) (lf 14564139161)) (node (lf 34638441930775) (lf 1135006070465789980) (lf 34638441930775) (lf 34638441930775)) (node (lf 47834326425623) (lf 112162668904506) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 15234973722) (lf 811059) (lf 811059))) (node (node (lf 2617548835) (lf 918829990421299246) (lf 96767358402586) (lf 2617548835)) (node (lf 138551150198956) (lf 1035947767908483100) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389304397) (lf 125359358771296) (lf 8389304397) (lf 8389304397)) (node (lf 136905641238713) (lf 16845832248) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347516) (lf 16845930564) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1144013269854748677) (lf 7674638256163890004000) (lf 8412490009117514285188)) (node (lf 139650796044462) (lf 1144050653250650140) (lf 139650796044462) (lf 139650796044462)) (node (lf 1843297) (lf 139654889193596) (lf 1843297) (lf 1843297))) (node (node (lf 13624369291) (lf 3260711) (lf 7231952416195958210572) (lf 13624369291)) (node (lf 103915460059301) (lf 927853682484691020) (lf 118759604551736) (lf 103915460059301)) (node (lf 14698520779) (lf 1117018059967332382) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803303) (lf 8855446079352376918102) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 3178841) (lf 114358739402766) (lf 14161240211)) (node (lf 8855234388183685070992) (lf 1135032459349426276) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178595529) (lf 139650057355316) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211023) (lf 1022405086275698708) (lf 7584211023) (lf 7584211023))) (node (node (lf 33537051025429) (lf 98959536390151) (lf 7010483406417541988374) (lf 33537051025429)) (node (lf 136351858458792) (lf 14630469660) (lf 136351858458792) (lf 136351858458792)) (node (lf 48934106603593) (lf 8855446063959214129210) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389599349) (lf 1022425978070679588) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1155205) (lf 3162371) (lf 5460875833932270125068) (lf 1155205)) (node (lf 1035923583015338118) (lf 126452763508790) (lf 114359947362336) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 12080021534) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 9298140910026889052236) (lf 1859747) (lf 1859747))) (node (node (lf 1171471) (lf 3424565) (lf 6124985643284297842702) (lf 1171471)) (node (lf 8707709976289488486540) (lf 113258623828046) (lf 114362363281476) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 139649520484396) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 9372081019704308629600) (lf 909421) (lf 909421))) (node (node (lf 84022336846697872777953286) (lf 3457381) (lf 6789122476433113088020) (lf 84022336846697872777953286)) (node (lf 31339638579221) (lf 98959536406556) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609772716176) (lf 13690830902) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718383) (lf 1022405086409916438) (lf 17114718383) (lf 17114718383))) (node (node (lf 18144022454287) (lf 125353386082332) (lf 8560117995003019984918) (lf 18144022454287)) (node (lf 103916399648923) (lf 1117004865827602460) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117015867454570696) (lf 123159127523406) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1135043461982748852) (lf 1022435873809694758) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 335897) (lf 3326221) (lf 81373255860236) (lf 335897)) (node (lf 11879653541) (lf 1080966174076698682) (lf 96768163708966) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 15033171998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 8265123242996786741326) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731791) (lf 3522875) (lf 7231817309306648477710) (lf 2214731791)) (node (lf 97318524510351) (lf 126452897726548) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551566) (lf 123156980039726) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958091) (lf 1022405085738827788) (lf 1958091) (lf 1958091))) (node (node (lf 3825475609) (lf 3482023) (lf 96766955749396) (lf 3825475609)) (node (lf 134702591025317) (lf 11543085084) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933445) (lf 125351037141046) (lf 5704933445) (lf 5704933445)) (node (lf 1085498367919587504) (lf 1022407285701640218) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 53328528793625) (lf 11543814188) (lf 6789122479731647971354) (lf 53328528793625)) (node (lf 33538661785629) (lf 131948912214044) (lf 33538661785629) (lf 33538661785629)) (node (lf 6107603021) (lf 125358687682646) (lf 6107603021) (lf 6107603021)) (node (lf 17114783959) (lf 1022420481854636088) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1646761) (lf 3326231) (lf 6789122472035066576908) (lf 1646761)) (node (lf 11745452195) (lf 15301910628) (lf 104465416306736) (lf 11745452195)) (node (lf 14027399367) (lf 119852807913502) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 1080987063388209236) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3162443) (lf 91268994875406) (lf 11879587985)) (node (lf 1450033) (lf 1026940570734198874) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 8855446057362144362542) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501005) (lf 1022405085873045518) (lf 8389501005) (lf 8389501005))) (node (node (lf 50029859676187) (lf 3391869) (lf 114359142055956) (lf 50029859676187)) (node (lf 93696104730989123407855638) (lf 5637586972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 125356808634426) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 1022413883174158368) (lf 2056437) (lf 2056437))) (node (node (lf 12013838499) (lf 1144009971790233646) (lf 103364428267546) (lf 12013838499)) (node (lf 34638576148527) (lf 1144034160575987740) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101288663) (lf 138553498501216) (lf 15101288663) (lf 15101288663)) (node (lf 1121531563521933496) (lf 1130512370738184252) (lf 1121531563521933496) (lf 1121531563521933496)))))) (node (node (node (node (node (lf 548871) (lf 2056315) (lf 12617277500) (lf 548871)) (node (lf 55528894341157) (lf 918833288956182580) (lf 107762474844186) (lf 55528894341157)) (node (lf 69823216705567) (lf 1144037459110920220) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114603727) (lf 138553766936676) (lf 17114603727) (lf 17114603727))) (node (node (lf 2885787659) (lf 3211553) (lf 87970325725196) (lf 2885787659)) (node (lf 1417261) (lf 16107233392) (lf 118759067680816) (lf 1417261)) (node (lf 15638012101) (lf 136347495596062) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 1117018059967332436) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1543675923) (lf 3490127) (lf 96766553096206) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 1135026961791287386) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412305) (lf 102266661453876) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177933) (lf 1022425976594284558) (lf 16175177933) (lf 16175177933))) (node (node (lf 102264984453258) (lf 3359103) (lf 6493947550754970746902) (lf 102264984453258)) (node (lf 66524279136309) (lf 138546787041308) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384919) (lf 139650460008506) (lf 14564384919) (lf 14564384919)) (node (lf 2023651) (lf 1022424878290599968) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335435) (lf 1139548161054703804) (lf 16845946950) (lf 1335435)) (node (lf 56628540203047) (lf 1105974) (lf 101165807632416) (lf 56628540203047)) (node (lf 13624713411) (lf 95661135872030) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 981896874993287244) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 80999653353768227677749252) (lf 3522861) (lf 103363488743436) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 981896877879017548) (lf 114361826410556) (lf 130304007577765)) (node (lf 14698504387) (lf 1144050653250650142) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 9298239994716249522262) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83418980732527781374738436) (lf 3391835) (lf 6789077440436839301140) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 1080990363466727526) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 1026919677798547508) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735119) (lf 1022418280415428628) (lf 8523735119) (lf 8523735119))) (node (node (lf 18143888187405) (lf 1089564) (lf 87970996813846) (lf 18143888187405)) (node (lf 1531963) (lf 16643981340) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 13690896460) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566549) (lf 16845668388) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 188423) (lf 3178761) (lf 7010402336126691033100) (lf 188423)) (node (lf 7046766631) (lf 138547391594550) (lf 7674638258362913259556) (lf 7046766631)) (node (lf 1026932878448541828) (lf 5637586974) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 8855464088253328293964) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370651179753903570950) (lf 3473719) (lf 5903633721598635327502) (lf 81605370651179753903570950)) (node (lf 26941189349391) (lf 1135020364855738446) (lf 114362497499206) (lf 26941189349391)) (node (lf 130305886822541) (lf 98967723868206) (lf 130305886822541) (lf 130305886822541)) (node (lf 811083) (lf 9298276031209849946212) (lf 811083) (lf 811083))) (node (node (lf 963853893275631750) (lf 3506535) (lf 87970862596116) (lf 963853893275631750)) (node (lf 33538661720085) (lf 113254932398108) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933395) (lf 15033172022) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992464) (lf 1022420479572934678) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 17044242358287) (lf 138547391594524) (lf 7969849206241004863510) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 1008919572671741980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867454455960) (lf 14362001492) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121147447) (lf 1022420481317765168) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1384583) (lf 3178773) (lf 7010438364923710062604) (lf 1384583)) (node (lf 15637881001) (lf 13825515598) (lf 7010609516003201613862) (lf 15637881001)) (node (lf 4899528773) (lf 16912449566) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 8855446074954330406990) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 3547567) (lf 6789122473134578204686) (lf 5435957261)) (node (lf 131404458762415) (lf 138547391594580) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448519) (lf 139649654702126) (lf 14027448519) (lf 14027448519)) (node (lf 2056363) (lf 1022420478901846028) (lf 2056363) (lf 2056363))) (node (node (lf 12416393367) (lf 3506547) (lf 101165002326036) (lf 12416393367)) (node (lf 9002857885867424759956) (lf 98959670804508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 1117010363385823286) (lf 5704818709) (lf 5704818709)) (node (lf 974965) (lf 1130506870898262042) (lf 974965) (lf 974965))) (node (node (lf 10805772432) (lf 95666437537838) (lf 7969714100451206758426) (lf 10805772432)) (node (lf 103916399665325) (lf 1008923970718318620) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389353501) (lf 123159932829786) (lf 8389353501) (lf 8389353501)) (node (lf 13872496543863466164312) (lf 1022431476971077688) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 286739) (lf 1007675) (lf 1022431477373730878) (lf 286739)) (node (lf 88255274414894044227608580) (lf 981883683739484212) (lf 127553684439066) (lf 88255274414894044227608580)) (node (lf 69823216607263) (lf 1135032458745249820) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114521807) (lf 138553901154406) (lf 17114521807) (lf 17114521807))) (node (node (lf 10403029131) (lf 3178789) (lf 6936768482219049484300) (lf 10403029131)) (node (lf 33538393350157) (lf 16912523388) (lf 7674701319752812838968) (lf 33538393350157)) (node (lf 1663051) (lf 1008926169741606942) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 1144040757645852756) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403094675) (lf 3260753) (lf 7969849201842958352398) (lf 10403094675)) (node (lf 97318524526737) (lf 1144037459715145824) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192721) (lf 117659824472116) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 1044959917650018318) (lf 15906676909) (lf 15906676909))) (node (node (lf 981886983751221386) (lf 3473791) (lf 7674539171474529533974) (lf 981886983751221386)) (node (lf 11511025036863824265240) (lf 102260219002908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430134423) (lf 8043708259921224646714) (lf 14430134423) (lf 14430134423)) (node (lf 2056403) (lf 1044959918857977888) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597603) (lf 1720444884832141374) (lf 16846028880) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 113258757996598) (lf 7969849211738563002400) (lf 88859811120685952352403462)) (node (lf 14161633475) (lf 95663149137950) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 1117004865827668044) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552835723) (lf 3178801) (lf 8560226075896518934540) (lf 112711552835723)) (node (lf 103915460010125) (lf 1035940073541779532) (lf 108864402407486) (lf 103915460010125)) (node (lf 5436448837) (lf 112161729380396) (lf 5436448837) (lf 5436448837)) (node (lf 136905372803241) (lf 9298194960918998990938) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 810731505810817156) (lf 3539291) (lf 5903651739295679725588) (lf 810731505810817156)) (node (lf 12148170915) (lf 1144040758250029158) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353737) (lf 9150548929844295155764) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 1022425976996937748) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214830093) (lf 112159246352412) (lf 7674593214670058078230) (lf 2214830093)) (node (lf 94905178124558541550665754) (lf 112155823800348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584074776) (lf 125358016593996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852433461) (lf 1130506871703568422) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1237127) (lf 3293449) (lf 5903624713299868942348) (lf 1237127)) (node (lf 3825606697) (lf 12483354682) (lf 7010609514903689986084) (lf 3825606697)) (node (lf 56630687948871) (lf 1008908577555300382) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 9150666036628746534988) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 783705509597364358) (lf 3277113) (lf 7010438366023221690382) (lf 783705509597364358)) (node (lf 34637770711055) (lf 119855693643860) (lf 127557308317776) (lf 34637770711055)) (node (lf 1062963875027697804) (lf 1135002771930923054) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958125) (lf 9298276032309361573990) (lf 1958125) (lf 1958125))) (node (node (lf 1677910037) (lf 3391851) (lf 6494001592850987663380) (lf 1677910037)) (node (lf 103916265447603) (lf 123151745007644) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 16643981366) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 972859989528608790) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551816850933027127318) (lf 1089566) (lf 7969876227838769135638) (lf 10551816850933027127318)) (node (lf 1548349) (lf 1117005965339246620) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 15435874388) (lf 14698569883) (lf 14698569883)) (node (lf 7986798679) (lf 1022431476434206768) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1384581) (lf 3293461) (lf 6789095450437302304780) (lf 1384581)) (node (lf 3959808043) (lf 688135) (lf 8560262118987189125158) (lf 3959808043)) (node (lf 5436416069) (lf 981896874993221662) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 1117010363385823316) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9731956877) (lf 3260741) (lf 7674566188674247294990) (lf 9731956877)) (node (lf 131404458745999) (lf 981902375437156438) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448463) (lf 9371864819434403758126) (lf 14027448463) (lf 14027448463)) (node (lf 7584194661) (lf 1022431474018287628) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563877013) (lf 3408249) (lf 7674701299961603538964) (lf 14563877013)) (node (lf 34638441930803) (lf 98961684070428) (lf 34638441930803) (lf 34638441930803)) (node (lf 48934106587159) (lf 1035953265466703926) (lf 48934106587159) (lf 48934106587159)) (node (lf 974947) (lf 972862188551864346) (lf 974947) (lf 974947))) (node (node (lf 123156108083344) (lf 11678031918) (lf 6789149501329412243482) (lf 123156108083344)) (node (lf 103916332548268) (lf 1144031961552699420) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389402701) (lf 136354072559706) (lf 8389402701) (lf 8389402701)) (node (lf 136905775456441) (lf 1044959920468590648) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1204357) (lf 2056379) (lf 16845881406) (lf 1204357)) (node (lf 99517413531813) (lf 1080962875541815348) (lf 91270202834976) (lf 99517413531813)) (node (lf 17047216314) (lf 1117024657037197340) (lf 17047216314) (lf 17047216314)) (node (lf 139653010899150) (lf 139654083887216) (lf 139653010899150) (lf 139653010899150))) (node (node (lf 11476787339) (lf 3309861) (lf 96766418878476) (lf 11476787339)) (node (lf 97318390292645) (lf 17046741118) (lf 7969876246530466807864) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 1135030259721961502) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205353373736) (lf 1144050653250650196) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3424599) (lf 107761669537806) (lf 12013723795)) (node (lf 132503030833297) (lf 1117018060839911524) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 131953475846196) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 16845488142) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477275) (lf 8925921287) (lf 6493974572352735019030) (lf 33537319477275)) (node (lf 136901614280873) (lf 13825064988) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076770979996205891734) (lf 9298122885732774887482) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 1022418281489170468) (lf 1728691) (lf 1728691)))) (node (node (node (lf 172037) (lf 17114783935) (lf 16846094424) (lf 172037)) (node (lf 8486285992611741450374) (lf 119855827861558) (lf 107762877497376) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 1135002771930857502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 9298122895628379537484) (lf 1876195) (lf 1876195))) (node (node (lf 7527046280383705464964) (lf 3309873) (lf 5534689832924518449166) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 1135019265344110668) (lf 8560181070686570725444) (lf 6936768500368374268044)) (node (lf 5167947789) (lf 119858310889516) (lf 5167947789) (lf 5167947789)) (node (lf 9150634525732254580904) (lf 8855464099248444571744) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 98966248267908) (lf 3375461) (lf 7010456383720266088468) (lf 98966248267908)) (node (lf 837768498751226002) (lf 1135043454465704056) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855378520966094717072) (lf 9371981916323250487348) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911055) (lf 15234924564) (lf 16040911055) (lf 16040911055))) (node (node (lf 4093878293) (lf 117656804573212) (lf 96767089967126) (lf 4093878293)) (node (lf 105016045559987) (lf 1026932871938015260) (lf 105016045559987) (lf 105016045559987)) (node (lf 136903762043033) (lf 139651667968076) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549861) (lf 1022425978204897318) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 204817) (lf 3244301) (lf 7010429357724455305228) (lf 204817)) (node (lf 11879653543) (lf 963872583764852794) (lf 127554355527716) (lf 11879653543)) (node (lf 118211393151171) (lf 688158) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 1008919572671791182) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 927837190347636870) (lf 3440955) (lf 5903651735997144842254) (lf 927837190347636870)) (node (lf 91277957943849737030778894) (lf 125351037140999) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 11677630510) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 1022398488668962828) (lf 1941675) (lf 1941675))) (node (node (lf 2214797333) (lf 3408241) (lf 7010555462912068419604) (lf 2214797333)) (node (lf 103916265447589) (lf 136347495153692) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385299) (lf 1135019264605519926) (lf 5973385299) (lf 5973385299)) (node (lf 132507057660081) (lf 16845553686) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18144022470681) (lf 123154362794014) (lf 118757322850326) (lf 18144022470681)) (node (lf 33539064438813) (lf 123151745450012) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510305357) (lf 17046683732) (lf 6510305357) (lf 6510305357)) (node (lf 16712130791) (lf 15235153968) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1646737) (lf 3227927) (lf 84671790792716) (lf 1646737)) (node (lf 11611234467) (lf 14630821978) (lf 101166881374256) (lf 11611234467)) (node (lf 7047094345) (lf 113255335444510) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 1135026961187029076) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715085) (lf 3260743) (lf 6936723447322287325198) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 1135024762163740677) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040714439) (lf 981880382318870574) (lf 16040714439) (lf 16040714439)) (node (lf 8389501029) (lf 16845471756) (lf 8389501029) (lf 8389501029))) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969876226739257507860) (lf 7969822190145161576596)) (node (lf 31339772698647) (lf 102258474139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 12482936890) (lf 65426780905495) (lf 65426780905495)) (node (lf 679987) (lf 16845586458) (lf 679987) (lf 679987))) (node (node (lf 2886000675) (lf 95666437783598) (lf 7010591495007622332442) (lf 2886000675)) (node (lf 1135011022429913260) (lf 1080983764853276700) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 5704884253) (lf 126458870415456) (lf 5704884253) (lf 5704884253)) (node (lf 136905641107641) (lf 1022421581634715708) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1204359) (lf 139105000128748) (lf 1022431477910601798) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1144013270325116980) (lf 7969786161343779700768) (lf 8412526037914533249156)) (node (lf 1597507) (lf 1144052852273938460) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 8043708269816829296716) (lf 6510288977) (lf 6510288977))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 7674674273965792755724) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 112159112200268) (lf 127555697705016) (lf 95119232770189)) (node (lf 13758980235) (lf 1117019159478976542) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 8486529212276024311894) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3211609) (lf 118756785979406) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 1135032459483644004) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353743) (lf 7896125296833490157620) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584210991) (lf 1022407285298987028) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946378261) (lf 98965106622492) (lf 7231844335302459260950) (lf 1946378261)) (node (lf 136351858458776) (lf 15033171996) (lf 136351858458776) (lf 136351858458776)) (node (lf 66526426882133) (lf 9298185936127558189114) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 1022431475628900388) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1220741) (lf 3416479) (lf 5682236762817187397644) (lf 1220741)) (node (lf 1384489) (lf 126452897726518) (lf 118757993938976) (lf 1384489)) (node (lf 125907840344261) (lf 98961684070430) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 8412724216084984234060) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 3473717) (lf 6493920524759159963662) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 113258758045774) (lf 8560262135479863541828) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 9298077842039919706156) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 9298194966416557129828) (lf 892971) (lf 892971))) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 6936696429023057936404) (lf 84023517438318590189256710)) (node (lf 33538930286629) (lf 3624124444) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 13825065014) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 1022407285433204758) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636831121435) (lf 126452763508764) (lf 101165136543766) (lf 34636831121435)) (node (lf 103916399583387) (lf 1135019264605519900) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905540248) (lf 126457662455886) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023543) (lf 1044959919260631078) (lf 2023543) (lf 2023543)))) (node (node (node (lf 598057) (lf 3162383) (lf 5682272791614206427148) (lf 598057)) (node (lf 12416524453) (lf 1135009369605242938) (lf 6936804525309719674918) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 15301640222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 8412697195586731589710) (lf 1892455) (lf 1892455))) (node (node (lf 3288473615) (lf 3244349) (lf 7674539167076483022862) (lf 3288473615)) (node (lf 105015240155303) (lf 131950321729620) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920480632667160590) (lf 125356003328046) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958059) (lf 1022407284762116108) (lf 1958059) (lf 1958059))) (node (node (lf 5972959257) (lf 3359091) (lf 6936804515414115024916) (lf 5972959257)) (node (lf 134702591025301) (lf 918828887084204060) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933397) (lf 126450682986550) (lf 5704933397) (lf 5704933397)) (node (lf 8892402629997261095088) (lf 1022408385213284378) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10625473221738958618640) (lf 11543830572) (lf 6936696432321592819738) (lf 10625473221738958618640)) (node (lf 68723570810925) (lf 136347495596060) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389353557) (lf 131955757547606) (lf 8389353557) (lf 8389353557)) (node (lf 16577781975) (lf 855785090914435128) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7379454317793767374980) (lf 3408159) (lf 6936696424625011425292) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 15301927012) (lf 107763951239216) (lf 12550791339)) (node (lf 14564270279) (lf 123151745450014) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1135030259721961556) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3457357) (lf 7010555459613533536270) (lf 14027071633)) (node (lf 26941189365801) (lf 1026940570868416602) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 9298167915131978907694) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 1022407284896333838) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738724379) (lf 3416479) (lf 8560262109091584475156) (lf 50031738724379)) (node (lf 93696104730988573316399126) (lf 117653515976732) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384979) (lf 126456320278586) (lf 14564384979) (lf 14564384979)) (node (lf 2007267) (lf 1022418281220735008) (lf 2007267) (lf 2007267))) (node (node (lf 11476983971) (lf 1144009971924451374) (lf 7674701303260138422298) (lf 11476983971)) (node (lf 34638576148511) (lf 1026943867054456860) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101288655) (lf 139653010145376) (lf 15101288655) (lf 15101288655)) (node (lf 1121531563521802424) (lf 1022431477239513148) (lf 1121531563521802424) (lf 1121531563521802424)))))))
set_option maxRecDepth 524288 in
private def p36330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39caa02c81510261842754c815205e39e63118ea90bbe39e257fcaff15fa01fa986d30d1091500640a852d0a6238fc2f18ea8841f4fe46cf86db041e1d84a008815280a17644a45405902a39caa00c8150bf2177c5f953fb8b622136030884d124525267398e790bc614a4715420f902e4fec9fc820f0eb2224435686e51292133c2244daf924225ac4864aa9862e01fa4a4cef7205e1b94266901d096236ba448d02f0dca010c01e84cd203a3bdc2588aa8841f1e1436d877d0e861f8c3ae875b0ff6098c080848902ea40ec9ff828705520a8c77b8fa7006a0934a008697129225e4448820f28070ce41cd540188da11cc813901d00a6010c03f53ff902e0fd2591c6e70db64ce403f804d05f5224e4b5889296432c84591807ea7f31e3436d88170efa1a949fc875d0cae0a8c1f853fd81ea01fa756c17500fd367e40a8ead102e367c607817f1eee063640a881703170634012818aa7f70aa41fa53f98f1a1e143da86a50ffa0d5c32b53f786224fd639982f6a7db0ec49f685caa7e7092410453f1a79e174c37585530aa209ec13b8030a7df0cd4199939aa747204c39e93a2a7db2374473892ea7d7204c3ed873510754fa6407840127614efe9df883a922f25cc48b4907926a241a9f3c17504c64f96080807ea7c7239c46e48c7918e25164ae8944a6eb203c2009374930f116433b48d3930e234c416c80b105a1dcc1d653e18e0225ea9efc1010a7a4f7603e8322a7b7113c81253d9902e20843c183c4a7af4e4c37553798c6a4de29eac29121214f4e3e4872110554f4607980d0a79f1b843c985d2a79b113c33253cb833206ac89b53c98a3213f29e3c49909914e76243807ea5ab205c0f683cb25aa0ccc19a939ca78b222c9e1c84d00c107b640b86e905060a140f648cd92d62332468c93111a14f06383875aa77f1e2c1e249518e3620aa366c9510d994ef638493bb89464eaa4bec551006120fe41f897ca77309fc3754831901620c29dbc817050a06141e553b580ee01ec0f453b38e4e20c29d8c7cd105d4d86030936107294ebe08a814a8b831c6c3e6882a8b7b166c2bd431f8b7a01ec2e0431b863e01d418d51ad8276102411391aca75b1ca440587cd081620b29d5c7310dd5128625284a100614ea6456880b0f921c8441646698c6a19a29d3c6390e6e11643ef867ca74b12649c453a3882220ea4a6c25b04aa195a496c6390c7a08da422c845129a1b32420c84112594e864bf8926a73b12a49ce539f813a060c9cec4a700614e6e24f849b00614e660168188885f0274217811d00614e5e1f5871305714e563408666a6fb4df44c653938c7618f401853918f9620aa47fc95d11fd4e3e3888824a71b25f44bf8956a7174b5c4aa53898e2a4cfa9c3c71b270b202c41653838c6e1edc3858656a70309fc17b537f8c6e1c3c99f48ada6da261a421c843115922a633388a926fb25cc4a1537b84de0b421cfc39f0d994de62278668a6ef25144ae8918a6d303e4190483390664da4168537586560eb29b9c26f06560ed29b8c5410af120ae405882aa6df035c06a809501e203cc90d91b5037647ca9b6c98912f522ae4ae88aaa6d7202c137840505ae20cc9b4c8ab12ba263a9b3c2350e7208e29b2c051046a1ce49835363872601849b0c8cf109b254c426466d884a1172171c0510cda0b8c11b436d808209540fc821e86c70d8c3c1836ca6bf03f40f8535d80a2095c16f8234816700f415480b2a6b721a49acc979110d4d5e07181de8223044c0888798a6ab0cb41e25353807e1ed409b53518c5a1d829a7c57f0b0a1e629a6c11d0b9e15529a5c03f02da01fa995c67109024caa9a4c6390ce61baa9a3c1f904394d16029842b0932116a9a1c70d0e0e1ad2279c4f30856116a969d2d32682118422f84e7084a13229a0c47b08fa1322969c4f325a54cfe40b82790dd54cf639b933b89321baa993c275264d4cae028932aa673014412c807e825f043c0975337849e0e3a99ac18703120f0c999c5d10dd54cc6087816d025d4cbe13a8715265b1274375532b847200bc22f458d8b2216343cc532982e2079a993c73905e94c96029848100fd4c8e920874524794c861548322a63f205c20b531d8c72204c3ed8798a6370abc987531987460e6c3da836aa62f043c1ad812ea62b4c3c05a871505714c4e1dd8186a62303dc0f3530f807a02ca986c97911214c1e12a9306a6170e643528d14a61305c40f7530780a207e411c530585be014412b823a91e725dc47948d58a4a01fa43fc8d512fe21fa981c40301860742980c0f901694bfe408870b0f6e208297ec80b0f9a103441952fb891601fa97cc96312e6235a97bc10d02694b9e40584070a724b9a97ac0730b7d1c064c488d28a734b7c41645338a6601dc29c42958e020a52979c21905754bc640584050e5209bc41892df07614bbe196836aa5db18dc32a52eb90ee25ac43152e9902a12742e9482790221c4424e88270f02174a973c80b080e05ec1eb826d07614b9624287faa5c706041da41cf8276073a970c7a90dfe0f7c40e52df93164b764bf88d4852b029414a52db86520eb24a7c85f12ee24221cfc97f129d0e761cf807907394b66212847b0f66111296bc989130d4b562e98797079507b62e985510aa600c20f5c1eb00e607b2969c42b08c51ace039807906451ac6358807d0d65) (ReplayFast.packedGroup 6 0x48c4e3494386220fe2490c72f1075232e3968678911b1f642d987fa900f18dc403484b928625cc48148078f661a9432a41f383e600f402186e509a220544258807160e17745734807902a17d4403485f92ba24f2425cab5154e177c403ca9f0bc62b3a3c2c04512ee217c06346db9026205c17284188c23313429cc40d1a71144e4b5884b00c1083e48881e111ca22320f9c6110efa1e146cf85390d5e1b6c4658761041e2c8c5198a050d3a19fc31f88070f221d0c3f1902f1f26144c3fc892100fe16dc0b4816f1e7239cc81384691d5200dc7ab80471fea057481780eb0db61d844fc828706222b0401781f3088a3bdc7d3824b0686018498682089def40747ab8ff5205e1b941b682a51f863bdc2668377096234f2754c7a50dee18cc1b48367040a0f3c322881d127625cc4c049f9902e27e2739cf39006e03ac3c888170efa117c0178425203a11bc5608311043a0da44fcc3f113f24032560cf57008e3fd40ae82371f860ddc122936292433fd40ae902f01d603e407983131dee3c5c04180451242031c42f8977110a3aa40f149219026205c0e28e728a2740bc3be8785140a3e4c07587e30ffe40dc23a815f0c4a144c486896b124216c42d7856d1582117c0168425203a159479c816d02612b062b6881510261b9436d90270ae23d5c0b3807f01e613f430d46118efa1e146cf85390d5e1b6c4658761041e2c8c5198a050d3a1d0c3f184d5205e3e4c07586110ffe40dc0af8625158240bc81b847509aa1e3c3c2856d0b5e24844b5890d0a2a4c047d7859701e6059c03f5301895a11743368029203a12c49808ef68c2318442db807f01e6160c7d7461189aa205440984611f5e03cc03f85bb0c21501e16f8236940b28144a487fea02f2474439c97710e52b0640a88130c3528de2dd807e929305c44a44a338db61a7433f86330dca013402984fd14661fe451b8faf158125864bf89610ef13ebe817902709ae3c5a560c78f009e014c3c28597158240dc2b89026946f013c7ab4a338dca013436d805309fa013c40a88130f0a1df43ff8a331eae28dc1bb8ff4946f01447e14a338b32292c51b8a3f145e1c847d785b3146615242278ac49f5f176451c48cb841e14e46cf9407119527e64fc8cad07aa32a24fcc3d907be341a465c7850efa232c3ff87590d3a1abc31f87431fb640dc4fc807f269605341cc817102ce3ce47c98f57006e03a4023901705863ebc11c836d005e3e9c2228249203a11c4a0cc061109625ac4598308a82f07847d9cfb310ed405e4098817047610547e1901706f20b2466449f9a06e3f6c3c787850dce1b6c027804d00a2014c7ab8f171f860bd48138597059615c44fc5415923e21a64bc8868a80f367c1078539119603ec07f85310a5a501aa09c4710b61501e31f90371f26501c77b5411944e2122a07c92112d6502e44481e4a80f112480e8561096e188471448cb919614c429188151026185a4f4c5d92815232e3fc87590d5e18a431f87e3280e11247fa8fdb203a27a4127803b00fe05340b9816902de3e4c7ab8f39020e06ac2b3812710d225e44658393072a0ddc19c83431f860db47d3540d9ce217d471c540b8bc6177c71454078a32501c4f4c6db009a1b9c02882f5009e3fd47ed8f571e2e3f0c1bb82cb13d15026083813ea80f2054409807f0b6e1842a02d4051c87501c72185dd1cfd501e2ea85d71c6150167558e3d0bd239da9acc169028921569ac8854a80316ec9fcc53100fd2c8e9fc8813102e2c8c70e48c592e623129fcd017263f204c98f53398f5a258e4b989630ef122ee4bf88baa61725ac490503b910a40164bb885e9ffb24847d9c96b11113ebe40986e70db6205c73cc41705e539ce20a9016964722446c24ac58f9e15e49bb86649217242c513c97910a928160b9894981fa01fa448c4011aa114e61078d9f0f1a1e1436d877d0eba1d6c3fe894904c6040429c8a0500fe4ce4029867911222cb229cc539140b0104021903b1f4e190480e453982021df43c287fd129214e2448d03b1f86198c81345398db61e343c293390cf2098c03f8813100e205c54c8a4f15061c843e4889106222c8c4ef83fb04da0f64513853926e922464098a99102e293c4f98405082a289c1138fb2841f367c3c687850db6205c3be820f11222b14352875d0eb619543fe865704c60404021807f2672014c33c8a93149e2a0c73983d907aa277c10c8a049ce740147d786631ff9367e3c286db0efa1ab43ad8d7d89121fea57fc0ff00fd2b16107900d158a205c6be4ac59c0e0f6c5d04891841e1e443c288170efa2524352900d11221ffc7fa816f06ce3ce41a08d1491231a9470386a5112125263c2877d0ff605d43fe4891a6160f546be420f8f0a1df410787ff15fe22440b98f9291232bfc3be8785041e1ff435686af27f2367c7c989490dca1b6c3b0902f112203f403f9325009a409c27e8f1709ae2b1257fc77d0f0a083c3fe869d0d5a1abc3ff93f91b3e205436d8e7315fe1d8481794010b6639e2a00c8910dca1b6ca00807f264a01345898af3204e13f42278ac4a80303e477b902f102a1b9426784b31c76177c7154ea98c4640ba57fc6ad0d5e252640a8949102a177c2f5940115fd39ce3be8785041e1ff435687ff27f2367c40a806d0b7616dc0b78f391d52501428c8449203a159c4a4c9490bb2)) (q (ReplayFast.packedGroup 6 0x203c9714979902e28ca4bbc1a91ead25ce407921292e3011ca04496b80a2501a4a4c263129125a63ec943692cf00e49f9496582ce0e6a4afc3fd26e5257640593b0826f00f409b495b8afe4d324a9c16d262d24fe0479312927303e499043b1901e0ec2321c6330c85049601b81248ccb18d4332420b8072082a106c0390419082601c8208886f00ec21b4439807610e2055c0350155029e01a80a6815300d405440ad806a02b20a0c047028104fe023813e8287011c0a1413d808e04f2094c0370251031602280c4818f0114063422b809208aa116c049045908a60248228845f0124117412b806e04aa21dc03b0875049e01b812688a7012c229445580961152228c04b08a120be405882e926b25fc49c485193122142487c989127d23be4a988ee913b254c44e489592a6225242cc95310b122d64a988b490cb254c43248f792a6243a476c95311ed239e4b588ec913725ac44d487792d621da435c96b10d5232647388c89183239c46048a791ce229a441c8e71105246e49a891a910324d444046cd92ba1b324a5c95d12b524ee4b98970917b25cc45e491392e6244a478c9731275239647288f0924b2394492491191ca244247dc8e511f524c6498894a91c724c447148b7926222da44fc931113d225e498889691d725e4475449792ee125a009c977002522664bb88988ef325a43bc492792ce1de247ec9650ef121464af8778892f23f424b406190a20182427c84f00c121264248060908f211c03048dd91ba239c4c993848eef1c6431a93948ee7101c0c083af0eee202c1d886cb0ee61b149c2898b12fe249c2e553b390164eca1d6c80f07590ed640783b4875f203c1d743b3901e0eca2e5c80d0b95191631986448c8f18cc323544d80a65132270c05309c1512602694489c6318ec7185359809e4d62a10c813284124864098920a7a301349e848cb8c72232aa17c707285d506e383941a83e720440f953f784ea4fda171c25705c54d9612a9364a6cf01449b340b381f202ca4a6c637129919b6029866ca72f09e49cb53af809e4eba9c7c811271d51863939390a6ab205c9aa44f380a613ca9a3c255268d4cc601f9330a657096c995412f807e04baa2fc08f263508d60288234846f014411b423980a208e211ec0510479117e029845e88c7014c231445d80a6117222dc05308b5118602984609077204c41d423b80a208ea10ec04104390f3640b83cc8ba720542e948239022208a05cc03d017102d601e80b4840718f410144318c7610c209ac03f026904c601f813081a7013406940d7809a035a33ec6390cf94bde01f92f6828f013c0a3414b809e052a0a4c04f0291035602680d4819f013406740d1809a034205bc03d016d02ee01e80ba826700fc0994145809e0512a28c03f026d195e31b86568cb718dc32d467b8c7219ea33cc6390cf119de31c86768437010410d42238082088a10fc041043d088602082208887010c221444180861102223c043088d111602184448893010c22443c5902e0f121e3c817078d0f2640b83c88797205c1e552e190124b8232cc6370cb1197631b865c904b204441248219022208240fc811103d4f3e0269450a33f01048cf48078e06201a754c7091d514b6640a93ce925b0144496508d80864b6241ec28f05164232009c83d00255176067809701321baaa2dc601031510b622f863b085a1e62a2ac799023e5152a2cc6e3050a0a0c3cc854d0a9e00c2a2bd22b254e189495454558dc61b8404f9392a8a700b401284aaa8a303d42729448a89f09d407a80fb05ea4c1c15d44e189c25136215845ca8971dfc3c387faa89302640685447809a014417a54458f661a943fd42938df6081c14949878fb21cc431c869d130d510e31e86e3043e0aeaa20c4910a021372a1fd111059649b232ac7b325ca1952402c5290bfa12aa401c8030ef62012a1eca370c6150ee0b981f09c6311fc2428430946f16e451b4bbfa8662efc71885e11c7950e60b481670ffd50de2db8596a3c71fec3fe81750735467e0338021043d45be84081b5228145b6860916f09ae45b2876d0ed233e071c8f15435803a007c0c45433a86617dc2f28e76a8672f842ee8bfaa863319c6fe81db175150be39885190ec150b639885230ec150ae39886ad0a3a1d6a333c6350e4a1f4433354298dee1e941379427880a509a333c2270ccd509e39488d39012234aa12ca510bea2952a11c7a50dee2076404881ca3df18e48f754218faa2482a0fc7d527455076928916b06864a32a0dc03d008614a4269541194c64ea62fa8a6ca6db066c7ac530d8c5607ba980c03f00823cac7cc83431fb94be601f80410f6a4bba96dd1db2276066c83d4faf951e269c7d785f314f1484e13792daa3df1a743eb88caa2a347bc8a88193242540de14c86eaa05f3fd411282fd05a1409e8a39087033647a280ec7310a3e1d827fac69d1f871cb43ae4faf9f5e17ec2948a6291a720749b688d2920b25744824faf807a010c2fd84d314c53e9e7ab907f0336477a7abc193034e41c279cc8092752207277bc3370f3124f6407826f07fa0eb245fc93d12ba22fa754c03d00820c4413a82ba914b24ec4b988a49ce71b7c3b04d9f91562362454d2f90ef10b5639287d1044e22a416a4b23840e3e62583c2411f7d2b06a08806094670b7417283cc93f30184a0880ac938f) (q (ReplayFast.packedGroup 6 0x17c02e8059281e16aab01c35b0265580638186b6abff1eec32e5343890219c49a1933b08b957f647d887cabf704841a1856506d2349aafcc43711ca2172afbc0790b8957d6245848900fa01ec1d1839b0f6a1feaaf9c1010a7957c603985c4abdf03ec29d55edaba214f2aa5c0792a9557ae09e800f045157a6190826304ca200aaf3c48108c1579636786dd099d578e38a951cabc3239443855df80fa01d429d478581161e12aeec11526b1576e07b943aabb355cc09885c70f6a0442aebc07d0641575636a86e90571574e38994e4aba312f426286eaab9f092c01c804702a64f0a0c7c11b011e0ef40c748fd928a23f2ae6c11b0f31572e083812683fb07f410f55c984aa08d2ae3c6510d7557162c48146ab87043c09855c18ff20e82aa6d54d024d56fe3288444ab7b04240cd8126ab77139c2c9845aab73023c05a55b781360622adac899111d56ce44b886eab6310949b9869b088956be0929565027d56b604680ef01a120b6407876f0d9a23644c7882c8edf1dbc3ba95aba70a56a696f83acab4f097410f55a584be0872ad1c0fd261156860e081512b32042c4318877027d4e76021939cab3f24ec3f44d2b8f561eb43cf8d2aab3b21444b6559b81be037490e55998116031aacbc0eb01c243928a5c037007600e48a5559588ea40aaac9c16d06d556468108fbd0cc640c2ac7c563024d1b6e07982e50db64c5a498c8150c291a5e42789310d2d563603d807d0745561e03a9586ab17059c1d155898dfe1e9c40e558780e60e8aac2c07b07454dce23d9372ab0724ec4c6558183ea0822abfc2a5043955f61eb8b6aaaf71114264530387c22d7243fc40304de4c0c43f83b0aaf336c42808dc0aaef0cb4abac3cb297a0f1aab8c2792ae254eaab9c16f28a1537e0b994df0b7d55c63c183caaadf135c2be556d866a0f2aab5c0f7017555a60b28148aacf03c406a556590d221d2ab1c08f0311558604a8188aabf03bc05d555d8e524e12aadc1c721d555663dc83e9065a208436b83caaaaf048c1a55555849a4f0aaa9c41104fe4e8c3c583ccaaa31504a82554f878e0f243c586df1075553642c886caa9701cc190554984fe0f32a9fd3c32a7d551e3e0882eaa8b1e64aa1c11d2a8315540148188a9c31044a70553f924616b2a9ec7b10ff554ee38983eb104154e608a8146aa6f104c41d55358e262082a99c073026120ce3948832aa630814322552f8e6e1f7c22c8676aa5b123435d552b840e1eb43225529881a2572a92c40f2a49549e1ea8972aa4b1ca441854e58f722082a71d4e329ca2082a91c7b10ffd548613a82bcaa3f09d417b551d84ea1baaa8dc2070691546610c836aaa2f0cb4a2c9354aa2b0ef43cc551383b62e92466c8b3119a0e52a3ac7bb28e95446a2c83caaa1f1f7c3cc550d8e1a542e3dd92ec85ab030c16a55098fae19f2a83c72725f9541609d95038b3e15eaa80c13b089e15f2a7fc2190cad231e463837aa9fb0cb41e34da187fe36821b8c37112c553ee14283c8a9f324ec3f542d381861cac16951c7837606fc8e354f782964ebc08b83c6a78b4f140ef54f580fa01e42e345bd82761f4c2a085bca9e71ba415e54f186560ebaa77c169029153b6386821ca9d7126430954e984b208eaa73c07500f207a2a72c6cf0dae3d5aa71c77b0f0620ec36f83c4a9c31cf413f8f56a7af06140c183c327ad537e03b81eea9bb05c41d154db80e614f2a6cc17b075d535e1968366a9ab0eec0c542b185621baaa69c165028953464348848a99f0864a66c70f0cb9532e3868444a99309b41d854c78e7e1baaa62c3bb082d530e24285c4a98309e41e254bf865a1e62a5ec27f083552ee04b80d6a97309e49aa54b781224c3aa5ac211057151ae3cc84290881124e249818128d552ce33f844b0ced52c6456881ca95f1ce433b54ad83fa086aa55c42508b552a648d8926a94f1cd43ed847f091a19daa52c7350fb619f433b94a384b61aea351c5b90d461feaa50c1bb2395527e14080c905ed52760a28596a937096c11a549982220d440995497886e239403054958e161edc40f5493a4261f9c487c90f12d91aa691f92390ae2469a32ac6a90ca910fe386843f25d95246405840706524e144b0898aa91f0e041b2548d812a033aa45c7b1281212343ff548984be0e8aa43c115290b059c0a25483805a1172a40c1750b8d4e8613386b4928f1e7c34187e89283098c1cd4907892a15244a089472742241c48d85cb09be071c2be547f85ee0be413e8238916f22dc427547d848e144aa3dc16d026551e613f83c4a8ef025406b547584320d92a39d1cb0ae24acaa38c14110e6211a9f6c7d900f216dc40193ed0ffd51be04a93d0a8db0254068546b84da4c82a34c08d01a1519e388881ea8cb03d406a54638e222082a2ec0ff03d1513e87981c321a9510e1279362a86f097411154098f621ff2a03c2650d69500608a8144a7e71e842d287e6a7e3213c45b830aa7db1ecc35a53cd8e260c6a9dfc26f07694ec613286b89207240c48b8578a72b03cc06a5373884a117a9b5c59f0fcd27e601a89f8a69b20549f85321901e4fb2419c80b10654c5e026945ca62b0c3ca2753138c6e510a402c4e310092b1631a8ac4a5c714bca0052d3807a4c5232ac6370ca90b5631a82d4a4271f3c9e64f5790264efa519c72926d5262602992d292ff) (ReplayFast.packedGroup 6 0x2ee65dc8683176d5c6e7358e6eae1b5c3477381a71e555c360d4970cae33007403180b4ae2f305c7b9571586b65a6ab89c26307455c4602480451e015c3e04680d2ae1b06b476b570bae163f4c1218fbeae1709441238fa8ad7711fcb5d570988fe171ab83cf8b03263db2b82c75927415c0e79785711e315c0603a807307495bfe7df8fd32dfb0b2c78756fb80f601f41d2562d8dde58b2b7cc16503cd5bde0b59450adeb1a047094e8d8c6e18e47488e2d9d0e1a047464e2b9c5e38b43418e2aa02f04fc80b85aaade7043c09a4e0d8d023832b78c68d17415bbe344868d18115bb606d93c2ad9704bc032960c982f5b2c60b56eb972a2e6421a8ba0add3343468a84351a115b9e80280c490ab21540f056e5910a21cc09e56e3870e2de2b6fd6df1bed5b8624196bcadbf1a0c6fa56dd8c6e18e413386b700f60e92b4dc6370c7a5a6a75bceb71d6a1a3475c4eb78d061a2475b56db804a02d2b6ccf631eba0d0c78d4f878c823e1ab65c6392d961a245d156d782a204fab6ac17507493d2e02580471e954fc607493f0ada7176c6e456d18efe207a735c6370c7239b43418e6aad9f1e1c3c986390c76165c273845cad9b40e481a87e51fe55b2e31b8639182330443418c0aaa27544c63156c98c7218f411c56c78c46188481456c58c6e18f4130821ead87406c2b29034ad8313bcad656bf862e1d82b5ec6370c761112b5dc6390c76160c22f56b9944e029a4cdc99b133e01fab5bd035205a18947c856b5862a099c3ae56b386ee3cf2b06c03f2c195ac67d18f3506863fba60bc6370c7230366068c170d02304ab57c16d28a15aae31b86392d562f72b56c06111ca10eab55cbdb0d022f62b54c48301f6130c29e43af93164b741d756a78c6e18e403480670d695a960d581af1dad3f967cb86411fc93006600868118055a2e0cc968aad4708e417941e38a26078a45bc8b7060d5a86a1d87fead3f03ec29a569d8d5a1d6a6bec7870efe122c6be569b84be087ab4cc3110eb95a5e133839aad173dcc0d581af1e6a3bccb06c10f011e4e4aae2c6370c7253fe03d80790d694cde3bf8713103d3c5e080853a96331c6c3e0938495e31eeca7f435d808e0d7486a484d909a16aa427c84f11a24cda571c6cf0dae0bda56bc343143304cc8614a138e1e4bb233ac1692b8919ce212844486bb012c88d859306b9194e477892286bb19d402490fd0096446c99591211426447c1ae807b00fa11ec0a391170056043411c90c30ce6159457187e50746442a1aeca13223e012c88d804921fa4cac890814b0cea012c88d802d0056043422f90c30ce6194c3dd8445222e15945718ad70fca1904885835d21e9194e33a804921fa583488587e515c628642b28343222e43d432984448ce7012c88d804921fa19cc3bd87b5211a1eccb45911721ea15943208ad69427012c88d804921fa4cac890867502d211fc0a385c3021a1ed484687f70f66430c88b910b06da43d41a18641142519d602490fd0096446c78b8f1315e205a42c4847f028e00b4b12867508bd2bc6578804b0b26446a578c04921fa012c88d8af10cea2c620f1c88903c52c667898f172c4a052a578d11f009243f4025911b26e6445cb4b9307265643d432d91210c822b5c578859f16315a5e995969702ce200ab4bc147265600ac401969584b208e2b49c10d02c6051ab48c6710cea1feab47c1f904355a3607c930ead17087c1b682610cf15a2619982830789526e33e949b0ced33a6285850519d15a1e38a82beac771e7cb1d568581f2040426656838e0e14b407b84cead0303c4a46567f8eae1d44375567d81fa50eab3dc5490b9553e6a7c898cacf31f349c25633ac6625b2b3bc7b12a7559d6396869d0eb559ce382967187d253923b2d4b110551d8e3b286cf0ec559be38385290eb5484e31a9212a1d30734874566d82ca051a0f6c7970b9e07b41e6566b864e1f4c42856698f62519aa49c71d0c6a1a24a49566782ce0522b32c98312961d1ab31c5cf25a9502e289940aacc31a343f3533d8c724cf2b2fc4330c8558e6b1c8644acbb097418c565b81ca0c1c05388b1944e22c2b2cd6390fcd243e3f3890f0cc922ee45d896eacaf4e1436283acacab22f449d89630696156c3f5565392762562b28c7df0ced593e34c872d0eb54b96224848725c959362438448ac970c9c42856498e361bcc2858746ac8f09b41d6562d8e361f04346962d2709591628b93c6ac8710340e7548f931e263442f893b0c8a1fa4102948eac831e2c1b25635ac6a263ab1fc32d25de0d940b68130926b24d44ab559fab3e2632b1ec68d0c8a58e43f4563b8d1a190ab1cc93512dd54c642f9530ac6f05cca2e563592961d22b19d2d7105558c63d483d5103958be9c5882aa9ff1c3ca7f5517902e545ab16d38b0e8d58ae3578faf00fd58a63f987ed0f31589e0a396258232045c3cc5623811a03bc98780b52b5a033cb10c4990e7e578ab0fc0f103cd58762b2961b820e04a2a84c6b52a121aea269c4d30daa132a107c0eb041e1442b0cc32f0735585e1998283079521be468886eac2b119c21081272bc210dab09c16b02615846331822aac1f1c3c32b560d82ce09641d048a191f6228299dc44508821c3499d560b913208a416180ce8c9319242608442ac131b5c37484ceac0f1d4c3a686eaac0b04240c9812680bb)))) (q (q (ReplayFast.packedGroup 6 0x1cac2079385131e22ac48282d70d96137ac34c48d0b8d3ab61318eac8cf71ce433d5867888600a405b465382aa10842b884390ca616b2461c96111860dea1afc16d28a20d7cbd758338c3e60cac05c44130161112c32c47501da211ac31c0fb0175618623e84e708c15f9e24397e6b0bf011c0aa8512aa17086ca85821cb0bb01f403b83190e660c8ac2dc2470c8207d410546578f66195ac2cc0f509de51b2c2bc73f09f96156328821eab1f04240ad819f2b1d614e0989451004a5ecc10b930eb0a305843f285b0800f00ec4738513000e10dac27c0f930256136079948c929f253c288584b944e6032c24c0230889611e0de904c916b22d44454bfb97c22fc45ea85eb17f561169a7831ea5f7099497d5843813a026c375584181fe14f2274c66b09d211729d8c75927615fde07d97f6929b253411c583f865e00c2c1ec02f043957260fc95c8b07713bc07a8534b0731cc424c98378e0e1baac1ac18300612bfe0b28afeb06711bc2b084af2fcb5f9421b58318fba2482a5fc817297d60bebc680f3262d60b63c087890ffd60ae23e845cabe305ac0f342f980ee57c2178c2f90dbe0bc2c14d3550f721b5c4105643932620c297ed6431106264c97e5827902a131404792d90121605ec0b84c8b043532c26744cb8996133c386867283a360840e8582581e251b208cc1192a72174ac11d5292c8660864408990b03f05ac09895c30226174ac0ec029005a15440c385d2b03703dcc09c08f261d2f86c0985d50bb617645f04e7197e239c42fc8eaaac631bc4b1858198f3a1d92c0bc715261e134a562c44f0d022b12c0ac44f0d062b12c09d813180a177c5eb58138bce178473f55cb829e572ac08c593028d248e9e189230b5d34be3f283431a5d573608e95ccb01f12cc0da980d8106036c054580b8e1a195ac04c29f0dd5601e03c807503cd6016ae880b490ab2154054580388fe01fabccc08b2f3160060e59798ab7711f4add57ff8c5a07a2bfec47d09d6116abfdc4f92b59505609394150b595fe60b8839aafef130c05a57f58c3a07aabf9d3c311160782bf8c4ef01ea0342bf7c62b03d55fb6245870f0ea61aea160c4eb01a10ade15b86d705815fae0a097e9abfa1152bf3c6510d6d5f9632985aaab8305d4ae057e38ce208e2bf0c17507455f7e0cd97caafbb121c2224a138436284c10f57db82ea1fe424685c2adcb5b940ef57d981ee02d2bebc56d02914d6e092935b03bd5f5607b930eafa7109423d8440afa312142df57cf81ce12c405457cd896602a2be5c0850151505e0a881bb282e04fabe4c26700fd5f1e0b980f103dd5f16468887aaf871a94381875caf8311fc22d57bf910e0792bdec08d01de02d2bddc4b7035e10dc00680a8af73023c96957b7821e5dd2bdac7b5065a4d3abd9c017003e01fabd8c015003a01fa9a9d35302615ebe088813090df21bc09557ad896e02a2bd5c07300ee171abd4c07300ea0d3c1cd57a7ac4a4d62bd2c42708855e8e0999353a6a60442bd0c04b0842525abcfc2670d6d0d46099835106be1e62a3dc35928f558160ab9604af3b0d6499840918122024c375575d891205a4bae579b8ca2110aadfc4872b7d5a3e12a968eaf33135c0635797838e0b2c0625795838e5662ba3c0372e8d5e4e01b815b08ea5d1abc8c083096202aab5fc7092d7d574e077930e89e300f407b807e89cb139427886ea91eb119c2108451086e23ac47a540d87da574aa02c429088d389ebc89405281a17ac2f78e26af2327a4a024bbf977e5e44bc985f90bea2ecabc9d79117aa17ec71357918bce5e3e2ef85e3175d5e3616e82e90dd55e2e2b39614af1315c409f578782120d0c0925785851a02aabc1c07900f619c435c55c7890e571a7fec6210356158c0f08ffd0b555e06327836c845b227c116577f80ee01d4222802f043d5df60a8810b0376505c09e577b8212067c0ad85632ef3049ca0a85aa8233163c08c8146aeef13d4a24577582de04c2bb9c4f908b54bd603b92f4841b09040fa820caee3099c12f8656aedf13e4a3641e381d2078abb6c1e12ed74d6c093576988f613e4a5552fb82024beabb3c2e1046e009c0695765807611c49e1504d811603124bbc977209a065c82a57638f721edc10f5743ae8606b40cb8edaaec30ae415f80f901695d7e2b88f52aebb161c2df575b812a4e4a600cc0117fd568606e95a0aeb33c9c5b5574f8dc65d3a308c6111b0e354cbabc3ff18d1184630884012eab101c62157539af610046a34f27867e3e5c7ee83471e4d5d4606e8f0aae9f0afcb9e82bc9d071a24741574d829e041c09e57258c6e18e47028e031d1b1a247004e4f8c725c9474684351c9e39363408e4cae4b1a343418e4b086a3a2a583d725160e3e8aba5c3472b015d260af81571e655d1e9e1886d024d5d16077808d019d5d0e7b281951dcd5d06020803d057d5cd637187950c6e18f43bf82bd05725834b9a573f804a04c2b9ec6370c7a569ab9dc16f0b8d5ce60988366ae6f1214222573586ce087ab99c1632e630434098572f82d607c2b96c3771a050cfeb968f2b067e3c7ab96c34106863e62b95c16b2e5303dc0f857279ffe189480055858c7218dc13395850d6d564e1ce959307455c9612682471f295c8eb9181a9032e3c6ab91cf2b03263d92b90c16d2b855c7e31b863b088d5c7607180eb1ddd) (ReplayFast.packedGroup 6 0x63faca1c41128f1592e3e3964ab2831cd433b593f8f8a56749b5551d8e264cdca8e593d890a1122c9dc04300821972a40d6fb2901540e2a09502b27314a43839937893a133ac9ac5f50bf22f02c99c7e70ac2190ac98c733083564beae984fcb25b21ac486592b812202e2c75c4cf31d61342c94c47912456296c1f879887931b243ba83ac866709fc1e683c906660cd4c5386dd0952129cc528051006155be23b97f283a704ec3e9956f03a5649e3c085d2b24b19fc21992ecb2471f5c33b59218fce1564b1d591f80a2014c33e489d8dd20aea114c229113a21e2c8ec7c7064e5952c8dc5df0bf22fdac8cc7bb297d242e4858510b22f40ec0f04855810a038c0ca8854b22b1c3432c59138e3a1d22c88c11102693bde016802f1ded643e140827d00611a9e3dd86a6b21b1bec321590b8a961e629b5c7a126d563163d098c4b2131cfc25186eab20f10d4b1d5905888a134a9b5c7c526d5640e0759416a13f427c257909cb20301ecc7fc0790d7563f6377868d0e8d63ee2818746b1f31c7434686ef086a140cb1d8935926a1d1ac7bc67f15e162061979880b1eb1cd43ed8678b1e7203c494892f12c64f8c36483b4acab1e84b2a5297890a1102483c44f120e484a8b2d29722c9620613b9880b1e309f41198202b13b62740c858ef808200f415b58ed805200b40c358e9885263a2a81c7c52a0563ae2928444b1d3121c22058e78a2e639624c84ceb1c757340c855198f765462996c707265963863ef88caae035c0499458df80f201cc18c58dd81f202dac6dd14103364202c6cc26306314a5e2b18567252d45968b1856122c9635ec4295b8a97309e419683e707953b4e1f394b89d974ca403a94dc9d873b4c76186831d953b3e3468ece898f12fc26386eaaa931044aa458d58c6a1f4411388c2ac7b1bbcb1e58d3812202d2c68c5fd03115d86bb0808f057d633e377868d2c7624d43a458cd81f202eac65c6cf0dba132289dc7112c8944c689881ab227563263eb8678a73300a49cc58c7884e11028edc07722df01ec0f3513ba262067c8ed5057a2de06ac0d79056a26344c40cc913ab18b1f142cf87eab187096411b58c180fa170ac5fc0fb302562f69a382f305f60974c4c58bb89fe134ac5cc2f305e21cfca3658b782d2051ac5ac6b3316703f40f358b184ca0c8a760c6891d8162beae68188b15b0af4bde951eb157526c36e8430b153040419158a78f2e0ef42e9497d902e0f343cc95cd030a25f2c52c2f327a20beac51c02901a1628619996470799627e26984cf00864e6a334c723089e241c334589d80521552c4dc3a306d162660798322b12f25143345895811e02e2b9cc84512a954c6346879f0dde1be458c82fd131e54c415c55a5865a5ce408792ef2b4a0d9ab9cc32d2c7e087403c825f2e71624e3848760ac831decb2054b584ee52d2c48c401080e311ac47c67f0e91623613f9354b117599c0a4816306cd622624e870727ad621e37b87a50c89621624e9388a6330104037803f00da4c641b15883ab260d92c40c211040561fe31c8add2725235629588d4b0fb1c24c3dc279057161e6b239616ac6b1a34451d59f16311be638d86ef16321a34b1a42958df218cc103826b07ba21144518294a6431f5441d502fa05e47ba3b8c2750e121baa361c181106220bc36286c30ee24c82c3bc48108b561be40e88ad2a51074639480c303a24e12ad3c7152d0e569c15e5647804e00ac0c453d98e2609e49ec48a787be09ac18092e10526229c4c254b1a9624e129fcc52f27f1231e3e88227118e1a0433354d986520f4ca6c43d186520f44b234e838d1a3a0ac36c3870f8e1fa2af6c0fb2bd958ae356962aa687096c9a15511902e54429ebc81727ad61ae372986aaef31bc4bbc57e588e25f92bb6c1572ed93ff60af8ffca82b056ca0a57a188ce5e821a8c16d06a15cd63689734a9271f3ca4955058fa65412a2cc81728b110b6029842ca6df01349b748dd8f9a2372329c46b0ca55ed640b97b4a82f042ca0b580181c26002c0cc7c130315e5e04597968edf1b043b755518fa655429f6c07b27d94c4e3689312b0a30cacc37581d8e6a61b2b3cc71b2cf15e6623c985095ff013c57f578782b25e1abc8c0e12f315e160729784af130554bc4576781c25e42ba5c4a730390906120974aad6b03ccbb3561d8e125ad2b08c1552c3956c61239610aafb121cad8530387a255f24a3c3df26051a8e3eb86a28f871f0c4a35875890a170abf3c2612fcd61562779464b0530984c2a464989161922274c48109d14ec624593b0afc70fa4c14575d8c525d72ae3c2612b8d570613395c0af37121cbcd574f84b65f8aac0c2412b0158ee377963aadcf1b44ba7560382da580a909c7232425593e381964eaae30facab8557f84ba55faacdc0e12b35565e076959692e3053c4b8496b84ae25aa4afc80f12bd04de0b5813692b710a44ad4953807e254a49cc26312710c2606f83092dce22baae9c08d2ba561ce0b595c286bb01141ae467388f619cab87c0ef2e1d61c624296bca99f1eeca6754ab88f652aa270c47d09c107ce36981f2a6cb07e49b2466d88f619b29a3c041268d237620088dd26e961be1368401075961b63ed949ab0d7573404e8190b07f0cc4c1f5779a96259e2a90c15b2ef11afe18895208d4f1a9c21f46bd8d7a1afcad544df8186)) (q (ReplayFast.packedGroup 6 0x662e13a82f4b2e71c6c46e59078daa1b743ae4cc18fbe1ce433c4ca19d4a25746504c259982257461242a7852e0a9c3754cf38e4e33caa87c5290ec523f631a88fd0ccd0f46200999d07a22dd2720d83f2a1d2576206895c967b45040d89168887b1c349cd843d0061209e59e99b5169510f621e84c88d8f351c19dc33b1e9d0ed62ee8dac86770ed4363833b0822337462e999b0fc62e7c0f5882707760fa43068d13073a36f41c380c3244e442c8fc81952b5a428a413c7e303d62e7c413831f1bb6167c95481b1247d209e305833b9e9e37fc405999b076a1f1c36383fb0fc60cec1e783e91a260e741c383271fe265ccb2a8ddb131a1824ccf9384867737fc36383fb0676376c4ae8c5c8677666c97f8df51bfe1f1c36383fb0f42209c6fc998b32a6263c19d832510be344cc8387b932aa3902cd0cdad0bea37f27b7c27906313d3e6f385e1173d209e1da8b9f14f629e4363841b0e66209c2fb8dac904f6224413495f8f72208a1dacb9f076a17846f343b5973e666cce58d7b06561b1c1fd8c5d0c1605ec7a788d712be0ed438999a09e9f3174195880f0f8e1e843f1831f1bb615042cf813b12c63d3c9d78f6eb397105c36359c98d7a52c2ce3c97b0d8a1c049ba59a9893266a2ce2c4a333871cfca8e4e419c8238face0c6392a1d594639c9650b37f05fc64759b5870e6312cc5d3850c1266cacb6c38702460f4c1a54e418c7e3904cc586ef291d61963d0996ca953007ccda4117822e052a451c7090eb90e2e39694a8802719fc00988a30fce1d1c3a4838b071261924aed551122e2572cdec71b2ef166ee45e8348b3731cb4a5959b78d9e579426884830a7566d60328132ac7f0cb41b5810f2c7d115e22b8430b3671c6c3938e66b363171c2cb550f8a96543ac8ec38708020cac3e0880f2cae1dbcc8e599d87ae6142365c4010656174c0bc86cb105d654ec908b18b1e71dec49058ad84da2372c4bc02b030d25fe200832b12fd15ee3e3859f318a0dd42bd4919b12e2462b2cd7bd057558ee178825b28fd538ead69859099d52a6381999ca023122c29a455d8aba1a34b2c963a8d8f351ca5498ad0fc6666c3639011173e5f8c68981231a8e0c9c1c3839d0f42538c9f5860b079e37dc18f8ddb069618d42a0859f32a622e2a54c7e333361b1c5cf97e31a26048c6a38387073a52a48b083eb2dee5bcc09a9451244a47dc0128073032a4c3c84d58ad9bfe103462e54a98fc6666c3638b9f1a8e5f8c689839d070e048c8b096f3026a0cd41e350118d8e666c6a387a10fc6379c2a197e31a260e741c38327173e048c80888b906960f3c1ee93d9197140461c3880d1fe2592a4bfc5430e4e4e144c5994d079e20924afd4f129b20f3ca728d128d8f31746bd880f1a8e1f8c363831f2022376a363c6c718b91b2e96f83b48d8f1e846a387c71af61b2c6ff86c71bce0cacccd93e90c1236f4393895f1bf264846fa92ff079e66945cf495f9af61b2c6ff8d470f8e1e843638de733364fa44c592dd0e0a10041958811173e05ec1d792e7076a0f3c65c8269266e25fc4af8cdc92ff1ccc99798ac8d971b2c6bd48a984b608ea365cd470f8e1e8462e86c71bce182c40787e3063e52a46ed46c787fe0cac4078543030263cc2e586cb0d8e22a44bf599bb33637f2a54cd4718ba4046195859f0a821f1c3d083ff2a0a4044a5458f387fe0cac0c098f2b35f1f044a859ad8f720fa4a8b59ab8e364e42c9fc3fb16315f663d08541327d229631c86b120710a4e37783012a56229414948bf811e5f621a6c2072a5622fc1a659a98e621464c9786730991669639383ae9227262c9c2456b8b3e15043d08913127666942b559a783264602ad5c4050e5209bcad559a5b24a4daacd1d843030d0ebe0bd8407075e4e1219dc68d0dde1f043d0898f131a648442f893b0c8a0cec3f459a184da32e2c90c68d0c661f0440587a1131e263442f893b3242258accfc7271b79667634c875c908b1cac24888449f6720ec39d861282873ecc0a1599b8bf22e7acccc6df05794bb638192ecb32f1c2415d59958dfe6062cc9c43d08616646393882ab31f1c2415e598d8d0654aaa13c3d904da1bfca134eb58d1a3ad2427c24f109d52ce3e2859f0a82245c49d857929664daacc5ce3f0d1a3902cc4c3d92b115ad612b96b4b30f03c4068495d931a2572cc2d2a925561f9494659838172625404985d2b303618cc668760b2ff1f743cc597db12a421a5ffcbb5086a2ffacbdc705103d65e61a98798b2ef010401f836aa1ff486c8da81c121fd34c621a8d30b2eb03dc98458ad862262b2cb9c7e30ada167c18f929c8ef3202c3bc594d901e4b74ca6590fa5b2643c2e95971ad5e4602c97c519325e6392cb7c255046d65b6346963b0ac21f9acb5c123228d65a640a8733265d595e46b96568ef31dbc3bc896327c6595e4c696568edf1b243b759678e366062cb2c7332771658e95492a30aca45aa055c08301b602aa3b8c7330ee1658624285c6b2bf204c39e93b8b2bb06140c19392abaf01dcaeb595b90261cf49975959a47e447c0e091d6b2af59544c059558f72519aca9cfed2c9521fe0bd887eb2a305ec8f4594f877e1baaca6c3c912c1643e2a88553321e1baac72c7070a326392ca5c51909321332ca4c4830891638ec2198e2b28f06cc836594587d65302c7fd869091a) (q (ReplayFast.packedGroup 6 0x5a64ace8d090bba18046884827904e17e42fa8bb0904f2fb42fb8e368aaf32d4710855d0aae347c2fb8b708abb388465a87a10f8e1f8c195880f0aba0cec18f85a50bda40cc45d854110a2249c4b6891b2a0a209a45dc55d067616943f18cb5063e40cc2f68e210f421f1c195880f16e20e1c3f5929d12de25842af99708abb388465a87a10f8e1f8c195880f117615042cf855d070e343ec62896f12c23fc4819817531820e822aece210aba17e45b5455d91765a6471087c70656203c2cf8d1b292a3454319855d2fb24dd468b48bbad32388465a8d2d0aaf0e1c7108cb50f421f1c3f1832b101e0e745cd8d0f1fe222ec45c855710a134b65b885e10c0234b2acec387318a3fc4ace56999c4232d40098bab1bca34742cf88ba9c43004c710986d2d324cbcb29586d975661462fb8db6ad333884b2b8b950bba2e72b2bc5e10bee36aa710d6570bd61b1cb3086012cae17e471056618bf2177c5ce5657b2aa595c19d965f8bda2ea2b2bd65f0c02595ab2fd95529e14dd633f93749d373a6c2f08becacaf004ccaa8e1caca7180436355af8baa17b45ce54f19be217845d453f38276472a6dfc07b1b7d4fa60ff823ca6eb1cbcb374dbb8bd636d265accb50c1636ea981d3030bf217d45ca532f8bda17a45ca53039b6a17dc5d450178e1664ea7efc06f008200fc03683a306c539fe2b0917a9c8301cc29a4e2180262eaa707c68d0d82594c6854dbf80e614da6ddccb500260e9c5d58c69082e0ffc2fe833b03d6076c9184cb59b762e741d38cb50676062c0f58c5b03b665426ddccb50baa0cea65ac605196922ee3d087c7070e65b445d87ea9a171c742828746996b004c6f98013118b17845d5455d8f421574462493d865624f2462c6332b3a1b023b9c1072b5d09de13783ac84e71c7428298fc84170f6c5ae4013a7d209dc4c592dd00261e843b9401384e6082c3dc801310451dce5cc999d19650f463828824841709dc4c592dd07a22d741058ca887a34c0cc28427784e61c4c00988248417263449d88c508021f1c1958387041509ce13b82730ee60f6c5ae827704e60f541ed879d131a24ec3e3832b101e2dac5cc85df173a14fc33f8af1174218cc4b185eb0a820f4229fd3f326d60f46363837d8bfa2e6a13bc37d13164b744c6893b08021f1c195880f1752667465d8dd50f4217846f883d11c0e18ccca989631c2a15046f185fd0e1220546ea893b1bfa4fcc65a867f0d06383c31c872d31c222d43ae932d04ae09dc11a43d19baa1f1c578867f27e64dac29f8d0a86fb262c96e83d1131a24ec46284010f8e0cac68d8ba9070e1e8c105d86d06fa0dec123820a9a170cec73f4cb59baa25fe2f48db492e71c243999698922714143a548d78e361d1a458c8b1060d22d640a86390e724cba44fc6fd0dee2eda44bc75f099219fcb2f4647916a077a2b7c155202d12e63a399250971082e4c6893b0fd6262c96e88bd07a65364ad583490ef20d2c105856f10f625c2104c2090c8d1dce1ec82728d97203c394826f0d991b163d1986c8d8706e40d890808d831e7cb3046bd8a0a142c71045478bd217b45dd45459022670a105c1f504150f263b992df0d850ebe13a873306220bca115c73305e9004e1158013079e3754139c7c70f3a667a115c40110521f8c1d3827306720e1c1ce84172525082e44f889704561f0c1054273879e09c4009827307da32ca139c0131a1909c6c2893e313264fa2009c3af079e1e84ce384010f8e0cac5468a910ef2595c35e991d0a8e151449d8d1b07921b0470a871b1632654c46e898f1c0e09cc138894b00262bc2360c3cf0f42671c1d787c708020cac1e49657127656ac67287330d820cec2d287e70cfe1c24b4c46c1875e0f3c3d099c70f8e0cac20087790a8637c42a0853f8bfa378a1e4c3a707e90ebe1d786c10f420f3c20087c706561de4c8e85431a2237b41f6871b315a32da1d7c3c90d821e841e784010f8e0cac3bc96570a8224ec2ff833b0b4a1f9c33f853f07da1b1446e826d075e2d72362c71b0e4265cc6ef453f879e0cac3e383c9323a56ac40899c9338a331a1e4c3c90d821e841e784010f8e0cac29f871b0ef2647446e85431a2209b41f68cb68a7f37046f6854312250f263d083cf08021f1c19583c907da1b1419d87790a7e1ee440f86d50d9609b42f68b5c8d8b1ee440887a108021f1c19587790a7e15044b9872711ba09b42fe8cb487930f3c1e486c4875f0cac46e83af11ad1b0638086c092e732c45338a691b7609b446e86cb0e421b8425484a71c8236fa46bc26d18451c063dc997a8d830f3c36086c5867664742f68b6a8d831f8c1ce870510220f3c2008829074e672499b86c10e6240741888299082a60e437584a30d8a0e1c7ef870111ae53c44b98b6502fe336a380c7a10f8e0cac40788bd12c665b42a18b9c8d8b34442ee8d088d830f2438287a108021f1c360897f32da22e496b870126ea1b149c2497f973a25fc5cb46c19a2225fc68543c98bfa1e8420087c70656203c360937507921b149c2898d117a258c2a08d0e8d831e8420087c70656203c46b93e3117a264c3608d0f973665b468759c9874e0fbacb9d52f1c1565361369972922765343938912b38f1f1cccf46c18a82258c3609384b36b1c9c9c2596d8f420caccb64cf38e5233caccfc32b08021af440e99c73391) (ReplayFast.packedGroup 6 0x1e0c3bf93192aea0df420d83c30e664cb455b83a9197d0df67698caa86e324641048e070f360dc437b87c10d064f4c4c7898d10be24ecc994371923202fc10486c70bf2137c1b88b8316a617f44ae8be886e3137c48c83c9041217e405f86c706fa24643e0882f131a24ec48b82091c0e1e6c66185f9101618cc3bd837089bf137c1618e0712321f041e4882f131620fca1183cf0f36082437b898f10be263449d99330cfe330c2fc85f50bbe004441487830ef62fd46bc8ded1b56106c39688cb12de57ac1e244df84120f242fc8ba31c0e24643e0882f131620fca1183cf0f36082437b898f10be263449d99330cfe245c66185f90bea177c00880bf0d8e202c319877b0af6137c1b8c56d0a82540cc6283710a7d15ee3c1877b1af237b466d8dab0e5a232c4b782df28f1137e2fc837c8793082448c87c10bbe02fc36383c9131a20ac2fc8727168610346a285ff1a7d0f2610489190bbe02fc3638e070ef6137c2fc8cc30af60f222d4c40f08162cfa2bdc57b0b5210342fe8d448b5317f45a6457b9276245c29f840d18b215042bd453f9a9a1cb4a598b7e89bf082448c87c10bbe1dec41587170e4e0f24a5984df2a52316c62c860918a9137e6a28d430c1234fa1e4cc61081a352a1d4c709273d004648c87c11c0e004c00883a9284625ec96b9755105d0ea60088919002602fc10486c71c0e1ee43bd83a91276312c1e48d6b0bfa35a42cf936b01821a0c6a699b91ae50ea6448898d2a8d082e0878186802300441d483d904150ea63dc801119760f5c5d440119232082470387b906721e6c00883a900261f046338a8d1522385420380c10df258d4b1685a70b5203b442743a98f7200446338407123202fc10486c70f822ea40bd8ba90efe2e4498181b132d217fc67281d11b890046143891904121f0470386330f721dfc37b85df07b60ea43a184df105e17d44c7898d10be24ec5a18b91172a65a429f8b650cfe1a0c34886cb00222e8a26fc40716850ea61ed82091232381c26f83a9080e318cc9099ae89bf082448c87c11c0e20bc6618ba48413381c48c87c109be082441983db00262df2104c2091aed20cea11897b25ae624441744df8f7224641048d95092f004c6b042098f72375462b80bf0f7253c424b898b107e08242fd8b98892f54a46a042099c0e1e0ca1183cf092e08246d3449787f6103ca3c8cd684131e049748179093a381c48c9423079e1f043bf877d17320f8c0d88dcb196617fc13c87151b7254c40e88dd10ee2335a05fc0bf0412108e2f98b98841302fc3dc8dd481831f04cd795830d8102fe3dc85eb2cbd0046137840f12321f0470383390f361dec39688cb0cee089422588331466137c06080bf061622cc4578893092e00442118208b2e3312c2f585f31691654e3e58beab2830f64ccf5925831656e413c82bc9c5f64945ef85fb1c5d2466ca99971328115f648c857c993f1a0464f59718bf21ed45d3596d8f9a353a418c71b106165963409212b2a71ed43dc8e18920f1f3c48359518d024aeaca5c1010a6d65063da8dd2b24b17d42fc8bbcb23b04249adc15726b564663e6999eb2131ccc9964e079c0e1eec6e64de98bfa37a29cfc3c327ae5d84108939e8eab1d5437558fdafba1d8aacfc707291d3a4639e883a9c0f381c2fc87bb1741381e3dd87b91c0d330e4c7898d10be24ecc324cab9986309665585fd18493a2e3e0959f335d3a167428e910d063a2a716ce831c5959865c894f19baa2e642f38dc897235984a784b8197220cec5c04ec78d121a0476358e180f601e435a8802b1831ecc39787d50ca961963e09864a88b11fc22f53e7812a061a32ac7030d4a5f0ca2286550eb64f9c3fe4191812a0642be4c48b2f9162863e0882a92c30c9c3d78960abd7095c0ff82d904694e469b595832721226e43b889b2bd561b604180c4b0a30aa4c27565985465a3aafdc149028a1f64b1255578f62207a794d28722ba159493f4f2582d604ba6f2c86d025125d683e81b52279230624c851909912146afd8e1d1bae2144460938f1b6d23062fb8baa90a3375c5d588510bc237ca428cdd7175661441e78dd72b3a361cafd8e1d07d234743d08bab10a20c9caab88c112ea3c94974854b318a3792792d5fb1c3a0f3c6eb959d1b0e0fa468e87a11756214419395571172048c3f1839d2de63c9479485ed2c9637fc2a09658b003089c70857d988364d52afdd5fb17555e5ecdd8980a783146439893c0a98f09fca6356998bee375ab2cc5fd1bc957ee2fc8dd6912f133cc278896ab3b004c19d8dd6aa571ccc13a83112cb20bd22abc7070aad547608397468793101c1e455058df66632452c6371149523e40b9964a7b30a0cc505375902a6422996c815265940ce04598009fe3037cbcb4ec58f9666d2710c815338134b631b99189a471c1cca54d1f90225472687c6fb2a5532d61f593d897630e04afd4b758f3e523a5b8c0750d7525be383875c9253055cba349278d063b1245dc5f718dd21461c38d1c8f8f122429a46c98fb665022aec529099e134caf2849b2fba59ba2abc5290ec10ece494892f12c64f8c36483b286771f1c195880f196a38842ae855711760e1c428833b0bda17a45b6491b923617dc2fa8b7492372db42fc8d229177167c2a087a10fc6343a428c5570a82157471087a10f8e1f8c195880f073a))))) (q (q (q (ReplayFast.packedGroup 6 0x358cb6784ef0c31358e0b397b32909356667d95850ff25adcad198fa99f756143fc86390f0e18dc9d096352bea4c24b5b4cef9b0e0ff46a94a499bfe5614cce83990ff218e431e8267047218dc6778cfb2d6e3f0424593a132ee292c5248d6300fe14b42f48d5899f71b6431b86d10c7266ec9d08cfb0ec203fc9844cfb8c6e18e49d0958507321b4484d80fd266e2a64b154cefab0a66741cc87f913fa33ec4ff8cef2d6e66d4cddc077261166d613387870c6e18e43bf93a1140a63ea677c9ff13fa18dc133863909164e8403f852d0bd233baccec63b0c6e5f74ac287f90c7218f41338239073605b47e0999d32ee667eb618cfab33b56143fc863b0c6e5f74cc6d6c31ac565de31c9800b2e75ec49875935891a648a9b6d36d034e065478d593384ce4ff2c91c26511a5648631b863d2ad9643654c86e30f2a58341e587bb1b0d642e03b8527016963ee36c86d10ec13fe67738ff909623ffab61d6c31e6d629607f87609ef33b747be828d1ef1626e1658f7ab123096c11b58159eba3d841468edaa6db4db478e5803891a234a7f0c06f00d60c627cdcf9b1fc20d0c796575b8f0e1dfc3ff57558986110a554c6370c7a010412e8aa90439162631c863b0b12117ab93cf950c823ed2591c3df16453a5e74786831d2d3e1e7c38f78adfb5c9c7c04d378c6e18e469b56d3891a542269bcd350d0234da7e5cf230aca3f2ab3cc2071979597e81686231f21594e7d28ff306863cdab1ac6370c7258b603b80750d69214631c863b10a13b0631c8ec0ab5f18dc31c8e090d023842768cce7060232f2764c7870c721dfc3fe90391d833b0434686811da13b0631b86391d823b22ad4c7451fad560e31b863d054655b612e821caa331b8431b86d10c76120ca8bc4cf088d53ee3ff848d280d53c608a975aa9931ffca59c48d0d693c1e31c863b09aa030c22784631e0d51d6b7e8fbea8675eac98cc4890a750a4e98c8dfa84d709ac14953fd8916234a9f0cbab1bae048c68e53c98b6654f29cfc6d70dbe1d729c2c01132ee545a9bcc0e302ae069c0ef53198d8e3a02912d22523d2068c8435225833206bc83b4eb19d62451c0d7905c9d6306ac758509b81fa636273bc48927f908261048be117f617b473b4f4f8d8e37ea758c1b5210d3abeb698dca9d4f56bc7a74cb799b60c0465b4e378fee4d3a4cdc3df07c6266a719c70f0d36195a703c6230c424b326dac0bf0fd5367e1ac839a9b371ab4357807e9b2f1cc4029804d09324f226b9c727314135ae39886d509c61d6a6b4c69d324519d623f86750b1200b422d4d6187e60afa6add78d262d074620781d094db29b4538807e9aaf02d405d8709012134ee029980299e70f5ca644ccb82ce54e2612d30b0b611c963928c2499870f6413684050ecf1ca43b34cbf873a4a4a655c0cf291a53ea651c47d08bd28ce3e78a328953004440a86e109526292650c5410f961de2469c6390c6e1ada3b3c8d30ece1db4ad44767a70a1d9c4694c51880259e2625c6f1103919e633e8679085661da612c3fd127a089c6cf82d097ab0044ae4823504b20d925c8c26104392e0e04880b296ff426c0ca922496fb0d9412c9592956f00441b5836704be5372548d1c303824432519c72326f1246609a96f32ad922461f394b9065a5464b9094748f73023c018437d87ce0df23dac81532151df60088041007e0da2365c01100de010401f806d3135137e008836506be0daa1bec011065a65dc3be401191220df448c889109be17ac36380110c02137c44885f91739137e3dc8a331be2137c3dc891911221b1c2f68b5889bf137c3dc943089bf246444886c70f6a137c2b6831f0b3e1ee43c085e90bda1b2c97493af03d62e1c09d91a4946700443dc86011be1243e391981489bf2464448890f0d8e17ac48c8891121e1b1c26f80110f72182c4aec5d51be1243e008860509bd232e34686831c15137e44880111232137c2ef85f90bd61b1c3008be49167442c8df81c1244d22be2ec85f317a9225e2a481810b95224e9f094228a7f1f1422787230a7d22463dc8dd5112200443008b990be6372a3bec77d297122463dc94f086e31c741b848518902117235fc7090d7d20ce24e882709a214acc09482b8e0e14a4413c49d09911eee1ed8baa8efb4e7c76940118022246437cc8511aa51b2e3dc8db50f722efc00886cb1232369c2f596528d9764d4719457b881a332a1e4c405079114fe341890e89bf1ee46f143c9881634e21d4cd930026356a1b8c68d31f508262f98bfa817f169436340118f72246405f82090d8e0dc400885f7095a50cc5ac8b8712ba17f44134011802208241bec7b90b922e42008ce07123208241e48371002202fc36387b907520df46cd8c511a7617f44ae8d968793330ccd7437d86e2246405f82090d8e1ee41be83c918ea38f46ab895d0bfa38da1e4ce070df60a1c1b88919017e082436387c10f761ee43cd877f0efa1dec3838529079235ac6499529131e263442f893b326619fc3418eaf0e5a232c4b786772bd619cc37584d3093e5a321e4c919017e082436385290e0e381c37d828706e21f043dc879b0f021dfc2ff85fd093a4ba4a4784c919e610cc415898f10be225cc86872d0d0632846b943a999463534758895d0bfa3a9a1bec371123202fc10486c70f7237c41be83e718490df641489190f72) (ReplayFast.packedGroup 6 0x1abc9714da38cfe1eea50fc77d143d34de7bc81bb032a3b6254ac0f12be1287679e81c71df91eee42887870db21b443bf87fd0eba249a1c2c6e30db20eb41c282f50d0b16243dd438586720d3404583ad07f20e143428777869a301a342c3390eee385a1c2c339069a022c1c283f902f221443c986e30da23b24b6282bb2f7a31a45d5817d25d237ca1c2c3390dc61b641d69447069a022c42886370c7218f450e92f71a6e0bd411c858900ea01e411f812f1ec63bec7b08f73070a01141fc81e72b5e384470482871eb21a1454a93f09a6f34d47b482ed1e7534d601f863d0c7602540878030943b0ce41d6834d01161b6437186391a6a4c1cb6282f307e60eec50e8f729a6b0ce41a6808b10a23e6cb6c8ca787760fca597c6d90dc60bcc2c49012943b19fc3ddc8510f0e1dfc3fe8a4a8eef1b64368875d0aae5b142c4952a875b27fc673434d81164cdc1a683e90f760eb420a8ed106363f221d6ca4b0f76022c1a683e9266e0f3c42887870c6e18e47088e09197a361c70b87d104da0cac1d688d9128a1ddc1128a1d0e32502250ec6d90dc639e23ddc08b069a0fa499b88510f0e1e5431b863d0efe292c3fe948b0ffe1abc5c8858906d205bcbba97b31ab2105480a4719ac6a62c237dc6d12da10d3699b863701160f3c42887871a3a0c9c7048a4b197a1eb437d94090cfe4f841a645898c7218f4184c25b0471022e4ff8f210e323fdc045933710a218dc31e830904423e6419fcd1d2cf23822045c8511fba1eec36c86e10dc61e54368808b07960cfc98093d71c3a37cc2f38baa867f214468e83098f2a3f7431c877f06ca0d9c9838fb0811721443ca877f06123d1c045973306cd022e0458d1c8613022c4288fdd0f2a18dc31c863d0efe011c1bb81531f5a08e411e82ed260a4c1c11f825b1e0a3f1c1b2900301be287469a8d370d0a5062045c8511fba18e431e833907060cfc7d68239047a0bb4982930700f2096c7828fc71e4e400cb988f47011604bc7b2408b8116071cad78308867f21447ee8387067218dc31e83771e8e16240a2807902c6087c19f4589867221447ee87870c6e18e431e863b0efe043408a833f1eca5b1410f900300fa198c7fd845d08be16243048801194e3acc0c08da28f77013c0288b2e8e331c643dd933719f7347465e83dd17551eee68e8e1d07c22eaa38ccf2113fe214437187950c6e1b4431e877f06ca0d9c1028ce71c121eec33f8b91266e387437b990d310e0af435f88f105fa385c4ac87190e911eee42887950efe0d9c5d58787149621443bf880102de1b8c3ca87bb1b0e570c1e547bb874e0f5c67d87ba9e773d7c79d83771ec53ed6b598f7a9f635ccc59749ff8c7218f4161823d13fe106c7d84b2f9e8e0ddc7d6485190a23ed45974927924e40e27dac7870efe61c4b5e87fb2b193e9603d807d07353b467688e169d9b18dc31d877f28ce111a760c6370ce53af675e901e9d333a647c449279d8218dc31c8e13124e3b327d0cfa108f211dc8144fa1ab2a40c2790c6391c213af681586631f753a667bd86631f1d3a3e25684469d133c8481c4e1b80f65af2597cb2f1d12386c6cfc16d1b3d3a2636c86d110a23a3c131875c9d0318e431e9694983f18e431d845f0c121172603ce8117c6307c2f58c069d033a2474085f91d793a262f985ed1d31386e5978e1b1d1e21443c386d90c6e1b4431c863d0eb61d74afa82630202560c11c8e8902ea2c84b938e110cc63a5c54b8d3a9d13214470d96c31d113a5e80c86411f393a263c3877f0ff63a22597ce1b1d1e21443c386d90da21dfc5978e969e833e842b28f1e9dd73bac77885651dad3a5e3ae87fb2e2605b4b618e898c6e18e474b8e88965f05d470d8e8f10a21e1c36c86d10c7218f431d877f0eb61d7441095f504c6040411c97b32f623ebc0188d3b165e3c867e0866320493a3e70d95af1c2d386e42890389ac7098cc544cfba66e32f257cc3592d5d2b2681c901b0c823e92525c6f91c35214613388512b8a0e6c5258e8f06b62b223ddcd870f763872564c77f0da2208480486e30da23874c868bab057e0f8c65e4a4b90a25a9cb1a82672b8a4e74ac2839b06b21fe46b14a499f963f42428d5850ff2214467d8a490f0e1b6437087930c72013c0268053165e13f42cb8ac927b62be2524c6390c7a099c11c8fc11492292c747c6372b0a1fe431d97dd1ac75b0c6eb4a4b90a25614356826726960c4c6734a498c7227fec008d5290a356143568a490ff218e431e826704721b6431b86d10c761d842ab901d0a62110c4288d6313fe4d2c5258f211d1e089ccc64e8f8c6e18ecac286ad14921b642ab844304ce1b443b085310c7218f411c87f9203a21446b189ff26965b0c7474f218c6e18ecac286ad14921b642ab844304ce1b443b085310c7218f411c87f9203a21446b189ff2696667a525cfbd1f6a3c842b28dd693ff18e40278a4b165e27fcb67822715f23ef47a085711f6d358e52486d904ce1b443b086e3288e358c54b93f89ac7561452486d90aae099c36887610a621b8c31c863d04720bcc17a901d07325b146b1909b082e1b8c3ca946d0795426e368877f103e0fe26b1c6d12a55356636c86e30da20c4c17a80f50ec129265248dfe99f718dc31c848b2e09292652486e30db218e431e8267047233ec6ac875905ea03d4ac286ad0ff2)) (q (ReplayFast.packedGroup 6 0x18e431e8ef9182e1f8c1cb8239160e3c3472192e32d7a19cc03b8f4b25a60cfc19082c305ca00040f081bb037e3d22000c88511122264289803900023e74ad88f949c87013c7214f0d960e406c7cb8785004a0234b88833f028a4b8a19fcfa10f0a40547868eff00720cfa77cd01b1f2e3e843c280430c7a18ec8188fb102be013c0869015006202347874e9ba0363e5c7d18fa10f0a5b1c02187870c6e18e431e863b0efe200481993d71d363be49828c17009e04347b98031011a3c3c8099015058655fc7e9996f28e93be680d8f970db21e5431b86d10c7a1dfc77c4e9ba7ae3e8c80d8f970db21e5431b86d10c7a1dfc74d8ef98ebe55fc77c83649d371e140cc87850f0e3e8c3bf880120363e5c7b98f6d1d3606c47098f650e8a3d8477cc0b3004a3be29ebce1b28a14e360d88f64a60b5c5c60b8fb18f0a406c31c8f531f62505c2b693729c37386c80d530188ea14446d785aaa5d703a40718ee2a5c7057c0a88f50a13715c44264fb7809601247db433fa786248c445856d03c25a4c19f503382be40660ae8feaa02b01143c2901b0c7206f480981e10586221444590052b321354336892d278600e47cf97911f3924b611f892d160d404e0de9917308d3fde07597509e3f00dc01c8f1e9f971b1c6924fb19ee640ac7a999031ec740c4baf90229d373dc47b987e51ec52f9674d85f90bbe2f927d1cefb20353c86085856e8f0b1e147908f909e73099c9a54f21a0363c4c70d961e9cf356a481c4e1f9cf237ea5e5c6d90c6e1b4431c86b132461d823c2d01b0db218dc31c863b0f0a2f2c26a866d1c3e5af422397dd30e2120c7608f212cde512c60b4f219e42406a760d02b09ae408a3b9c14f0ee5267e793899e9cbb18b46f94e1f8c7213543368f8909ae39725e5c7851c3e406cb7086370c76406cbee80bd0db21b8476084fd20461b6431b86d10c722f2a70fc785017a406c36c86e10c6e1b4431c844b1c3e3becb7084fd20562f2e5e58bc90d021d6c5e64e61829e547272fc16503dd396e31b86391cb53976b708f8a9cb71d64a034e1f8f0a387a711c7430d69387e370844b0db202f427f84fd172d363e07b95f0921303dc7d14785817a406c36c86e10f2618dc31c8e5b1c463d647d88f971f1603842e981a5033e3e0478e98711f1a187c23a8e1f095a1e1427e8f8909ae144448490052f2240cc0bd817d069a363c72e8e5f1cc24bdcb4983e90c0a022c73186f70f4a3ce23c2c0e1017a18e4336937309aa14442c98909069a1e1270fcf971f1602f436c86e10c6e18ec221807708f602ec27e8f89266e387a7d8cf5903463b72711ce231f613f2681c95a920593ec67d8901a9f6b01940f84fb1aa325af270fc4d71c3d388e711901a9f4718aca1d4f9ba5d625c2711c0f722de5af270fcf9b1c46179c70f4f9b8bca17ec7314f978c6e18ec24197549ef30594a9c4f69809e04543dc4e5ba0365b8472d4f3b9e3a06d476e4ecd8c5258da72dd01b0c723e4472d866d26e6180c0f54e5b9cb63b32790d3b52d793b36b5e80692a321ee408a8f549cb71b8436c80bd09fa1e1c3c986370c7604e4b5e844730e211949da84ad0b2e18747669025205a038426b8511121a4c2c81a81550ae216ac2fc8e5a9df718dc31d97dc9df35af403d81309da31e1c3c9804f00a6165a764c16f1d6f12242e24eb389125cea73cc6370c723ada721c10d272527a64f48e42977318dc31c8bb89c7b5cfc9874b7787560de45bb4e11804a584a704c5f10be638f26f9c16b28b934d60268d34994718e431d8ca29b470dcc66447b98c7a18ec01e87b89b0f095c170892c814f021407280a69ab303fcb7c4d3785ca523268ec1711281334607b9328997b03c49944b2f82e262ca50fc6290b7d287613387f927f927fe2c3814892f31e543bf958306ce5cf24a1c2af2ba5249e04680b28c8f1004668430782ba03a4323830690a303740748f028d0b096c9fe45898d065bd21a6ca1d067f06ec0de8ef881171a1404583fb0b12339c1a6833f1aa61b64371879505e631a41ff8d87078a250c4934719809a014417d45899aa61624045434d9aa6022c1a68589881231a21a6cce701160fec36c86e30c720d3498382f332420c4449343858e924e34625434d9aa6022c1fd834d1da65d5c6c3434d90a21e543bf836906ca0cfc04583fb0db21b8c1a680510eee0bdc69a83cd07e90d3642887950efe0da41b2833f01160fec36c86e305e60bec026834c867f354c04583fb10a21e1c36c86e30f2a18dc31e877f266e25e46c383fd067e1df454c8a4b19ce1ff42c48b9105e60bec1b4871901e60e1219fc63d266e18dc110833f011525e631e93370c6e022c1fd97e304420cfe3bf8d5310a21e1c525833f0ffa19fc7cb8fa306e616247ca43858f0e1dfc3fe87ff02de366a1a6cd3512f20fd2045cd53149627fc6738385069a022c54c89270da20c443bb8d590f0e1dfc42887fd0ffe560c3ca962b02de0da41fc492790a218dc31c87bb0d62249a3ddc7870c6e18e43bf94fb0ff91dde31c863d04ae08e21d6cfb51efd0e161d68da3165e105c1d68da3165e1e544288385143e1b8c36c944701160eec68e8c6907ce2eac65e87771be61eec36c86e30f2a18dc31e877f0b122e44b1a95c505ea0da40f395d32e6634dcc0a4df3949621443c386d90da21dfc3dd87ff0ec2) (q (ReplayFast.packedGroup 6 0x1e543bf8f8b1e9a3c2c7e790291b0e3eec9848fe706ee07bc0b58f3112f20da42b28f9f0686340a6b7c6411add34be06c83ab28762fd261dc00108661904b938fe506ee3cfa5fac1971f210eae0f883ab0c52039c81643ab83e2039c3c387930756165c3018d3520590eae0f8819707562fd46978d7f187618b479e4d7f8c5a3e32697c0010866341637086d109a130ee30e80e501b6065c02b805b000218dc31c862d1dfa3df47c48c191b0e10842b88e9908aa38d474f88f3086a24742d54bf5875607c4073800108661b8436884cd1e9a407c814857120520004428c4b70ac238921d5c1f101b6039c31c863b1946118c27c8f0a83e33b640f88eed10a2065c76e80d9000210cc37086d12d7618b477884d11dde12bc2b080e11daa5dbc63683ab1db52dde23e96ce90a307c477686390c762ddc651885108c52dde0f88eed2d76065c76e86390c764ed422e96cf10a313e477780e11da90eae06c81c9038e3ba476a8e1b09f23bbc06a80ed05ca3b8a0f8c3ab0002108476c81971dba015c21981f11daa2ddc77780ed1dc6361c7708bf510a218743158eeb1de212bc2b897e497eb3b5c76c800108661e543bf817102e625e47728eeb1dbe0da41a1972c90a3065c4288edc96ef065c76e89278c5a07aa0f8c3ab1db2065c76e80d901c2037c7778ee30c5a249c0f88c191de63b5c3c387950efe01ec0b881732d9e25e4772836910023bc46978ede924f038477780df1dc6065c76e862d0ae259f477843ab9db2065c76e83ab0ae23bc431581971dba05ac428c0d903dd0eae000842107563bbc0cb8edd02d6015c06c800130664c3477843ab832e3b7406c824182d65ffa0cbc05b0002038c06e8851032e5c7476a8c191b0e3bcc7708e1b1dda108433182411db2616476d810b03760eac49384552bfa5b5a493ce1b1dda15b42b88ef10c521224447c16f0b7d0eae0cb80e304823b6402d971d01ba3b544288d871dc230647798e1b1dda198cc2c8edb03760eac0008421009a03643ca86390efe3b5c44785711de2122475689791dca0da476f834306ee3412447d7e912e10906071819710a25c7460c8ef301ba3b546c38ee11c363bb433183ab009a53c412043ab800218dc31c8041124e2c42120c19701c6214406e8ed51b0e3b84b8e8c191de6386c77686630dc61e5431c8edb111e3b9c1e58d7f07560902493c6411dbd223e0cb80e310a2037476a8d871dc25c7460c8ef31c363bb433180010c6e18e4ac18edf0c823802120cee905ca61520cbc85101d6036437187950c6e18f43bf803d2afe39bc7fb89271f3e01340468d871ffe3eec44782411eda0f2c0cb8e4317ea0dac798900f068e0eac0df8c3a848318f431b957f1f3e58347988241050e613a0cbc0eb1cde3d344288ff71b0e3eec4938fff01b21b8c3ca8f6d0796065c74b8b77201d3a5e0468bf4911f03ac737863d10a218dcabf8f9f1fee361c7dd81f5009a00f40469393020a249c02b80d9111e22544368e9b1e9a3a5c5fa900e9d373ffc01e8f691c865c8c798834702493a5e02c80d906f2582a737c0dd2d823c4a72dc4e71a69386e2758d349a6f00042198e970cc65c9a69ac6390c7660aa60cc48b1cb508a62108450827b08a409e485181d24bac42880eb2d823f3a60ad6bb204527fe0b489fe980311a49e14bfb88da4f0a5fac2e5019d2c1e09588692f7d000680d987100012bde31b863d2e1655fc583492d81e634da435c1952f951ee67408fb68003406cb7080008f0b14b4b1a4001a03618dc31d86d100021b84a8b40018f0a406c3ca86370c7a1dfc7cb800101d603a47fb90291f9e0234abf80b31f3e3ffc0d88efb0f723cc41b58563068e2dba3dccf972ba64cdc6c386e10f2618dc31c8d350ba619cc75e8bf480031e1480d8f972d8e18dc31c8fa31f420004b8f84ad2d7a19cc0348af7125a40c481590231e6a158c5ed87b91ec6113c7b485111ee6243443596048f73158ca90977b020a1ee47b9492d95ee18dc80d8793000219ccb5e87851f2e3e8c0ea86e1125a174c3188bfa97eb30545ed85df17e92fee368877f103e2fea5eccbd317b6113c5e1492d80d21e4cb6381d50f0e18dc31c8f690f72165c7a581051c3624b4810901f1e5e158c5ed8bd90d0e5e4a496c07730264cdcba48fa10db218dc368863d18021d7cabf83111e3e24b4a054c018c6e18e4b558c011746113c60c8681181e2f242ef85ff17e5306660c8bcd0bfe646a70dc63117cd2bde80d80012d7a01dc03486370ce63e8c7cb878500865a2c57b819903563c6a57bce6b2e921e4c7d096c70f0e18dc31c8f693026165c7a593371cde386c2fc8ea31d4a2bdc3438683124539be73581ab2e0539ae0d58f329c371e1c3bf8e6b0ff639ba000ce1b2b86000244cc6370c721a343448b128003386ca288e9b0f0a0d64000833f83324e32000c6d11d365c5480d8f971f463e843c296c70db200043af8899067e5ccc971433f8db21b4480d8f970ebe03e4b8a8785202a3be4583833f011a574c18880ce867f3bfc19f8f009df3098cb64489984c618e431e8f731ee23d740af824d067e08e47af433f80720cfa000ce9b2e2a406c7cb8fa31f421e14b6386390c7a00047b98f711eba305c0af8039049a0e5c11c8f5f067f0124a0540019d360d64b8a8e1b20363e5c7d18fa10f0a5b1c02186e30c6e) (ReplayFast.packedGroup 6 0x10c501836f074229f440087b30cba1c3452f8a8e8743286c4ee436f940600cc651803d0032010413a8ea9150a0e8453e836f14c61c54ad382bb079e0bf42b29669151d1596377871b007a010ca1189830ab7252cc5d874a874301040218c8086df292401f8043086a269c091917a8697011c7304033994623f4545879d15ce00cc1a58a31002629546b78a0b25c20f7c1038387064e5e5a1a5c03311fa2b9c6518a8b06960dbc5109989130626044bd885f12764b5c2fa8a290742619452043a1807a010c6918d7314590dbe1a5803315ce23f4545827f1ade280497089830bea217c51495051a1e28f434686390e72290499685df14690d2e57388fd00da01ac03780710696266c1a58d6f11fa2b9c1f18a8b1946004c4d1434b9946202c47e8a8b0f8200cc31980130f3a508c4c0897b25ae0e841b789630a82150c1a58d6f14ae29643048d7314a50d2e47e8a8b19461f04019863310162b9c1a58a0286df2a2c1c0803311fa328c40587c115ce18cc1a586ff0f3a206401e8043064a0dbc3be99bd2962285c3938a091a46246a1d0ca8b006623f46519423130224ec40587c115ce18cc1a5863f0f3a20643e187eb318a0e844b183250ab21df43de8a15141a38842ef8a0e8ab301b403783a2874301b401f804300de156c2ac83a322c50d2e97083df070e0c9ccab403395ce328c47e8a8b0f3a1f04405806d008601bc59b8981127600cc1d0856515aa28ec508838707be0d2c3f5456580662cdc4bd92d719462a2c0208043109e1964381870d132e280c59b89811276328c47e8a8b0f3a1f042b289c70fd5159647e8ae707be01bc036803307422cdc4c08ca315161e743e0880b00860d2c2fa8a28869722f41c383272caa0d2c2b28fe2932f66bc56f484f966e260449d88fd15161e7465187c10cfe1fa44e38a0300672cdc4c0893b1306252c47e8ae70dfe328c545879d0f820104021806f00e20ce40088d6f1a0657fc32d87030e1a19fc35c87e90fce0e042cc877d0f161e5c0198a5514ba29442cf871b0e8e295c2818d6714a500ce0b08033002628c44cb8a410b4e1c6c3a48305109d340e56a8a3b0676296a59bc8fd15ce1bfc545879d103a0f3c7ef88fd15161e7457386ff103a01b4035806f00e2266a573c9dd1d522a1413a8ca311fa2a2c3ce803d0082010c38d86f115ce0aecba082fd079e312c4c1894b0e9219fc346865914f92b9e52488fd0e2a297e2fa8a62948f1c6c378876491fb2a3c47e806d00d601bc0388a6d14c625e46818a769437081c036806b007e0104037807114da269c091914c92f31c4401e804312f1278e4008a7c92f3127426848fd91fa200453e8a8b149210d4037806d074601ac50d8a25067625e4143832313c60e1c5018d6f1499278e01e80410086493484e828d24e125e66518435007a010419d89790e36633c4ee82fd04ea1c4c15d497994ba25e44f14a1b9d5227745248a1b1ade297a50dc43500de01b41d18a030082010c103924d138f0e1c51248fd95ce2cdc5238d6f11fa01bc03683a1143600fc4e391669aff0bdc9b382f09ae3011ca384d6f865a1b2a6b3c06d002e1164a4e4d5fa5ae66ba6aec68916212bf6581868d15f92fd65fa84d09a6f18cc99c4d2fa3c2556c8ce4ca3952e01b4035806f00e229b46518d038bc2269a651ca77134e18042f68a7899031ecca664c3b886a02948494bf5893214ea5f4c3e925f12f8682a913f032a44d25d8c44f26e1297e526833b1449291e523833b14bd2926036806b00de01c453649e18ba206224bcc3eb0fa1242e37b86ff13c123f65238a1b070e2cda47cc3e725f123d6281995090031edc80b47d184ea1c4cba044eb80a2013437486dd05f50eb6c0684d712150eae07a847d09d614da120c035008a5bb2116d3672a3e08d2104d57300225eba0f8c1bb02a25b92051c811102e0fca02dcf4f17ad015e3e888fc801f2fd4007862d00ad01661048be11ce1003e5fa800f01b2000421986e10f261b44264956b2b724cdc2e98bbe80af07ac5fa400f83e203941d58d2f1afe2ddc651800f1f9a3d0c0728fd10ae2065c7be80d92e5e039406d8f0301b200042198f2314922f4c0cd80a31ec223d426a946c801f35fc6978b7719460eac0f880db032e036400084330c6e18e460c8241001e1ddc9848f3d1dfa3e347c78f7b1d323e241bc85711f0a3a7c1728f87291a5c549b68be8801f09041d581f101b6065c06c800f1b0e4c2477e400f848235fc60c8d2f16ee328c1d5819700ae016c02c80d900020eb49848f8d1ef63a647c484210ae21154bf588f9001e08b21d6c2410756065c06c93091e7909066bf8c191a5e2ddc65183ab032e03643bb83ad04821e1c3bf880112f23dfa120c77718322ddc65182411be6340a4bcc6391f1a3e3c74c87e51ae109061208978875b1ddc1d68bb126bd2dde3c3879316ee165a5d8c777183201ec0b596cf12f2328c6818c8100021e5431b877f1ea23d4c78c8f3f1e8a30ec5d84c818efe1e1c4008d371aba32047df83771fdd320631b971b187604ec6404d5d800218dc7a08565017e3cd4b8186411d4134de7f583771f79340e000877f0f0e200431b86391a063d046b395911ade40c2681c7950efe0da431b86391aba357c6818d372d61359e0008565017e5c0c6b34d7f9a5e0eac0f880e501b6039c0cb80d90002)))) (q (q (ReplayFast.packedGroup 6 0x273c53c840903b6486c1dd855a846f417c0e0903e8037006c019801900de1eb418e8237068e19fc1638b31156a1de458e86810f4a2caa163c23714c60b1c4ee803313de280c1a3867f0ef223e44538a7c868f1eb454287c3046e280c00d871f151e298c3d486f1058e27741ef830107090b1e019806b00de1eb4190801b117a213a162d10524f60b3c92d423791ea299c3e188f91002140c379806b00e21eb447a84ad0a6e280c01f8041008620243d48237103a0b1425b9255068e45d2162c03f007a010482d8347211508de28186f30e56124403580710f5a23d42568537063a005401980d3003201bc4c1897b120a252c3a587470cfe0b1c26d8f090896211436482c5046e43ea163c5030de600cc00c806f058e0b2c42282351f71246e37484cc91eb0a2c47a8a9691f31eb454248f59002181c3068a790bb229da456c1c5039a465a427c3f331dd206605f92869003006c54747ad80362a3c9d4836f80360dbc5314291a4f2425c14892488e0300cc4f789dd06021c023d2c23531e91c9640f871307dd1c0601989ef15022934512826f0e4919664278d5c803701bc036801b00d601c453c89a70bda29b22adc03f007a4b6a20ac7ad2a350c761458a96803710541d089e3082a59a4400828b00d6006c0378071063a2bac54f8adf0faa181c2ad8abd0a6e2b6c22e86b50a061a049e492c5089e2b2a18ec28b00661c044fe8b3313c61054b348ab90f6201ac037881f0e26279418e83010cb2272a380c4152cd200cc30086070f4a1c044fa85dd13f51e9654d85dd15851c06037880100e2105430087d50ab61ad403596690c0e14dc4f180430e561c045538b03160210d447a455b8c0e00cc00c801b00e21cd42ad47018a8610543ea89e32cd21ec4400806f00e21ad43fd93c90b3217745588aa3158a2ab220ac9e3082a270c1458b390c022c142f08ae08cb300f40218c3a882b29241458a97082a655432c843514c5196620a806f0e0201c440086bb32aa180403680430c0a170c32c8afd10322bba32cc07100da170c32c859f0bba2a8a32cc06f00e2200435d8043257e19644274415882a10d42ee86010f4a26e2427c68d0d062c9240cc59f257d10563028601082a26d42f08aee882b01c403685c300de200440c86bb006600f400c801b008615042cf84150e22519c89d84d10ef6116c36e949b14ce243c5404415807e2ac420a868d22fd2066a0d8a628f4b1e94036803f008601c43008605141e170c57781230b3e45da3d2c28b15d61804567477d8e0a1cbc3ae46598066006400d80710c0e1cd43ed855b8c0a116ca4d44158cb22a7a145c7c310321f0c145891b0ab62a14019806b00de0c843948829007a01043be89dd06021e945f48a4d144a1054c5693d524891e964008a7d006601ac03783210082265c501477d8f860a2c48d803300d601bc1908729007a010438998ef272e0aec1e78a4d04d22374512455b95161f042ad898f129600cc035806f05160c8448d88010f861ca40208a8514fa1bbc3468749060227743be98ef272e280c52683cf1331156e45687c2874b0104021993b0cb61bb4c47428b8ab62a3c4c3884f00da00fc01e804100de23e41e7828b051e1e944c0905114060e941a0908891f3213c3e18729133623e4501499b900229f450d884e930f213c4c383cf123620043d2898113360a1c019806d007e01040378fe114fa0e941039243068245224cdc987079e246c3d28a0293330ca4ad549878ab62a3c4c3884f10020a1c01980411fc2280c53e8997840e49224c3c7c3109e1ca448d88f98f4a0fa452698ad1449213e2ad88f9151e1c144c3884f13b9261e3e188f90ab6261c54787a514062a2c19487c12b560f4c4d3498791f2156c54789818e0a25e63d8882091f3156c47c8a8e9237156c54748f991f227741d083eb079e293450187c3065256ac3e08a8a91fb0d0c8ae48f9879e1f0c39483ed07d2276c13788dd13b11e9638294e48efb00cc035806f07da0c84c7747798082010cc8a455ba8221e943be88f911fa1de4a1383010ab628823bcc8fd11f250443d280330ef227aa47ec03311fa27dc2fc899891fb23e43be86f111fa28843b383db134123f6a0887a50efa1c6c01e80410816156cbbc82fd079e0adc4ee48f9a8221df43a188bd11f227723d2c79b0f4e1e9432e8ad491f31df43e18301144a156ea08877d0de21c6c01e8043275a156c4c748bd806601ac01e804100de1c5413c832105751d9e20287668ef31de44f348ada75a2892427d74104f2293240cc40b14491fae3968d688ecf09bc3b3477d8efa29223e8c4052a4d1df63be8a848f8700cc4f7477d8bea298c40c836e8cb326b40918a0686df1c1c7d740338f8600cc1b7865911f23aa413a8a49194628945428a4d151e3144456877c8f8719641b783ed0fa11df63be803d0082312c2fa83cf2d0e298a32cc03306de292465189dd144a1df432c8a8f0dfe1de452692f9079e61bc4e747798f9a650232cc9dd06de00cc5f48a4d0cb20f5c4d3465980660dbc5128be9149a0cac651840114921df43e689dd0ef262b465085430e361c9c5398659150a261c533477d8f561e9c53e8801151d19666518721100229245888b0112f22ab432c89be8cbb0104021870d0cb9196601e8043086a029485545658e361d221d0c7052aad0dbe52480330082) (q (ReplayFast.packedGroup 6 0x12824f3c0152735279600a939293c700549924031802a00c203fc01500fd27760aa909a93b7062c4ecc601082d2756381821c93a71e2c3ff49c980ca079a466c22713910c2e0a988cd0615273eae49268939b429c146925092db1cbcc9844ab813a12aa362c6c5118e25b24e5c81332fd2726519937d1d89271ebb188209387005424493e4937f513c0e681c5234d26e60aa857109ae4c023e1c04b0f85195632a95c883e3042c0f849b58ada3c1a4d6c32d27090dc637783708a7f1e7c29f43a98d8e0ea24d3c71b2721268e384952a92af1cc44ab47a581361e923c7c78f0411268640b94c692ff176c70446798dba19e2483c5eb12fd12963918906800f053c00342c181ea0b02114c46704510b1e19682c680d7129403544578a9a115a4cdc0db30d9265e00894d6930f0044a5f436580220d921b5c01106d50d9e00883668f7b00443de498582da05bc401498380222dd24bdc0112b4925cec2193348abb1c1c2ae49658dba66da4abc499325d251e38399a8927b00bcc55490b8022622a480c0e32f7523e6b5e933a91eb0044b1f48c78f46592a453c79f2c792286370986a912700ecbd041e39c9e0002092c3612cb1005e12781e2800f041c09240038962001c42b80a90006003400b486b88525f72427c0112f01212e152984e8f8703ac600445188a20f8c1f08ca8896b1c4499e439f802a657496c41ef94f607bc1cf8053009a1854251822f004601a443587c3099212d44e485ed15d112d625a87b7088921162f58adc8f8729942f889aa896b07bc029804d073e1854251822f099e2a644e8985700ca018c00f801d28c61f0c1f581e9030e1064427884b13550e7e0f78609073e2bec56985e113750e7e0f78609073e12d42ec85d515d112d656885eb16110e7e0f7804d00a608bc032804f00d2555c40f877b0f0266c2117c6cf0daa13f20f7c1ef161e08bc59d85eb15d908be0f78b0f073e08bc55d439fa92a229a117c5f1139907be53d81ef045e274c2f489d483df07bc53d822f135e17b4550422f8c2e12744228063003a008c0348445302d07de2b38107029e58520f7ca7b11261c9c422880b00a60144011804d00d212b42808491088607bca20911921f63c248898901120a186425a842108ce0e7c4c7856d03ee541ca9293d308aa228411741ef8a0212b402781ef239a12dcb8c906883df1404256806500c60704b8c88c7096e07bc91948c780ca018c0f79084917b1dec3c085969127211453d8893158e229c54e85f11361229e30b802300d21274388957a912717ac55f484594f62114435c5f30bd626ca427c40d080e288a425c04d009e076c6974845a92a2a4a400c3e925fd1f0e031801d261d1eb6b1184fc8f4b005414198348ef35674632476da78250bc13285190e0e1cc424c98e5099203e42198001274a523c18c4655802a1ccc98387d70d3a25ccb47934700221952395c16f2e761cac3ec85be8e5705bcaec471f89f613d4375470187ea0fe41de836980220da2376c6ed017e37ec2cd8c8c8ddb31fc63d85a1190d1b2e0b3814502921654b1240198e0e1fac8f7863903e63fd4b3a80192bd64d14b3f46a18d423f0a04bd3cf01aa034429d8535012e1cccc1b469f802a5f22333c0e3035e02b2228c94716d5031e43288ed018e003422846658842119c21c465d82de04cc0089603090a170cbed87f1301610a41a8465bb0c602d415680908cb301dc03a86b88ab71f1438e844f0d121566332884b09b1136e00a92fb0eb21aca21bcb4d18fa17e464943df81c621aa1d2c46f08ee4ada104c16f04110e1637787c50b42383a1b7c0150f224fbc9dc4347a2d6069c85342c780220f9c1b2428b88e210da13dc71504f602bc15d428192ca562c00895fa819b00e4aaa4071934a4f12037c08f31a101b60aa813e80d70a04066809e8087142c2818d908083005403f8ead04ca1ff201fc01502024bec75687fc80671c0c352865680370dd4ba640198e0e1cb4293869f0eb5005e01d84b108de525a00ac015003600cc4f78a4d007e156400b8015051600cc00c8043152e27bc51287d506560ff40208381118e2a0439a95368083006401989ef003600fe5128801002e00fc0208363079e224c49e4043802a0a2c0198a97150a00f62099420803300545264017802a005c00d8a5b00221974a128800802f006c0218017299e29f200bc01b0082010c00b95ff14f9005e4ee803d10020f64163880107b21f0c019801900de08d41a3895700d601b41fe893d27c6261440e879d002e2c5a036ca3b0e062902035c01b00220a2c036806b00de01c43a1871f06021d241d2867f16422c5cc7a8658868f200496e883f127a20743ce8a44863b181c22d42c7803600540088041008629f432d87030d361c04542403d9002006c02080430dda57fc48540178082010c00d80110cb619fcaff870310021db43ce82771c26236434d89451482199c592401585162a5c163806d002e051400d806b002200fc02092ef03ce005401980cf065a1b2c0378019046a0f9c01e89ef13ba269c51289cf06022a148f7836f15020294113904320f2070483142c7803600cc008803f00824bbc1f38fe100da01ac00a80cf03ce0b1c30389ef134e273c53380c321ca00fc01e9045034e42fa163c01b00d601b4008803f00824bbc0f3803307ce3f844f789a7144a) (ReplayFast.packedGroup 6 0x2fee0258bfa9aab32e41808cdc9a770bb4ae44d3383864302695c2c9059a42f2681c0fb0a7933c62c9814a99b70f2467348c18e0e2302669c9712aca572a663c03b292d24c64098930998711bc2108a6499531b4437084cc99470a94c6e4281a63e0a02650cca11946094412192629947328492c824724e932861228253049e496a646d265048649da05bd5d1016d03160ef903b0189321e37585d131c53206af0866498a30b84622c257046930b60a7837500360e3ebe2838e8af715ec622840b185915ee207857a92ef2f840d68976834306740d0904e97c33e9c5f04c4f9802636a61dd18b23c2070486d4c039806072c0df81c9218d300e69781bd0376433a004c2cb001130060ca819320b92fa661e8d1303b62daa57ed3092d412bb62b384b7036a2eba567c7b132f6207c389832290a307acb3486010c3a1f543d8881132f6207ca4a88230d9e1b4436b871326421814316862b15da1ffc3fd817104ce079cc59956b01b203c4bd4962d0f32197ca02839b07d20d641ab818b08260bd4b488bcd159e4af496690b110a24752567cbe9159e4b0495c9117240e45ec23a819b07592b3e56791b7235243548e9828d08a52b3e428920d23022b3c964819b15f921462b0885118da04ec6aa4be9a0d6412c82e90b3215642b42b389b8979b2f3425984af21552f3695e84b721612f1e88384d725012736125824f249120f6237800285230a4441e89cc96732ce41d08ba496732de459c8ba697272e542eb8b9c96732ce459b4b8d8e0a20825bdc48f09b12dd65cf8b3b973217ac5d44b3986762e621ffcb3716860ffc5bc4b37865a2e2a599c1b9210d2cc60cf91469657279c9c44b2987d64e3a592c17101fe1a7a1b7c79506dd2c860089978963b1ce468f4b178dfe330a588c10f2ac52c3e0aa85710b5d005602680149613054c083834102512c1637086d909f92c0e841828d24212c0604a809b05ed2bfe328983d2f352bf60a7978a91f703c4bb984f93145114e233842109ae5d9c22988fb10b92bbe0808759091614da171c1f905c601442438651268e0a9c4f397a495db5894b364aeb8ae2041ca0a4ae982e616fa101c25b04052af6ab98abc95cf1f2c9734ae18a821f4ca804adfa26e47840d3907295bb080411c4adb96f62f042008b8c95ab0ff45c447c98f9a1f243e58d6495a311d42d84acfa3ae041c8c04acb958e2d3ccdf8c4e958f2b1c5c9817d1b312b1e0bd818117e12b1624c873709f92b0e028825b00fd015e1938056957f076c43f401782ba005a55ed9112d5e51443eb98e095771ec44114ab98a42146c03f4ab599fa140c6784ab18a1614045e64aad98062ed42818bc6954f1f5c35a40438086362c2828d88954747d49058745241d266e88e899b21611c6636b86cf0e3128ce33f8a32954301f403c85be953f45c41a1929095370bac9e786ea95331ea41ea991893330f4c4cc4a97a49e4a2c1a19168951f0cbc10e4a8d8a96272a545c0d701aa009c03a82349513093ca0543b184de10141d844a7894e12a2542c7b128c52a0626f801100f2097cbd7836694fb01cc1cd4a798f4236d253bc79f11e224ec32287e9040a0e041b24a73846a096412d87fc94db1f5449093eb29921ff2533c07b29b5269e9a389a7260d27c6130826706d1032e065830f331527b6c8f8b28934f1a64976485f9a5634cc3d78e868d9b0d5c10d41f181c606540f846c584c6097c15b46478e0a1cbc3ad464381226012284c03501ca4f0a1c2c0f12edd0a2607397de84e71a34377879f0c6627c44f683850e3a1b14673880b0f8209cc66d84953322263c0608e8b10be252c36681610c86191446b856508e209241448509116d09ce66b86c519ce09cc2fe86468d8b09cc30086c519b50e161398cd5070a181c673438599aa09cc3468cd7134e180c66c427399ba299c66a8273070a25546af8ce694cf33745338a6d19b5299e304860d19b2339c2d080c0870b33741c28cd919ae299c3058cda94db335c533c5d519b91b165338cd319ae150c3468633101a655466386c51991299e2ee8cd68c8f33642cf80c087930f243238cc894cb5f3c25895f8827b36c41808cd2801718dc3d987988013090c44d8863018a0024005813c94c705bcbe84a61880a557252fc27f05e9297612e83648d371f5c34d8a5b8f661ff22bcc5990af12966408872d0e0a1baa52bc48b0a7919be337930694ab4dcc27e4a53893610c2528c0b901760094a994a4d8d4a1d6a524c7d50ffd29163528af09483120c07d8536947b023c0c34a3b890614da51bca3714d617e44d24a37951a2a24535966914c217dc4d24a35a4264df4a304a338702200a466c40b119927deb4e826513ed0a060b38280814f03941218ac1014d27a6436800692071f3c2278723092a152448184d892ff27a44bf8eaa802b005473b4a31802a366a254c015095128b600a8d3a94530054c60443d802a10f2512c0153359288e00a990e8667005419948d5802a23524bec01512f9288600a988894370054c3f4a17802a4fe250ac01515fd284600a983e941f00547564a0d802a4bea505c0152d1507b600a81ec94130054b314a07802a5442502c01528b1280e00a931294030054a2a442f802a10ba4fec015287927ee00a8a3693ef00545024949802a25224fac01527dd27be00a934c93d7005496a44a1802a))) (q (ReplayFast.packedGroup 6 0x2a2c7048c9f1f62031275fd143210a2bb49194e09a43a3afc5f4439baaae1c4c97a80bb1cee1f5455094091f4205d41cd83391ad238248be4fbd9d8a1414738ceb12b5a36d40d58e6e818b39c47378fbb21c641dc06291949f7706f40dd90d49f7303cc0204fb7979a2e527d8cdb5036a06ac0cf906c9a5b468c87781c723c91ad63a183f907ea34b44c3832d0c721ad27d7d15d0e8a460a74bce9723e93cc6b838f309f4f48f47d1d17d0326482a35acfc913e21ad21a6c34d1ee93e865518f9f032645f219bc07f2f661ad4010833700153e7e99192209f3b070c0e290cc9f2f06ac0d8819922690d4e1a994ac9f2b04ccbd18025261e34127c4c5eb173125762f5895c9dcb3b9490181bb23913dee91691a3039247927b9cf73036206e483d4f73a43206bc8474f719a0e3434680833b1a3100260a9800892371b5c48d4f6db0e23cfa7b0c4d30052127cc104f5f8c4655ba61dcc3b16e9312624f809e96eb65c462441a187ea06845ba4f499e922e72779c1b11de53d760d281b920d93d469838add06d13d26bc78ba89e873d0c91d4f459aca17cc75e4f43835e42ba7a0cb470a062d1278ccba9174e2e5c5cd8f1917453cfe36886e109912a3e1b38a8f06c53cf61dd83f49e5f2d741808b649e47204cc57443dab9a10f208fc7950f26047a3d6c499015e61c433987ac9e3f28441b34dbb9e3e36b46dd8da69e3f3c7c6fe85f51b953c7e2f485ef1ba93c6e03480650b7d3c663ce949280130ddc0044071935201c2022c04700893b1e1d28ec72fe53c4e24298c69e0f01f47834f0d80d201942e14f0b8096011c8d04f0980ee01cc2e146b9891a1ae4783c0790b853c0eaeb954b0b853c06242842930152f865a48b4f0bd62d62372c6e509a525de1559036834325dc5f081a1328e44ba77fcc4d07b6319a77dcc4d03b635ea77cc07d2bed0a7636786df0db22c8415d427b8f320a7413d8a109def0fcc50193889d6b3ad464d4ef3835e06648384ef1974e5b8c5b54eed836a4212775d7431dd33e040d28f589dcb06fc0e191929d435aec5824e65835e416a1e9c3d307c2361269ec3fd1a7902be05780b1302d25fe6018b428bc725fc2f985e29c9f05749b042bf8da21b8c15f4e3f85360ab437546bd8d7a399435e85031c7d2d46c0b80b48a7f2d4c5a88b4b168e14fc5ab4e458daa53ca606c6cf33312eb66068bad036e06e48274c0d83620d1a5d6d07f036a44fa558c68d0d123912158c74305612ab67278ea08a0b1d0c5568ab10a0a2eb2158d6ef18190a7614e82b09d6b076c6b2445380023a6477e8f8b1f12114c76e46c9902663d43648eb52691337e38a84ce8133026406b46c18dde1e7cb1c86c08a7309cc66f4407880e14e269ecd3d0a16351a54fca9f24a53b868dc928b06f2497a767c2b33011227636a889c9d8f11cc23692b49d7f456c9398343248d312e378966518953af67638ecf1d7d312e3d48c4a942700dc01d803520b107f650981fd1d7939de73b8ee09dc74b1423392ba808b012c0224ea19d4244940a9913c9d1b3a340df81bb23693a368f981c3230d38367068e8d1c0927964f2815102ba46cc3a291bc9cef03a473b4ee19cee03b407290849dbf0f043cc4c9f98560c0461146e589121b9264ec5050a16369264dcc9f193a1a2464d4edb893213f276cd1252282073485d4c3b98764a3c8e2837724d530ee61d91bb06e646ba61dc37506f24982601cc3b1805327e3468c9e93cb05440ae91ba823f047c4f24ed78c763bda706c68d1c193b5686e81c123193b166358c5c874b03ac0f088891116144c3e183a49c4b03a47124d2f8e7a51fa601cd2f1806435c0e6918499ab33547124e4f82ae393a0a1c1510286077a66ac0ed19a9031604181c126ae031444383012d713af631e87989d6b10ac22d46418072190423996ac9d5b441c8fa81c7236d3aa6a9c91f49d4b488488381c1236d3a5e91081bb236d1a3e4df9111246207048e5400389625f3c00188570d1e239c21d4db59d2e36d220ec2e710721072751d191038648026b2cd651bf529962378a649d4305640ab814f23313a7e7ed8fd70f313a6e43688592fbd3a5e74b81bd037642da74bd125038e42ea61dcc03187607140e190c49d170ddc1c84e879d0e4b3c23692c69d0f11dc23492ca9cef39dc07180eb212939de83d80e7243939c67388e871ced31ae285850518d53a1e07380e1208139de84280db21dd39c607180eb01ba4122737d1e921e6071c8d34e61a23a07048ea4e4f82ba05448934e43809a03bc03f4e358c464ac2712d59b2b2e44026b2c6891d692c1e0ab8b069a67359469990b69b470974131836897eb453c8aa915717ea368a70dc62325052fd68a782cf217d178e6d685e31bcd1b965fa853c8da71b4c37284ce9c1f1ceca9b413d827a32ba4efc9f30602277a1cac24f07293826905991d247938068df91f9038e442a6b4d20b247a06ec8ea486f82ae35a21cac15910de0e526dad0b9225e07048914ce98a0636f255ac74319d22ad46754cd581be43ba658ccd5195e140c6584cd58e860c0409e850319a9366e261979a9b33014c23d807e9b23437c0e0918e9b171f7c9834d8982ae077a022c04521a5361e083814093bb011c4ee4d6fa3b207048904d6982b6053c8d24d6782a2057c8954d65838207148944d5d8c7a1b443ca950b06d1) (q (ReplayFast.packedGroup 6 0x6447e495cc9c1f398491e4b4183d61f5406295dd0e863ecc41d860d0d9e1cf4aab947715424bd41908f9f1f6206bc5a04c3b8ffa1e640ba961896831a3c637453fa5ea56e221fd5e5107506867628c3a818b03140d086291c1e10fc41b88131eda08221d2c3a52fe63b1c771443f8342383c0b786290c56181c0628b41087e56b4c3a84d2887f1d0c9f586b92d2605bc2cc8c031fce170c24298cb10761dec21f853e9fcf5a4c601874327d61ae40b785c328a21214a868c9b241e06649204b4190261f5499086d904112cfe5ab8b49167e0cec5a04d2fa7d634ba707ce0f034218ac30394ef2b5a31dc5988b429f5f1d1495e4b319fce2cc40cc91389c1f03140d0862909a61214303862b1fee383c7b08f0901a23ac47d74ff789a61c44a4a84cf093611127d7c5c302d20684315860118ee2802707c1a1018a59a45acc6012cc128065ac8b4d0bbe2d220d0c0c50e860c7c97a81a12632183450084c51fed22be4578dd49403068424485bf02ea0c7c3a192f51542031450090132a952806409831f0faa3c6c0d084890b7e05bc3a192f5263213bcbae8a010c1a05d406284990e762a8477b8faf1c1e1fcca0f962128ce0fd277bca8500b1383e409831f0faa3c6c24485bf02de28043a192f5263218347d98aa11c1e655402c4e0f89321cec3ea88131dee1c4437583b91c1d3ebe3fe940900223bda77fc49d29d52dd638a82a10dd5068618f80c52cd203145ba92f5154206840ba8a2d063e1f5439e883b1f5e3fbc80b8613093a53bca0f943b10261d0c80a89390646578c1a68be11dfe402280ac1a12fb62dd4a77831f283e4bd4a1d87d51542031440985cd18da082480a50178932615a0d0c31f0faa2dd439e883b29de507c97a943b1542031440987432026173410481a11fde31dcb34901580b2656c5f083f51f2d06865508743018a0c7c97a8b75202659a40d0501390261eec191962132b6184a0d0cb75063e507c97a943b0faa2a8406288130b9a082402c995b03412dd697a943b063e1f5455088130e860c842e68b752fb653bc63682091f422d0a5bac31f018a59a47d7974500b22dd441c80c5093a0c7c3ea8aa10e864bd419085cd10260824a1d8f1b29de31dc5f09131193e1c544f74b759f5e5d1418f87d515421d0c97a83210b9a204c104943b27d62a84a77823b18062f845ba8fd11fa645441ba926c9f5f0c7c0629669018a01642a8d2e909a664dc2a8848529953e867cf8aa31f42064c7d7500f8e2a3fdeaab805894031dfc3ca879314013bde77b83f89fdf204cb11974505ca173277ed89b1df93fae7c881991ee93e5e7cb8b309fcf06ac598cb3123d1047e0269623011a047a7f2cc7716853f8e0da81b720e1066e0cd819d214d3f8638a82bc9e8b3d141584e25834e41da66ace2519a93f7e8be819f24153f4e1bc837725253f468e591b106e646fa674cce91b593f363fe811106a135a655d8e26866f0cdc8f14b47838e47f21cdc06706410316062874307364bfc4128abb0e263c1c7848323168d0e6e5678fd10c1a0e6c28280c5063e2aec3a192f5151631bc7e68d6887370c7c3ea88131fa24b64104860d0e864bd45458fcd07363e9a7e8c0c5063e3f3e55d8bbe9f9b18aca6f4fc3a23a482c0e391d49ad353bc6b44fbf85ca4e527decf9f03322a8a7ddc0f9008131be5ac8b450bde2d3a636cf9f154606ec6b48e970e8a4762062c0c518da05bc637831f1e0e3c24300874328a22efca0683229f6f3b548f491a7039248c21efcfb1179a0f7a7d8d097216a1d148584ee58f0e3eca76aced5240a070c8ca4ed5837e528268fcee522b931b63a180c518de0c7c7838f090c0e3b54636939528921cf468f832298db1d0c0628fa3063e18ac6378d611daa525475886010c0e64f463694ef1b6a39c45768e6f20ea421c0de90489dab0314567831e9ab713d46ad4c6f818a0c7c3008bbf018a52545a3c7431f463c1ca968aa3063e18ac7cf81990c0e1804784859918de53bc7cf8ed518ee2d1c06a82ed31e92d1e5518b4712053b5676a8f9e9f4712243148f4194ce1712772d1830e8a45f25a5c1bd22212d1e0dd82b123b1240e5a38f41169a2d2c4818b529dab2a8c7468ee5037e1d149584e0998ae319c2ef8c5a818b0314704874302de1f5440982090f760d644a04e09818a1f544098e090c523b54aab86d104113b563a185330c1a389a704c0c51c1218043ea881302de4d4c3688ebfaaae2efa704c0c50faa204c55085cd041134b6aab8e26818b031430086070c5618a469694ef1c1139c68768ed5037a06ec8684e6f8ace12bc5d74c6d98da3afc7d18c6e9c131f543d8949525ca36466c88e7118ee56b47db4d9198da3e9c637cb4d169217745a24c6d9e8231b42fb85e118dd358615498cc98ef39bc7dd90e303824652636cc770a0631b2696c0c5159f18045df40c5a9be4bd43ea80c50c1a389c3d8949525ca555c38980bb0e862a2c7588fb69517122429e4a238f321ff41a791e28b9b1d0c31c863729663f22254cd2d1f763642062d2f515421f540628acf0c264bd45508f1b0e86204c191832105520a8c155829927461cf45118d612e961734254439ba9de3ef2062c61329be36ecaab94ef0daa174c3cb85512f821f54aab86cf1f7a525438987430a664bd455080bb073612343fc9509155a4d1c1b483ef2746) (ReplayFast.packedGroup 6 0x3d063fc8059194259a47a04e7787da574a4f2c16f2ae60fb471e43df9cee3e7c55183df144e221c4f281de9ec361c468246ab8f661aac3fe4f4195da3b8a78cc0ff0a750ea6bd5943316a10a4e6fd83a905253c2e40894092aae1b44b144f03a4fa46dc1ba92769df346dc3b9915c9c6303d498c4043808638c277bc8172a293bb683081b522493b9682081b521753b8e9618faf24fd3b7e5cf932f173103b65569147244e48f48d392311e1648e401b824f01da0dd423493629d3712343f685c29cab039c74d4ca1a92a12147fb993c95db347c5768fb097a32f4465085f90bce39526b4cd1f036a3ec249ac9350c892ac65588d689d8f56b4ba297bd2ba612642a24e65a70e4e2c2b24e63a13e12cc25b92949cc3055c0934e598de2659a726c1b103323d9a674d5c9047a0cbc1b24c9d893208bc2644ac5993a33a252acac514a9088e12e82229c93282c7c74e319c623bb48a14b9397262e7a718c1ab1cc92dd65ba98be8e9758bc3a54223951e088a712c19f1fc5295624c95e514aa134a11bc1af046d35be84384b7246d35a67268e489a7b5b6cb094437886e17842f38c8899630fd41f982af06d12ad61578369194d114e2298ab5228d114e0d5845299432f4472c85e11cc52f465e18bd10bbe2f12643c0e101da441a61dcd1f033e2a8a600c02908892fd654d9316964312247a04a9181ca039c9414347868e48aa52dca5b02ea0d9a52dc36729120daa49ed0271802389489c47258e4a0fca214cb210852240eb9b95bf14b51ae6239846d2571193e5e6929b22fa4b1c95e81592f15140e2818b968343204c41c8212818b0684bdb80c487af0f5c1ed8cba887b2a4491542138f320f04c7141a1818a204c0d0890304266164ad6860d0c0e3be4b118fef1dc9084e3a180c5034210f44818f090c9e604c35c93eb063e1804a6a87351e0e54b424688d31e1a2fd4109818b19425752327c43d0e86068418f86011e0e54b4a4a8bbe84271c3c3ed8735011e204cae3829f0c9e084c76795cd190e00c421784f3082224f2500c8350f3110f60628903087a06847849812887b30ec21e86290c5618040628903034257743a1818b16522804650d85129c23c0a500cf9f1a3e2b740d58a009877031448181a11e1256e25fac715267e062a481c43d018a18049cc86291206134cb9b843d0c025254b304bb59ade4902481c903018a516c21e4b599d6239825a0d1b7038649f2509d087096648f2481c43d0c56181c300861d0e8606847d180c52bba591c9cc97c112060eec208981d175a51dc11e8b59292a257c358839d252e3c0c5568a1319422d025acc5991e31240e21e80c50c02591c31586072bba16649f58b590d1e3ac44814b59a7d651b4a37947700ea1cf413f96a2968b20dc76f443d863e068606281a10c0210f40c54b41808a33547cf83a515bb3e7c6b78ea50e8a383a21ec43d2cd22d640d04ab5836245aa229c1b7245510f606281a10c0210f4c4a9677177d10f60d080c50c02062c22987f7034216e431486010faa03144099647273250d455a84d31eda3d8421e9736956b114c0d086011f9e03143fb86010faa204c1dd83bd26421b64aa24453834218a422986cf2aae5794567445383420314314860108a61ec43d993992e6e2a2e2698bbe88a70684990862b0c021f5406288130ffa2a2c5d6818b132e114cb62975888a757342294a8b83424c84062860129a929b60ba85be8e770374071904a83431d0c0d092f526321cec3068a8b018a062c3ea883b07763bda29fc3bd16810c8688b81c123a1068606281a125ea604c0d080c50faa0c843f988130e8612342df95c52b9a4bd4550853f1072023c51e98d7031114fe04787f30ff21f544098fb3107629b42e785d10d9e1b7c39e800b26d2256c15c865116a110fe2e7989c83431f5419087f3018a204c3a1848d0b7e5714ae687f92bba2ba497a8aa10a7e173cb1481a1078210fc7b08186887f0314190848d0a7e577497a8ae90c1a51b421f964d179a3ac46b48b44950b2e7c516cdad114317dc6e547ad979a3ac45d78907176910fea4a8dba83431834a3687d527d610fc5368add292a068229fc7d51f660c843f980c510261d0c24685bf2b8a57340c5845387825504b144043808632c4848921b034e2fd2021c0431a7a2ad20d0c68f03410c8697a8aa10a7e3bfc0628453011e07ac3ea95dd10263db43d685cf0c1a56b445087b3064220e4516808f16a263b4b9b4a2db10a604a190c74310761cf41908f9f1a3e1a3c0d58b4291432a8478d87fd2b9a30ec0ba80311c6216fa3d6d2f5154214fc77f84530faa031440986131f661cec45087b30f5a604a450c73b0faa204c3fe88a102ea507c516974509f9256e04783bd030d14fe062853f08a707ac3ea80c51026114c77f843f1542256c54292f515423bfc0628743099e134c66f870d090a111419185bf005e63b47cf817512f60884a188be908a250724adc3bb099e134c66f8f6d0e22256c1f8801114452d061a783f088a707ac06295dd25ea114c5a0860d28da2aec5d68e6198de35a62828e0e968335a4229cb41018a0eec0f58e610b9e183497a946d08a61ec40088ca688a74bd455087d510261ff40ba85bf145a529c511863d0da23f244b5955707ea0a1c22996a50a0a40b2730cb4129aa0312450c7fd114205d451684fd125a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c3a185992cfa08bc5a78b93292a0aa41f69621327a55cc5e68eb117822edc0608bbc845f1414021810315da16d43ec85b70f62160c14e87b1045e207a282c5830b0a161c081881115da010c104967d0a0a0aac15483ed0322555c6508eb129022b143274505820620442c282090b0e2bb402187430ada1acc5a7831b0b6a0b0c3d8967d053a59a46b08eb10a0a383c4cd4c6dae6e632a5f0d4492f192e4eaa595d70b8d2d66ba98dfe969b2d34267429d809a3ee2081c29d0205142e6b2850b1561040e02180590a962e4c15488152cfa2bb42c3858504122f84081946f16b12f8615482ab326d2e4e021874307f20fd45a787d9130d2d3e35997ab27ba171a5a6c49b32092bfe17382df0cf92bb63a1804309123c5caf9849915fe2d3440884ed12ee62a4033848915da2c3c2e342db85b60b9c3754b4d8d661514aa54b0f8fb216dc01f4aff8e86010c244829d1e2d2bb63d885c695bb1e1c3bf8e810ff92ad631b86390e860ac44524aada87e0b2416690fc933745f44cd8f9b23a929ce5398aad0392072c86a4aada1c607348ca4a73a222472c0e3920493cb37ec3638e2887930f246778cda8f5b1084233845483bf21cc442937883bb25c40638878815f05440ef40438e8602bc0218fc92c6a00042198f3f0df6389c96c95b92f6e07ac3d64043815e000421987430912010c0ee95db1a0a61020eec6fb000218dc31c87431fae3e444528251032e387c64d8ebd03ba17ac2f788930b0640923ded0b1036a45f2372d7331d611ad62778e30815f161c057464d9bf61b1c6e5427b8a964ba20c8cca109a502be02181eb0dca02bc0c8827b02de570cc348fbd18da31ba13dc191015e1b940f58043292a05bcbd595c315f22794c34993d04f506460578429032205bcae192e900b10646caa9572815f02bc6dd80af0dca07ac02194950e865eacc9e98ff1dc63e7c68f8aed0ace06acadc8c6d169102be02181eb0dca2ab4bd58aff102a152c30492e9093a51b42c280af091a2b7453940af83d62ab42e386b502ea337c057811b03222ad43de864d0d1e29ca57fc04303d61b9402c8aad8e865254c7f8f9f1a3e06ac02d8623259e5bc45d346e580861b943a1829d28651b962448aff2e76525424481eb0e865eaca1998ff0a7a1824a978711155a4e640c58445196a62fc3724aff89125ceca4a81eb0e8650ccc7f86092a5e5354556cb31169a0ac42778bb48c9f47548be81070c9d29ce7cf8d1f03562f8252cc7dd10265e9a511c1ab1a65256e6fd86c718fd20f6073883c8cbb61c432e418f88d2063a484d4e919d123f62358b0e915b0254105465580a21952334c7cf0cd11e3e0a7961a8da703dc69e411b8236256a366c14f1b0d15660ab8d668aa3098457f453f8c72296225cc49b3325115e12f86cc88531e243c743df8de612e201fc489007d0eb63918558831f039c1d6409fa42e46c40e090fc80e343fc45690c903864392021c0430ff2063c7e480710fee1f6404f88150a961ed40f583df03224ba46dd43df8ff20f7c1a787f71f9220547e681031dee1c921efc49d0aa2337c29f418f80e216d43a1845700861fdc3fc87d90e86027c40a854b0c1214ccaef8f611445027e02c807180861fdc3ec86fb2aae1b5403887b5314e0d3c39240718fb2010c3fb9669013e1bec40887f9031e0f7c48497bd00e23e843658c7716990f7e021818f0fb2027c7a0418f8fb2010c3fb96690df620443fc85b50e8614f403a857f1445010e3ec80432f6e063c40a92d9041109ee9128c6d07bd063e3ec804300b2027e40886fb041101c6c4a82b51d7d010e021809f0fb216dc2da857f0b06161c0c788150c12182cad681ef04f610a46dd84290d6a242466a8aad1eda02c40c8807f0fe608fc68f8f9f1d0e2b740d5807088531ec437d819084f74ba42e986d50403555c6dd418f8afe010c3ec8201031e3c2c02c42018fb2027c02185830b0e080402c40ed9daa03b2100c9092cd21ec4aab94952f7a4b941178d9083231e64ae6895a8087010c2148dba8207174c78987ac80870644304854b102a10a404f87d90b6e16d43a1856d0f621b4c30586fb2aae502465094951e1607bcae68ef70d9e1b542c185870862040c0f58042820751b404a807500620804a844043aaae1c4c36b86cf03de040c03f8ac304c20bd420c804304f51b4e0c8854b0ba61b54aab41918852389c36987b12aae1bec408809f0fb215fc2c1822f11fa573477b819091fb555c369809f0b0608bcbe3842916622e4a369c7d92aae1b3c3d8809f19421bec40884290b0e185c9a7885110760edc0c58d9088b35ed41fc4429813e1f642da84290a9664dc38887150d6909ee17b868f04f510a6b34809f09a61b4c7b687d90b6a403c35a83f90f2e10a41b4427b993e492477c88fd24ed027e04f85b50e86115c04f827b00220fcc1fc82790f6616d43a1829d0a7614cc38a82bb2efe134424e805884f7027c2da874304f6115e14e95ee84f7027c3a1829d04f614ca14ec60900b109ee7b0809f0fb216d43a1853b00c609ec02c87b5093a629a13dc3f50e4a016440a854b093a5d2c14e827a813f1f642da87431022525437d96692aae50243d8993d1a0614f429986cf0daa1b5cb16845700c603d430484590cfa4d3c04f8201076e0bdc539409f8e4a062c04f8a10969b2d245a685d5169d) (ReplayFast.packedGroup 6 0x1eac5ac93868f571eac319880f131a258c1958d468ecb06bc91445a58eca371c2d28de094af58b452b4a4f88a24e3c76f89d78bda17c46d340d781ae36023b2c5a10b36374a37ec6f70ec911463c28dfd173e17e46e543e38dfa60621eec39915b90f662288ba919760f7468d43d787b20f5c65683e31b090f665c58b5d07b22ea24ddc7810f121fea4cdca310ff52576296852700fd240e03d8e40915f4acc310923090ff043ccd145198a3260e4c7286df0536624a403ce07247e187c91e4785967617cc2f68dd48efb20549de41038d5a040a3bcc70927551c9e6178c27067630a235ec6d50dba1d82117c7310a3208bca1746ab98861de46264013949635e46a280131bdd193eae887608bb33aec6ce80131ad916d66959153059643022a5c001096e12bc77745358db21b445e5875a812f03d404b447392ba22ba22cd18921b207048ee442382de6582187c4893075084e24684890ec503b6000847308ce408a064c7c10f4654a41c394f88083010437d80c88083084c0208b0d15a617e44dd4041842603b42da80c90b6e1f64b5e8041052b66846e54213819201640f592d90b0e084c00e801f030e0eec026868f13a1084e2da85b701da0164064839f04260c3c9818294883b0d344e840418dc21b443bf830f2d0a0102187c6d90da21d743b087852c550a7614e80150ec103b60218df90192010c0f595131f210326076804301920e846fc422fb05e13f2064c0ed14f616d42db80c9045e0c3c11783a1045e03b406485b70b6a084c00e801f137602cc098967d1d610fc69f19642845f0fc4076c22f074208bc07680c90b6e1f642da80590a96261c19b80630c1618240f785350ea24ba41df932c866f06841fc430f83421162117c0ed019216dc3ec85b5008608bc3d8967d100e152c3da8ef7076e0cd49ac829d1806318a117c0ed102e03243ec804300b2152c4c3822f05520824b3e899b1d622f72117c45901db03b41d0822e81db03b430580ed045e1ec43ec8043019229642db85b5053a2144409818b0bb20fb42118c030c9e107416f857f0b060c3c186867d066d193e2098c028bb31ec440980c90fb20c6c1f7873d1076160c9a782df069e502413294952da508be076860b00b103b607683a1045d10063988eda845f03b406485b70b6a0f3c55a83f506220a8c0d080331526293c4f9942914fd084e1fa81a1862a0c5c03f40ed8086374402185ed1749035e2008d4c81931f6406b88130192084c39789210c160edc2bf934f2c521ec411740c981da035c2db87d904261cbc490860b0afe161c06487b110a21c143be81a10ec21abc00a86ab0e5e1c143b0877d0d5e005442885d918ee323a2ecc85118ee1cbc4eb864f0bba31c2064c0d70426161c2bf87d912421cbc30580ed0b6e03243ae87610fe61abcb1b81a1002a1764355cc7718fd17662ec8afb1d5617d4b15852d1c71176663b85df192d0fc60218df881db035c40987d901da0fc43d8821312420edc9a744238d5632121f8c0ed01ae204c3ec82130e5e248430583b70afe58a4117c96f1c4d084e06b860b100d03b607683a10426010c6e8421381ae182c07683a1008617546f640ed81ae204c2db87d9008603b44ae8dd10e5e2484064857f0b0e1d743b087f30d5e58dc00a8213045e31dc2ec8c7c845f31dc64440ed8c16035a064c5830fd615fc39797c30fb2248440985b70daa1b5c3838709327a0fc42188011269e104c1a78331065e511c3fe8309006228c406482f481af035c6e586bd08462c3c0f587050fb21ec430487b528ce205410480d70a9616dc2da8727130e0fac77b95fb076e08bc43f80ed1bad1c9e35e8b0f08461c1430480d70b6e0f3c20b887f18ae35dc5cc8db9157e335a211c0d71b96035c14ac4231ba903b63d894670b6e1f8c14a8c0328ca1d8c2c187f901da10342078cc881db300c076936e852b202c5768c53168630ac6118c5f187a1c9c248829490ff3fd4399875d0ec21abc00a963a81af1af41d0999b1b762d3c35e8b0f16aa50bc43f85eb161e1f642a5898707f209e440a820903d6127435e959f285e1c1c6e28d1b28622ea467281230186103c8a090bb076e56b406b94651c6e133415d8029120521fe2f583cf1b0a3714a188ba907ea21fccb48ce496ab17ac6334b4f8bd63872587c6bd169e0e845874b4f8d7a0e845a78de70bd637c25a7c5d5169d2bb63828c5513a22bb25a7c5df1bf92c3e6e48dd50bb2372a327c7050c9d2bb6398875d285a28c256ec39700fd2ad66ff8dd70bda2eaa35ec6bd0f62519c0218dd10a8e37e2403c0431d4e374235ec7d900861af402c88150a960824403898713363a4c73e85f317b9266e0f58ba51bf2345ca89996a900f0f3c6e88e151b0235343d399188d7b010c70b46ab8bda2d52327c96f0ec214b4518450b86526692117c1f30f661c0c11797710d551416013989686a731cc2808c78845f00cc3d9880706a651aa081c6a5309228c2021c043020659f411786370c721d0c55a88a51d6a3e42117c22f0206000421980432b061d0c28287bb127232a2282c6370c721d0c81685050a162292282d02d000210cc3c386370c721dfc3a185b50b6e0a74a038ea115921af2117c0430206560c60c800108661d0c81c8ac92e4a306431b86390efe2b7458780531d122c4a081c5050c1e1414081881115da)) (q (ReplayFast.packedGroup 6 0x11724ccc1eb08321a3c4cc895aa037062c2e8818d07e64cdc3b88fcf1df21cbc149899994963e6c2f689989f9f07ac7584cb7a552187c9534c398dda32da61bd927103d30d69ba8352984330dc6108c39332a30d26c9d3cb2461100e201895a8b6b56e4bde82f90d1e3f3a165c5b503560b2a201cdfb0d8e33e42018d92a02f1d8cb008760993f119c23890208bb3384c06b85d9193e4aca78cc4ed1e3140560ff823ca027009c10d4e259c4a41540d19134a01f1d847f7c7631fcf1cb435b4ce58d7a03ec6724673ae6e19ca7f1c0fb1faf4b646774fcf900e256a7e6cec519293f2e0878a3c9f7b010c0624fb985523a8a7dac6133062185a691cd2309324dcc1174fb38e5e1cc430b4fafa68211727d1cc77184d3e8615680f91262634c77f8e3e992713b45864c27984e176c2f98c928597485416590ea9f3f1c44c734f9b9de6292a7bec24b04a6495a7bdd29f23060d0c92b4f6f86f249927b3d6f324493d868b381b521453b8677081b9036e417270cce19034a06dc89c4f5d84f252da770d0a7036a45aa70cd1fd033e45aa68dce191a360e1c6a8437386e63b848e0837724cd32ee39d8cbb210d3afe5718ebe9dfb3bf47be4f4f98f25142739d15d03564882167caad24fa49741679106847b08f411a46a18dae39ca11ec6a104793d06906819521653c5e129824d24950dce770837506e646aa789c6713121190612686409e17457c0da90989d7b06bc0d5903c93eb0964116464381f6190a267d609099e27d41e642c985923af2767c81730f65b147674cdb902e653a2acc55919b53be615082b50dd53bde77b81a3033e414a77bd06f036a44ca75fc2751d7e0aea779c7c132d93bbe1ce8f7111962a7a771c2a331e13b6e7d28a7d0a6d2d8e7798f5d16c539f63638e7c9dab1c4c388989499b721bc66d815522493b0e3f299289ae3041c6b84ca58e8a145232ccca50ce2196275fd51f26ca0bc26d7d5c926ca4e022d7c4750a2236bc2d74ebd859a43da339c6730b2d360e91181ab22bd33e66fd86c719f134e67e58dfa995b360c1c38d38958b32b45624eaf88ea21322d7c4750b5d3a9e7538eae96eb12f45ba4a7d80ea29f275dc0631f692ec63e78bb09b2b01dc05a4ce19ba633846bb4d07ade604d42a992e8892f125c6ca43f1880a0fc413b4cb7a41a669c91f4a4d996e37b21edc70314990f4e1e98d0707b6346a4ccc9991aed24d637789348a8715242a18dc69d6b34346e983871a813aae1808cd69d473a8c987807328a13a8e01281349d133a240d7819920dd3a2674491dc9d273a4c0d5819922653a4e8ee819f227925d64ba81ab035e414a744c1a320f9231e46388b89d0f00bc22f4e418b72283a719cd111a8a0e1c6f747a98f523462718c5290e0e133a714c3110e66155a6c3c73905ed338e6a28d871b913386ace8d409333335c4cc8d0c8a73338429c8ce29b0f0cec6f746c18d1a1b02416c7b11b0d09f61378405105908ce13e82329c0f00447034e1fa15206d48b94e179d7a3b0a706c5f90bf6369a703c3dd0ffd125e24b8e9487ef0aec1fb4de7843238ca6ddc7a70f5234326d6c54900ad172e39b98c887670ecc2e54da18e66511c1b7494f81c2253cacc4d9d8d1a343a6c8c44f07590ece40783b29b0f1c9455d4a33946663526c2c0bb261e2c3426387071af7024c2644d6d84fe3dba6b3c16f2e1135960ba94c294630684518896e8fa71f4c19589629aab5c8c7c04d4d8e660c44c494d3d9aaa37e2627c025016a48925adcb5b214d0ec61d88a6095bf313c56f43b1a5be0ec2699c0f9054a65ca004c0df001134ae9b3949e9a071b5436e875a958b2b146fc4cef99ca174a674d9b33031339640a86d50dba1274c6946db8db61c149e641f1a3ae48fc90692b3253a0dd40f84cdb8ab221bc8a24cd5848a093c92e4cbb8e76036c87945d78bd2175c6e44cad958a55e2652c4812f062b0a21fc11d087d232e7068e031196384a63cc07b00e614ea635cc791ef50d4e635835298df31bc8f3922f03924692393c727186907ee0fd956c985330a4652922e9953120cc634ca59852479c0e590f0993f187c9584c9b85b61062160c2c100525ff2647c2c9048622da642c7f50fde1e6263fd1e921e6072c9184c7998f206fc0dd91c498f347fc0e1918e83e3475c0f890b298e759fc2994c6fa38e3a8a614cc29240206f48874c29837e07148704c27992e179c6474bcb821e00c25c9c1070add260e346898296e3200c3ff87b32c992d8e83f81a323bd2d6e0d7922a94ab132c52a4b558e362b9a5a7c56723012cee8e781c12229088e1528222961f04045874b339d9e2c3607d8b0d30c52c3e32d8e3f161b52dcae84afbb04e4c3a55ac1b11665293e38899368b532d942d48a4e81af035c55a4aed8de21bd45b14add81f656e255fc07716e119e63eb8678956b35346d08ca494b3296407480dd2205296690f80df21e1293e5ad840917111e5ec85969e894f0d94b208797094e174a119c23305e91fa636b82f48f571f04b1987e888a340d43108f90876b114452787ab1bce372c7a789790e220ed23d5ca4f08a21eac4f58ab502f2372c5cf8f4f12f21c44c4a8bad2e66296255ad5350f62193252ccddb1bfe36b465c8b9f18ba351c052813b304606c483247ab949e114497f864d1302376c6bd8dff1bf237d46e585410f96) (q (ReplayFast.packedGroup 6 0x232c7a14497b0b21a3c2fd4043845a00443a080430ce60a64116801107ea0cb475895d330a26254c0998bf1a3e01d46978e731a7a125c4034043845a00440218741903e3b5475840438ce60a641fa83bf1d62574cc289895302662fc7398741079e010c4038dfb197234f46ff8dfd1bf21bd49c0873f19d11d06116832d00221c1c5bf934f193119ce14c822d29aa3cf4caa85cf33063ac2211d7332ba633fc6498c770ce6201c2118d6719391c9e3a787548dcb2944912464f89de14ca1bacfd106ea3dba2dac93116fd125e9a782f887db3d0491f43e3980e17cc2f6849685971b7c37386d710fd0ad636b9014853307ac11683ed05320aa415a82a1059616d41f383e310263f2cb99962318ee309c40996232e6631dc11680110c1618343938c5d100e190c63c88352f5d0f8e11680111662046c40983e30316573441a8d948b6b204c3278462859707ac11683ed05320a8415a83cf059616d4372472788520be467746e5917a1b943938740917b3ddc0cc8f928e835cccb118fa28e4f205413d97332c4631dc2fd46e592622dfcb49962318ee1e1433945b5845a0b2c14c83e71f95141617c880685970a6411683ed1662023c1548e7305420ad41f383cf0022063428281870316588c08d81150ba2365465882cb082e22f42da8e210c121d04ac389f5317116d630c84ed100e16d46b284c885971dc4396841931861a3c5568726853307ac16582ab053208b41f380111d620d54912810f07c7204c0c599a30b9e2802165c1eb244a08b41f382991d62043c1f183e703160b2c30687150a662b145f443e390261cbc38499a2853307ac571829905560f8c11683ed07ce0f3c9128eb1115a4894758810f02f206340c586e5013a668c64d868f117a259466f8be9186a33b24b2c10109da25946394ae395c630325f4d23d035e42c2571c22d07c607ac1f68eb106c222745f48cdf07ce22b40bc83cf05961b9420b88bd15c633b25f4c3e3045a07ac758810f05961c54533813087c7303411681eb17d20a64188870907da0f9c1e78eb1115a0d541f14ced9d62201c2118bcd0be6363472992f119d9365640a933287c707ac758810f045a00440c6841916fe1b9404e99a30d1e4d3c1f14be9981a08b438481eb05952a7e1e488ae85970f9c0c68eb106c2043c15d86df334508b611682cb17d22a7c3ca86e307965b2c6ca4e459d9e1d726cac1eb1f2240240d48f369a7300042199895317e3cfa5f4cbe90df608b25f4c3f9153e08b415482af17d1335696c805897d307ac36c86d115961d843ae8f912dba4ff45f480792ca604bc7f54c8d8e0a1cbc68f992a98ff33546464c1f98fe07140df90e2845b2a7c16581eb045a205cb11839d16624bdc63b8c1f23f206649134d1f8e5e1c1c5868b830ec133fe30b827b0c3108b654f8c97059608b40f583eb302662fcbd58c988c9f1cbc3274cf98ec2624c383989499d7205cc5f8add04f25742672c1eb0d1e319c2f988bc9933201c3264c978f0a1932205c40b1885010eaee82f900861a3c6314c8f836e347a339c6731bf531d689681c1218531c677a8f91032a3dd2606c1eb24492a7e0f58a9f24491c7e60682b71c8a4dfc10f40998dd61c7c04c4c1f987a31941c38c4296ff18549dd861896b72dfc8fb445988b22d6c87381c723312d6e0de81bb21952b2e31b86390d62232c81c41b3ae1a3b747c081b31e39278655a8b5a813b02744f04aa3b1e665ea54fc1eb0aa50f8eb3f88072bca0f8a52cc1eb0d1e319c2f98c5c93335a9479d45fb8bf617c42f98c74917b37ec3478673992a325c72c8c988aa75bcc75843e39bf6154c6388c9707c632622fdcc710bf6325a1f1c72907c515162a29057038a0734776455399d617ec67f45459d7a3b92165c2cb0a8a0fbc02281eb1d463e5a2a2c2cb07de19ca165c04503d60b2c2a98545266e0f4c7b28f8115963bec0ed87968a8b151438982cb10491e5e0bf8c5a8a8b1e5c02282cb0aa6151497b83d3117a204cb1181eb1f4522f60f586150c2e403491591fd238615b426a96232b424432339c0450ce5154e165804503d6151497b9451026a55ccb57807b00f205340158553117a18dc00093372dce003c60f88d3043e00ec1e98fe31e963fec8018f4720023f74b7e85711e2e3b0a45ec545026a154ca288073008a33bc3cbc045059619ce0f58b628a8b0b2c02281eb1f2d118e384872f31a603ecb5f4403a4da3f4c8e542cb87e61c4c99b80a3008a07ac39294950f020b2c23192f72ae6514409a807b320200b42228403244a3ee41508545100e2b2c6fd8aa31cf91516af684ed1e9d118e02281eb16610b2e1f980a3008a07ac1659224880701cc61b92e92eee128c481880712b6279473884af09510b2e389933705520a841658fb31df2624c048864f09c61e5a165cce5186d011602283ef045b07acb798452808b5bcc0f5845320360fcc99b818b0ba21414c76818d03d652547e78a3d05520abc7638ef9022a1514305860d10721cf439a831f08c60114116880712b6100c67c867300e2630c165422d863e156414396a92bde577c8a584652df608b433986b10b4a232c7778a59250a323c93746738d6237ec2018d390d8e39f47418a9e8a8b3f3c51e8115031617441f98ec7011e1c943bd949520361c4c2e798ed13322c742a286190ce60ea445e8faf1b2a) (ReplayFast.packedGroup 6 0x10cc370813125ea00945a8411f8bf6035c08f804108a5047e4cc87870efe0d4c3fe85fb01ae000421986e1023e023c97a8b50823f1b64368875b033a3cc449c8e79023e3a8455083ec823f1e34b33811e87db24e436c86e30c7218f4ad682392cce0bd41a685d91866544c77e435386a617ec06b83ed0e42010424b8eea8e4317ec1a9816f091a035c2df45d98c723a7467e8e67192a26d475c43ed8bf605bc24687f901ae1e1c36c87950c6e1b4431c877f07da06942df8fbb00821d841b2826129650fb6ab985fa86a726642fd87f90f2a18dc31e85d90bf65aec3c983ed0b0e25a47b685fb091a035c3c386d90da21dfcb8c97bd1f763a843b096352b7202d4798802506a64d641a643edad8a17ec06b800108661b6437186370da218e455094b30ec2555c79f8cd507da5d84c4a46fd84c20d922fdc6730f0e1dfc3ff85fb2e425d6c2fd86fd0dca3baa37ec5fb01ae3354368877f266e3a8c1ac88208dcb1e1c3bf87fb04ce367a2fdc6730bf517664f883690bb20d9a339c0d703d517ee33989990bf63da45bb8add01f635f42298001086618dc3c3877f0ff618e43ff93a11182099c69c93370db21b9441d893f194e0e64bd946e581ae1862339c9990bf634e40008433011e1b845a887870db21dfc3fd96bf2c6917ee06b92d91d4d1766157821c8b9b05840af8f7e8b1f280c1fc449b86ae0aea22bce6b1f1905f6157845681af05f406b849b18e1035e06b800108661b442c786292aae3cfcb8c839f177d163e0be84df02fa13d20cecd552e463d640ce8f1c81af035c0be8fea89bf1b44aab92d90f0e1b6431b86390efe1fec31887ff091630649d08557177d035e26f818b1a7228f400f800108663f2c300808f02fa1e1c36c86e10efe13d42dd85b90c523eec5a8989300ea173420b80d71f0a06ac79644f58f0e1b6431b86390efe1fec31887ff0916306456e85572741137e0be8c7102fa126e4cc84978f0e1dfcbdb8423ae421ffa0bec62b28961dfc3c387ff02e218b436c86d1265262cc3b096348117022c021822d002205f440b97330d96265a0bec04301165ccc0be8f97058f045451e417dae662eb2045c08b02fa0b1c11680430e5e204c21180f91aae3e5c38380912d1a0a9471f8fa109361f740d28a1109bd108e0be808b058e010c3978423092e1c1c3b0449790263e5c2318a50884705f4409808b058e08b40088043171a1cbc07d8b0d1aae3e5c38484bd034a27bc02c42c7845a010c397842319d60cb4397801119f2613c42583152b260b1a211c08f0e5e204c0c581871f961744198836b10962ccc67c43e3854a5972149d6df1bf5069600f8065026105f61498043045a0694abb82930116588c0be41a59c9a3d6c0d28f828527022c149822d011e010c1f18b112b8601cc7ae80b526aa25b499643e38086114a149c043045a0044149882307c5102e36187652149022e4f0804383d6010c565808b00861e54116840b2b065ccc6d1958b06d1102e021808b045a102c99b86d90f2a18dc368863d034e1d745c8973306d1102e021808b08163da466a440bae662662045c04301162b2a1f6c99930a233520d3c6d90da20fb43ae419380d2019c469408b80861bec0c980430c7a1e1c04589210c7225acac181a730a23faa0d3c00108661b8436884d108163cf41dd81a68817000421986d10dc2134496c85e2834f268c209419380861e1c04589210db21e54368822d0eba1d84342848b27fa019c13089f103260fa436c86e308260bd4caa983a8327010c0c9960d1fd5064e02186e30da20aec79e8fea8117010c116840b01160d647c88f370326069c7ba98511de9022e021840b0eee0f3c045440b80861b6436883cf0eba1d84342993301171bec7cd808b0c6e18e47aa8ff31f820ddc6a78d4b1aa235243ce87210df90fb6c99876082ff05fc6bb404383d6010a14cc72f202d010e14c804310224ffa0bec41718061aaa0bdc5cf2a8505160be817b1af1010e1168423008639dc27a4043845a108ccaa84230816010c14c83ed0c1e489464680b90176618c012807314a23e9c1a9814518ed0fb6021829907da02e405d802500e6051c63b80bb05f2294461c43ed845a010c008893d06aa5cccc228c770dda0fb2211c2990086125cae9922481331cbc38384232976026224bc4f50086125cb998c7714b20a642058497106e20e41048b0d0bf513d60219224892f010c598442389ea125a205c40b00860a6411699550845125e39884ef305e1d8221fc5950b1e261a205c29907ea010c1e78b31244a108c2058cfe88471b94598440b8eda108a021c43f0086043c11697330816182ca6a956103160fa452c440b80865ccc116801106aa10fc9a7840b07d2062c4568fcb32aa182440f84170e0a14cc3478be91d8a1762205c0432e6608b40088355087e4d3c14c83cf07ea3cf41df95c300e6125ca3686170d1e256c457880718f2240c9968717081517ee4038c5c88176424610840b149510fe14c80432b8601ccc09822d06aa00443398c9707d2062c21f860d32aa5254cbd931d0bf519ce14c80432b8601ccc0997b7045a004430c849707d2655440f949531da1c142238a67179a201c4f2449780865cccbdb8299079e0fd479e84970eda19346729859100d125e14c8f3d00865cccbdb864d092e201a1a9c3531f9917ee3588533158a)))) (q (q (ReplayFast.packedGroup 6 0x1ac424dd6cd08e5125e00084330dc218dc368863b31d65914b0692d90c3511ce7178e51183617dc74a41a78c62396c19b85310a52147c0d38d6113320cec1abc5fd177d069e19b80150db21b443ae81a727fa09845df92d9073e56e41ab43f7809e014c00a81931da2137c7b1863707ee0fb220eced1002a064c029804f0c6e18e44db89c5137a27043418f6287ef22640f18b1a87db3b4400a819300a6013c31b863915ea2c5459385891ec50eb6b6681b3000200ec2198f911fe640e456481971efa1a5a1cac1010912283a146c28d1f52093c7d543578dc61e5436883f68677000421986392d862f648124337802a000421996c3114a0ae600a86370c7238b415c42018f2a0fd41f9820101fa560c994836884031b8c368849b04010afeb8983648573005431b86391d090a763ca836b002a3c9c5b48b6f16ce0cec5b94201802a1b6431b86d10c721d843588fc92d9a384a053c4af2059005605383950c5a005206bc56113b9029e0f58014807f19cc0004015840200fc3ca801506ce0a74026804f014e5edc20e4015853a019400f8133002a5cf401f829d0402035c4cf429d802a1e1c3bf803f0ffa3064053848d0f760804368882101ae0a7415c973d057e05bc7dd8496857f00042198f3f1e4e0cdc2fd8f1d1cde3e2a15cc79506ce0d940b78aa8853b00543c3877f007e1ff41328c19014e12343dd82010da2208406b86d90f2a18e431d861d0b6616eca22829d155206847dd836507b216da01fc0a7007e5c543fc80d7000210cc31b84cc807f0804368877f014e1fe40ba801501ae000421987870db21b843ca86370c7a0ae41b5957f09a20eb401f875b057e597c2c742bf802a029c06b85b906ad0ae600a80a702ea250200ac201014e000421987950eaa3cfc682848901f6005415c836706ca05bcc2942b9840200543aa800108663cfc68280fb014e1b4406b87870dc61e343bf87fd2d8a0ae4bac816f1f2900563aa800108663cfc68280fb014e122436c86e30c6e1b4431c81750ff23a043ae82bf072e0f745438a7f15060054a2386812dfe27ca15fc0a702ea1d5400084331e7e341407d82010da21e1c371878d2d360ae47ca8201014e1fe4b4d86e30da20ae436c875d0eaa00042198f3f1a0a12244bc83ed2bde29b43048473057d0fb605387f91d025c2c06b86390c7618742d994450f7203b47c884f51e6d0cde00086371a4a34c469042bf8c6e344c6fe8df5164632e2100c0a7000210cc37086d1057e0cdc0b782011a0a5a141f64337857e029c020800108661e1c3bf83371eda341460c87fd091229b42948938866f0afc053804101ae1e1c368877f2aae0cdc78d869f0ffa05d401f85d88d3f0cdc3689557057e035c60c85d98b1e3584483854b175d0cde05382bf0b7216ec36895572b06035c3c386d90f2a1dfc1d6803f0bb20cdc3ad87f906d1176606b8356875b000431b85d886af000431b8639280e40e41d68f36857f035c00084330f0e18dc3bf82bf0ffa0d5c266cac917410afe053839509121334020888f014e1fe43689557099a0104000843325ea0804682805925b2517c0008f370ace0afa100c4cd0da208021fbc36907ed17ee311902c89eb000401d819702ae502a266c0a70c520e521d6c5672d550e5606b800108663cfc34f40418b6601021a9c0c517490afe06b87e30f0e1e4c3ca877f1d3e3cdc7f996530729029e053975a851b09141218fc4814f13d40b695c309ea0eb474097150f0e1dfc3fd8c1901ae17ec37280a70da2208415f86e30f2a1332053c001007640047b283531dce3e647e38fad08e20a3402480a68bf717eca2543ad89ea5c841d6800108661b4479f92d91a590d5e00084330f0e1e4c3c686370efe097c1ab81fc8eab035c34f47418c4240c2390cbd32d563d8a27ac3ad08a213d234fc0010c6e5baa339c5610ace3cca2c7c0010c6e2ffc5eb44f581ae000421996c317ad0eb6bad86730759137e0008637154a2b3421a8af2875b18c4000843309be035c3f187870c6e1b4431c877f0ff635f41d684f52aae306413393a102ce0e642c7901d140634d41ec85cd1ff640047958f4732c62baa339c63102da0eb627f80d70f0e18dc36886390efe1fec6be867f1832099c9d0901d0a52285c4e08ed1136e26c44d787cf089e12441d645fb81f605b40d2869e8bb326f44d98435135d173664f80008b6f00042198ff91ffe3b9c782818f1ff5125e15f86e30f2a04bc24b84cd87960f5a24bc2bf000210cc37086d1099a18dc7fc8f99176e2db41038b5e86a73e040af9000867f101c5a141b38b9a40647c6419d8ac2504a06bc67301ae06742fd97b7023f0cfc77440d78bf606740b7811f0912035c02085be833b0d4c06b86d112f201642fd84970b6e0d4c0d9811f033a62fc07d95b9011e122406b86d90f2a1824af78a31003e061c2ec836b06ce212c50e88a28bb31b6408f8353036603ec0ce95b9317e17ec24b85b7091228c403387870dc21b443bf8e451832478a24bc3530366047c0ce98bf0bf6122406b87870efe3c6c5508a6d2e6a30643fe43538df6035c02c85fb01ae047c244804114da1e544cc8f1b073e32c208fc5fb01ae000421986d1023e0d4c02097b71e7e25e496c8e2687db0aa471e43538bf61e1c3bf83530ffa047c1f6957306b25edc77543ed823e17ec0b780d70002) (q (ReplayFast.packedGroup 6 0x4546479780022af2171c00105c51e560008a808d97000436544c78002131a32dc0010cb51e4e00089a08f1b0004acf42a780020a9a04bc001012d1e1e00089ca88530004214472b80021caa104c00104111dfe0008d568eef00045c14771800238da3afc0010f691d5600095fa8e8300049d247218002523a37dc00132d11bae00098428dcb0004caf46e3800225f2370c0012c411b66000932c8da300043b846b58002621234fc00130711a5e00089868123000404844e580021392342c0012f1919ce00097a68c7b0004ae6463b80025eba1a8c00106a118e600093528c6f0004b3f462f800258922fdc0012c45176600095e28b9b0004b1445b780024d0a2c7c0012ba11636000931682230004088458980024e222bec0010b19152e000934e8a6b000499f4531800225ca297c0010dd5149e000879889eb1bc446b44df8812354a268cce31af113366f58ae126ee484a252c80d18f6311c6418c2f1b5a30fa24dc17b0819125e091916c88e71c1cb3a445d8dae1b7c3ad445782960524012807301a111466d19898883b442487c8377219d10360008813168905160a2879718990fde6a18d45094a352a1f8cba7171656745bc43ed852e20ba1bec70906f90f86381875e86fb3b4c4b6837c853b0a7462b43ada75e1a3a1d4c0010e1252e44b98ed282db00040b6949919090e7e9d18b6486bf4e5400080f317c10d5e1dd868e869b531434742b58176633403a82b486771e9c5cc430f9d5632ca183c0010fde0d7a12dc25b1ea10ae63e09952856b5ef405c80bb05e2009c695429d98ca167c62c4297968610345bc42958f06274a149cc6707c230f2146c40d199109f61fd8c1e847b311411e423388ee3292100c72904f907f639483f083f709fc6d041f7822e242a0d9c62d1e31069eaf582b4801f054c00741978e7208ca0c9c629061d047e31486b481db1e0478040d7897632a2053c29703f5000e2378002808b1f3c2be403f81c226e200ac24f060d003e1228e8a800300040078ebb0089003e022862b0c3a000400783ac800300040f580448003005402280010866035a00ac04500021b64368803f0c5e00543ad80a7034d00fe37d80450dc22efc96c981f073e22fc316803f0402152c7708bae81af18b479f4015802a18e431b86b1008a18bc2468534808b005400084330c6e18e431e80d7008a019c0288053032603b474c8f8f16162c4c7c3821d266e211459640ed808a0694022806500d2035c00a85c7083a00fc22b862115a501167c8811f000210cc00a80d7008a03b47598f3e808b065c33f80010866047c79f80ed0912035c00a87870f261e543c686370da21dfca7a85c702ea06cc410836700b207f496c839f008a0a720d9c0ed023e035c0cb81b30df601620d9c015063e00042198f3f0cfe341407d86d90dc24b64c138afb0c12614445183a8832f0004219811f1e7e03b424484ad01ae0054b9d8015000253d42e3819702d2282c79a8f5303ee305208fc0d7023e03b406b8015000210cc31b863d063e5eaca7a81971f1e06cc81584890f8e171c304816f02ea389c99b8d5d04425ac4b7441b3802a0004257862313c9065e00a9802823f005431c86370526047c2f88ede823f0cec2f68bb9002a2ef2076c0d7002a18e431b80ed08a20a4a076c0ed01ae00547248f8f0e82016a076c0d7002a000421986370c7218ec35880ed095a3cfc29388c1183264cc342845d08a206cc1468dfb0d8e39ec72b90250842224c22781972fca3e32076c0d70df6114414a40d7823e0d34314800f802a064c029804f0c3a000431b877f1da2003c294835709be3d8c06b85f5086a65ec58f40d7803e007400a863714362b943418ad8801f00540c9805300a2013c00084330f0e1b641fb83ed1a0a2bdc00782b911321584ac889ec801f03b40078001007640c47a980d720450d3608f800108663cfc1a684732e32152a239c0150c6e18e45598aaf0d062aaa1d6c00108663cfc00a819300a603b4027800f00a200ec1ab854b095e2bdc814901f01ae3d321abc053009e00540c98ed109be3d8c028863915662abc19d859f2b210d360268053160a00042198f3f002a064c8158f0f095e3b0454e411f8df6047a0d3c015069a229208fc1a70c52047a1a6c0150c7218dc5588e470b12392a0d3c34d0db21b443ad800108663cfc00a8357034e22921abc11f069a00042198f3f002a4b642fe8f0908e65edcadc90390a9626645dc434d823e005436c86370da218e4c9a87610d610cee00a86370c7238aa19bc4af0a29078e0839520834f005431b86391c2e0ae40f185f50bbe38ea08fc631023e14a45678631023e069cb998b770a5e147c29480150c6e18e430d92d92e42570c03c86b70935069e318851f0a5214c41ab8e5b0c364b64adc89990675047e0d386311cb61b8431b86d10c760cdc3028601092e5ccc1a683ad31d6583408f44978c620cdc30084f4866f0cdcb998b77092e0d365df84cd2e424b620d3c6310f0e1b640d386050c02181c41d94d509ea2be4b9984d10c62396c1d684cd069a31c4295946889eb18c42688336869b0eb41a6843689a314a45df43ad802a18dc31c86b1182e1c847b18be4834f18c472d85cd002a18dc31c81a715f25ccc5bb8f4b092e13343a1851f0a5e186c96c95c32de601e41b086b70759133600a86370c72) (ReplayFast.packedGroup 6 0x52aa02ec1d500ba5ccc739405d93fe4a1c31089ff250e033c2b6859325025ccc8ae8037037e11ac025829300ba0bae2b1884c837f03ac07180dd2506425cb60910680bb27fc067856d2e664574943856300b9033e067814a81a311c4235927f25021094add40cf93fe4a1c14981d5005a0094082810d022a44c48fa81bd037e441c93e82c901a213ec27784f925064a04312804b0612599c0a4915d250e3f6c03d8073019e0bb41758c7f2f2623e47944309a50e11d426a810d22ba04140168fdb0ada165430195210c5e1b1c7948dfb0b5e1ecc74740d1822a47d40de9107021a457401289ff250e034403980f52506189423a82d5829215b4bbd42c981b203ac06884ef25050a4e0a88157236e07eeb99915c83bb3f6c2fd41cf839e18b494141cf80f218740b291b702e64a1c0b5915d02e2053407b9107190e11d40e79281178e15c40ee8ead117e12b401f41cfa50e45742b18475190e00dc93b91b706ba068492481fb10ce21b443881cf10e64f0c49284ad15a256e41c48ead2e9907ee3c78b09067249e498d82af2025073e23a927710da21c447b93c3124a145463f825315a21d0c94487e30cb1068608395cf06863792081c14f020e0d2c093823f10da21c44f18d9911de2494944927f08761a44a09403f8ac600fa058c7050e41008e011852901621fb431881f30342008c01980b10f121f640e887ef0d4a14a423996690206073c30d41d18e0e1264398942f0122223cb4641cfaad207542fd85290e0e127441385ff0ba65f740bc981b005a00bcba58d4d06121ee438b841b039e2332081c1a101ee2722058c0b10a5218c40e880b10342008c356852908e61c1c07b860302061324a2681e726520594c16896882071a94336810310d605944b441d18e0e14a4239898903e6074428c895683a314a401980230d4a1c1c30d849d104e074443585d283a314a401980b10c3612740d081f308e618c4011981b1a9a07ec0e888cc83f71d3c44741d18aae1c5c2948473004602c431881a13036353445481790e0e00cc30d882703e617ecab480f703aa59a408181710836073e0e781d119ce4bf466c41d1881210740618dc51b7217e45cb41cf9aa634fc66487c903a102c601981a100461ab435786a50a5211cc383966903e616cc2dd87f30ff219cc72181cf093a209c2ff97dd10d6040cb4185d3005200b401785cd016203e4bdb811b030e0c245c881fb151e0f0446683d906e601c46808cc905922a5a0e7c1a100461ab42dd87f30b6600cc0e78fbb285e186a0e7c0330b66365c30d4057809e31da019c52900461abc0d0872f0aae03e402b89fd00ca1f5430086ad03e665cca1a829b0c62131c10480331355015e3ea89210e5e155c0d080f905fa0fec0f987070122181c300860500461ab433f852908e659a40ea862b1b1e0c544cf8e070f061e6c98787771a9a0a6c4478413098e123c1e5817917a20fdc1f181cf1be2202402b8cf718fa0b5473a4057899a015a0e7d67b125624bc4a288832426373ccb181cf05262d4a1f1cbe51cd2129467a82d51cd90c5607c89c88343008c352855c806714a438398cb1f2e1ddc2ab40238066543c2948d031c6203e438384c90eb61ccc01183e30cae06842dc831513f6347440145b9b0ba111401497d487c703e41f141a18a52543c383875b1a0638c407c80230022068401984c90b724ca4b2045b981660aa4014985d301506863fd8e410ff9008ea8785291a0638c438384c900d2008c0d0865708890686032806700d234ca019d50f0a52340c7188707099218c42dd85b90342019c01197371a6600ca0d0d50f0a5218c42dd85b90342340c7188707099203e44fd825d0cae1114014968c880b101456a4855896621524d9c5630b5526c687e837721a926be2d980c49347139cc15431d8c0a0c724d0c18b18ed267e4cf8afd01fa62924cfd3510c5a27dc3ad4999a8721f1a391c3eb271e1c8a40ccb4910322d5a3afc7d90ebd261eaa399b9131925f63e089831631121ea3385290aae1edc2ae98cb0ec61cb4bee848700521adc03a930e92f71c144089467271e155c3db87770ab9130615c8bef0f8a307225dc4c1097614ba063c0e109ae031a4bcc3e7132d0a66109829892ef2e744b9c5df1731233662a8c2b1886318462c88cd18d10fde62183f71a7d25ae00898828a6b1c2429a42bfb1be55b415f4057991631046488c310a82015a4b2cd4d0da24f3c9fb4057864e28cc02b44638e5e118ccc0472387d61c8a227c3e930f2113a4add5c3132d1c8ec3c871304f255c4bb089c700ea0974c92444fa5fe25ecaac404598262e145ef8beb179e1c8c113844f0a8201123e7c7cf1b2124c601294848f6b5194177c2ef0f69242e08a9401290a4fb2483c7d900221ffc1a7875e920703d4a3640018002365221fc001087d234e00096068e4f000439346438002190a460c0011a45118e00084628b6b00042da409980020262165c0010595022e000808a915b000466d48a580023be2451c0011b091b6e00086da91330004642451980021462449c001161d08be000822e911f000471f487f80022c323bec0010ef91de6000877885b7000416d48458002634a41ac00117e920be0008976904700046ad482180022dd23e3c0012c4d1eee0008f228f73000459540b7800202da140c00105011ed60008a9a8f33))) (q (ReplayFast.packedGroup 6 0x435400f802128f605f415490c321ea000c0fa818f2806001cad98966831f003c8858063031e4ca4879418f801e442c00f947b0356430a043d04b010e059e0d290c2810f06d44d5400f810e0694861804f21aa003c02889b10d9a054c87e8245071d021e032801f0042019c19c808721ea086c0b382af221a0d0450c416780ce0ce4010808721ea086c0078051009e26c487e824521aa054c029911b06ba412c01a816721861b341a08879221a0a8c00180e50a122fec23391213052445a095c06300d214f40f740878672021a007c065003e003c19c8a1900ca15b4095804f21aa014c88d8571223e18a475b87e300a226c451c84ff132a003c19c85750aee054c1c0802100ce3c4478a835d06860d041a2833d21ea44344b1919f043624cc34d82a3055e189c51f80030e761134a21412b809e4354029911b0ae2447c2b68051136243f4122815300ca01a409588cf0b861f8c1c94167867252a2086c107035624a2007c04f21aa014c88d8571223e15b402890fd021a04ac467800f0fc63c32095c053223644742348051009e26c44ca90d50ae2447c87e824502a60d743e193c321e618ac51c85070a1e14345178a43080228aa086c04f21aa014c88d8571223e15b40328069143d021e032801f15ad0126024947c8007021c001922081a319ac27b95e6818f1fc4bf040a986aa149a040c869110e362202ec4811e2619c4743400589de025a001c1eb000646dc002805d250e056c0fd405d800a000c8db8fdb0c5648840ae815724ee4574086805d000a18ac9108003236e055c8ae810d029a051a02ec58b0b020d42002c29306e6000c8db81fb0b32000c8db861d0242158c0028167015248843188e7300ba06fc068976d1ffa042404040a9800646dc00281670c3a18b4941847501520b548fa40a98c5a4a0c00191b7000a158c66580c70c06063a002c0a92b1e47d40958004831f6094643412b800600348db40c7800646dc7bc856d02ca045430e862d3022180c9419825178e4c0425684b303b9001605492770ac6048401b8599000646dc30e92210c6239cc02e8e61037e03440958005018e5fcc081c889071a3092054c1210c3a21a444380a9244239cc0df80c6815349dc05490970ac6187443889252f324a244368895000646dc0b280f70206063c2458a15158608fc130925d249201241a1820d2eca560431f927f050e130cc33418f800646dc0b2861d10e2249494184752fae26ca081c0a9212e3f6c31692830bf6321a054c869110e02a40c780e30205063e0da861d018e040e3169220818f01740f040a990e2249443688590b32000c8db861d250618c423a84b302ca26cc14480818ada3aa2006c11529a5000e149862d25063f6c0018c8715220c52001c61d0c5a0d2c315928702064574001800d24fe4a0c23a816b23ea073c9408081018e0fdc6d48409212e00d40d18085031e02a4883885710ba0134078930b30be244447e823f0a2a1a549ce9288881305ac07b81371c7a12fca06981f17c90fde25684b30da6425a040c47502aa47d408581391fb615bc756808109660c52040c4750b56247c513930109aa56b4cc3909701020d6e0d180a8839f1874316834b0c564a1c081915d0006003493f9283027211ec212928708ea47d430e80c72fa65dcc22d84ad220e3ab426a894e801b4a0c23a815523ea042c09c8561306615bc2d5800d08423ab448f92812ff6289c84b8a9103465eb2001d28308ea05548fa856d0ae24a040e790971522068c04284b30152214c42e900512220fdc288851524fe13542b08a650006107cc3b9288839f15c494091f5027203dcbfd9107190e3ab40e784ad095e5f4c93f41cf8ae24a042b9856d08ea05540b58047129e1354a55927f0ac2073c4f192890c824924204825324ee0d6cb7b4409808e0554320803b08ea617c03093fb121a23943f28515114e10ea1eac02908562d420e7c07d047e116c20f8cc682070f541a591f5033e053c085862d25061874093886710da401442c862b250e11d4a90856d0ae24a041fb927f095e0a2484b80f72ff6321c0e7810287ef5da4a559107190e1354bca434b869661cc8ae434b8c5a4a0c204910707ee053c083834a88130fdc31692830c3a3f6c07885fb304a425c26a95f1152245740a78107070a4a0423484b3036a1444c96812687ef61cc8ae83d58ac60dce315928686970b2484b81cf26210b260da954d301d077645f9096818f5ccc8db81dd250e15b430182c9250618c423a834b30e64a048fa810b00da21d443c8a27018e441ccc395ad0102425c54881a32f9907760ee805d244261cc09c8ead0c063844cc3434b8c5a4a0c23a8593236e15b430e8373069645721b9c56317250d2e7ed816b2dee1644184c0110c750b263168293810e48820eed733236d06be27394aa81130f545c54087810e01745a1408780ba075473981b1033206bc93c91f5212e5e740879733127e3c0c621405d83aa3f6c02e8ea5010e17ec0d79096810f075402e8e971d4a0d2c8db985925060c2404a82c9008e2d041498fd91faa386ca0581dd03ca0dcc84b8887111612cc51388f70cce02a428885150dea022404399130e3a5ce21f1d5bf005e60a21b9c24d048e492469d925c83bb01740ea81dd1d490d2e7ed8035062b17ec84b430988ea11a42379287250249fc067c4f90b06) (q (ReplayFast.packedGroup 6 0x1c4c3e08b192a6226346e689171276352462f81fb2aa2178453c8de91bb90fde4139737088a45bc31843dd854258221dcc2a10b1d0ed6b99820928a204d42cb807b2905032e39f80ca873737240c5817f23f10e5607a8834835329340d440458e660cb4008827f102e1c2429a83110d7e61eca5a804500ae56b42938d8b05e90e4e7698cbe871b14a4a33897b090e3fdc3c186df309e0f321becb8117f10a2636f86d701ea1632019c0330bb1003e007828886df003c1be4357801e0e521aac00f1c0d0d160078b2485ab003c4cd42bf801e0f72141c00f07690996007895c84bb003c253425b801e627a11ec00f1e3d08be00787b883e3003c55c41ef801e1e920f6c00f06dd07a600789c283a3003c26d41a7801e3ce209cc00f144904ae00788d48187003c371409b801e285a04cc00f142101fe00784f080e3003c5064069801e07b2033c00f135901960078a0880c7003c503405b801e281202bc00f085d014e00789fc80a3003c4a4404f801e27aa022c00f094100ce00789e68063003c9a54021801e00c200fc00f00fd006600c872f003e14a4b39802107721b6402c40218032007c29480213062508477f80451735007e00c83e70e5e1c1c40987610eb6099400f80fd063235b42089553283e1a7c9f598252be2537412d82fa803f0cb40088813009e152c027801907ce59cc019801f28420c7a019c00f0e5e1c1c3ad848d0ec20994409877700665f8402893eb0d6e133c26986512f6e1c02028c0330e5e1c1c3ad848d0ec21044c6f85c2809f18c44038019009e01445f3801f28423bfc0224051ace6301419680110f322fc42ef8dca809f003c383872f0ec21d6c132801910261ddc1f3802108220c6403b808b14522d32010d4210085007e397881307721b6434f86128033003c19680110e0e1cbc409801f00420062026cb3b2469007e007872f065a00443838813003e00863ee87990f0e281c2a786eb0311007e007872f0aae50bc383875d0ec2122c296801f1026008449093eb2a9e3d5c3c495e730b20134bcf84b90f4a3ed2010c32d0022204c01088370a4d0136007848b065a1c1c1b3836504c25f9c4ae86b7299e294c0968215006221fc375828518910086007872f0aae50bc383875d0ec2122c296801f1412008200fc00f065a004440987d50d2e381c2a58a090c250066007832d32860044383804d00461f5400c86971dfe2424504801e809b003c19699430e5e1c1c026961729720f2c11e98df057e1ba4b8982d506ca097418c895d2d0a5f9c3ad404d809a003c409872f0e0e28843758011106e1eea026c72f1eae553c490878927d6508419699431026026c769968d2d120cb438388c1001e0afcc6f86a72e2611841b384b917950116409872f0e0e14bc3c681a70a6a15b41dc88ad01320134409809927d61cbc2b68557285e010c0f5805b16ca0c7c0278c03185204e42d08044809f2ab440c404d87720a14c6f80b331660524b898c03009e14a475b804c809f62cc48d98750c62013637681f080431c1c40986131dfe50bc117869f0f1a0a1401083b901664fac460402190261a7c14181a7278212043978741285e1c1c01087db03a22302010c32d0022204c21682d5057d007e40987d523de184ca15842d045d007671a9230801f274402b8051068a0194031800f03d20134027801d180650d430680c2803b26ac031801d00424c3c028805700ca003c0f4801f106e014ca1a85cf07761a5c0998bac80430194031800f03d20134027806900e231dc02888371072015c031801d0042019ca1a85cf07761ad434b80b50e3d01c60328063001e07a4026804f0d1d01a602b8051068a018c1aa839a80a3015c03289ab00c6003c0f48355003a0134027806700d2014ca1a81ef025614ec27686b5261e0c8c1ab805113be01c41dd8f7280a301440268a5e86af003c031806906aa014ca1a81ef0a7618240bc838d166a2bd4c118a4280af0194031800f03d2007c00e804d009e015a007c393003e0074026804f001e015e0c38c76801f26ac0078393009a013c02b8c772f6e114a02bc393009a013c1ab80538726015a007c3f7072626ac029801f003a01340278c770d52003c347818703820eec0d891c287ef0e4c026804f18ee50d42fe8a748727019403181e6871f08241b3435593560d542fc8a70871b26ac0ed8a7a86ab2a4c00f8355003a061c031806503ce01340278c7713a10dce397852e86ab59cc032806300ce01a41aa8373196a65ca1b9c9ab06aa019400f813300c6079c026804f0a8a27421aac065003e26ac099806303ce00741aa89812cee0eec987893c86ab26ac116896d00c600744bd80b500ca007c4d5813300c6079c75843518e361d2a16dc2db08350d162088344818701344e889f3018629a21a5d26906ee4a3202bc04d00ad0d1627587190dc90d0638699368187030c007433d8e3a244a18ac7d52a450b963ea953c85ab1a64c7a4293974e0e1c5b5428980222844293408987a62ea41e9808907a62daa106c72d12f507ee7028d15070e35220eed23116964812035c09100d5073e078972e837f010c1f841a98636000a0d2c041120d063e17286da82fb1c146fc41678332505a043cc81024d003e4d5816702fa4434043800f221606a466890f282fb0194034806700c6021ccb98287001e442c02890fd009e) (ReplayFast.packedGroup 6 0x4344238d7110f2157c2b488f3027e11540e186610cc6230a028c14f020e011c0ba82050c5601442e380032e522aec12490a7056e0a4407289f92e8e17d42f48cc480b315fc0ba848506c618ac2e387f70ff22aecc0584270ba601621b1d1fd02af48ac0dd8b428267121480681692bba161c2e191fd046248ac20981992e6645ac0ab81330fe21fdc3e34133a2d600e4102928d283a0d8c1259787133a5342076c039090a08c49158413201a011c20e80ed254e298c0b7861d0b861f8c20a842b23fa043c32e8133251a0ce41258e4e88570544023803903762154bf990a7047e092400f80f924f110560cc95c323f903b6242823108a645ac20e92a7090a08c49158151008e00e41028413201a10540ba97db0b864aac07687f10fee093406684073016149c43681c30376001c95091fd06720f0476b4415a2d6081420a441d840a1214118922b082618a45318a6d22d6114c20ad28d283a573c4f4441381d6038c06e92a7214e4434261819286630cc41b243df88d611c4952842525450e7e72a95bc85c756fc01682e2864718b4002426b8fae1f7c2e142318c562ba20ecd7892bfa07620ffc5bf0fb2171a0ecc5710f59075e21284e90c925d3c33881ff09c214ba0d6d40f136506ae59e81ab036e48a20cacda30645028605086c30ec904960f581950c9a2e7c09297331b2504965cf8c5d23c2075c0ec87e30462300c8c585fb20e62b7c01a81ad23f62be45ad812504d61194002872b18d611d46374125849e092c1228e8d23d604948f8426b808e4d8c727813b0672248cab98c6e832b31740f58b9f04d62b7cb99819524610dc60169772832b06ec0ca906684d707ac62e82310bf609ac6c98b9e84d75cccb958c028463205c40a8ac71ed5086e7978ba4832f1a5c20b404d973201342fa8ba8809b01345d38197172e4bfc10d4197817a2e5c0cb87b704372e84c7c8b98832f01345d340bd809a2e5c2818197173a0f3c05e8ba70922086c302881f292a2d0c5cd87131742156c2a48b5d0d1a2e8c3ed93eb07f608c41f48493171508c61e78b6b0e4a09ac1cf421b973a2e7c100c5d51731065e2818b97009a0f3c05e84ad0e8618042998b9f1f7a07ac40340bd974e2eac3e084910e3a1bcc6b98351131e0bf410088ff120a252c16184dd09b20dc446b80bd08962e8433f86890d2a1c2c9c183df1746020c33d81972cb608c41f882872ce2086a026c7b1009a207a029c95525ae014a100cf2f16ca54ec1008b8a809b01345cf85e91731014e2e08b78809b01343d8841517561c2c4088b970a062e8424884ad173210d402984490bba2e742fe8b9b16861f2c2098ba30fae26648e6830382762de2029c07700fa476c029404d8e162e8438986d70daa1b3c3d88b970922140c314804d09161a8c44687fb17462e6c3df8412809b18a43168ba1173210d4256994930c61d0c6df994b0a6e036407a85dd173a17f45cd8b990c3a2d0c08c8e712b8601342ac859d0606158c8ac430396ba26a44d28f2f06060bd4a0593471605105620a8601173a17745cc4415895a1d0c2998411173d104e3408d908823214455d8fbd100d101e0758f5e8167358438880b3093e00a407c82a9296e18dc39384c9270611121c6c2a9296e24e4c6c873311450cf6835904b0382421a16ac2d517f90c3e1888275332d0c1629480231fde155a180d66914950b564628dd6827309ccb3981391ba109ce09c8dd105aa09cc6e487230812519c3db89470c350b565cc83a1045a0e8438282731b921c8c1ce8eb505aa1ccc058897b3302180ca298135013a3bda16ac41b0bca369c4bd848730ba0e32139c27302720e846e842d1b1be62ca139c1391b9237445cc94951b9a0f443198d0d1a820c9c75a8dd3101a0f3c1f5822d1966181420a8543118d04e609c83eb0e262092103c013173104e609c94951b9904e609c8dd7040e372c31f8743089e09a413984112746554c9f5877b073a3ad43588e2d28ce0ad49cc90a11b4e111c25b929884e71d0c18d830f000509a63a196690c0e26bc18a82e51f4a0b52103cdc90bb62e6209cc20704e604e465986811b9e1bbc62b82d1131e22ac13485d71b4d0b462e08d4084d31c443eb867f0e362044482894b04d20c043a28cd704fe1ce4a5784b50a5e112c5bd8db884d31c4438d8811067a36e424c84b50b961e4c134822519ae103c16841398dde101c4ac895511e24b5c4a8883133561efc1fd83050272371a203c71b2c921d246858da70e2232cc6dc830109321e4c66b43059966343c6864273880e374a103c6ef0826374c3e0879f0d1a09cc2b2895911e219141828d0d040e32ca182c3e9065a29da139cdd30f821bbc5358a6f19660c0c180830504e6107468683e9065a62344c1993e883b1a343cf87c10e36081c68788a70d8224d449b816108ea4b5ccd5884c88273724b3484099b4e17945cc44078dde1c6cc50868d0182263c4a5861f0e8d10063d087a30f3e349a1f0c6a507c10b5653e96970a6e05c431841fb86aa01ec16a418f8e0a063c1ca87608027292c0fd940d082e0e746708f7102463bcc35584070bc24e1c009898b1a0e4b748b094d9195907ee0fd8dd32a76004468c88110f06651420d86e10f6e202c7798d4f1b863814cc883270bc2263469b8def0a8208b42fe8de083f754ec3c1994500220fec3db83eb04f2))))) (q (q (q (ReplayFast.packedGroup 6 0x42c01a92a902aa15b40b58047201a4a9c0739613005a009408996f7001e1f6406e806d10f24f0c11f83a301d9037600b804b2386071cb9780f1221902de00b987323fa00ec85380350096470c9548155008e02dc0e381c9221a4a8406e80e90c5a180c04292a72ace3efc42b80e705da000c02a851281d3073c00b40dda01a119423a8323254d02de02591c3002e61cc8fe810b0076429c954856d00da21d45138c5d010b021431692a70966039c1ad403b802e05ac80680f7007661cc09b96130da638f4008895f022209eca5c87d9086e2cfa037c03b0ada005c0b5804b23863c842b791fd020a01ba01dc01701ee012c8e1900d2e5e17ec2fe910d16222d1a018c1af2545005e02591c32456054402380b72552005c01d91fd0376037430e801b282e5df40f0856d0ae2221c444888b254a289c475930b0c6206bc23e92a308e215840ce89012eca0e24853823f251a03ec01840dd802e02dc91580dd255100ee00b80b7255248ac01d80dd8c422e7a01dc04b016e18c4c2c843d1686005e05b92a92456012c8e1804701ba043cb799721251a03a430e863113c2616456e808f087a130c0c392a311ea00ec238884b002e000a074c0b7255248ac025900d13c218842fd843d18b90376915819923f902de915816f082a05bc915900d020618a495380b725465edc10491fd090a006c30e804b2386059c2b685c30fc606ec0a880471d361fc49558a3701da101a05bd00d01d2040c31492a7095e11bc01d84332456006c30e816f0096470c0a88047201a04c4bdb8209005a00ac8fe8e9b01ba06ec95583a5254a083c128824709ae02da081cb9f201a05bc9158623254e122407140eba01a03a62c2820881c707fc10440dd88fe09aca2240cd8096470cbed932b069502de886927918a249a200dc0eb00364a9a046d4ab26e64234abe96910b95006e07480e301ba023493c90a7221a145c00d408da01a03a407180dd24f2429c88697bd2e1e12f42628684810f066c8fe4055848649a2025c9ff00aa012c04390a701ce3564953408780960574099805502ca40340ad85fb0c5a443407092a680974aa406690a72e6645ac2b1815d23fa45ac08480b7251a0584099808d254a012c2359747049e092c076927924a24a8c111863f010d02360ae91fd0212015407b80b7251a058409981652ff602341ae9747047e094c4f192aa819b02dc94692a902c2057409991fd00aa059408192a50b260234c089693005a04148b595bb254e057c1cf84b125460334076974682bf00d494692a902c2658c066976901da5f4c8868849095a612a081c15d23fa00d405b928d25520584025846b02064f0c43697332b1e45aa081c15d23fa021409980b7251a01540b2824f04a65ccc07692792556040c03892a682bb003402a415b973e517465b406f80de5ca205bc055016e5ccc0998f79022a3b84037997482675ccc70c40b7816e443402a8b4302664a840e5800d23f904ce1408075265102de02a900d01e217ec72f9733214e18b4315916b254e4aa4259815b0ac602dc1cf86031ef247f2081d2a332c6330a05bc0551262661a02ad22b00aa27fc31092a880ab04ccb33815f254a04cc91580ef016e4a340ae81ad255202340f284f92ed20b04ad696932546658c95390a70206015441e41e582be4a940d692a9011a48ac09980ef016e0d74b498102835b48ac946815d02be4a9409980ef016e57748fe81ad03c2221480281e5221a566426a867483cb11fcbb9802d26b106b6aee91fd08fe04cc91581bd26b20dc4886415f93fe04ccb4992a908d648ac025813301de02dcb33810281db4a3412580ec82074aa48b58563245600dc0af940b251a48ac0af81e502062c1a076c0ed24a104ceb9985872552164c952922b01de02dc310916b255211ac915815f0ada06b2090c0252fe103be07580e301ba4a9c85396c1221902deb998452811b11d41ef95bb254d01860aa857125464aac2368035008e02dc93c808d0cca194c47488e511e61eb4114865f0cc61a2c26a926901de0182046c04725564a8c2b88155016e49e42cc842108da00d409088f3123a16b4cc28691108e038c046922a824302dc93c846d006a1eb4114865f0cc61a0c34384d524d254fc077d6b501b6443205bc46d006a03941288849108e54fc47588f30cca1a0c3d6408d82aa4a8cad1861d096e5f9200dd55f050e0234077900d19460a6c156925109ca5c3c57782c306220b849558a3b075649a495192a503ea616cada95b0802b0484946815d201a0ce4a0e8123002a4a8400d8873110a02bc9ab80d901d603a406e90a7254e49e488682a5011e0ba416e80b6802b0b0c0ae801524d20ddc122889b111202bc07480dd24f224b4886401585865a3c16f8287002a000a076d28d201a0914127825324d249e417192aa819b012c1ae97692549016680680e701b64a9c028c005221900e62428051026600e2028c0510c524a9c23b846925564a942c197da80a305d42df85c70b061fe4952846d255500e601c84531dc218accba4039a38603b40ba916b00720814242805900a248ac20980cd0b8e18743018291047e092400f927901e610f45a14291a456470c0a780472fe610f4ac3946c819b104c0768583254a15b40a78107008e0e0401c8205090a402c80690070ee21fdc3fc83252556602c12680cd083e) (ReplayFast.packedGroup 6 0xdc023900d00aa4a340d092510012071c8fe8ee1117e606c42584ad0e2a0a7c0018989267a093ca5593fb25466614663841f30ed0026007916b0096470c0a78039002a443400d856d000e00ec02a928d034249449548571254a00dc023900d18ba18b470c8ee101ee22fcc0d884b0e2a0a7c0018989267a093c00494ab27f649a41ea98cb0b6e661202ac01b001e334477040398036001c954804b2386003c8b58107029e00e402a8059047e00542d5856f123e21a4094833900ba5fe421e405d801e40342fd8ee080b3006c01c80072552012c8e1800f22d6053c01b804705d5015600d8039000e4aa402591c3001e45ac0a78037008e0bac94680072552012c8e1800f22d6053c07692a332c616ac48e891f10e621a436683832c2100e600392a90096470c007916b020e053c02f847508e211e423583df254e4a8c95592a508a60d149468039028221ec43a88d110d20154a0e878f0b4e0e4202acd9b1dc100e602591c3201a0ddc0eb92688037001c954800f22d6006c2b180072552012c8e1800f22d6041c0a7900d2a42049c669847508e211e423583df10ce4a9c95192ab254a192443984e90d9a075c934837906ee4a849468395068a10f200dc0072552012c8e1800f22d6041c0a780470ada15c49528015024e21b400d97932eca00c601892a68037012c8e1800f22d6041c0a78015024e21c4492886d11ee001c9548571254a15b4806805f0b621f8c00d922b00724a34cc2824f048a120493c926909e6017432c82d90e4d00e602f823f02e200e495582510d2a49e407e95a31b3218b49518337254d00e60b8804b2386003c8b58107029e0d1424092a711f601fc88682c9214d006e00a804b2386003c8b581072eda075400392a90096470c2b892a5087a06ec0e184f923fa4a8402a9476802b001c954800f0ac645aa003c04b2386003c8b58107029e402c80380150c3a01b4915801b007201bc02c976d03c22214443887310d225c4ba680070ada15043d78327070659ac94688b92fb60d2412692aa80df01b4007845300720054036922b0036187402591c3001e45ac0a78037008e5fcc0378629254d01be01c801500da48ac00d861d0096470c007916b029e11a423b92a5255601640f0888510e625c4ba6856d01990166036803b801e114a01cc01500da48ac00d861d0096470c007916b029e00dc023843d0376070c02c91fd254200ec49692a7000601bc0408a890a264f0c086928d121a21b42b38175000e4a8c19c84850072570492892ab04be08cc72184b3214d0206036922b0096470c0dd91fd00764a9c21e846908de4a9406792a280df090c12492691a764942036c62b002b07ac00a4017887a114c00b4059801e4034028c5fb068d00560078453002a4a9c9158623173d005600a805123fa012c8e18ecd02ad01460078e18802b003c00a8ecd08a5005676680150ada003c8b5804b238648ac01d8cd300a2016485384c30ace4a8a02cc04b2386003c8b58107029e077c09f4051802a15b402591c3001e45ac083814f007604fc439888524560144244805926f2429a02cd69f0c12389a028cabb002a15b4244800f22d6012c8e185c702e605d4915928d00761dcc19c829301de050a01dc04b30b210f200ac00f00763b3400a403bac6e114a00ad22b01de6164025843d0912470c007916b020e053c53680af2ed64a3402591c3001e45ac083935b015e507400a888510e65d341bb89ce802f0204093400f802e003c72e92a6801f003c00b804b238600ec8fe805101b203f407880f70006443485381c7006a0164954815508ea01bc26a84d7254a52ac951806d10ea21e4513886504825d9c17f904c80db003c01d91fd00a2036400b80fd000603c488680f7214e00d402c92a908ea01bc26a807709ae4a9422d802f0096470c0e38075021601b4042904d1fe20b0c11a9268810b005c02880f7214e003c01d91fd01b203f400180f1221a00d402c92a908ea01bc26a84d7254a52ac95184b100ee116c20f804b2386071c431886111ce289c14580850b363172037c04b2386071c085979510c621dcc2f978904a2090c95292ab265649a202cc01700a201dc007823080a3014400b816b2619014602892a908ea429c07384b309fe32dc01d91fd03465f2c42e89110a2213548fe81a300b101567df82ed00aa000a02cc0170096470cb098b43004a071ccc3910c80a300ec8fe80170096470c80681370da6584c4af811325d217ec88681c71c1100eec398016801f005cc3991fd001e4a8c07592a908e2012c8e181550ada005c01d861d0ac216ac037891f214e289c042403b80764a942c8801702d640341849450807747f400792a301d64aa42b0800f2546108402591c3021603ac954847102aa15b400b80dd00da15bc0ec887510f221f447588ed124a0a2c21c82290b5a12b434184d50a024aac95380ff2021003e00b800f0c56403400b800f090a05ac071400f8096470c95481550ada005c023803b214e00d4028800f0c3a18b4953847501ce3abc2d580ed123e2cbc5138003010a09248fe895324a1003e028803b214e005c6e58e5d25524a9c23a800e80a300ec85380350096470c95481550ada005c0b58047201a61cc8fe810b016e18742d1800f01fe120c00f8059047e211c439806d038e0142007c61d0096470c00b987323fa)) (q (ReplayFast.packedGroup 6 0x63aa057c0af01b64892059c97b286e617405940db815e007459480da817b0074a4a8c6d01b902be38888251652207c3bd805d003a525440883bb077e02bc2fd9851302662fc243807700ea01cc55f80dd0b86160c2fe9399088a632c17b86770a7208ec46582c50bc22932057c01d0aa50176043801d1b4e017468380af1d62017400e80871b4e59a411686010e22207c3c092e9017a62fc29482071ba102f60438da70e22207c3c0805d25d2023c057801d2cd208b42fe8825292a03744138f092e6e4c3c1f598ec815f00740438da72cd201741168711103e1e049748825292a033452780f730a2517cc0d93972e960fda02ec0871b4e1c44412801d04e60fbc00e82730316204402e92f72dee48942fd8c7718ad017600e80871b4e59a46e485db0c9a09cc0bf818b0e222094a4a8811166244e4c0391db2e0206d41cd90770bf60aa4157807f21c60c1400191ed02ca037c35d8343232a483c6948d190d260172043c4ad010e1c4c05e85f701c622fc07b80b5012602ba071c0870e26555c00e822d003a021c3899557103e038c06e85f7017a1e0425685e51b9217f478495b91fad038e2fb80870e26209405e82a1095a204456e86430dba02be61b80ae81bb18c411640bd81ba12b4a4a80bd1d610376256801d2dee5bcca28813500e6313a043c4ad003a021c0ea80dd010e0754758808703aa038c91240d580f201ec06a40e3803a5bca052c08703aa12b400e80a501bb625406dcea3166101bea4a83a10e0a01ba052c08703aa3ac404381db03aa029406788a081ab2a9c4c240cf803a55cc31840a5810e007497b96f3026a04840cc8236810f12b404380a5019e0354cbe8b3081ab00747519086819f12b4a4a956b017b07ac8ed844901790336316822c817b18b45e640b780ee01d407f80fd201d01bec3198cd017666043b1807700ea3f9a00ec01d00de004440f870532aa36c42fb8dd0815f17946e4401db2aa01bc00e80850bca025e2fb8dc8810b595c6d3401d80de00744af83e932aa503430085fd010a32bc6ba8da91b6e2d54629408580de503404280878bee32ca042c95f07d2007403785fd0c025a6438d85f71aee371c5738c56810321fc05d80f70c6101becaa8b9500de257c00880bd281a0f3c1f48b5d171609b40408bab0e3623745bc40818c0e0072037c011103e1c145d2401d80de00740408011103e1c14caa85f11b6101be00e801102fa207a00ec08100de00744af83e900222044042808703d6105c7de8a4905ca0d3c1ac889902f62cc2043c08100de65544af81a51b9617842fb8e38810b00744af83e9082e02040379955281a257c00888511f7a1044524986306b23ac2040c06f0022207c382895f07d265544088b9f010221445a180871f7a104452486cb0109021e008881f0e0a65542a38bdc8103004440f8705174a257c1f483cf281a2eac5ae8b79329a2e2a037c95f07d206fc4af8043281a004440f870503d62e7c4af83e932aa2044037860f0a66201c7de8b390a9501be5a181eb173e0204042880705f202ec03740858a66193c30689a080df07ac5cf8fbd16422eeca898a1280830c6c10d8002803b5034008881f0e0a0104359801d26be257ccaa8d61244a570c7584041803a004440f870532aa503400180411a7a17c409e4041803a004440f86cf12be0fa4caa940d056a07ac9128eb11602082a00ec087281a65544af83e90022207c36786d70e0a02145cf81eb00de01041f8949510220c6c9ef8d61317a007456d83ff179a501453185270fe20da2043d40d32aa257c1f48011103e1b3c36b8705010a2e7c0f5806f292a000c10d82b505ee047c00e8adb327a2f32037c80727be193c17b8a9e8083257ca06995507d2004440f8705010a2e7c0f583f10dae1b3ca4a80410fb2069440387fb27be14cc32784e714ae0bdca4d964700dd0216008881f0e0a1b3c4af83e932aa20ec3ea87dd03d601bc021818b275e2e7c5a1860d0d1e14cc282946c80df004440f87050d9e65544af81eb00de20ec3ea87dd00862d0c5cf8fb701030524a778a67100d01be4af83e9037e257c1f4806f03d6004440f870532aa2044308801d2462481453388af03321d5408f897e80df2d64092406d81aa1cc42c6406b8862008201cc1710071018600881fa80bf203c3e9405d82a6068202cc81308c500ee27d803a80ab1bac03540518dce0a22025c40110bd011e24c8a54807703cc411403982e66382018c07103d2200a015c3750805006e66785f91999005e5478131005655b41984015884a0f52007c2ef30a900263ec80410ffd001e53e81e6800b001400380ef2455001e00280d9201a001c88680e101b6037c95390a724f218b4004800f276a06ca007c87f0cb60a6c2c740098ea21dfc25e8892800f40342fd8005201a429c07392a709de18b49da8096800b001402591c3001e45ac083814f002a001c00b922a800f5fd4004400580121874003801b254a00140f59456800b001c954804b23861874007900d09de56b400290a70906122ccb180608037002430e900d003611f4002401b8012001c65b4009800e4aa4007804b2386403400d80390ae24a94018800900a2003c8b597fb070a021a018c0072552012c8e18571254a15b423a84710061002600d80390ada001c025803b221a4aa48e18571254a0054007916b029e) (q (ReplayFast.packedGroup 6 0xd9c0988017003252e41e586df04fe018605398df00c10066196836b06ce04c400b80191da64d54c4698df0dbe029c030c3db0745006600b801900ce18c464c87d908360c4c030406780320cb400888170a95006619683670262006403380232fc101c6063852680cf0cb41b3801902ea24b41e180170022205c2da86150c321b3c36a806509fa149c3f897088033005c318805a802f59cc00b85290155005e00b801900b707ac141401f902e4f3c07a872100d90066033883700ce006402d836f065a1f6c3c48017003e4d54a7e86e900f207bc9cf86010c1a6184808843100ea15444b54067902e0044196852700ca016e0088019171a2efa00bc32d0022005c00c87990c0a2e347134051865a205c0c498790f2a27543754045865a004429a805704222df4c404017802e0cb402883cb00ce205c022863730fa663c10b80fb04ca56e2022c017065a01441e5935500ce007c36e805b132e043c022841a80b758741d1401780ce007c196805b002e0d944b5971304ce641a00bc05b065a01441e5806730b24d5420d896d065a007c00880d7134e0bd403881312e26005a02dc81700a218dc19683cb26aa007c4b6841b0a5e616408f813d00b625aa028c27f0836019c028801f0746256ca7e4051b00e53f4033940104fe014404d4079865a04040988d6c80cf019c13f827900e601e4094817131b23d744f08110825301e4033827f00a2265c0b1816b01371a3c0604079a97a019ebec832d079601e400f881712d6016c033873330b20bd43ab93b10c6e1bac6b585d10c2e4e6440240678e664e9c66089030eb20bd202dc32d07964d54008881705be07e4983838b0fbe087431e8044803f007c1cc8997025a0cb41b2805b130a007c1cc8997025a205c3a683a880b701e440b89850ea61d34352821d2d1214c4b0b401f8252007c1cb86af1005007e094832d0022205c132809b003e1f6402d80630ebe019c293854d026604dc1b5857d30b23ecc3f5930705ea106c30789bb0956234a09bc7d9102e18e2099c0710ff5007e04d832d0022205c09b801f0a3a04ca09bc32d0022205c29181338c26019429387d50c3104a61968011102e1224094836706d605d41ab825f003e026c29181330fe21fe4293939f0796173c2a5861282670cb452d8129865a004440b816f026e04a4099809b0a963b22099c32d02de04dc099939f027f099c37e4133865a05bc09b8129091204fc0a08132827f04fcbec41418c0a171a09fc32d027a05bc09b812909121ccc13f994305ea55d4481851f0b8d04f612c825506c904de09881e8825304dc19687f106ca19543f687d502524e7c4b6841b12de064c17a4137902e0822094c32d102e3b4c9aa988d04121fc43f6836502524e7a099c6290b8904c61318a5c82530404b2e41278bf631da092c3f500090446b44988d065a2d946558bd5059d03fe17882cf16c903be13e81dc81b35ccc598400782e2001a060c0c118a6315c2fb8b428183315c0608c5d0bda2d0a065c72f12f5030662b80c118d2180406540c18182315c065cc5b0bc22d0a060c5fd019603042ff8c548197319c62b85f91685030662c87cb18ae150441487112cd2319414e87a10196318c06099af18be26344c587b7122e24ec96e856b2a0663143f382531686318c0918013033e30f46168c23100233cc62640cbacd23194a3387b718be243c1068c6081574c0c0778dd4801362cc8ed980703ce01fc00494510156032c07f91db1fee52540438abf1ad236c2065c0ab0012079c07f91db300e62cc35e87630d4214fca4a86b6815751440f391db300e01fc00398b31ec2006c00180f101fe03640658111049e3b841fc8ca7050e387c05584b30f7904460da90c28197000c1ae90b1209641740ac8037049e07ac3158ee121660fe46538475050e42a416688b68037006c0d1819f20b9006e89c81b520ed00260f391db300e01fc0f580070012514431581eb10a2006c3ea80ff23b6292440187b30c02008cb1687350222181406586712935044601784451515032e0f58a490f66200c42886070faa03fc8ed8601004658b439a867d0cf2132c5df401ba83e18040c58110801351448ed980700fe3b84c59800723b607acc0381e700fe03c4bf7812507e60fe413c80a3100660b401181270eaa00243ff87d72c5a1c3c15d866f0196106c00d40cb87e60fe413c80f11d7e032c17a8ca70c361b742e9412783d60fe407f8023305a200c07891db0ef61eccb168129024e3afc9938ca7109e2efc44e85d282531c545a6412796e2106c70f8bcd0af636da00dc2cf0056006a092c7b10ffe200c3eb87b132f65254b164121b26e591c12d411f8d9e1fa2088c3f307a63892023c047088104360c585ff304903be98180ee8217354470e8c671bc61c6c97e4109856230447094107809a2e52082d45b173d005e976801681cb204c1b9404988ee0122055c0e5059a22c405540f381d203ca081d56b2faa1c446bd40f3a30206d40cf90b33036483203bd4670f0202bc388949525d220ccba580db00ee1112076cbcd1b4d039e23a89228047039c01180ed01df38345cc40ed81ce0e846ea40eb877631da074c5631cfd039e01183a12605038e823906703824202034c0690d2d037619e828f000502f6c27848680ef1c4440880770a4a4c3c01480bd0121036e0c598ed093a) (ReplayFast.packedGroup 6 0x12c1e883cf015202948b240a9802600043008dc9178604e45c78bd317be06042a4849506521f141d940a5802600747784097810a021e5ee804d1b4d01de00e800107423b6c18a406f80a200bc00980010c0220443188ca10c0a181c5a180c5008a1cbc1d08aa300de063c0b484a91ce239bc6da406f8002031400986010b8612343238045808a2f742ee8bba80a301440c8863080a33e7ca4a96690e2200bc0098001003a01440378605029101be0098fe528ce1dec3888001102261543da8e9080a30e7431486050aba05dc0a586290c0a149427f802d063a1114c758ef1294a123c8b2810917862f4c3e78bda805f004c00e8b43019e4bdc09a80252fe231da009c0010c02004c397897b005d004e0008601010e37b4000860100a2021c00984d080a30004300808700261c8c0d486052aa6113cb7981291c660e747b0401380020074134400180ee02949c7809700de0074a4a80a900022dac5d083f107d62d740098051174900062f080008153000403785e1174d02960008409014a17845ca40a580021774204409780de292a043c5e100b902160748b4f258101beb34808500de2e52042c06f17321774000406facd200042e4802f810e0212009c811271e121c059855c800300bc052801300022e740379955271e02bc1f7402f802600bc000949523b6025c6d5871102062d3204bc097173902960008dc92cd2004c0548b9d014a36aa054c8bb1685004e0008dc90e46062ca06802f292a02a49c78013173a1574714897b0552632c3b197dd005a04d420c8d11028a0f24091913681530004037402f800202a43918013173a14a401740a9800202a40178001173902a6316801d00025254b34938f0a520fbc0578bfd16d62fcc5fb8b6100a22fe2009c01d000202a46e48ded002601be5ce802f810e36aa009c001271e0fbc009837c800302e408f80bd005e52542fe806f0176036c5ca8001019e3ac2000d495017a17f405d83a132f61dec2ff83d10e0a02dc00e83ef23b6601c8078d6d05a21ccc058875b000213cc35b8aff0665036e03783a1003a021c079863123b65c0422480da81e7021c037801d327a3c1cb6a80db9de2398a05dc3d1017a00bca4a99490c5a01bc00e80bb172a3d9c75840bb80de1c1400e80871ade2d0c1f7801f017612dc82581c5037a42a41dd90768177445c0e281bd255a0eec90340b98172047a03ec07d00ea14da05cc02f017a036c00e80f3026602e4a2880cf0bfe36fa05cc05d0246030475895d30176625405c80931b6a01cc2fe8118826700bc09940f3a92a00bc05e801d23b65bdc22480f3026717fc0838ba481eb3bc48b240f3803a0174004817301e5036e017801d01b502f6017801d017a036e5b580871a1102f601787130bfe20941f583cf2aae030405e87c107e2021c6ba850b1b4902f65d380871b6500be017807780ba2e62017d38f003a1c4424e8c372de617fca7185fd2cd2525407a80bd0252036cc9b98eb0776060c456862d005e01dc1108b6b16861a3c020814719961ce4a7f812d82123dea06dc0f50e22127461b85fd2cd2525406d8129b17e604cc0d81259e1218c207ac711093a30dc9c783cf0bfa59a400e949510222ca4ba580db0552229438b812501ea2dac0098d1681eb030409480131c0636046ef863301e904a65c58b9b067e1dbc07a4125905614a4c7e40778e2259a424e8077186e18b48ed981b1fed047e5d58087060236da05ed97b0f020e84c9c80bd25d1044e098896a822301345de4103afaa300408140f58f9615043d7949081af130c52040c7818e4afc2b3917e818f158c06340d387ae0492063c56122f102a600e882c814f0cbcc40821106ca09644b5409ba75e05da048c6b52c8e08ba03dc58f15b9009ebea956b004e53b40484079a8a201cc09a8025016a59a468396f3261e55c4ab9881125ee18c4a33938f097a14a428b877b17160f3c1dc807901a62d9403d8b431072300a03dcb6b065207f416a4079a92a5144c80807b026a00b4222811310222c7408489a3076a4b0c96892cb0ac22f62033c0110151018e3a194a280c3103c26f405b851a339a02ac07b2b1a256a028cd9d1abe24da022cbb3009a2fda00cc73f00a9005e00c8045002e18c464c40198032084c022832d002e1d8c008881700a20d9c4f897e080a305bc2a585c2808b005c00c832d0ec6205c02287ed0ff20e3a022c01700321a8419683cb008a624c02d832d0022205c3ec875f0c7a014447a405b802e00643509355065a0f2c31880110936016a022c01700321a844b6935480330064022832d002e205c03083cb0dbe11741ed80a7060e0d92030c019008a018400b80112f6e18c4b908a4900b501861968011102e1f6429380630852108a022c06100325edc0224061808a00641968131002e004440b83c7079610a4104807106ca029cb278585106e1f82022c017065a18c44038b9f008a52e41e58b63050a5a32022c017100e18c45cf832d02622784425896a80330cb41b38131002e004400c872f3286018403383a32b1a637c4488709008a1d6c98e86b680cf0cb400c99430e5e0d9c098801700ce0c6415f87092d39019e00c872f065a650c030813106ce019c9aa8011081a173c00b83db06d60c5cc3c821c80cf35b41e194212b0d0186196836b06ce04c400b94b900c20f2a00cc32d06d6)))) (q (q (ReplayFast.packedGroup 6 0x5b2058cdd1016217e45d240bb817604ec05e40c5865a0d9205fcc75228d02bea3992ae807700ec1af40a18d1e577407740979ad2604c61d405f818e1a5c040403d807a2e6a025c04b1b9602842fc804b012d011637886ef015d00f60628b8b01722eac01e8b65008a2c5c5ae404580be2e7401e8b65171602e40628bab0f9629844c592dd0fa22dac39484050142011431986350ed21dd43b78ba117464efc1e78af10432379c0bc867f04ba2e9c1c087aa8143012c5cf404580be2e7401e8b65171602e40628bab0f9629844c592dd0fa22dac41f898d1276245c20280450ece0ec4a1186f102f22e845d285ff148a2e640508ba6808b02e440d803d16ca2e2c0628bab0f9629844c68b990a82011202fc973017100f605c803d12ed011602f8b78807b031401e8b9f017e044c02240bf817200f45cf8815017e014439f84a30bb2042a01ec03d0bfe02fe5d280c5175602e45c58b97020e51844c5883f2c622dac05f8b5d33122e6205fd461131e251445a8ba3146a659405f403d807a03141f8411381721bec085c5ef172903160628b9f017218044bb40c59f1202e205fd8f71741028637b86f126d6167c33f8af11816227c5e492e917621e244c38c08808b2eac0508b8b16f209c45ae403d80a2011405f803c808b1c241438b8b017e2d9413787e30e86101405c8b7917561f349d687291532263c4c988ab008a40bc1138ba2817f07cc39980510e120c446a686d100523fd432a93152eee662a05bc60100dd024e09d8387237d00ae41b802a80870eb4077402b816e010c30380930fb61f543ee802b0e7a09fc060860102160bcc17b822530b251b403c8075018a0a647058dc10cd237b2015c113070202dc02186070fb61f749d7947701821a3c3009807047600ac05f8b790bce3512089c0b70086181c3ea87dd02264ebca3b80c10d1e3b2c0844113816e010c30387d50fba1cf413f93af0182042c17b982528da561c94991bf0386489a085c0430c0209fc39e86070fb651bc17d825727b208e2084d293221607348df40b78086181c3ee878b2a9202cc06080b581de55a453940438096317402587d5106e010c3ed804b1bee351c04987dd0f16650c1e294f719ba4fa48d640b3821251dc1e6404380862e7a049c0930fba376c05986011bb2179c5cd409381261f742f98b9a81271f74059405d810203cc00240298e661c2413a8d4d0c860c3a012c01b166203dc05a809300523864ab582af0196174c08580250bda02143158a84804b006c598956b1c320abc07b80b50052024c06585d302160094a698e0d2f7a369c2f88a85016e18b47e1805d095e481a085c781088e63a4b07410984fe52ea032c417032e0f9c032400180023d22082c0010215022600080888207000468d40f580022bb2079c00107b103b60008cb081d300047a240df80023cf206dc0010bc5034e0008ca6819f000438040cb80022efa063c00107e902fe0008d50817b00045c340bb80022fb205cc001175102de0008c88816700046f140b180023852057c001181d02ae00080aa815300041f940a5a222038495840a180020f5a04bc0011bf9021e04280ec810300041fc4079b0b2609431840778bfa01be000966080cf0f3c55a8b1108a5018683581c720ed01760cf8d8f00b744b40e390c280b3044c15b40518002034a025c0010f0900be050806720ad0076030805a800300bc00e800116d6344c2f68d0c808b0ff4195826f1086232416b937b06f60dfc06f824f061500be0178001008a52541d083390f6220443cb8001009607ac3d89467018201440ed914702460172028c0011459012e00087b128ce3b7a022c339045a2e9a017c001008a00bc5cf404580a200bc0228059173a0114025802f0fc60004305831f17322e6c3e2854106720e747788b791fda3fa44b089150b7901663f18001017e16943058dc880a300bc100404b805e2d0a022c6f90fc60ce4000822d018200045cc80bf01922de2017c7e3067200041164013a53a158c8b3400180260004a4a801d16d600bc42880450e224e3cb7b86070c0a18b4b8091db300e3fdc08183dd05520abc80786bb0d9204b2022c02f0c5600bc00e96f700022144a4a80130c025c048ed8449008a03d409c4045805e0004c0391db003a21440098b432dee2daca4a860110221814303862d17360114382872f07a22a8c8078b8b079e0fbc1fd82fd105e0c44194848f16ca09dc13788d911b622ac42082d3112e2f12022c449012d00be028804b00b2004c000860110221814303802f0d9e1c4c04080c5008900be009804b0002181c0288059010e2d0c302806f005e5ef4a4a88112aae01dc42280b510721cd4014802518061ac40848447316e031a03bc0fb02490166000870500b1012e0288013000200745b594952cd24e3c02583cf00f2181c3028b430152032c302807706a618c203bc62909860212028d49500021804028806f0e22519c9c7877b27325354c7586dd107501be00980010c02187403b86050c0e04149cc80c5095601bc0224077803a5bcca4a80130002180430e86310c0e0414ca493990956025c037c7050e5e22b41e8405180a200bc0098001003a2daca4a881100de652431486050c0e2d0c03b804b012e1c141e88aa30f6a0f3c05480a52cce39c42b38db4814b004c000801d16d618143038b43292a) (q (ReplayFast.packedGroup 6 0xeec0e140198042033401086290c5a01d40698019130a200c097839702562b744f040198c52063403a862d0042034c0878023091602ec1e0811f013604fc20d806b0312072400c852103e2069c1aa80d50c960312035c13f021e02740c680770bfe173c9db80bd0d2e03143eb84611c460854328806a813718b401080d30136246205dc9db0041026e1e182ca80eb18b4229862d000a2ad405d8adc804318b401084530c5a616403a80c080430304c2c862d004201d6b99868e804302dc0c6807730b218a431680d915ba2084c5f808f2fee12f407d811b0a2e149436f817b0c360394074818301d6200c0688431004201d404d812a81d70304665868e81d3022415f80ec81cb0304347800d058d03663168eb081a7114c066d4d507762762064d7b70c6102ee29589e11f960034c0940b3800a005c07940b181d60282053ccfb0009024e02c805101be005a03ac261040501866d189f1025100a6030904a801f050c13a8029026e064c0cd800f0162105c0b7800c80db0364093922480cf1804025405980ce022201dc6d500760162033c00d00b9018e2c480ca80b34f3c0bf405782360634293404584f2050c0c3401f87760ef41f38143001a09e440b801f0bf6015c36e804500da6134a3b8075035206bc0bb8112808b04dc0d2816303520db2006c11f0126019c022800d001205ac066822d073a040c03b806304f2205c20d82e71ec2016415684c70065024e006804502060e74033800902d608b404980772ad204240604063801a019c022800902ca05ac0f5839d02060304066809300c63802049c8170bf63d82031c045073a040c060827900c6050c0c9817f01ca106c04f4063808a0e7408180c104f2047c03180d30211019e022839d020600340608817045a01dc0338093116617ecb7989748127030422c85fb1d11019e97b93af1d25018e002807708a63b8406680f7117e5ee438a803302b2323a019d3c7104e186a009c739102e1c5408c803303da3b8a006c063016e205c0338b65001a1b84000400d80c60114081839d0182042c2fe8013275e46fc049910b11660c0c0064093a8da3c2403c401380c60114081839d016e042c2fe806716ca030402791f9079e004c91381bd0376442c22b91be8027040c1ce80c116d618b4ab48193237e02ec09281c1183a2e240498bee801b1874315862d253a4a6c23a800d23f2071cbbd91bf25ee459a006d29d001a3c948df91670026078a04fd10b252604240e581c523f200349134067808a0b0c08185a908360e4a031c045073a040c5cf8b6b03d6489c5bc8ba700c6019608f8baa80c7030431080c880b7067c02d4059801205ac03980252b720eec770405784f2205c0ba815d01650156bdb8996808b0f9c0228055165e62cc0b5899680ab0f9c002827926aa0114c0381eb23b60fec19688910c5a012408f8133156e363c7f08fb103720444000c5ff000101260a181be808b03041f38017000a047c13c935507f60cb444894b90672205c1d382870836029c02a82fd061a24b49ae82e712d60a9c4258057013a32ec4f08197021e045402283e517561efc4cb80bf013e0d4446f8e652fc200dc437804880ab09e41f39355002e047c20d83fb065a2244a5c881700aa018c2fd82ed039a01640db821709f205ccbf0867b0fc20e3a031d4b900aa4ebc06083e7002e001408f889104f24d54031812d0fc22ed403280670561018ea5c8055275e0f9c00b800304f24d5408f841b01820cb44488739264e04f40318173176a1d147078629063d018e1f3801706ba000c0608005023e09e49aa83fb065a2244a5c8339102e0e9c14382830c6201ec15e8fe113c20cf40db97ed07ca17fc0f8851b09ce2ed44709399029a110c12886b90a11015613c83e726aa005c08f841b01820cb444894b90022205c2be854b087e07340749651264e015403141cd8bf661644f08631100e2e7a074c07701d106de7f089e1022103a609680e917690446026804502222edc4be8bc0815b32ec056833c815357741a640399f3a02a2005c023001600e20d8c1b1036e3b62054d0e92335022605480890009072630b80770c35070e2fe803c83833bcc52341039d6a040c2fc8ef0816308ac0584029805202c206bc74301ad01f63a1807c837f403c05840e581ca02c200bc0170161008e01180b0803f007c058406d80da02c206ac74301a900e63a18038836b64e405841958e860652020c743008106ce3a198b4835f665c05841ad860a02c20d4c3e10161069618780b083431d0c6df419b92ca02c2077c74301dd06663a184508327353405841919c6202c20c7c8d30161061e2da80b08117022c05841818d4202c20bfc6bd016105f69fa80b082ef1df405841758ef202c20b9c7432a5905c63a198a882df1954058416d8eda02c20b4c7431ac5059e3f580b082c70ebc058416192ae02c20afd8e50161057636880b082b71a7c05841598e86571a0abc6370161054eb2780b082a31d0caf4414fa03a02c20a5c9210161052634e80b0828f1ccc05841458e5a02c20a1c7090161050638380b082731c0c0584137862202c209ac529016104ce3a186ba825b1d0c35841298ec602c2092c79d0f51048e4eb8a84823f02dc0254119ad12530419a822e8227591c10f40f981f20e3205ec7f50179042e4bb80b881df242c9d740bd8fde) (ReplayFast.packedGroup 6 0x5edc0014005800a001ec398002800b0014025862b00ee000c9d780c10092187400380f7303622fc38a81e726520534004811f1eba003401987e3052a023400a83c5013e6144a2f89cd001600748b980370035002e0018007009603dc994862b3036002400682951eba012408f8015078a614400283cf00ee25e4c1681e703aa06340bc8d8700161efc08285f91b76291c6eb401b86ba4acc95880a5015e039a00ac8bf30361c5403b8033097e03dc9948009001a063416d80388013023c04498ed013203b411e40078006012400d804b23b63b84002862b000601dc024811f000e06cc155802d008e0134043400780063b841dd8e1f023e002400280c1009235a400380cf1d7e0072003c003077e0eec08f9807000a030400393292b0e1fbc03496471afe0072004cee1000a000c0248009002a006e0c580510156174466f40159dc2000c060811f0776387c6d782f10039002615181b2800b012c3158003031a012408680792d0203c42fd80952eee17fc27d827f2be24ca477091db273206241dd811d000a06cc067809700be19bc179400599be110404340038096030403b80490c3a010c315956923b6000c54a8cbd11f6386400d802512861e441b480a28007030402191db300e01dcab4862b0c3a02d41ae8fc3005246547bb920d21c6055423a80031c32006c01280f709e6005422f845b063a4ca439b8417114a009c1db836900b9000e070816b1b1e62cc0049077000600d40dc8083096600141b091ed04920112014c0c100b6068c6c78028804b03040128fdf003612b42fd805b232a44e49069209007e438a026c4d3008f1114220804706820722016c02d024202aa01cc62b07860eec047803919a2606c45f82b31006265c1f180328093012c31680c100960064021404595825e12021c8bd00d9010603f814303024bcc024403d8fde03e4094403981ee4b4a010c1b10071000605c800112ed004e40b800e8003010c020803d00420f3c7c48b9f009e06140008023015606d4bea80128087010401e8f89008a2e7a010c041009a0194414861900ca01345cf80430dfe010401e800100a600841f6898d1316245c41f85eb103a17bc3cd876b0f3a2f4c02a816d177901560b381490fae112c2bc87fa80a701345cf8043050e010400085eb0bde369c0a0898902c1013600080230086010403282b907da262c41f95891731010e0218b5d008200f4022c00100460032021c041007a01944148001008a2d72020c97300862e72010c0650f9a2de2000c0b9023e2eac02987cb0002013402083cf00410136060804d022e2de414b93f28083013401e94c128f20102000c0530f9600841e7800080430cec523400180a603045bc813b07f666ac4c88881131a245c010804d007a042c5cc85ff009e15045cb800102f24ebc0e991d480a72e6c026c06f008702e42fe80219f122e7a009c0c1000218c4021803d001a205c00980b72bba000c02685ff0b9e06149e880a101620f040498059002204c40388020809b00043188043007a00340098003309e030405b861b009a1e2c029815f0195014e02c80010c62010c01e800d2bba004c00180b700a602c409897e10041014eab0810f033101369cc80010c62010c01e881700b2004434b863d0aa9010e2fe85850afe062c34b805880270bf4009803d000218c40bf80c1001a205c04980a10bf600c60c880aa8027000431880b700b2004c1c08021898200f45d380b917561e7452383cf00a9004e05b84c10b322e9c05c8bab335e1e74a7c40018042008c055801900d6004c01880210c52200c33f800104f213fc28b8043022a5ccc0488717009a0f3c1f38b6b189602e2026c2fd1fc2035c0428b988087006408f862d0062008431488030cfe0304c2c84ff137e2e5c05c8bab27664e2c27a40318032008406098590c5218b4018852b0a4a0afca43933132b202fc2b18b988063006403598590026000417e804d008600c40d0404d95ba096403e86c501fe17fca6a404383e2041a000c019004218a408f84ff0002200c33f80b91756014c27a400180ba00041cc83970255008600c806b014e047c00698bf002618a401085fd09822e6c5cc8b5d01722eac5d387a7148e167c14790b280430064009806b001a029c08f80010a2e0164c5f80c105fa6164316861b16ba10fc06e868f00420012000c001020d004e0018043003201ac3148075002600c62ff84ed09c6018a009c01900d609e4143810100461f8c1d3818d01826164314862d0c3a01340098021000a054418682e700f6026ccac80ad10ae216c98588e307ca0ce4018814d0342067425d8321246d00c64a0803081370454a0080910341004e080801900d60304c2c86290c5a1a3c0a88115280203bc00981a080eb008c0b481d11005010e0c68043021e5ccc04e80752b6e026c0ab800281370064035800d01826164316868f000600841e081710262016203ac01900d6003427f85fd0c02130405380f506a22eaa021d8590c5a01d404d85fd0086030204dc01900d6003404d8003020201741d38b37032901d600c806b001a0f0403a809b000604040ca8058813704d40654075803201ac010800d30b218a431684ff0bfa180426080750136029e09a80aa813703d41a880a680eb130400680c1002e07dc07a8351017e65642b18be280d7070c0c54021a9aa))) (q (ReplayFast.packedGroup 4 0x2e002800a801f003c20b800f0006007408793e705963f2cb99818b011206340608019000a022c2e78611004a038c0a1801f005d007600780890022000c0c58019000a022c2e7801d0c2206ac82b80c70542015c0a1801f8fb2061a00ec417001f000c0c68005001e00b40028003001e0eec059400f80660164001803500425774a00948700e60a540078bad2982604a007c019018200cc02c8003006a0084aee94871006045404e8cf1031a00141df8081031e007c0078175100e36f400e8d13092e372a010c0c1000600140108081003e1a3a010c003031a03045d681ab0bf6008201ac0332de6000a019c003000a005c1df832d0022006404580330ebe001400c81870282048a019c019000a000c0c6861702b6036a012c611018e102a00cc003004a00640644025800a008c012402d801e106a012c02500060034016958730263ac2016ceb1004a003401489970006037c1df800530a2574cc09817d00e60304a008a23003a48c2014c39d020602040798d82804b02240088003000a063420b86110316006403b81ab20ae173c2e880c70012015c4528025028a1f82013c0050046012a012c0050079006e0028022802b368c18c400b816e022a002c04b00920304001818d023e0014318800b08a63ac42fd80a88017012c02480050c62) (q (ReplayFast.packedGroup 3 0x740da80aa803b00140a38009001a205c9ec821d0272054c4a6852f00760bea00cc00503d6008c005800700060024006981b0032020407981031e1500668ed980703d6001400c81ad01550066003800b00120cb41b48011003200140f580b7124e060409c821502a6053c3f080c30c35006603b81ea801700140f5980700465372004c0090006019c0c54009801600140118008801707ac00740098016002405b81ea8013000c00580050012043c00c809d1b1e00c200cc00b02d6022400293b529ce37cc9af804100a10026005800303d6601c8ed818b31da04342fe862d29ba002402680aa8017001400580190115) (ReplayFast.packedGroup 2 0x80030012001c00296f3004e00340144005800e003c004802b000e000c00280170776052a003c0090006001c1dd800b00220174c39899680230024003800503d602dc009841a800f07ac0048003000e002c00d800d00ba265c1df8927000a0cb40308369003203f400a80113036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36330 : (runProg 6 (evenMask 217) (s36330,get4 s36330 0) p36330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36330 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3102,Z6550,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4254 u91 91),Z7365,(R u65 Z851 65)⟩,⟨Z1566,(R Z4884 u78 78),Z1566,Z1566⟩,⟨(R u111 Z2430 111),(R (R Z5638 u32 32) u96 96),(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨Z175,Z3465,Z6784,Z175⟩,⟨(R u117 Z1065 117),(R (R Z4450 u32 32) u96 96),(R (R Z7672 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R (R Z5015 u79 79) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,(R Z5773 u106 106),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z379 68),Z3682,Z6976,(R u68 Z379 68)⟩,⟨Z1186,Z4630,Z1186,Z1186⟩,⟨Z2032,(R (R (R Z5314 u32 32) u91 91) u96 96),Z2032,Z2032⟩,⟨(R u53 Z2763 53),Z6050,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z615,Z3876,(R (R Z7166 u64 64) u128 128),Z615⟩,⟨Z1394,(R (R Z4805 u78 78) u91 91),Z1394,Z1394⟩,⟨Z2219,(R (R Z5517 u32 32) u96 96),Z2219,Z2219⟩,⟨(R u121 Z2933 121),Z6310,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3206 u128 128),Z6634,(R u65 Z26 65)⟩,⟨Z915,(R Z4314 u91 91),(R (R Z7433 u64 64) u128 128),Z915⟩,⟨(R u1 Z1663 1),(R Z4904 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2467 46),Z5657,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z228,Z3506,Z6837,Z228⟩,⟨Z1110,(R Z4476 u106 106),(R (R Z7740 u64 64) u128 128),Z1110⟩,⟨(R u117 Z1909 117),(R Z5049 u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2699,Z5804,Z2699,Z2699⟩⟩,⟨⟨Z440,Z3727,(R (R Z7036 u64 64) u128 128),Z440⟩,⟨(R Z1233 u96 96),Z4690,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2065,Z5356,Z2065,Z2065⟩,⟨(R u53 Z2817 53),Z6118,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z660,(R (R Z3990 u78 78) u91 91),Z7195,Z660⟩,⟨(R Z1444 u91 91),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2248,Z5583,Z2248,Z2248⟩,⟨(R u57 Z2949 57),Z6382,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3337,Z6716,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R Z4354 u91 91),(R (R Z7488 u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),(R Z4944 u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,Z5689,Z2576,Z2576⟩⟩,⟨⟨Z295,Z3570,Z6892,Z295⟩,⟨Z1128,Z4520,(R (R Z7811 u64 64) u128 128),Z1128⟩,⟨Z1962,Z5163,Z1962,Z1962⟩,⟨(R u53 Z2726 53),Z5856,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z517,Z3786,Z7073,Z517⟩,⟨Z1300,(R (R Z4737 u78 78) u79 79),Z1300,Z1300⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2857,Z6182,Z2857,Z2857⟩⟩,⟨⟨Z710,(R Z4032 u78 78),Z7248,Z710⟩,⟨Z1485,(R Z4848 u78 78),Z1485,Z1485⟩,⟨(R Z2291 u106 106),(R (R Z5604 u32 32) u96 96),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z6446 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3384,Z6749,(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),(R (R Z4421 u32 32) u96 96),Z7582,(R u68 Z1012 68)⟩,⟨Z1816,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1816,Z1816⟩,⟨Z2621,Z5727,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z341 4),Z3602,Z6927,(R u4 Z341 4)⟩,⟨Z1161,(R Z4578 u106 106),Z1161,Z1161⟩,⟨Z2004,(R (R Z5243 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u117 Z2747 117),Z5978,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3835,Z7119,(R u4 Z566 4)⟩,⟨Z1331,(R Z4760 u78 78),Z1331,Z1331⟩,⟨(R u46 Z2147 46),(R (R Z5471 u91 91) u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z2909 u128 128),Z6246,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z780,Z4166,Z7298,Z780⟩,⟨Z1519,(R (R Z4866 u78 78) u106 106),Z1519,Z1519⟩,⟨(R u46 Z2355 46),(R (R Z5622 u32 32) u96 96),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R Z3050 u91 91),Z6498,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3110 53) 57),(R (R Z6566 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z885,Z4270,(R (R Z7382 u64 64) u128 128),Z885⟩,⟨Z1570,(R Z4889 u78 78),Z1570,Z1570⟩,⟨(R u111 Z2438 111),(R (R Z5642 u32 32) u96 96),(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u1 Z182 1),Z3471,Z6795,(R u1 Z182 1)⟩,⟨Z1077,(R (R Z4457 u32 32) u96 96),(R (R Z7687 u64 64) u128 128),Z1077⟩,⟨(R u68 Z1862 68),(R (R Z5019 u79 79) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,(R Z5778 u106 106),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z3689,Z6983,(R u1 Z392 1)⟩,⟨(R Z1207 u32 32),Z4644,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2040,(R (R Z5340 u32 32) u96 96),Z2040,Z2040⟩,⟨(R u117 Z2783 117),Z6077,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3881,Z7177,(R (R Z647 u78 78) u79 79)⟩,⟨Z1403,(R (R Z4812 u78 78) u91 91),Z1403,Z1403⟩,⟨Z2224,Z5521,Z2224,Z2224⟩,⟨(R u121 Z2937 121),Z6322,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3211,Z6654,(R u65 Z30 65)⟩,⟨Z938,(R Z4322 u91 91),Z7444,Z938⟩,⟨(R u65 Z1694 65),(R Z4923 u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2485 111),(R Z5665 u106 106),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨Z250,Z3539,(R (R Z6855 u64 64) u128 128),Z250⟩,⟨Z1116,Z4490,(R (R Z7762 u64 64) u128 128),Z1116⟩,⟨(R u117 Z1917 117),(R (R Z5075 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2706,Z5817,Z2706,Z2706⟩⟩,⟨⟨Z464,Z3737,Z7044,Z464⟩,⟨(R u57 Z1242 57),Z4700,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2070,(R Z5378 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2821 53),Z6127,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z664,(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7214 u64 64) u128 128),Z664⟩,⟨Z1448,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1448,Z1448⟩,⟨Z2258,(R (R Z5589 u32 32) u96 96),Z2258,Z2258⟩,⟨(R u57 Z2953 57),Z6402,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3352,Z6725,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R Z4366 u91 91),(R (R Z7511 u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),(R (R Z4959 u79 79) u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2598,Z5695,Z2598,Z2598⟩⟩,⟨⟨Z310,Z3579,Z6905,Z310⟩,⟨Z1134,Z4552,(R (R Z7826 u64 64) u128 128),Z1134⟩,⟨(R Z1971 u110 110),(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2732 53),Z5861,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3794,Z7083,(R (R Z544 u79 79) u91 91)⟩,⟨Z1310,(R (R (R Z4741 u78 78) u79 79) u106 106),Z1310,Z1310⟩,⟨(R u57 Z2095 57),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2881 u64 64),Z6198,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z717,(R Z4044 u78 78),Z7263,Z717⟩,⟨Z1497,(R Z4853 u78 78),Z1497,Z1497⟩,⟨Z2295,(R (R (R Z5609 u32 32) u96 96) u106 106),Z2295,Z2295⟩,⟨(R u57 Z3010 57),Z6458,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3413,Z6758,(R u68 Z163 68)⟩,⟨Z1023,(R (R Z4428 u32 32) u96 96),(R (R Z7596 u64 64) u128 128),Z1023⟩,⟨(R u4 Z1825 4),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,(R Z5753 u106 106),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z351 4),Z3632,Z6936,(R u4 Z351 4)⟩,⟨Z1165,(R Z4584 u106 106),Z1165,Z1165⟩,⟨Z2009,Z5247,Z2009,Z2009⟩,⟨(R u117 Z2751 117),Z5994,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3841,Z7128,(R u68 Z581 68)⟩,⟨Z1338,(R Z4785 u78 78),Z1338,Z1338⟩,⟨(R u46 Z2155 46),(R Z5479 u91 91),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u57 Z2916 57),Z6258,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4196 u91 91),(R (R Z7306 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1533,(R Z4871 u78 78),Z1533,Z1533⟩,⟨(R u46 Z2359 46),(R (R Z5626 u32 32) u96 96),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3074 u64 64),Z6513,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u117 Z3136 117) 121),Z6581,(R u1 Z17 1)⟩,⟨Z895,Z4290,Z7403,Z895⟩,⟨Z1594,(R Z4894 u78 78),Z1594,Z1594⟩,⟨(R u111 Z2448 111),(R (R Z5646 u32 32) u96 96),(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3489,Z6820,(R u65 Z207 65)⟩,⟨Z1093,(R (R Z4463 u32 32) u96 96),Z7703,Z1093⟩,⟨(R u53 Z1874 53),(R Z5031 u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,(R Z5783 u106 106),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z421 65),Z3696,(R (R Z7008 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1212,Z4674,Z1212,Z1212⟩,⟨Z2052,(R (R Z5344 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u117 Z2787 117),(R (R Z6097 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3885,Z7183,(R Z651 u79 79)⟩,⟨Z1418,(R Z4818 u78 78),Z1418,Z1418⟩,⟨(R u111 Z2232 111),Z5535,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2941 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3235 u47 47) u64 64),Z6682,(R u65 Z34 65)⟩,⟨Z950,(R (R Z4330 u91 91) u106 106),(R (R Z7460 u64 64) u128 128),Z950⟩,⟨Z1706,(R Z4929 u79 79),Z1706,Z1706⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5670 u106 106),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z270,Z3546,(R (R Z6873 u64 64) u128 128),Z270⟩,⟨Z1120,Z4498,(R (R Z7786 u64 64) u128 128),Z1120⟩,⟨Z1937,(R (R Z5116 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2713,Z5833,Z2713,Z2713⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3756,Z7056,(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),Z4714,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2076,Z5397,Z2076,Z2076⟩,⟨(R u117 Z2835 117),Z6146,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4008 u78 78),(R (R Z7226 u64 64) u128 128),(R u46 Z668 46)⟩,⟨Z1471,(R Z4840 u78 78),Z1471,Z1471⟩,⟨Z2268,(R (R Z5594 u32 32) u96 96),Z2268,Z2268⟩,⟨(R u121 Z2973 121),Z6414,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3359,Z6734,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),Z4374,(R (R Z7530 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1787,(R Z4977 u79 79),Z1787,Z1787⟩,⟨Z2602,Z5705,Z2602,Z2602⟩⟩,⟨⟨(R Z329 u79 79),Z3586,Z6909,(R Z329 u79 79)⟩,⟨Z1151,(R Z4560 u106 106),(R (R Z7848 u64 64) u128 128),Z1151⟩,⟨(R Z1975 u110 110),(R (R Z5222 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2738 117),Z5867,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3806,Z7096,(R u4 Z551 4)⟩,⟨Z1317,(R (R Z4745 u78 78) u79 79),Z1317,Z1317⟩,⟨(R u121 Z2126 121),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2895,Z6214,Z2895,Z2895⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4072 u32 32) u79 79) u96 96),(R (R Z7271 u64 64) u128 128),(R Z729 u47 47)⟩,⟨Z1505,(R Z4857 u78 78),Z1505,Z1505⟩,⟨(R u111 Z2336 111),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u57 Z3014 57),Z6474,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3420,Z6769,(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4432 u32 32) u96 96) u106 106),Z7635,(R u53 Z1041 53)⟩,⟨(R u4 Z1833 4),(R Z4995 u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R Z5761 u106 106),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z365 68),Z3641,Z6941,(R u68 Z365 68)⟩,⟨Z1176,Z4599,Z1176,Z1176⟩,⟨Z2013,Z5261,Z2013,Z2013⟩,⟨(R u53 Z2755 53),Z6010,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3860,Z7143,(R u68 Z589 68)⟩,⟨Z1344,(R Z4790 u78 78),Z1344,Z1344⟩,⟨Z2198,(R Z5500 u91 91),Z2198,Z2198⟩,⟨(R u57 Z2921 57),Z6274,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4203 u32 32) u96 96),Z7323,(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1548 u96 96),(R Z4876 u78 78),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2363 46),(R (R Z5630 u32 32) u96 96),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3088,(R (R Z6529 u64 64) u128 128),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,Z6602,(R u65 Z22 65)⟩,⟨Z908,Z4303,Z7424,Z908⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z4899 u78 78),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z5650 u32 32) u96 96),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3498,Z6829,(R u65 Z214 65)⟩,⟨Z1104,(R (R Z4468 u32 32) u96 96),Z7710,Z1104⟩,⟨(R u117 Z1900 117),(R Z5041 u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2693,(R Z5788 u106 106),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z428 65),Z3721,Z7016,(R u65 Z428 65)⟩,⟨(R Z1229 u96 96),Z4683,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2059,(R (R Z5349 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u53 Z2807 53),Z6102,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u46 Z656 46),(R Z3982 u78 78),Z7191,(R u46 Z656 46)⟩,⟨Z1436,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1436,Z1436⟩,⟨Z2242,Z5559,Z2242,Z2242⟩,⟨(R u121 Z2945 121),Z6362,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u111 Z3257 111),(R (R Z6710 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z967 u91 91),(R Z4344 u91 91),(R (R Z7473 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1736,(R Z4936 u79 79),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5680,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3563,Z6885,(R Z279 u78 78)⟩,⟨Z1124,Z4510,(R (R Z7802 u64 64) u128 128),Z1124⟩,⟨Z1947,(R (R Z5120 u32 32) u96 96),Z1947,Z1947⟩,⟨Z2717,Z5843,Z2717,Z2717⟩⟩,⟨⟨Z493,Z3776,(R (R Z7067 u64 64) u128 128),Z493⟩,⟨Z1288,Z4726,Z1288,Z1288⟩,⟨Z2080,(R (R (R Z5418 u32 32) u91 91) u96 96),Z2080,Z2080⟩,⟨(R u117 Z2845 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4018 u78 78),Z7238,(R u46 Z672 46)⟩,⟨Z1475,(R Z4844 u78 78),Z1475,Z1475⟩,⟨Z2285,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2285,Z2285⟩,⟨(R u121 Z2979 121),Z6425,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3376,Z6740,(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),Z4390,Z7567,(R u68 Z1004 68)⟩,⟨Z1808,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1808,Z1808⟩,⟨Z2609,(R Z5715 u106 106),Z2609,Z2609⟩⟩,⟨⟨Z334,Z3594,Z6921,Z334⟩,⟨Z1156,(R Z4568 u106 106),Z1156,Z1156⟩,⟨(R Z1998 u47 47),(R (R Z5238 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2742 117),Z5962,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3828,Z7110,(R u4 Z560 4)⟩,⟨Z1326,(R (R Z4749 u78 78) u79 79),Z1326,Z1326⟩,⟨Z2138,(R Z5453 u91 91),Z2138,Z2138⟩,⟨Z2904,Z6234,Z2904,Z2904⟩⟩,⟨⟨Z760,(R Z4130 u91 91),(R (R Z7292 u64 64) u128 128),Z760⟩,⟨Z1509,(R (R Z4862 u78 78) u106 106),Z1509,Z1509⟩,⟨(R u46 Z2351 46),(R (R Z5617 u32 32) u96 96),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z3028 121),(R (R Z6491 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3427,Z6780,(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R (R Z4442 u32 32) u96 96),(R (R Z7651 u64 64) u128 128),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),(R Z5008 u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,(R Z5768 u106 106),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z372 68),Z3649,Z6962,(R u68 Z372 68)⟩,⟨Z1180,Z4620,Z1180,Z1180⟩,⟨(R u111 Z2021 111),(R Z5270 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2759 53),Z6034,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z599,Z3868,Z7150,Z599⟩,⟨Z1358,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1358,Z1358⟩,⟨(R Z2210 u47 47),(R (R Z5513 u32 32) u96 96),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2929 57),Z6294,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4220,(R (R Z7352 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z4880 u78 78),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2367 46),(R (R Z5634 u32 32) u96 96),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3098,Z6538,Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3103 u128 128),Z6562,(R u1 Z8 1)⟩,⟨Z859,(R (R Z4262 u32 32) u96 96),Z7368,Z859⟩,⟨Z1567,(R Z4885 u78 78),Z1567,Z1567⟩,⟨(R u111 Z2432 111),(R (R Z5639 u32 32) u96 96),(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3467,Z6785,(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R (R Z4452 u32 32) u96 96),(R (R Z7677 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),(R (R Z5016 u79 79) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,(R Z5774 u106 106),Z2668,Z2668⟩⟩,⟨⟨Z384,Z3683,Z6977,Z384⟩,⟨Z1195,Z4634,Z1195,Z1195⟩,⟨Z2033,(R (R Z5317 u91 91) u106 106),Z2033,Z2033⟩,⟨(R u117 Z2780 117),Z6054,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z644,Z3877,(R (R Z7172 u64 64) u128 128),Z644⟩,⟨Z1396,(R (R Z4808 u78 78) u91 91),Z1396,Z1396⟩,⟨(R u111 Z2220 111),(R (R Z5518 u32 32) u96 96),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2934 121),Z6312,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3207 u110 110) u128 128),Z6646,(R u65 Z27 65)⟩,⟨Z916,(R Z4316 u91 91),Z7434,Z916⟩,⟨(R u1 Z1666 1),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 Z2469 46),Z5661,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z243,Z3527,(R (R Z6838 u64 64) u128 128),Z243⟩,⟨Z1113,Z4478,(R (R Z7747 u64 64) u128 128),Z1113⟩,⟨(R u117 Z1911 117),(R Z5052 u79 79),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2700,Z5805,Z2700,Z2700⟩⟩,⟨⟨Z459,Z3729,Z7037,Z459⟩,⟨(R Z1234 u96 96),Z4692,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2066,Z5361,Z2066,Z2066⟩,⟨(R u53 Z2818 53),Z6122,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u46 Z661 46),(R Z3994 u78 78),Z7196,(R u46 Z661 46)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R (R Z4833 u32 32) u78 78) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2253,Z5585,Z2253,Z2253⟩,⟨(R u57 Z2950 57),Z6394,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3339,Z6718,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R Z4356 u91 91),Z7501,(R u4 Z976 4)⟩,⟨Z1761,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z1761,Z1761⟩,⟨Z2581,Z5691,Z2581,Z2581⟩⟩,⟨⟨Z301,Z3574,(R (R Z6900 u64 64) u128 128),Z301⟩,⟨Z1129,Z4522,(R (R Z7817 u64 64) u128 128),Z1129⟩,⟨Z1963,Z5170,Z1963,Z1963⟩,⟨(R u53 Z2728 53),Z5858,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z518,Z3787,Z7076,Z518⟩,⟨Z1302,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z1302,Z1302⟩,⟨(R u57 Z2089 57),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,Z6186,Z2859,Z2859⟩⟩,⟨⟨Z711,(R Z4038 u78 78),(R (R Z7256 u64 64) u128 128),Z711⟩,⟨Z1487,(R (R Z4849 u78 78) u106 106),Z1487,Z1487⟩,⟨(R Z2292 u106 106),(R (R Z5605 u32 32) u96 96),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3001 57),(R (R Z6448 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3385,Z6751,(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R (R Z4422 u32 32) u96 96),Z7586,(R u68 Z1013 68)⟩,⟨Z1817,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1817,Z1817⟩,⟨Z2623,Z5730,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z345 4),Z3603,(R (R Z6931 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1162,(R Z4579 u106 106),Z1162,Z1162⟩,⟨(R u111 Z2005 111),(R (R Z5244 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2748 117),Z5982,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3837,Z7120,(R u68 Z574 68)⟩,⟨Z1335,(R Z4766 u78 78),Z1335,Z1335⟩,⟨(R u46 Z2149 46),(R (R Z5472 u91 91) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z2910 u128 128),Z6250,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z783 u32 32),Z4174,Z7299,(R Z783 u32 32)⟩,⟨Z1520,(R (R Z4867 u78 78) u106 106),Z1520,Z1520⟩,⟨(R u46 Z2356 46),(R (R Z5623 u32 32) u96 96),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3052,Z6501,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u53 Z3116 53) 57),(R (R Z6567 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z887,(R Z4274 u106 106),(R (R Z7387 u64 64) u128 128),Z887⟩,⟨Z1571,(R Z4890 u78 78),Z1571,Z1571⟩,⟨(R u111 Z2439 111),(R (R Z5643 u32 32) u96 96),(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3472,Z6800,(R u1 Z186 1)⟩,⟨Z1087,(R (R Z4458 u32 32) u96 96),Z7688,Z1087⟩,⟨(R u68 Z1863 68),(R Z5021 u79 79),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2675,(R Z5779 u106 106),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z398 1),Z3690,(R (R Z6991 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R Z1208 u32 32),Z4656,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2044,(R (R Z5341 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u117 Z2784 117),Z6078,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3882,Z7179,(R (R Z648 u78 78) u79 79)⟩,⟨Z1404,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1404,Z1404⟩,⟨Z2225,Z5525,Z2225,Z2225⟩,⟨(R u121 Z2938 121),Z6326,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3232 u47 47) u64 64),Z6666,(R u65 Z31 65)⟩,⟨Z940,(R Z4324 u91 91),(R (R Z7452 u64 64) u128 128),Z940⟩,⟨(R u65 Z1698 65),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2487 111),(R Z5666 u106 106),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z251,Z3540,(R (R Z6862 u64 64) u128 128),Z251⟩,⟨Z1117,Z4492,(R (R Z7768 u64 64) u128 128),Z1117⟩,⟨Z1919,(R Z5100 u91 91),Z1919,Z1919⟩,⟨Z2707,Z5821,Z2707,Z2707⟩⟩,⟨⟨Z466,Z3738,Z7048,Z466⟩,⟨(R u57 Z1248 57),Z4702,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,(R Z5379 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2822 53),Z6130,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7217,(R u46 Z665 46)⟩,⟨Z1450,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1450,Z1450⟩,⟨Z2264,(R (R Z5590 u32 32) u96 96),Z2264,Z2264⟩,⟨(R u57 Z2954 57),Z6406,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3353,(R (R Z6730 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R Z4368 u91 91),Z7512,(R u4 Z984 4)⟩,⟨Z1765,(R (R Z4964 u79 79) u91 91),Z1765,Z1765⟩,⟨Z2599,Z5698,Z2599,Z2599⟩⟩,⟨⟨Z317,Z3582,Z6906,Z317⟩,⟨Z1135,(R Z4554 u106 106),(R (R Z7832 u64 64) u128 128),Z1135⟩,⟨(R Z1972 u110 110),(R Z5210 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2735 53),Z5864,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3799,Z7087,(R (R Z545 u79 79) u91 91)⟩,⟨Z1311,(R (R Z4742 u78 78) u79 79),Z1311,Z1311⟩,⟨(R u121 Z2121 121),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2883 u64 64),Z6206,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z719,(R Z4046 u78 78),(R (R Z7264 u64 64) u128 128),Z719⟩,⟨Z1498,(R Z4854 u78 78),Z1498,Z1498⟩,⟨(R Z2321 u47 47),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 Z3011 57),Z6462,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3415,(R (R Z6763 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4429 u32 32) u96 96) u106 106),Z7599,(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R Z4991 u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,(R Z5755 u106 106),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z352 4),Z3633,Z6937,(R u4 Z352 4)⟩,⟨Z1169,(R Z4586 u106 106),Z1169,Z1169⟩,⟨Z2010,Z5251,Z2010,Z2010⟩,⟨(R u117 Z2752 117),Z5998,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3854,(R (R Z7136 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1339,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1339,Z1339⟩,⟨Z2160,(R Z5486 u91 91),Z2160,Z2160⟩,⟨(R u57 Z2917 57),Z6260,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4198,Z7311,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1535,(R Z4873 u78 78),Z1535,Z1535⟩,⟨(R u46 Z2360 46),(R (R Z5627 u32 32) u96 96),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3075 u64 64),Z6514,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3142 117) 121),Z6594,(R u1 Z18 1)⟩,⟨Z897,Z4291,Z7412,Z897⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z4895 u78 78),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u111 (R Z2449 u79 79) 111),(R (R Z5647 u32 32) u96 96),(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3491,Z6821,(R u65 Z208 65)⟩,⟨Z1098,(R (R Z4464 u32 32) u96 96),(R (R Z7704 u64 64) u128 128),Z1098⟩,⟨(R u53 Z1879 53),(R Z5034 u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2683,(R Z5784 u106 106),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z422 65),Z3710,Z7010,(R u65 Z422 65)⟩,⟨Z1218,Z4676,Z1218,Z1218⟩,⟨Z2055,(R (R Z5345 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u117 Z2788 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z653,Z3886,Z7186,Z653⟩,⟨(R Z1419 u32 32),(R Z4819 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2233 111),(R Z5544 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2942 121),(R (R Z6348 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z3237 u47 47),(R (R Z6685 u64 64) u128 128),Z35⟩,⟨Z956,(R Z4336 u91 91),Z7462,Z956⟩,⟨Z1712,(R Z4933 u79 79),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5671 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3547,(R (R Z6877 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1121,Z4504,(R (R Z7790 u64 64) u128 128),Z1121⟩,⟨(R u46 Z1939 46),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2714,Z5836,Z2714,Z2714⟩⟩,⟨⟨(R Z490 u106 106),Z3760,Z7057,(R Z490 u106 106)⟩,⟨(R u121 Z1279 121),Z4718,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2077,Z5405,Z2077,Z2077⟩,⟨(R u117 Z2836 117),Z6150,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z669,(R (R Z4012 u78 78) u106 106),Z7227,Z669⟩,⟨Z1472,(R Z4841 u78 78),Z1472,Z1472⟩,⟨Z2274,(R (R Z5595 u32 32) u96 96),Z2274,Z2274⟩,⟨(R u121 Z2974 121),Z6416,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3372,Z6737,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),Z4378,Z7537,(R u4 Z990 4)⟩,⟨Z1788,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1788,Z1788⟩,⟨Z2606,Z5707,Z2606,Z2606⟩⟩,⟨⟨Z330,Z3589,Z6910,Z330⟩,⟨Z1153,(R Z4564 u106 106),Z1153,Z1153⟩,⟨(R Z1976 u110 110),(R (R Z5235 u32 32) u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2739 117),Z5869,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3823,Z7098,(R u4 Z554 4)⟩,⟨Z1319,(R (R Z4746 u78 78) u79 79),Z1319,Z1319⟩,⟨(R u121 Z2128 121),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2897,Z6226,Z2897,Z2897⟩⟩,⟨⟨(R Z731 u47 47),(R Z4076 u79 79),(R (R Z7277 u64 64) u128 128),(R Z731 u47 47)⟩,⟨Z1506,(R (R Z4859 u78 78) u106 106),Z1506,Z1506⟩,⟨(R Z2346 u110 110),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3015 57),Z6486,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3422,Z6770,(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R (R Z4434 u32 32) u96 96),Z7637,(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),(R Z4998 u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,(R Z5762 u106 106),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z366 68),Z3642,(R (R Z6945 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1177,Z4600,Z1177,Z1177⟩,⟨(R u111 Z2014 111),Z5266,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2756 53),Z6022,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3861,(R (R Z7144 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1346,(R Z4796 u78 78),Z1346,Z1346⟩,⟨Z2199,(R Z5501 u91 91),Z2199,Z2199⟩,⟨(R u57 Z2922 57),Z6286,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z811,(R (R Z4204 u32 32) u96 96),Z7334,Z811⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z4877 u78 78),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2364 46),(R (R Z5631 u32 32) u96 96),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3092,(R (R Z6530 u64 64) u128 128),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u46 Z3177 46),(R (R Z6626 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z911,Z4306,Z7425,Z911⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z4901 u78 78),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u111 (R Z2453 u79 79) 111),(R (R Z5651 u32 32) u96 96),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3501,Z6830,(R u65 Z218 65)⟩,⟨Z1105,Z4470,(R (R Z7722 u64 64) u128 128),Z1105⟩,⟨(R u117 Z1903 117),(R Z5042 u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2694,Z5794,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z430 65),Z3722,(R (R Z7021 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R Z1230 u96 96),Z4684,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2061,(R (R Z5350 u32 32) u96 96),Z2061,Z2061⟩,⟨(R u53 Z2808 53),Z6106,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z657,(R Z3986 u78 78),Z7192,Z657⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z4829 u32 32) u78 78) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2243,Z5564,Z2243,Z2243⟩,⟨Z2946,Z6366,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3259 u128 128),(R (R Z6712 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u91 91),(R Z4346 u91 91),Z7477,(R Z968 u91 91)⟩,⟨Z1738,(R Z4938 u79 79),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5681,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3564,Z6886,(R Z280 u78 78)⟩,⟨Z1125,Z4512,Z7806,Z1125⟩,⟨Z1951,(R (R Z5125 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2718,Z5849,Z2718,Z2718⟩⟩,⟨⟨Z512,Z3778,Z7070,Z512⟩,⟨Z1290,Z4732,Z1290,Z1290⟩,⟨Z2081,(R Z5429 u91 91),Z2081,Z2081⟩,⟨(R u117 Z2846 117),Z6170,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z706,(R Z4024 u78 78),Z7242,Z706⟩,⟨Z1476,(R Z4845 u78 78),Z1476,Z1476⟩,⟨Z2287,(R (R Z5599 u32 32) u96 96),Z2287,Z2287⟩,⟨(R u121 Z2981 121),Z6426,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3378,Z6742,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z4398,Z7576,(R u68 Z1006 68)⟩,⟨Z1813,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1813,Z1813⟩,⟨Z2610,Z5723,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z335 4),Z3595,Z6923,(R u4 Z335 4)⟩,⟨Z1157,(R Z4570 u106 106),Z1157,Z1157⟩,⟨Z2000,(R (R Z5239 u32 32) u96 96),Z2000,Z2000⟩,⟨(R u117 Z2743 117),Z5966,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3829,Z7112,(R u4 Z561 4)⟩,⟨Z1328,(R (R Z4750 u78 78) u79 79),Z1328,Z1328⟩,⟨Z2140,(R (R Z5466 u91 91) u106 106),Z2140,Z2140⟩,⟨(R Z2906 u128 128),Z6236,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z762,Z4134,Z7295,Z762⟩,⟨Z1510,(R (R Z4863 u78 78) u106 106),Z1510,Z1510⟩,⟨(R u46 Z2352 46),(R (R Z5618 u32 32) u96 96),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u121 Z3036 121),(R (R Z6492 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3428,Z6781,(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R (R Z4444 u32 32) u96 96),Z7658,(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),(R (R Z5012 u79 79) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2662,(R Z5769 u106 106),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z373 68),Z3651,Z6965,(R u68 Z373 68)⟩,⟨Z1181,Z4624,Z1181,Z1181⟩,⟨(R u111 Z2023 111),(R Z5276 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2760 53),Z6038,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z602,Z3873,(R (R Z7151 u64 64) u128 128),Z602⟩,⟨Z1363,(R (R Z4801 u78 78) u91 91),Z1363,Z1363⟩,⟨(R Z2212 u47 47),(R (R Z5514 u32 32) u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2930 121),Z6298,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4222,Z7353,(R u65 Z843 65)⟩,⟨Z1553,(R Z4881 u78 78),Z1553,Z1553⟩,⟨(R u46 Z2368 46),(R (R Z5635 u32 32) u96 96),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R Z3099 u128 128),Z6542,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3104 u128 128),Z6564,(R u1 Z9 1)⟩,⟨Z864,(R (R Z4264 u32 32) u96 96),(R (R Z7369 u64 64) u128 128),Z864⟩,⟨Z1568,(R Z4887 u78 78),Z1568,Z1568⟩,⟨(R u111 Z2433 111),(R (R Z5640 u32 32) u96 96),(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3469,Z6787,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R (R Z4454 u32 32) u96 96),Z7680,(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R (R Z5017 u79 79) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,(R Z5775 u106 106),Z2669,Z2669⟩⟩,⟨⟨Z387,Z3684,Z6980,Z387⟩,⟨Z1198,Z4638,Z1198,Z1198⟩,⟨Z2038,(R Z5322 u91 91),Z2038,Z2038⟩,⟨(R u117 Z2781 117),Z6062,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z645,Z3879,Z7173,Z645⟩,⟨Z1397,(R (R Z4810 u78 78) u91 91),Z1397,Z1397⟩,⟨(R u111 Z2221 111),(R (R Z5519 u32 32) u96 96),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2935 121),Z6314,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3208 u110 110) u128 128),(R (R Z6650 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z4318 u32 32) u91 91) u96 96),Z7435,Z917⟩,⟨(R u65 Z1689 65),(R Z4919 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z5663 u106 106),Z2472,Z2472⟩⟩,⟨⟨Z248,Z3530,Z6839,Z248⟩,⟨Z1114,Z4480,(R (R Z7753 u64 64) u128 128),Z1114⟩,⟨(R u117 Z1913 117),(R Z5053 u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2703,Z5809,Z2703,Z2703⟩⟩,⟨⟨Z461,Z3732,Z7038,Z461⟩,⟨Z1235,Z4694,Z1235,Z1235⟩,⟨Z2067,(R Z5375 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2819 53),Z6125,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u46 Z662 46),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7197,(R u46 Z662 46)⟩,⟨(R Z1446 u96 96),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2254,(R (R Z5587 u32 32) u96 96),Z2254,Z2254⟩,⟨(R u57 Z2951 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3341,Z6719,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R Z4358 u91 91),Z7503,(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),(R (R Z4954 u79 79) u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2582,Z5693,Z2582,Z2582⟩⟩,⟨⟨Z302,Z3575,Z6901,Z302⟩,⟨Z1130,Z4532,Z7821,Z1130⟩,⟨Z1966,Z5176,Z1966,Z1966⟩,⟨(R u53 Z2729 53),Z5859,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3789,Z7077,(R (R Z540 u79 79) u91 91)⟩,⟨Z1304,(R (R Z4739 u78 78) u79 79),Z1304,Z1304⟩,⟨(R u57 Z2091 57),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z6190,Z2878,Z2878⟩⟩,⟨⟨Z713,(R Z4040 u78 78),Z7259,Z713⟩,⟨Z1495,(R Z4851 u78 78),Z1495,Z1495⟩,⟨Z2293,(R (R Z5606 u32 32) u96 96),Z2293,Z2293⟩,⟨(R u57 Z3002 57),Z6450,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3386,Z6754,(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R (R Z4424 u32 32) u96 96),(R (R Z7587 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1818,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1818,Z1818⟩,⟨Z2634,Z5732,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z346 4),Z3613,Z6934,(R u4 Z346 4)⟩,⟨Z1163,(R Z4580 u106 106),Z1163,Z1163⟩,⟨Z2007,(R (R Z5245 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u117 Z2749 117),Z5986,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3839,Z7123,(R u68 Z577 68)⟩,⟨Z1336,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1336,Z1336⟩,⟨Z2151,(R Z5476 u91 91),Z2151,Z2151⟩,⟨(R Z2911 u128 128),Z6254,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4186,Z7301,(R Z784 u32 32)⟩,⟨(R Z1521 u32 32),(R Z4868 u78 78),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u46 Z2357 46),(R (R Z5624 u32 32) u96 96),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3072,Z6502,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3122 53) 57),(R (R Z6568 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z888,Z4278,(R (R Z7391 u64 64) u128 128),Z888⟩,⟨Z1572,(R Z4891 u78 78),Z1572,Z1572⟩,⟨(R u111 Z2441 111),(R (R Z5644 u32 32) u96 96),(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3475,(R (R Z6805 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1088,(R (R Z4461 u32 32) u96 96),(R (R Z7696 u64 64) u128 128),Z1088⟩,⟨(R u68 Z1864 68),(R Z5026 u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2677,(R Z5780 u106 106),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z3691,(R (R Z7000 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1209,Z4668,Z1209,Z1209⟩,⟨Z2045,(R (R (R Z5342 u32 32) u96 96) u106 106),Z2045,Z2045⟩,⟨(R u117 Z2785 117),Z6082,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3883,Z7180,(R (R Z649 u78 78) u79 79)⟩,⟨Z1409,(R Z4814 u78 78),Z1409,Z1409⟩,⟨(R u111 Z2226 111),Z5530,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2939 121),Z6330,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3233 u64 64),(R (R Z6670 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z941,(R Z4326 u91 91),Z7455,Z941⟩,⟨(R u65 Z1700 65),(R Z4925 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2489 111),(R Z5667 u106 106),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z254,Z3543,(R (R Z6868 u64 64) u128 128),Z254⟩,⟨Z1118,Z4494,(R (R Z7775 u64 64) u128 128),Z1118⟩,⟨Z1924,(R (R Z5102 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2709,Z5826,Z2709,Z2709⟩⟩,⟨⟨Z469,Z3739,(R (R Z7052 u64 64) u128 128),Z469⟩,⟨(R u121 Z1268 121),Z4704,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,Z5382,Z2072,Z2072⟩,⟨(R u117 Z2833 117),Z6134,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z666,(R Z4002 u78 78),Z7218,Z666⟩,⟨Z1469,(R Z4838 u78 78),Z1469,Z1469⟩,⟨Z2266,(R (R Z5591 u32 32) u96 96),Z2266,Z2266⟩,⟨(R u57 Z2955 57),Z6410,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3355,Z6732,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4370 u32 32) u96 96),Z7514,(R u4 Z986 4)⟩,⟨Z1773,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1773,Z1773⟩,⟨Z2600,Z5699,Z2600,Z2600⟩⟩,⟨⟨Z323,Z3583,Z6907,Z323⟩,⟨Z1137,(R Z4556 u106 106),(R (R Z7836 u64 64) u128 128),Z1137⟩,⟨Z1973,(R (R Z5212 u91 91) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2736 53),Z5865,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z546,Z3801,(R (R Z7094 u64 64) u128 128),Z546⟩,⟨Z1313,(R (R Z4743 u78 78) u79 79),Z1313,Z1313⟩,⟨(R u121 Z2123 121),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2891,Z6210,Z2891,Z2891⟩⟩,⟨⟨Z722,(R Z4048 u78 78),Z7266,Z722⟩,⟨Z1499,(R Z4855 u78 78),Z1499,Z1499⟩,⟨(R u111 Z2332 111),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u57 Z3012 57),Z6466,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3417,Z6764,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R Z7604 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R (R Z4992 u79 79) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,(R Z5756 u106 106),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z353 4),Z3635,Z6938,(R u4 Z353 4)⟩,⟨Z1172,(R Z4588 u106 106),Z1172,Z1172⟩,⟨(R u111 Z2011 111),Z5256,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2753,Z6002,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z586 68),Z3858,Z7138,(R u68 Z586 68)⟩,⟨Z1340,(R Z4787 u78 78),Z1340,Z1340⟩,⟨Z2189,(R Z5490 u91 91),Z2189,Z2189⟩,⟨(R u57 Z2918 57),Z6270,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4201 u32 32) u96 96),(R (R Z7319 u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1544,(R Z4874 u78 78),Z1544,Z1544⟩,⟨(R u46 Z2361 46),(R (R Z5628 u32 32) u96 96),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3086,Z6515,Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3148 117) 121),(R (R Z6598 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z899,Z4294,Z7414,Z899⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z4896 u78 78),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 (R Z2450 u79 79) 111),(R (R Z5648 u32 32) u96 96),(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3493,Z6823,(R u65 Z212 65)⟩,⟨Z1101,(R (R Z4465 u32 32) u96 96),Z7706,Z1101⟩,⟨(R u53 Z1885 53),(R Z5038 u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2684,(R Z5786 u106 106),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z424 65),Z3718,Z7011,(R u65 Z424 65)⟩,⟨Z1221,Z4680,Z1221,Z1221⟩,⟨Z2056,(R (R Z5346 u32 32) u96 96),Z2056,Z2056⟩,⟨(R u117 Z2789 117),(R (R Z6099 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z654,(R Z3914 u91 91),(R (R Z7187 u64 64) u128 128),Z654⟩,⟨(R Z1420 u32 32),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2234 111),(R Z5549 u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2943 121),Z6350,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u111 Z3254 111),(R (R Z6686 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u91 91),(R Z4338 u91 91),Z7463,(R Z964 u91 91)⟩,⟨Z1729,(R Z4934 u79 79),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5675,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),Z3548,(R (R Z6883 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1122,Z4506,Z7797,Z1122⟩,⟨(R u46 Z1941 46),(R (R Z5118 u32 32) u96 96),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨Z2715,Z5838,Z2715,Z2715⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3763,Z7058,(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),Z4720,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z5407,Z2078,Z2078⟩,⟨(R u117 Z2843 117),Z6162,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4014 u78 78),Z7229,(R u46 Z670 46)⟩,⟨Z1473,(R Z4842 u78 78),Z1473,Z1473⟩,⟨Z2276,(R (R Z5596 u32 32) u96 96),Z2276,Z2276⟩,⟨(R u121 Z2976 121),Z6418,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3373,Z6738,(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R Z4382 u106 106),Z7540,(R u68 Z999 68)⟩,⟨Z1789,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1789,Z1789⟩,⟨Z2607,(R Z5709 u106 106),Z2607,Z2607⟩⟩,⟨⟨(R Z332 u79 79),Z3591,(R (R Z6916 u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1154,(R Z4566 u106 106),Z1154,Z1154⟩,⟨Z1977,(R (R Z5236 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2740 117),Z5954,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3826,Z7107,(R u4 Z555 4)⟩,⟨Z1320,(R (R Z4747 u78 78) u79 79),Z1320,Z1320⟩,⟨(R Z2131 u106 106),(R (R Z5444 u91 91) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2898,(R (R Z6230 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z758,(R (R Z4084 u79 79) u106 106),(R (R Z7282 u64 64) u128 128),Z758⟩,⟨Z1507,(R (R Z4860 u78 78) u106 106),Z1507,Z1507⟩,⟨(R u46 Z2349 46),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z3026 121),(R (R Z6489 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3424,Z6773,(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R (R Z4436 u32 32) u96 96),Z7641,(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),(R Z5000 u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,(R Z5763 u106 106),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z367 68),Z3644,(R (R Z6958 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1178,Z4608,Z1178,Z1178⟩,⟨(R u111 Z2018 111),(R Z5268 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2757 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3864,Z7146,(R u68 Z592 68)⟩,⟨Z1347,(R Z4797 u78 78),Z1347,Z1347⟩,⟨Z2204,(R (R Z5509 u32 32) u96 96),Z2204,Z2204⟩,⟨(R u57 Z2927 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4206,(R (R Z7342 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4878 u78 78),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2365 46),(R (R Z5632 u32 32) u96 96),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3093,(R (R Z6532 u64 64) u128 128),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3180 u64 64),(R (R Z6628 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z913,Z4309,Z7428,Z913⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z4902 u78 78),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2454,(R (R Z5652 u32 32) u96 96),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z219 65),Z3503,Z6831,(R u65 Z219 65)⟩,⟨Z1107,Z4472,(R (R Z7726 u64 64) u128 128),Z1107⟩,⟨(R u117 Z1905 117),(R Z5044 u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2697,Z5798,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z431 65),Z3725,(R (R Z7026 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1231,Z4686,Z1231,Z1231⟩,⟨Z2062,(R (R Z5351 u32 32) u96 96),Z2062,Z2062⟩,⟨(R u53 Z2809 53),Z6110,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z658,(R Z3987 u78 78),Z7193,Z658⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z4830 u32 32) u78 78) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2244,Z5568,Z2244,Z2244⟩,⟨(R u57 Z2947 57),Z6374,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3317,Z6713,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u91 91),(R Z4350 u91 91),(R (R Z7478 u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1744,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5685,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z281,Z3566,Z6888,Z281⟩,⟨Z1126,(R Z4514 u106 106),(R (R Z7807 u64 64) u128 128),Z1126⟩,⟨Z1954,(R (R Z5126 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u53 Z2721 53),Z5852,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z514,Z3780,Z7071,Z514⟩,⟨Z1291,(R (R Z4735 u78 78) u79 79),Z1291,Z1291⟩,⟨Z2082,(R (R (R Z5431 u32 32) u91 91) u96 96),Z2082,Z2082⟩,⟨(R u117 Z2847 117),Z6174,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z707,(R Z4028 u78 78),Z7246,Z707⟩,⟨Z1479,(R Z4846 u78 78),Z1479,Z1479⟩,⟨(R Z2289 u106 106),(R (R Z5601 u32 32) u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z2998 u106 106),Z6430,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3380,(R (R Z6747 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),Z4406,(R (R Z7577 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1814,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1814,Z1814⟩,⟨Z2611,Z5725,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z339 4),Z3596,Z6924,(R u4 Z339 4)⟩,⟨Z1158,(R Z4572 u106 106),Z1158,Z1158⟩,⟨(R Z2001 u47 47),(R (R Z5240 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2744 117),Z5970,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3830,(R (R Z7117 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1329,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1329,Z1329⟩,⟨(R u46 Z2141 46),(R (R Z5467 u91 91) u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z2907 u128 128),Z6238,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z765,(R (R Z4138 u32 32) u96 96),Z7296,Z765⟩,⟨Z1517,(R (R Z4864 u78 78) u106 106),Z1517,Z1517⟩,⟨(R u46 Z2353 46),(R (R Z5619 u32 32) u96 96),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z3037 121),Z6494,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3430,Z6782,(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R (R Z4446 u32 32) u96 96),(R (R Z7659 u64 64) u128 128),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),(R (R Z5013 u79 79) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,(R Z5770 u106 106),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z377 68),Z3661,(R (R Z6970 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1182,Z4626,Z1182,Z1182⟩,⟨Z2026,Z5294,Z2026,Z2026⟩,⟨(R u53 Z2761 53),Z6042,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z603,Z3874,(R (R Z7162 u64 64) u128 128),Z603⟩,⟨Z1364,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1364,Z1364⟩,⟨(R Z2215 u47 47),(R (R Z5515 u32 32) u96 96),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2931 121),Z6302,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4250,(R (R Z7361 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1564,(R Z4882 u78 78),Z1564,Z1564⟩,⟨(R u111 Z2428 111),(R (R Z5636 u32 32) u96 96),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R Z3100 u128 128),Z6544,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3105,(R (R Z6565 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z882,Z4266,(R (R Z7376 u64 64) u128 128),Z882⟩,⟨Z1569,(R Z4888 u78 78),Z1569,Z1569⟩,⟨(R u111 Z2435 111),(R (R Z5641 u32 32) u96 96),(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R u1 Z181 1),Z3470,(R (R Z6792 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1076,(R (R Z4456 u32 32) u96 96),(R (R Z7681 u64 64) u128 128),Z1076⟩,⟨(R u68 Z1860 68),(R (R Z5018 u79 79) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,(R Z5776 u106 106),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z389 1),Z3686,(R (R Z6981 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),Z4642,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2039,(R (R Z5327 u32 32) u96 96),Z2039,Z2039⟩,⟨(R u117 Z2782 117),Z6074,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3880,Z7176,(R (R Z646 u78 78) u79 79)⟩,⟨Z1398,(R (R Z4811 u78 78) u91 91),Z1398,Z1398⟩,⟨(R u111 Z2222 111),(R (R Z5520 u32 32) u96 96),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2936 121),Z6318,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3209 u110 110),(R (R Z6652 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z935,(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z7443 u64 64) u128 128),Z935⟩,⟨(R u65 Z1692 65),(R (R Z4922 u79 79) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5664 u106 106),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨Z249,Z3534,(R (R Z6847 u64 64) u128 128),Z249⟩,⟨Z1115,Z4482,(R (R Z7758 u64 64) u128 128),Z1115⟩,⟨(R u117 Z1914 117),(R Z5055 u79 79),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,Z5812,Z2704,Z2704⟩⟩,⟨⟨Z462,Z3735,Z7042,Z462⟩,⟨(R u57 Z1239 57),Z4696,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2068,(R Z5376 u106 106),Z2068,Z2068⟩,⟨(R u53 Z2820 53),Z6126,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z663,(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7201 u64 64) u128 128),Z663⟩,⟨Z1447,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1447,Z1447⟩,⟨Z2256,(R (R (R Z5588 u32 32) u96 96) u106 106),Z2256,Z2256⟩,⟨(R u57 Z2952 57),(R (R Z6400 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3351,Z6722,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R Z4362 u91 91),Z7506,(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),(R (R (R Z4956 u79 79) u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,Z5694,Z2585,Z2585⟩⟩,⟨⟨Z303,Z3577,Z6902,Z303⟩,⟨Z1132,Z4548,(R (R Z7822 u64 64) u128 128),Z1132⟩,⟨Z1969,(R (R Z5195 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u53 Z2731 53),Z5860,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3791,(R (R Z7081 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1305,(R (R Z4740 u78 78) u79 79),Z1305,Z1305⟩,⟨(R u57 Z2093 57),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2880 u64 64),Z6194,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z716,(R Z4042 u78 78),Z7260,Z716⟩,⟨Z1496,(R Z4852 u78 78),Z1496,Z1496⟩,⟨(R Z2294 u106 106),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3003 57),Z6454,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3412,Z6755,(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R (R Z4426 u32 32) u96 96),Z7588,(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z5734,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z347 4),Z3620,Z6935,(R u4 Z347 4)⟩,⟨Z1164,(R Z4582 u106 106),Z1164,Z1164⟩,⟨(R u111 Z2008 111),(R (R Z5246 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2750 117),Z5990,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3840,(R (R Z7127 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1337,(R (R Z4784 u78 78) u91 91),Z1337,Z1337⟩,⟨(R u46 Z2154 46),(R Z5478 u91 91),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2914 57),Z6256,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4194 u91 91),Z7302,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1531,(R Z4869 u78 78),Z1531,Z1531⟩,⟨(R u46 Z2358 46),(R (R Z5625 u32 32) u96 96),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R Z3073 u64 64),Z6510,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3123 53) 57),Z6578,(R u1 Z15 1)⟩,⟨Z890,Z4282,(R (R Z7397 u64 64) u128 128),Z890⟩,⟨Z1573,(R Z4892 u78 78),Z1573,Z1573⟩,⟨(R u111 Z2444 111),(R (R Z5645 u32 32) u96 96),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3488,Z6819,(R u65 Z206 65)⟩,⟨Z1090,(R (R Z4462 u32 32) u96 96),Z7699,Z1090⟩,⟨Z1871,(R Z5029 u79 79),Z1871,Z1871⟩,⟨Z2679,(R Z5782 u106 106),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z418 65),Z3692,Z7004,(R u65 Z418 65)⟩,⟨Z1211,Z4672,Z1211,Z1211⟩,⟨Z2050,(R (R Z5343 u32 32) u96 96),Z2050,Z2050⟩,⟨(R u117 Z2786 117),Z6094,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3884,Z7182,(R Z650 u78 78)⟩,⟨(R Z1415 u32 32),(R (R Z4816 u78 78) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2228 111),Z5534,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2940 121),Z6342,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3234 u47 47) u64 64),(R (R Z6672 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z943,(R Z4328 u91 91),Z7456,Z943⟩,⟨(R u65 Z1703 65),(R (R Z4927 u79 79) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,(R Z5669 u106 106),Z2498,Z2498⟩⟩,⟨⟨Z264,Z3545,Z6872,Z264⟩,⟨Z1119,Z4496,(R (R Z7781 u64 64) u128 128),Z1119⟩,⟨(R u46 Z1935 46),(R (R Z5115 u32 32) u96 96),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2710,Z5830,Z2710,Z2710⟩⟩,⟨⟨(R Z487 u78 78),Z3741,Z7053,(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),Z4708,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2073,Z5387,Z2073,Z2073⟩,⟨(R u117 Z2834 117),Z6142,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4004 u78 78),Z7221,(R u46 Z667 46)⟩,⟨Z1470,(R (R Z4839 u78 78) u106 106),Z1470,Z1470⟩,⟨Z2267,(R (R Z5592 u32 32) u96 96),Z2267,Z2267⟩,⟨(R u57 Z2956 57),Z6412,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3357,Z6733,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4372 u32 32) u96 96),Z7522,(R u4 Z987 4)⟩,⟨Z1782,(R Z4972 u79 79),Z1782,Z1782⟩,⟨Z2601,Z5702,Z2601,Z2601⟩⟩,⟨⟨(R Z328 u79 79),Z3585,Z6908,(R Z328 u79 79)⟩,⟨Z1146,(R Z4558 u106 106),(R (R Z7842 u64 64) u128 128),Z1146⟩,⟨(R Z1974 u110 110),(R Z5220 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2737 117),Z5866,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3803,Z7095,(R u4 Z548 4)⟩,⟨Z1315,(R (R Z4744 u78 78) u79 79),Z1315,Z1315⟩,⟨(R u121 Z2125 121),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2892,Z6213,Z2892,Z2892⟩⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4070 u32 32) u79 79) u96 96),Z7267,(R Z728 u47 47)⟩,⟨Z1500,(R Z4856 u78 78),Z1500,Z1500⟩,⟨(R u111 Z2334 111),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u57 Z3013 57),Z6470,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3418,Z6768,(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4431 u32 32) u96 96) u106 106),Z7625,(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),(R Z4994 u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,(R Z5758 u106 106),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z361 68),Z3637,Z6940,(R u68 Z361 68)⟩,⟨Z1175,Z4590,Z1175,Z1175⟩,⟨(R u111 Z2012 111),Z5257,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2754 53),Z6006,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3859,Z7139,(R u68 Z587 68)⟩,⟨Z1342,(R (R Z4789 u78 78) u106 106),Z1342,Z1342⟩,⟨Z2193,(R Z5494 u91 91),Z2193,Z2193⟩,⟨(R u57 Z2920 57),Z6273,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4202 u32 32) u96 96),Z7321,(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z4875 u78 78),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2362 46),(R (R Z5629 u32 32) u96 96),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3087,Z6526,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3149 117) 121),(R (R Z6600 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z901,Z4298,(R (R Z7422 u64 64) u128 128),Z901⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z4898 u78 78),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u111 (R Z2451 u79 79) 111),(R (R Z5649 u32 32) u96 96),(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3495,(R (R Z6828 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1103,(R (R Z4466 u32 32) u96 96),Z7707,Z1103⟩,⟨Z1893,(R Z5040 u79 79),Z1893,Z1893⟩,⟨Z2692,(R Z5787 u106 106),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z427 65),Z3719,(R (R Z7015 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1224,Z4682,Z1224,Z1224⟩,⟨Z2058,(R (R Z5348 u32 32) u96 96),Z2058,Z2058⟩,⟨Z2806,(R (R Z6100 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z655,(R Z3915 u91 91),Z7190,Z655⟩,⟨Z1435,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1435,Z1435⟩,⟨Z2239,Z5557,Z2239,Z2239⟩,⟨(R u121 Z2944 121),Z6358,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u111 Z3256 111),(R (R Z6688 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,(R Z4340 u91 91),(R (R Z7467 u64 64) u128 128),Z966⟩,⟨Z1734,(R Z4935 u79 79),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5678,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z277,Z3550,Z6884,Z277⟩,⟨Z1123,Z4508,Z7801,Z1123⟩,⟨(R u46 Z1942 46),(R (R Z5119 u32 32) u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2716,Z5839,Z2716,Z2716⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3775,Z7059,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1282 u91 91),Z4722,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2079,Z5411,Z2079,Z2079⟩,⟨(R u117 Z2844 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4016 u78 78),(R (R Z7237 u64 64) u128 128),(R u46 Z671 46)⟩,⟨Z1474,(R Z4843 u78 78),Z1474,Z1474⟩,⟨Z2278,(R (R Z5597 u32 32) u96 96),Z2278,Z2278⟩,⟨(R u121 Z2977 121),Z6422,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3375,Z6739,(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z4386,(R (R Z7566 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1802,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1802,Z1802⟩,⟨Z2608,(R Z5710 u106 106),Z2608,Z2608⟩⟩,⟨⟨(R Z333 u79 79),Z3593,Z6917,(R Z333 u79 79)⟩,⟨Z1155,(R Z4567 u106 106),Z1155,Z1155⟩,⟨Z1984,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2741 117),Z5958,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3827,Z7109,(R u4 Z557 4)⟩,⟨Z1325,(R (R Z4748 u78 78) u79 79),Z1325,Z1325⟩,⟨(R u46 Z2137 46),(R Z5452 u91 91),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2901,(R (R Z6232 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z759,(R Z4096 u79 79),(R (R Z7286 u64 64) u128 128),Z759⟩,⟨Z1508,(R (R Z4861 u78 78) u106 106),Z1508,Z1508⟩,⟨(R u46 Z2350 46),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z3027 121),(R (R Z6490 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3425,(R (R Z6778 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R (R Z4438 u32 32) u96 96),(R (R Z7642 u64 64) u128 128),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),(R (R Z5002 u79 79) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,(R Z5766 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z371 68),Z3647,Z6961,(R u68 Z371 68)⟩,⟨Z1179,Z4613,Z1179,Z1179⟩,⟨(R u111 Z2020 111),(R Z5269 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2758 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z595,Z3866,Z7147,Z595⟩,⟨Z1349,(R (R Z4799 u78 78) u91 91),Z1349,Z1349⟩,⟨Z2209,(R (R (R Z5511 u32 32) u96 96) u106 106),Z2209,Z2209⟩,⟨(R u57 Z2928 57),(R (R Z6292 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4214 u106 106),Z7344,(R u1 Z823 1)⟩,⟨(R Z1551 u78 78),(R Z4879 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u46 Z2366 46),(R (R Z5633 u32 32) u96 96),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3094,Z6534,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3205 u110 110) u128 128),Z6630,(R u65 Z25 65)⟩,⟨Z914,Z4310,Z7429,Z914⟩,⟨Z1659,(R Z4903 u78 78),Z1659,Z1659⟩,⟨(R u46 Z2465 46),Z5655,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z225,Z3505,Z6833,Z225⟩,⟨Z1108,(R Z4474 u106 106),(R (R Z7732 u64 64) u128 128),Z1108⟩,⟨(R u117 Z1907 117),(R Z5048 u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2698,Z5802,Z2698,Z2698⟩⟩,⟨⟨Z436,Z3726,(R (R Z7030 u64 64) u128 128),Z436⟩,⟨(R Z1232 u96 96),Z4688,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2064,Z5354,Z2064,Z2064⟩,⟨(R u53 Z2810 53),Z6114,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u46 Z659 46),(R Z3988 u78 78),Z7194,(R u46 Z659 46)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z4831 u32 32) u78 78) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2245,Z5575,Z2245,Z2245⟩,⟨(R u57 Z2948 57),Z6378,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3331,Z6715,(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R Z4352 u91 91),(R (R Z7482 u64 64) u128 128),Z970⟩,⟨Z1750,(R (R Z4942 u79 79) u106 106),Z1750,Z1750⟩,⟨Z2560,Z5687,Z2560,Z2560⟩⟩,⟨⟨Z289,Z3568,Z6889,Z289⟩,⟨Z1127,(R Z4516 u106 106),Z7810,Z1127⟩,⟨Z1957,Z5136,Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z5855,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z515,Z3784,Z7072,Z515⟩,⟨Z1299,(R (R (R Z4736 u78 78) u79 79) u91 91),Z1299,Z1299⟩,⟨Z2083,(R (R (R Z5432 u32 32) u91 91) u96 96),Z2083,Z2083⟩,⟨(R u117 Z2848 117),Z6178,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z708,(R Z4030 u78 78),(R (R Z7247 u64 64) u128 128),Z708⟩,⟨Z1481,(R Z4847 u78 78),Z1481,Z1481⟩,⟨(R Z2290 u106 106),(R (R Z5603 u32 32) u96 96),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2999,Z6442,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3382,Z6748,(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),Z4414,Z7578,(R u68 Z1010 68)⟩,⟨Z1815,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1815,Z1815⟩,⟨Z2613,Z5726,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z340 4),Z3601,Z6926,(R u4 Z340 4)⟩,⟨Z1160,(R Z4574 u106 106),Z1160,Z1160⟩,⟨(R Z2003 u47 47),(R (R Z5241 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2745 117),Z5974,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3833,Z7118,(R u4 Z564 4)⟩,⟨Z1330,(R Z4756 u78 78),Z1330,Z1330⟩,⟨(R u46 Z2143 46),(R (R Z5468 u91 91) u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2908,Z6242,Z2908,Z2908⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4140 u32 32) u96 96),Z7297,(R Z779 u32 32)⟩,⟨Z1518,(R (R Z4865 u78 78) u106 106),Z1518,Z1518⟩,⟨(R u46 Z2354 46),(R (R Z5621 u32 32) u96 96),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z3039 121),Z6497,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3462,Z6783,(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R (R Z4448 u32 32) u96 96),(R (R Z7666 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R (R Z5014 u79 79) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,(R Z5772 u106 106),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z378 68),Z3675,Z6973,(R u68 Z378 68)⟩,⟨Z1183,Z4628,Z1183,Z1183⟩,⟨Z2030,Z5296,Z2030,Z2030⟩,⟨(R u53 Z2762 53),Z6046,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z609,Z3875,Z7165,Z609⟩,⟨Z1367,(R (R Z4804 u78 78) u91 91),Z1367,Z1367⟩,⟨(R u111 Z2216 111),(R (R Z5516 u32 32) u96 96),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2932 121),Z6306,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4252,Z7364,(R u65 Z849 65)⟩,⟨Z1565,(R Z4883 u78 78),Z1565,Z1565⟩,⟨(R u111 Z2429 111),(R (R Z5637 u32 32) u96 96),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R Z3101 u128 128),Z6546,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36330 ok36330)
