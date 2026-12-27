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
private def s31967 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3277089) (lf 155659) (lf 155659)) (node (lf 103915460059301) (lf 131953475846196) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 1022438074309378108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 8560280149878373056580) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113261375774858) (lf 3424599) (lf 113261375774858) (lf 113261375774858)) (node (lf 12550840499) (lf 136354743648356) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 8117315068041846112270) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8523751535)) (node (node (lf 5972959257) (lf 3383707) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559979) (lf 1022413881831981068) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398278171) (lf 8560009908611962896406) (lf 51133398278171) (lf 51133398278171)) (lf 8389599349)) (node (node (lf 125906229469349) (lf 119861129461846) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878649893058) (lf 1022413883174158368) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843409) (lf 8117540257918819696672) (lf 1843409) (lf 1843409)) (lf 14020088513050675347548))) (node (node (node (lf 335897) (lf 3244337) (lf 335897) (lf 335897)) (node (lf 8707709974640019669132) (lf 9298194940028278063156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1022438074980466758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 893003)) (node (node (lf 10805715085) (lf 3473761) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 9298122895628379537484) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241853509) (lf 5903633724897170210836) (lf 6241853509) (lf 6241853509)) (lf 17114718383)) (node (node (lf 102264984453258) (lf 131953073193006) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 1022418280012775438) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817037) (lf 8117504223624242528278) (lf 53332555817037) (lf 53332555817037)) (lf 8523817079)) (node (node (lf 126455515512999) (lf 126458870415456) (lf 126455515512999) (lf 126455515512999)) (node (lf 127008023109831) (lf 1022418281489170468) (lf 127008023109831) (lf 127008023109831)) (node (lf 811075) (lf 8560081975002093977638) (lf 811075) (lf 811075)) (lf 14093884496544902529086))) (node (node (node (lf 10403029131) (lf 3195197) (lf 10403029131) (lf 10403029131)) (node (lf 131404458762415) (lf 126457528238156) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730831) (lf 5534689832924518449166) (lf 16040730831) (lf 16040730831)) (lf 2056431)) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 4228325415) (lf 8855464093750886432854) (lf 4228325415) (lf 4228325415)) (node (lf 16577667287) (lf 8117396136133673811988) (lf 16577667287) (lf 16577667287)) (lf 16175145169)) (node (node (lf 1318945) (lf 136351925076026) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 1022421578950361108) (lf 4228341807) (lf 4228341807)) (node (lf 1135030266232520908) (lf 7969849208440028119066) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 2039929)) (node (node (lf 15637749927) (lf 139654889193596) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 1022435873809694758) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229124) (lf 8117540266714912718896) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 1144052860462170336))) (node (node (node (lf 112711552835723) (lf 3342663) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524526761) (lf 138552827412566) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901283135817486237712) (lf 6493947546356924235790) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7315693613)) (node (node (lf 712727) (lf 3252619) (lf 712727) (lf 712727)) (node (lf 136351858458792) (lf 9371972933313251541088) (lf 136351858458792) (lf 136351858458792)) (node (lf 6510288969) (lf 6493947550754970746902) (lf 6510288969) (lf 6510288969)) (lf 2023669)) (node (node (lf 12013887651) (lf 119860458373196) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1022438071759241238) (lf 13356277955) (lf 13356277955)) (node (lf 139653010899150) (lf 8117396142730743578656) (lf 139653010899150) (lf 139653010899150)) (lf 136905641107641)) (node (node (lf 11745452195) (lf 117659421818926) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 1022431476971077688) (lf 6107521091) (lf 6107521091)) (node (lf 9076843046387410583718) (lf 8560145037491505184828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293449)))) (node (node (node (node (lf 548899) (lf 3260709) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 8265060178308352278580) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 1022431477373730878) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136905372803301)) (node (node (lf 3288473615) (lf 3277145) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (node (lf 712787) (lf 7010591488410552565774) (lf 712787) (lf 712787)) (lf 7449927727)) (node (node (lf 12416393367) (lf 3506559) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 1022424876948422668) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 6789194535126662774806) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8389566565)) (node (node (lf 1026919682362613922) (lf 131955757547606) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630279) (lf 1022420480244023328) (lf 1630279) (lf 1630279)) (node (lf 15101305049) (lf 7674674287159932289060) (lf 15101305049) (lf 15101305049)) (lf 114852565098911132447113276))) (node (node (node (lf 1253521) (lf 3424567) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 119859250413626) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 990906273875329104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909387)) (node (node (lf 14027071633) (lf 3391845) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447573) (lf 9298167931624653324364) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241689621) (lf 5903651739295679725588) (lf 6241689621) (lf 6241689621)) (lf 62129454063665)) (node (node (lf 981886983751221386) (lf 119858847760436) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399665325) (lf 1022431474152505358) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605901) (lf 7010483408616565243930) (lf 68725718605901) (lf 68725718605901)) (lf 8523800679)) (node (node (lf 3288670247) (lf 139653010145376) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575865450695) (lf 1022424878559035428) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1859779) (lf 7010609516003201613862) (lf 1859779) (lf 1859779)) (lf 17114718399))) (node (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 117661569302606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197967) (lf 7010429358823966933006) (lf 13893197967) (lf 13893197967)) (lf 1859755)) (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (node (lf 4228177943) (lf 9298194958719975735382) (lf 4228177943) (lf 4228177943)) (node (lf 14430134471) (lf 7969840197942238478356) (lf 14430134471) (lf 14430134471)) (lf 8892402629997261095088)) (node (node (lf 123156108083344) (lf 1687630) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341871) (lf 1022435872601735188) (lf 8523341871) (lf 8523341871)) (node (lf 15101288655) (lf 8560280126788628873242) (lf 15101288655) (lf 15101288655)) (lf 13872496543863466033208)) (node (node (lf 12416589993) (lf 119858310889516) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 846773493613166640) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 8117423177522647384120) (lf 1892455) (lf 1892455)) (lf 139654621692128))) (node (node (node (lf 918828891648401546) (lf 3457357) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132503030849681) (lf 126458467762266) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595533) (lf 7674539167076483022862) (lf 132505178595533) (lf 132505178595533)) (lf 16175177957)) (node (node (lf 117657945956498) (lf 3449251) (lf 117657945956498) (lf 117657945956498)) (node (lf 1116994424494424216) (lf 9150621013826612281444) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769417) (lf 7231817313704694988822) (lf 66526963769417) (lf 66526963769417)) (lf 2007219)) (node (node (lf 55528894341157) (lf 131955086458956) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1022408385213284378) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800609) (lf 7969840204539308245024) (lf 53332555800609) (lf 53332555800609)) (lf 136904835801273)) (node (node (lf 12550758539) (lf 126455514972206) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 1022438074040942648) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755045) (lf 7969930291925018607676) (lf 66527500755045) (lf 66527500755045)) (lf 3260685)))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 9298140896832749518900) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 1044959920871243838) (lf 121509793849485) (lf 121509793849485)) (lf 9150666052579048063176)) (node (node (lf 5435957261) (lf 3391835) (lf 5435957261) (lf 5435957261)) (node (lf 33538661834773) (lf 139654083887216) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698602707) (lf 8117414147233648443406) (lf 14698602707) (lf 14698602707)) (lf 16175194343)) (node (node (lf 14563877013) (lf 112161729380396) (lf 14563877013) (lf 14563877013)) (node (lf 102816351084699) (lf 1022438071088152588) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853147) (lf 7674674279463350894614) (lf 14832853147) (lf 14832853147)) (lf 7852564533)) (node (node (lf 6912548903) (lf 123159932829786) (lf 6912548903) (lf 6912548903)) (node (lf 12027736546106405347394) (lf 1022431475360464928) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15101304993) (lf 7674692301558441803812) (lf 15101304993) (lf 15101304993)) (lf 16980353213))) (node (node (node (lf 1646745) (lf 3277113) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 138550948364346) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551622) (lf 1022438076188426328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 614443)) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 9150611993433217990732) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 7674566191972782178324) (lf 1761367) (lf 1761367)) (lf 16175194345)) (node (node (lf 4228128795) (lf 131953475846196) (lf 4228128795) (lf 4228128795)) (node (lf 103916332548268) (lf 1022399588717477908) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389369933) (lf 8117288053041151606810) (lf 8389369933) (lf 8389369933)) (lf 974951)) (node (node (lf 3825541157) (lf 138553766936676) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1044959919126413348) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 8117423167627042734118) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 17114833121))) (node (node (node (lf 7453250302387237781643) (lf 3195205) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 136353267253326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 6789077437138304417806) (lf 1712209) (lf 1712209)) (lf 9224444023323630321834)) (node (node (lf 1243022086067363858) (lf 3457393) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 1515577) (lf 8486529214475047567450) (lf 1515577) (lf 1515577)) (node (lf 14430036119) (lf 7969849205141493235732) (lf 14430036119) (lf 14430036119)) (lf 958515)) (node (node (lf 123156108083344) (lf 1867876) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819316910) (lf 1022405086409916438) (lf 12819316910) (lf 12819316910)) (node (lf 17114603727) (lf 7010555469509138186272) (lf 17114603727) (lf 17114603727)) (lf 136905775456473)) (node (node (lf 3959791659) (lf 9298122878036193493036) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 1022435874480783408) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 8117504242315940200504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479))) (node (node (node (lf 5301985295) (lf 3244369) (lf 5301985295) (lf 5301985295)) (node (lf 1080961229026328744) (lf 139652607492186) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709085556937) (lf 6789122473134578204686) (lf 123709085556937) (lf 123709085556937)) (lf 16980484325)) (node (node (lf 1677910037) (lf 3375485) (lf 1677910037) (lf 1677910037)) (node (lf 33539064487963) (lf 124807724097604) (lf 33539064487963) (lf 33539064487963)) (node (lf 136903762043033) (lf 6493974572352735019030) (lf 136903762043033) (lf 136903762043033)) (lf 2056419)) (node (node (lf 10773348927599370633253) (lf 119860592590926) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 6778560579) (lf 1022420479841370138) (lf 6778560579) (lf 6778560579)) (node (lf 1585320401323098144) (lf 8117423164328507850784) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 1007707)) (node (node (lf 33538393350181) (lf 8486430111093989425198) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 1022424880169648188) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642341) (lf 7674728344649111994430) (lf 66528037642341) (lf 66528037642341)) (lf 3211535)))) (node (node (node (node (lf 106663500726410) (lf 3457325) (lf 106663500726410) (lf 106663500726410)) (node (lf 6936768500368374268044) (lf 9298167918430513791028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 1022438074846249028) (lf 121510062301325) (lf 121510062301325)) (lf 9150666052579047833768)) (node (node (lf 9731956877) (lf 3539291) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 8412679180088710447180) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 7969930266636251168782) (lf 14698569875) (lf 14698569875)) (lf 17114718439)) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 1022405085873045518) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14698504347) (lf 8117414151631694954518) (lf 14698504347) (lf 14698504347)) (lf 16712114357)) (node (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393167559) (lf 1022438072430329888) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101206689) (lf 8560280132286187012132) (lf 15101206689) (lf 15101206689)) (lf 1720444884832141422))) (node (node (node (lf 1006739467) (lf 3440955) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 117661435084876) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 7674512144379207122956) (lf 114912858300559) (lf 114912858300559)) (lf 2056429)) (node (node (lf 1812127763) (lf 3178857) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 9298239989218691383372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 7010591491709087449108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16175177961)) (node (node (lf 1812127759) (lf 119859250413626) (lf 1812127759) (lf 1812127759)) (node (lf 1564735) (lf 1022413882368851988) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 8117360110635189665818) (lf 139103322218701) (lf 139103322218701)) (lf 16712130775)) (node (node (lf 7046897705) (lf 136355548954736) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 1022420480646676518) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132933) (lf 8117414165925346115632) (lf 130307766132933) (lf 130307766132933)) (lf 16980582641))) (node (node (node (lf 9887797121270329483274) (lf 3162439) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11215841098488869093392) (lf 125358687682646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 7674521152677973508110) (lf 62127843434513) (lf 62127843434513)) (lf 7584194637)) (node (node (lf 98966248267922) (lf 3424627) (lf 98966248267922) (lf 98966248267922)) (node (lf 11511308765289616048152) (lf 9298276025712291807322) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777753) (lf 8117540251321749930004) (lf 1777753) (lf 1777753)) (lf 811091)) (node (node (lf 11476967587) (lf 2064508) (lf 11476967587) (lf 11476967587)) (node (lf 17047216302) (lf 1022421579084578838) (lf 17047216302) (lf 17047216302)) (node (lf 17114521807) (lf 8117360113933724549152) (lf 17114521807) (lf 17114521807)) (lf 16712114393)) (node (node (lf 11745468587) (lf 102266258800686) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 1022420481854636088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407143297191) (lf 7305766440476973973564) (lf 131407143297191) (lf 131407143297191)) (lf 3178761))) (node (node (node (lf 95667176464522) (lf 3391829) (lf 95667176464522) (lf 95667176464522)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 7674566188674247294990) (lf 132506252353737) (lf 132506252353737)) (lf 16980484269)) (node (node (lf 2214797333) (lf 3473789) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550600218) (lf 1022401787203895308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117012018962432152) (lf 7231844335302459260950) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1859763)) (node (node (lf 125905692565667) (lf 131955220676686) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342723) (lf 1022438072027676698) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101304993) (lf 8560172043696106668064) (lf 15101304993) (lf 15101304993)) (lf 2056411)) (node (node (lf 90673421238059478307651620) (lf 119858847760436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 1022431477239513148) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642281) (lf 8117504245614475083838) (lf 66528037642281) (lf 66528037642281)) (lf 3277077))))) (node (node (node (node (node (lf 286731) (lf 3178789) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 136351522422836) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 1044938474623098940) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404901) (lf 8117540284307098763344) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 3490135) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 138553766936676) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 6936768483318561112078) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7584211023)) (node (node (lf 5973155865) (lf 3408255) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559963) (lf 846753702403866636) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388745191374922) (lf 6936714444521079078934) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 8121131109)) (node (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (node (lf 125357748953282) (lf 1130500274231050272) (lf 125357748953282) (lf 125357748953282)) (node (lf 15101206689) (lf 8560280130087163756576) (lf 15101206689) (lf 15101206689)) (lf 14020088513050675347516))) (node (node (node (lf 598041) (lf 3260721) (lf 598041) (lf 598041)) (node (lf 8707709976289488437388) (lf 9150666023434607001652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1044959921408114758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 892971)) (node (node (lf 11879456909) (lf 3490145) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 9371909871923351961676) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241853461) (lf 6789077440436839301140) (lf 6241853461) (lf 6241853461)) (lf 16040714415)) (node (node (lf 119857170497674) (lf 1474612) (lf 119857170497674) (lf 119857170497674)) (node (lf 68723570860077) (lf 846754801915494414) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057755) (lf 6493974574551758274586) (lf 68725987057755) (lf 68725987057755)) (lf 8121147495)) (node (node (lf 126455515504802) (lf 131956428636256) (lf 126455515504802) (lf 126455515504802)) (node (lf 963883583378350274) (lf 846766896543399972) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 811043) (lf 7674674288259443916838) (lf 811043) (lf 811043)) (lf 2089207))) (node (node (node (lf 11476770955) (lf 3244349) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 136353133035596) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448463) (lf 5682263785514463297550) (lf 14027448463) (lf 14027448463)) (lf 1958091)) (node (node (lf 10403111059) (lf 3342697) (lf 10403111059) (lf 10403111059)) (node (lf 4228325399) (lf 9150611998930776129622) (lf 4228325399) (lf 4228325399)) (node (lf 14564384919) (lf 7010609506107596963860) (lf 14564384919) (lf 14564384919)) (lf 16175145137)) (node (node (lf 6509830161) (lf 138550948364346) (lf 6509830161) (lf 6509830161)) (node (lf 69823216705583) (lf 1022424877485293588) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553297944780) (lf 8117423161029972967450) (lf 138553297944780) (lf 138553297944780)) (lf 66527500640313)) (node (node (lf 11879653541) (lf 95669054717996) (lf 11879653541) (lf 11879653541)) (node (lf 99135754527527676485877828) (lf 1022438072832983078) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041039229092) (lf 7674692312553558081592) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 139654890193136))) (node (node (node (lf 112711552868493) (lf 3375433) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524526737) (lf 139652339056726) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553901350691461298454544) (lf 6789095451536813932558) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8389501005)) (node (node (lf 118207768879251) (lf 3375481) (lf 118207768879251) (lf 118207768879251)) (node (lf 136351858458776) (lf 8855473106447699329120) (lf 136351858458776) (lf 136351858458776)) (node (lf 8120967257) (lf 6789095455934860443670) (lf 8120967257) (lf 8120967257)) (lf 2056437)) (node (node (lf 8338730055520019054755) (lf 123158993305676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1044959918186889238) (lf 13624713411) (lf 13624713411)) (node (lf 139653010866382) (lf 8560118000500578123808) (lf 139653010866382) (lf 139653010866382)) (lf 16712016089)) (node (node (lf 12550791339) (lf 119858445107246) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 972878681226281016) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 7969876248729490063420) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326217)))) (node (node (node (node (lf 1161964990027153418) (lf 3309861) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 130304007577765) (lf 8265069185507607035956) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 972881979761164350) (lf 114912724082885) (lf 114912724082885)) (lf 132506789388489)) (node (node (lf 5435957263) (lf 3293529) (lf 5435957263) (lf 5435957263)) (node (lf 837768498751226002) (lf 138553901154406) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 745555) (lf 7969822180245194080270) (lf 745555) (lf 745555)) (lf 8523735119)) (node (node (lf 14563877015) (lf 3539327) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 1022425976460066828) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388194831515674) (lf 7010555464011580047382) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1024117)) (node (node (lf 1026919682631049378) (lf 136353804124246) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56629748359235) (lf 1022421579755667488) (lf 56629748359235) (lf 56629748359235)) (node (lf 123709890961569) (lf 8117396144929766834212) (lf 123709890961569) (lf 123709890961569)) (lf 16980549821))) (node (node (node (lf 1384593) (lf 3522871) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 126456320278586) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1022438075651555408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 909355)) (node (node (lf 14027202705) (lf 3424613) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 9371954907919625748556) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262711205956) (lf 6493974571253223391252) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 13577312605488510992464)) (node (node (lf 981886983751221386) (lf 123157382692916) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021045) (lf 1022435872199081998) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321741) (lf 7231844337501482516506) (lf 6510321741) (lf 6510321741)) (lf 8523800663)) (node (node (lf 3825541159) (lf 126459138850916) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575865442498) (lf 1022431475628900388) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1859747) (lf 8117414160427787976742) (lf 1859747) (lf 1859747)) (lf 2089151))) (node (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 119860592590926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893165199) (lf 5682272792713718054926) (lf 13893165199) (lf 13893165199)) (lf 2056395)) (node (node (lf 14161240211) (lf 3375473) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544570687526) (lf 9298239994716249522262) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 14430134423) (lf 8117414150532183326740) (lf 14430134423) (lf 14430134423)) (lf 974965)) (node (node (lf 15033704600) (lf 1753174) (lf 15033704600) (lf 15033704600)) (node (lf 1040447) (lf 1022438071625023508) (lf 1040447) (lf 1040447)) (node (lf 17114603739) (lf 6789140497428692369440) (lf 17114603739) (lf 17114603739)) (lf 16712130793)) (node (node (lf 15637815465) (lf 123156845821996) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 1022420481317765168) (lf 15638012103) (lf 15638012103)) (node (lf 65427989127207) (lf 8560145035292481929272) (lf 65427989127207) (lf 65427989127207)) (lf 138555110064352))) (node (node (node (lf 112161729912970) (lf 3490125) (lf 112161729912970) (lf 112161729912970)) (node (lf 132503030833321) (lf 131956025983066) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595529) (lf 7969687072256372719630) (lf 132505178595529) (lf 132505178595529)) (lf 16980517101)) (node (node (lf 14362542231) (lf 3506553) (lf 14362542231) (lf 14362542231)) (node (lf 1531963) (lf 9298194966416557129828) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584074776) (lf 7674539171474529533974) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2023651)) (node (node (lf 10773132750418941878306) (lf 136353133035596) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14161633475) (lf 1022413882771505178) (lf 14161633475) (lf 14161633475)) (node (lf 53332555735073) (lf 8117414157129253093408) (lf 53332555735073) (lf 53332555735073)) (lf 9187586568371679461560)) (node (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1044959920468590648) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498665) (lf 8117504244514963456060) (lf 57731273498665) (lf 57731273498665)) (lf 3293453)))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 8412724202890844700724) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 1022425980218163268) (lf 121510062301381) (lf 121510062301381)) (lf 9150666052579048063144)) (node (node (lf 3288604689) (lf 3440987) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 138555109113976) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 7674701296663068655630) (lf 14430134467) (lf 14430134467)) (lf 17114734831)) (node (node (lf 12416458905) (lf 123156845821996) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 1044959917515800588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 8117396137233185439766) (lf 121510733373595) (lf 121510733373595)) (lf 958517)) (node (node (lf 6912598055) (lf 125358956118106) (lf 6912598055) (lf 6912598055)) (node (lf 12027736550504451858498) (lf 972865487086747680) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15101272273) (lf 8117414159328276348964) (lf 15101272273) (lf 15101272273)) (lf 139104664395965))) (node (node (node (lf 1646761) (lf 3309881) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 139650460008506) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920481182758551566) (lf 1044959922616074328) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 109412288176133264657432618)) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 8855473095452583051340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 7969714097152671875092) (lf 48934106488855) (lf 48934106488855)) (lf 132507192074449)) (node (node (lf 2214780943) (lf 136351522422836) (lf 2214780943) (lf 2214780943)) (node (lf 138551150198964) (lf 1022405086275698708) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709890977997) (lf 8560009910810986151962) (lf 123709890977997) (lf 123709890977997)) (lf 974935)) (node (node (lf 7046766629) (lf 131956831289446) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 1022413883576811558) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 7010591507102250238000) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 17114800369))) (node (node (node (lf 1155085) (lf 3227973) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 138552290541646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 6936651389728249266190) (lf 53331750412365) (lf 53331750412365)) (lf 1941613)) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 9298185953719744233562) (lf 8120639541) (lf 8120639541)) (node (lf 16577650839) (lf 8117423157731438084116) (lf 16577650839) (lf 16577650839)) (lf 974947)) (node (node (lf 2617548835) (lf 1884262) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044462) (lf 1022408384944848918) (lf 139650796044462) (lf 139650796044462)) (node (lf 14698602703) (lf 7231916398394055458848) (lf 14698602703) (lf 14698602703)) (lf 136905775456441)) (node (node (lf 3959808043) (lf 9298140892434703007788) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 1022438073504071728) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 8117540271112959230008) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3514795))) (node (node (node (lf 9961593105863934074890) (lf 3260753) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1080961229026328720) (lf 125359358771296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178579145) (lf 6936696425724523053070) (lf 132505178579145) (lf 132505178579145)) (lf 15906676941)) (node (node (lf 2214797335) (lf 3391869) (lf 2214797335) (lf 2214797335)) (node (lf 33539064422427) (lf 1022395190134030348) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454570696) (lf 6789122477532624715798) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2056403)) (node (node (lf 95119098552483) (lf 123159127523406) (lf 95119098552483) (lf 95119098552483)) (node (lf 6778593349) (lf 1022424877887946778) (lf 6778593349) (lf 6778593349)) (node (lf 1585320401323032608) (lf 8560145022098342395936) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 1007675)) (node (node (lf 26941055082509) (lf 9298086850338686091310) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 891816086956720188) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227529) (lf 7969876249829001691198) (lf 62129454227529) (lf 62129454227529)) (lf 3178773)))) (node (node (node (node (lf 204817) (lf 3457327) (lf 204817) (lf 204817)) (node (lf 8707709976289488486564) (lf 9150611980239078457396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1044959921273897028) (lf 130306155323533) (lf 130306155323533)) (lf 9150666052578913616040)) (node (node (lf 10805715087) (lf 3318163) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 8486466156383682871372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 981902380672499858) (lf 8117504219226196017166) (lf 981902380672499858) (lf 981902380672499858)) (lf 16040911055)) (node (node (lf 6107389979) (lf 138550008840236) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1022407284896333838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 7674701301061115166742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 16980549861)) (node (node (lf 95668787273890) (lf 138553095848026) (lf 95668787273890) (lf 95668787273890)) (node (lf 118211393151171) (lf 1044959918857977888) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859683) (lf 6789194543922755797030) (lf 1859683) (lf 1859683)) (lf 14093884496544902529086))) (node (node (node (lf 1812045835) (lf 3473723) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 119860458373196) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448519) (lf 7010609501709550452748) (lf 14027448519) (lf 14027448519)) (lf 1941707)) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 9371954909019137376334) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 7231952420594004721684) (lf 14564384979) (lf 14564384979)) (lf 132507057856721)) (node (node (lf 4228079639) (lf 123157785346106) (lf 4228079639) (lf 4228079639)) (node (lf 4228341807) (lf 1022418280415428628) (lf 4228341807) (lf 4228341807)) (node (lf 1135030266232520908) (lf 7010591495007622332442) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17114783975)) (node (node (lf 11342766245) (lf 138554572243056) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 1022421580158320678) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644037) (lf 8117423173124600873008) (lf 134705812644037) (lf 134705812644037)) (lf 16980582625))) (node (node (node (lf 1207006484530044938) (lf 3211591) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 91882494582086001678942224) (lf 126458199326806) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 7969669057857863204878) (lf 62128917192781) (lf 62128917192781)) (lf 7584194605)) (node (node (lf 12080816274) (lf 3473779) (lf 12080816274) (lf 12080816274)) (node (lf 136901614280873) (lf 9372081016405773746266) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510288983) (lf 8560262109091584475156) (lf 6510288983) (lf 6510288983)) (lf 811059)) (node (node (lf 12013838499) (lf 2080894) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1022424877619511318) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465285902542) (lf 7010591498306157215776) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 16712114361)) (node (node (lf 11611234467) (lf 8855274920576303972398) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1022421581366280248) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394310) (lf 7674701321951836094524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211529))) (node (node (node (lf 113259362508938) (lf 3424597) (lf 113259362508938) (lf 113259362508938)) (node (lf 434227) (lf 138553498501216) (lf 434227) (lf 434227)) (node (lf 132506252353681) (lf 7969714093854136991758) (lf 132506252353681) (lf 132506252353681)) (lf 15906480301)) (node (node (lf 3825410069) (lf 3506557) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 1022405085738827788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9150593986187843141784) (lf 7674566193072293806102) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1728691)) (node (node (lf 125906229436579) (lf 136353267253326) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1044959918455324698) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101272273) (lf 8560181050895361425440) (lf 15101272273) (lf 15101272273)) (lf 2056379)) (node (node (lf 97318390292645) (lf 123157382692916) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 972880880249536572) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 8117540274411494113342) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293461))))) (node (node (node (node (node (lf 548875) (lf 3195173) (lf 548875) (lf 548875)) (node (lf 103915460059277) (lf 138550545711156) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827885064449117683724) (lf 1044959920737026108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835916005) (lf 8560280156475442823248) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140973581) (lf 3178841) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 139653278580836) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 7010555459613533536270) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523735143)) (node (node (lf 10268893333) (lf 3441023) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648939) (lf 1022420478901846028) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374874) (lf 7674593214670058078230) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 991349)) (node (node (lf 810742502202319010) (lf 125358687682646) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 125358017388738) (lf 1022418281220735008) (lf 125358017388738) (lf 125358017388738)) (node (lf 1843361) (lf 6789194542823244169252) (lf 1843361) (lf 1843361)) (lf 14020088513050675216444))) (node (node (node (lf 598057) (lf 3309873) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 113262180548666) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 972891875365814352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 909411)) (node (node (lf 14026940557) (lf 3514795) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995749) (lf 8265123241897275113548) (lf 103915996995749) (lf 103915996995749)) (node (lf 7852466245) (lf 7010438369321756573716) (lf 7852466245) (lf 7852466245)) (lf 1974385)) (node (node (lf 119859250946194) (lf 112162266251316) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570810925) (lf 1022424877082640398) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241869901) (lf 6789122479731647971354) (lf 6241869901) (lf 6241869901)) (lf 8121147479)) (node (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (node (lf 1035941177416278210) (lf 1022420480512458788) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1876195) (lf 8117396146029278461990) (lf 1876195) (lf 1876195)) (lf 17114783935))) (node (node (node (lf 13624254603) (lf 3277117) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 138552156323916) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 5903624714399380570126) (lf 131405666967695) (lf 131405666967695)) (lf 1958059)) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (node (lf 3825524759) (lf 8855473100950141190230) (lf 3825524759) (lf 3825524759)) (node (lf 119311441649815) (lf 7231970434992514236436) (lf 119311441649815) (lf 119311441649815)) (lf 132506789224625)) (node (node (lf 1297089471455625232) (lf 139650460008506) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8523341883) (lf 1022425976996937748) (lf 8523341883) (lf 8523341883)) (node (lf 138553499295948) (lf 7969930273233320935450) (lf 138553499295948) (lf 138553499295948)) (lf 13872496543863466164312)) (node (node (lf 12416524453) (lf 113261241024556) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 1044959919260631078) (lf 13490512069) (lf 13490512069)) (node (lf 9003056068993060733092) (lf 7674701319752812838968) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 139654890193120))) (node (node (node (lf 94567664820362) (lf 3375437) (lf 94567664820362) (lf 94567664820362)) (node (lf 132503030849709) (lf 123159932829786) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461164236816) (lf 7010456380421731205134) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8389500973)) (node (node (lf 10201784466) (lf 3408249) (lf 10201784466) (lf 10201784466)) (node (lf 1116994424494424216) (lf 9298194964217533874272) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510288921) (lf 6936669408524805292054) (lf 6510288921) (lf 6510288921)) (lf 2007267)) (node (node (lf 1351717) (lf 125358016593996) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1022405086678351898) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 7010609512704666730528) (lf 1843297) (lf 1843297)) (lf 16712016057)) (node (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 1022435875017654328) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 8117450201319434911804) (lf 1908841) (lf 1908841)) (lf 3195149)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 9298086853637220974644) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301387) (lf 1022435875420307518) (lf 121510062301387) (lf 121510062301387)) (lf 136905372803273)) (node (node (lf 2214731789) (lf 3342681) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (node (lf 680003) (lf 8117396132835138928654) (lf 680003) (lf 680003)) (lf 8523735087)) (node (node (lf 10805780629) (lf 98967589650476) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 1022431474018287628) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853203) (lf 8117360108436166410262) (lf 14832853203) (lf 14832853203)) (lf 8389566517)) (node (node (lf 1026919682631073957) (lf 138552827412566) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 56630687948871) (lf 1022424878290599968) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101305041) (lf 8560118002699601379364) (lf 15101305041) (lf 15101305041)) (lf 16980484317))) (node (node (node (lf 1646737) (lf 3211577) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 131953878499386) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 1044959922079203408) (lf 1695823) (lf 1695823)) (lf 811083)) (node (node (lf 7674638256168252850316) (lf 3457381) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 8486529206778466173004) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711205908) (lf 6789122476433113088020) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 13577312605488510992432)) (node (node (lf 2214813719) (lf 125356405981236) (lf 2214813719) (lf 2214813719)) (node (lf 139100906021037) (lf 1022438071222370318) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389402717) (lf 7674566195271317061658) (lf 8389402717) (lf 8389402717)) (lf 1040503)) (node (node (lf 7046766631) (lf 131956697071716) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1022435873675477028) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 8560136018197622521894) (lf 1876069) (lf 1876069)) (lf 17114833145))) (node (node (node (lf 11476885643) (lf 3359043) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 126457662455886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040714383) (lf 5903633721598635327502) (lf 16040714383) (lf 16040714383)) (lf 2056363)) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544570687510) (lf 8486511200076538052698) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 118211661586583) (lf 7231979442191768993812) (lf 118211661586583) (lf 118211661586583)) (lf 958563)) (node (node (lf 15033704592) (lf 1785946) (lf 15033704592) (lf 15033704592)) (node (lf 8523341871) (lf 1044959918052671508) (lf 8523341871) (lf 8523341871)) (node (lf 15101255887) (lf 6936714450018637217824) (lf 15101255887) (lf 15101255887)) (lf 16712130777)) (node (node (lf 15637881001) (lf 125355869110316) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 1022424879364341808) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 7969876246530466807864) (lf 57731273252903) (lf 57731273252903)) (lf 3162371))) (node (node (node (lf 112161729937549) (lf 3440975) (lf 112161729937549) (lf 112161729937549)) (node (lf 132503030833297) (lf 136354072559706) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353743) (lf 8117261024846317568014) (lf 132506252353743) (lf 132506252353743)) (lf 16175177933)) (node (node (lf 14362534034) (lf 3187075) (lf 14362534034) (lf 14362534034)) (node (lf 34638710399019) (lf 124805308178464) (lf 34638710399019) (lf 34638710399019)) (node (lf 136904298930391) (lf 7969687076654419230742) (lf 136904298930391) (lf 136904298930391)) (lf 2023635)) (node (node (lf 10773348923201055662114) (lf 138552156323916) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8338874188302428700867) (lf 1022418280818081818) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 7674701306558673305632) (lf 53332287299617) (lf 53332287299617)) (lf 1024123)) (node (node (lf 26941055131685) (lf 139649654702126) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 855787289937690684) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642343) (lf 8117540273311982485564) (lf 66528037642343) (lf 66528037642343)) (lf 3326221)))) (node (node (node (node (lf 1597587) (lf 3326247) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 8486511179185817124916) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1022431477776384068) (lf 130306155323589) (lf 130306155323589)) (lf 8855486620552901755048)) (node (node (lf 5436088337) (lf 3473755) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 139654620758136) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 7969849201842958352398) (lf 14430134419) (lf 14430134419)) (lf 16175194319)) (node (node (lf 14563942553) (lf 126455380754476) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 1022399588314824718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569931) (lf 8560117995003019984918) (lf 14698569931) (lf 14698569931)) (lf 16980582645)) (node (node (lf 10847144907794660253730) (lf 126458467762266) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12027736550504854519879) (lf 1022435873407041568) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 123709622460577) (lf 8117423166527531106340) (lf 123709622460577) (lf 123709622460577)) (lf 9335178535360133824700))) (node (node (node (lf 109962438312080) (lf 3359035) (lf 109962438312080) (lf 109962438312080)) (node (lf 97318524510375) (lf 9298122885732774887482) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920480632667160590) (lf 1044959922884509788) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1958125)) (node (node (lf 3422724115) (lf 3424615) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 9150621000632472748108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 8560009907512451268628) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16175194321)) (node (node (lf 4228128791) (lf 138550545711156) (lf 4228128791) (lf 4228128791)) (node (lf 138551150198956) (lf 1022407285298987028) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103322218715) (lf 6936714446720102334490) (lf 139103322218715) (lf 139103322218715)) (lf 17114800375)) (node (node (lf 3825606697) (lf 136354877866086) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 1022418281623388198) (lf 7047028807) (lf 7047028807)) (node (lf 107598678058756990325784612) (lf 8560118009296671146032) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 17114800353))) (node (node (node (lf 1206988890464952330) (lf 3293509) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1450033) (lf 139651802185806) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 7010438366023221690382) (lf 62127843434573) (lf 62127843434573)) (lf 7584194661)) (node (node (lf 98966248267922) (lf 3359091) (lf 98966248267922) (lf 98966248267922)) (node (lf 8120639529) (lf 9298194960918998990938) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 8560172037099036901396) (lf 135804116066455) (lf 135804116066455)) (lf 974931)) (node (node (lf 2885984291) (lf 1966192) (lf 2885984291) (lf 2885984291)) (node (lf 17047216314) (lf 1022418280549646358) (lf 17047216314) (lf 17047216314)) (node (lf 17114554583) (lf 7674638256163890004000) (lf 17114554583) (lf 17114554583)) (lf 136905775325369)) (node (node (lf 3959775243) (lf 98967723868206) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 1044959919931719728) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 8560280143281303289912) (lf 131407277777095) (lf 131407277777095)) (lf 3547567))) (node (node (node (lf 113811198713999) (lf 3342673) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961229026295952) (lf 126458870415456) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353741) (lf 7010483402019495477262) (lf 132506252353741) (lf 132506252353741)) (lf 15906676909)) (node (node (lf 3825410071) (lf 3416479) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 1022398488668962828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 6936696430122569564182) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2056371)) (node (node (lf 99517145063587) (lf 125358150811726) (lf 99517145063587) (lf 99517145063587)) (node (lf 6778626117) (lf 1022431474957811738) (lf 6778626117) (lf 6778626117)) (node (lf 15101305049) (lf 7305793446681575456800) (lf 15101305049) (lf 15101305049)) (lf 2072827)) (node (node (lf 33538393350157) (lf 102266661453876) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 1022425979681292348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227497) (lf 8117450202418946539582) (lf 62129454227497) (lf 62129454227497)) (lf 3195157)))) (node (node (node (node (lf 335889) (lf 3522863) (lf 335889) (lf 335889)) (node (lf 8707655931444491223180) (lf 8855473082258443518004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 1022431477910601798) (lf 121509793800333) (lf 121509793800333)) (lf 909421)) (node (node (lf 11879456911) (lf 3375457) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 8855401037858544992332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973368901) (lf 8117540248023215046670) (lf 5973368901) (lf 5973368901)) (lf 16040911023)) (node (node (lf 120409073868947) (lf 98967723868206) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548349) (lf 1022408384407977998) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 7969849206241004863510) (lf 1810525) (lf 1810525)) (lf 16980549813)) (node (node (lf 1035923583082487970) (lf 139652607492186) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 127007486173379) (lf 1022408385884373028) (lf 127007486173379) (lf 127007486173379)) (node (lf 827491) (lf 6936768496512700645414) (lf 827491) (lf 827491)) (lf 1720444884832141374))) (node (node (node (lf 1812062219) (lf 3506491) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 123158993305676) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 8117414146134136815628) (lf 131405666967751) (lf 131405666967751)) (lf 1941675)) (node (node (lf 10403094675) (lf 3228009) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 9298194954321929224270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 7674674278363839266836) (lf 119311441748119) (lf 119311441748119)) (lf 16175177937)) (node (node (lf 4228079631) (lf 125356808634426) (lf 4228079631) (lf 4228079631)) (node (lf 516155) (lf 846758100450377748) (lf 516155) (lf 516155)) (node (lf 123160135155916) (lf 7010609509406131847194) (lf 123160135155916) (lf 123160135155916)) (lf 17114783959)) (node (node (lf 11879653543) (lf 138555109113976) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1022424878693253158) (lf 5973352521) (lf 5973352521)) (node (lf 128108474179749) (lf 7969930285327948841008) (lf 128108474179749) (lf 128108474179749)) (lf 16980517089))) (node (node (node (lf 1207006484530069517) (lf 3227975) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11216124826914795094032) (lf 131955757547606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192721) (lf 8117243010447808053262) (lf 62128917192721) (lf 62128917192721)) (lf 8389501029)) (node (node (lf 12080840853) (lf 3506547) (lf 12080840853) (lf 12080840853)) (node (lf 136901614280857) (lf 8486529217773582450784) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120901719) (lf 8560280123490093989908) (lf 8120901719) (lf 8120901719)) (lf 679987)) (node (node (lf 11476983971) (lf 113263388508236) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 1022431474689376278) (lf 5033730115) (lf 5033730115)) (node (lf 123159933796558) (lf 7674674284960909033504) (lf 123159933796558) (lf 123159933796558)) (lf 136905641238745)) (node (node (lf 12550774955) (lf 112161863598126) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 1022424879901212728) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394278) (lf 7969849227131725791292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227913))) (node (node (node (lf 927837190414786698) (lf 3490133) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966728) (lf 8117288046444081840142) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 9298240007367613317292)) (node (node (lf 5972893717) (lf 3539325) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1022407284762116108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454455960) (lf 7969714098252183502870) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 9224480056518695862450)) (node (node (lf 99517413531813) (lf 138552290541646) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 1022407286104293408) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843417) (lf 7969930276531855818784) (lf 1843417) (lf 1843417)) (lf 2072701)) (node (node (lf 103915728511147) (lf 125356405981236) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140365) (lf 1022435875286089788) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751456828358694338600) (lf 8117504248913009967172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211553))))) (node (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 7600977391653600460852) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 1022424880303865918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 8560280160873489334360) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731791) (lf 3227993) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 131956831289446) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 8117360104038119899150) (lf 1728595) (lf 1728595)) (lf 7449927759)) (node (node (lf 10805780631) (lf 3473791) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 1022421578413490188) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191309338) (lf 8117315072439892623382) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 8121131061)) (node (node (lf 1026915284316102818) (lf 126458199326806) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125358017413317) (lf 846764697520144416) (lf 125358017413317) (lf 125358017413317)) (node (lf 123709890961617) (lf 8560081973902582349860) (lf 123709890961617) (lf 123709890961617)) (lf 14020088513050138345532))) (node (node (node (lf 1188989886728962064) (lf 3424565) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 26941189349391) (lf 117660227125306) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 1022435876628267088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007727)) (node (node (lf 11879587985) (lf 3375461) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447589) (lf 9298140910026889052236) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973254165) (lf 7969669061156398088212) (lf 5973254165) (lf 5973254165)) (lf 62129722695761)) (node (node (lf 119859250946186) (lf 117659824472116) (lf 119859250946186) (lf 119859250946186)) (node (lf 1423205656064065580) (lf 1022425976594284558) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8389369947) (lf 6936696432321592819738) (lf 8389369947) (lf 8389369947)) (lf 991351)) (node (node (lf 2751782949) (lf 138553498501216) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575462789314) (lf 1022421580024102948) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892579) (lf 8560118003799113007142) (lf 1892579) (lf 1892579)) (lf 2089199))) (node (node (node (lf 10403045515) (lf 3309885) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 139651667968076) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893198023) (lf 6789068429939049660430) (lf 13893198023) (lf 13893198023)) (lf 1859787)) (node (node (lf 14161207443) (lf 3506539) (lf 14161207443) (lf 14161207443)) (node (lf 3422871575) (lf 9150621006130030886998) (lf 3422871575) (lf 3422871575)) (node (lf 135804250415255) (lf 7674692292762348781588) (lf 135804250415255) (lf 135804250415255)) (lf 16174948529)) (node (node (lf 10805772432) (lf 1671244) (lf 10805772432) (lf 10805772432)) (node (lf 516143) (lf 1022431474555158548) (lf 516143) (lf 516143)) (node (lf 15101288663) (lf 8117504225823265783834) (lf 15101288663) (lf 15101288663)) (lf 13872496543863466164280)) (node (node (lf 15637749925) (lf 117659287601196) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 1022418282294476848) (lf 14027399367) (lf 14027399367)) (node (lf 9003074083391570215076) (lf 7969849224932702535736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 139654890127584))) (node (node (node (lf 112159850864778) (lf 3440973) (lf 112159850864778) (lf 112159850864778)) (node (lf 132503030849705) (lf 125358956118106) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858317001) (lf 7231817309306648477710) (lf 114912858317001) (lf 114912858317001)) (lf 7315497005)) (node (node (lf 117657945956498) (lf 3424633) (lf 117657945956498) (lf 117657945956498)) (node (lf 136351858360472) (lf 9372081019704308629600) (lf 136351858360472) (lf 136351858360472)) (node (lf 8120901705) (lf 7010456384819777716246) (lf 8120901705) (lf 8120901705)) (lf 2007251)) (node (node (lf 55528357404707) (lf 126457528238156) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624729795) (lf 1022407285701640218) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800657) (lf 7674692299359418548256) (lf 53332555800657) (lf 53332555800657)) (lf 16711884985)) (node (node (lf 12550758563) (lf 125356003328046) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 972878682836893752) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243941) (lf 8117459208518689669180) (lf 62129454243941) (lf 62129454243941)) (lf 3244301)))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 130304812916909) (lf 9298122882434240004148) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 1022438074443595838) (lf 114912724082829) (lf 114912724082829)) (lf 136905372803241)) (node (node (lf 3288473613) (lf 3359067) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 138554572243056) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107619411) (lf 7010609502809062080526) (lf 6107619411) (lf 6107619411)) (lf 7449731119)) (node (node (lf 12416393365) (lf 1409068) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 1022435872064864268) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853195) (lf 7010591492808599076886) (lf 14832853195) (lf 14832853195)) (lf 958565)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (node (lf 12027664488512367419458) (lf 1022425977802244128) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 123709890896033) (lf 7010609514903689986084) (lf 123709890896033) (lf 123709890896033)) (lf 16980484285))) (node (node (node (lf 1384601) (lf 3227961) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 136351925076026) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 990910671921840216) (lf 44535523106831) (lf 44535523106831)) (lf 811051)) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 8855464088253328293964) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262711091220) (lf 7010483405318030360596) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 13577312605488510795824)) (node (node (lf 2214813711) (lf 126455917625396) (lf 2214813711) (lf 2214813711)) (node (lf 139100905971885) (lf 1044959917650018318) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725987057741) (lf 7969714100451206758426) (lf 68725987057741) (lf 68725987057741)) (lf 7986798679)) (node (node (lf 3288670245) (lf 136354743648356) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 1022438072698765348) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 7674701309857208188966) (lf 57731139018789) (lf 57731139018789)) (lf 17114833137))) (node (node (node (lf 13624369291) (lf 3178821) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 131955220676686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 6493929531958414721038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1663147)) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 11437512784544167936022) (lf 9298167939321234718810) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 16577650887) (lf 7674701299961603538964) (lf 16577650887) (lf 16577650887)) (lf 958547)) (node (node (lf 123156108083344) (lf 1835104) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866543) (lf 1022401787874983958) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603735) (lf 6789194540624220913696) (lf 17114603735) (lf 17114603735)) (lf 16712130745)) (node (node (lf 3154485291) (lf 9298077842039919706156) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 1022431476434206768) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 8117450199120411656248) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195139))) (node (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 797232803100295312) (lf 138553095848026) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595473) (lf 6493974567954688507918) (lf 132505178595473) (lf 132505178595473)) (lf 16175177901)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 34638710399003) (lf 138001326563388) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043081) (lf 8117261029244364079126) (lf 136903762043081) (lf 136903762043081)) (lf 2023603)) (node (node (lf 10773348927599102173218) (lf 139651667968076) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1613893) (lf 846761398985261082) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 7969849211738563002400) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1040507)) (node (node (lf 26941055131661) (lf 9150503890549486485550) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 882808887701962812) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 8560280145480326545468) (lf 62129454243913) (lf 62129454243913)) (lf 3162383)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 130304812884109) (lf 8855446060660679245876) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 1022435875822960708) (lf 114912724033677) (lf 114912724033677)) (lf 9150634525732254580904)) (node (node (lf 5436219409) (lf 3490139) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 139654889193596) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 8117423154432903200782) (lf 14698569923) (lf 14698569923)) (lf 16175194287)) (node (node (lf 14564139161) (lf 131952938975276) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 1022401787338113038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698569883) (lf 7010609507207108591638) (lf 14698569883) (lf 14698569883)) (lf 16712114405)) (node (node (lf 127005338443943) (lf 131956025983066) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504854511682) (lf 990879885596262432) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15101272225) (lf 8117504231320823922724) (lf 15101272225) (lf 15101272225)) (lf 2089087))) (node (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 9298140900131284402234) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448523) (lf 5903624713299868942348) (lf 14027448523) (lf 14027448523)) (lf 1941731)) (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 9298194953222417596492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 7674584206371291693076) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16175194289)) (node (node (lf 4228128783) (lf 1523770) (lf 4228128783) (lf 4228128783)) (node (lf 138551150149804) (lf 1022408384810631188) (lf 138551150149804) (lf 138551150149804)) (node (lf 139103053766861) (lf 7010555466210603302938) (lf 139103053766861) (lf 139103053766861)) (lf 16712130791)) (node (node (lf 7046832169) (lf 138553901154406) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 846767996055027750) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076771388835266596) (lf 7010609521500759752752) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 17114734817))) (node (node (node (lf 1207006482650996746) (lf 3342661) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 62125695688749) (lf 119861129461846) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 7231799294908138962958) (lf 62128917192783) (lf 62128917192783)) (lf 8389533805)) (node (node (lf 10201768082) (lf 3391859) (lf 10201768082) (lf 10201768082)) (node (lf 8120639513) (lf 9298239996915272777818) (lf 8120639513) (lf 8120639513)) (node (lf 9076770979996205891734) (lf 8117504222524730900500) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 974899)) (node (node (lf 11208532131) (lf 2031736) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 846759199962005526) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114554575) (lf 7969786161343779700768) (lf 17114554575) (lf 17114554575)) (lf 16712114409)) (node (node (lf 90067113590792198824411146) (lf 9150395804158429397038) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638143177) (lf 846777891659677752) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288167) (lf 7231979464182001549372) (lf 135805324288167) (lf 135805324288167)) (lf 3383707))) (node (node (node (lf 113811198697611) (lf 3375445) (lf 113811198697611) (lf 113811198697611)) (node (lf 1080961228892078224) (lf 131956428636256) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579089) (lf 7231844330904412749838) (lf 132505178579089) (lf 132505178579089)) (lf 16980484301)) (node (node (lf 5972893719) (lf 3441021) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 1022399588180606988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570648) (lf 7010483406417541988374) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1859795)) (node (node (lf 99517413499043) (lf 126457662455886) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940561512800755778) (lf 1022435873004388378) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1843421) (lf 7674728328156437577760) (lf 1843421) (lf 1843421)) (lf 2089211)) (node (node (lf 33538124849165) (lf 117659824472116) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 936852083230507068) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 7969930293024530235454) (lf 66527500738633) (lf 66527500738633)) (lf 3227925)))) (node (node (node (node (lf 598033) (lf 3211569) (lf 598033) (lf 598033)) (node (lf 8707709976289488486540) (lf 9150620987438333214772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 1022435875957178438) (lf 130306960629901) (lf 130306960629901)) (lf 893027)) (node (node (lf 14026940559) (lf 3408225) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447603) (lf 9150548943038434689100) (lf 103916265447603) (lf 103916265447603)) (node (lf 5973368853) (lf 5682272796012252938260) (lf 5973368853) (lf 5973368853)) (lf 17114718415)) (node (node (lf 120409073868939) (lf 1425454) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064504365) (lf 1022413881966198798) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321755) (lf 8117423158830949711894) (lf 6510321755) (lf 6510321755)) (lf 16443547829)) (node (node (lf 126455112851618) (lf 125359358771296) (lf 126455112851618) (lf 126455112851618)) (node (lf 127008023044291) (lf 1022413883442593828) (lf 127008023044291) (lf 127008023044291)) (node (lf 843875) (lf 8117360117232259432486) (lf 843875) (lf 843875)) (lf 1720444884832075838))) (node (node (node (lf 9597722763) (lf 3522875) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 125358016593996) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858267791) (lf 8117504218126684389388) (lf 114912858267791) (lf 114912858267791)) (lf 1958115)) (node (node (lf 12013707411) (lf 3260777) (lf 12013707411) (lf 12013707411)) (node (lf 3825623063) (lf 8486529212276024311894) (lf 3825623063) (lf 3825623063)) (node (lf 14564384967) (lf 7969822183543728963604) (lf 14564384967) (lf 14564384967)) (lf 16175177905)) (node (node (lf 4228046863) (lf 131953878499386) (lf 4228046863) (lf 4228046863)) (node (lf 8523341883) (lf 1022420479438716948) (lf 8523341883) (lf 8523341883)) (node (lf 138553499295962) (lf 7674701303260138422298) (lf 138553499295962) (lf 138553499295962)) (lf 16577781975)) (node (node (lf 12416524455) (lf 139654620758136) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 1022431475763118118) (lf 7047094345) (lf 7047094345)) (node (lf 134705543946405) (lf 8117504237917893689392) (lf 134705543946405) (lf 134705543946405)) (lf 16712081633))) (node (node (node (lf 95117487743115) (lf 3293511) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124826914660876304) (lf 136353804124246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553310987325458780586000) (lf 5903651735997144842254) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7315693645)) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 8855464099248444571744) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769431) (lf 5903651740395191353366) (lf 66526963769431) (lf 66526963769431)) (lf 111830139851395718072385586)) (node (node (lf 12013854883) (lf 117661435084876) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 1022435872735952918) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 139653010899158) (lf 7969822190140798730272) (lf 139653010899158) (lf 139653010899158)) (lf 136905641238713)) (node (node (lf 11611234443) (lf 113261375242286) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 1022425979412856888) (lf 6107553867) (lf 6107553867)) (node (lf 8781695141208057757862) (lf 8117423179721670639676) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260681))) (node (node (node (lf 113261375783055) (lf 3408215) (lf 113261375783055) (lf 113261375783055)) (node (lf 483379) (lf 131956697071716) (lf 483379) (lf 483379)) (node (lf 8265082710607389065360) (lf 6936723447322287325198) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7584211047)) (node (node (lf 3825475609) (lf 3359103) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559987) (lf 1022408384273760268) (lf 105016045559987) (lf 105016045559987)) (node (lf 1794139) (lf 8117288050842128351254) (lf 1794139) (lf 1794139)) (lf 2007157)) (node (node (lf 125905692598437) (lf 139651802185806) (lf 125905692598437) (lf 125905692598437)) (node (lf 112163609419970) (lf 1022408385615937568) (lf 112163609419970) (lf 112163609419970)) (node (lf 15101272225) (lf 8117504229121800667168) (lf 15101272225) (lf 15101272225)) (lf 68727329235005)) (node (node (lf 97318390292621) (lf 126455917625396) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458639373) (lf 990895278759051324) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751488355205487591464) (lf 8560262135479863541828) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p31967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc7ad4e9983fa194247fc7831d3223fa41ac8351bc121be469886e906b16bc6eb47d78fae20d276dc76d1db61e0a7b2c28b0df93d8e3b981d306760bd2722ce450dbd3d860b48ba49ebf069c5e24f539ea6009a7aec0271ea601727adc6910bb9223e4478901113a15ba432c865080117062d287170c121702456c8d31159173e34285ce8fbb23843ee80269e73118c79c80269e7b009c79e816a9eb322ac47488f69eaf08ec0ce4f4582263d1246bc8f511ae1b7a7aac0270fba2384410825c8feb23bc3fa4f539e921f6a443c88711c23d463ff8144954b14c45524acf959e2aa628f852515512b3e567852b154d3a3608580e48fcb3a343f24f4f88f600d2414c8e91051236647488d90dbd3d3647088868fdf23b43f74f4b86aa092a7a4c8ef0fc93d1e08a8f45814e00d27a1c0a900693d061b784aa9e7f009c0b68f3d900a1f6a79dc52713253ce63ee88e110e13cde1fd8a3e900f23844034f35822e00d2093c7790ef60496093800d02493cce33289cc9e630994797c697049d3cb670a870b0c421e02795c2f91e3e142a794c49106d20e8a793cf030a36194424c84971e4b077c0ed80189e470a241438ec89e431dc413f811b1c56141478fc83f1096226278ec773067e228a71cce39111d220647488809e3702ac01a4f19909620fa45bc8d3116d3a7e3b9833f1d3d3c5e3b9827f067a0bd278ac3a10bb523fe47f88350f371dbc3cd86d705e915c644f85709e2738f44784f11891e140a787c7730236141a786c03304ed3c2e75d86509e1323d444f4ebf8ef60d3c35086510a320fcc1f88ebf06353a862cf8ea09e0f1ca434287989e0b027403d4ebf850e3afa781c6470dee146a780c38d0b9d3bfe1e880349dfb1dec70583191c1a0a1c1448eca9df719ac3e447df8fbe009a705c77b0c9e079c0f48e0a905f23844174833913620ca77cc6810f31231646286329def19bc77ac3ed1dc51f463e888f28faf1f5c47887829de7078c3284ee19dc22202778c901111d1e7e3b7879e9ddf1dec0f4811f06313bb6016803102913bae345879e9dd31a5473b48a38e5a1e723e9c7d311453a560138e9505b13b9e06180ec89ef1a043d044f389b612da139c4f3006213da138c273005609c2772c68d0ede1cb41a4879a9dc71a543284ee191d2241276fc3ef07d6006276ec76f0f023b6e40e8ed98ede1ca4342879a9daf072c30b45d38b3e174a76ac3e31d5d3b4e0e081bb0b85383e2d385ab0339225e44b8e0f0f413b463378e7d043609940ce4e2d8fa6225a240c76f09021e0447887d7111e23fc716448187be1a2c3b786cb0d9e1e6424085029d9f23d44484ecb87e63b2a766c04f023a3b2e1f880189d930fa41f280189d8f1e64240c48111213b1600a81229d871bf4760c04f06d6032c00c4ebf8512006275ec23b04e922d645a89049d7716a42d580189d731cac3cc4eb791f221a646988689d6b1ab4759c8f311ea2332758ce1111953abe33d8e769d5b122c29285029d571a04754c76f0f353a9e2d2871b0ce2170a752c1e3049d3a8e2d286751ced207674c88fe8fab1f5440e48b591d222d2118c1d304613a861c685d29d3f09fc17a42278c4618c4357822708653a7624484b48f331dbc3cc4865911e24044324e9b911e3a6648088f09037234c40d40e7810201fc006802901cd3a5e0cd869d033d3a5641887df91921f7a749c36107490af60dd815703110ace15986e905793a4605381509d1f08340324e8d91de1ff2060c0c1017e1bf2745c28106253a2638c80dc9d0f12ec26086fc9d0b032c28b849a9d07043c01a45d98b4e17643284e8182ae061a1b3c36707c60e8a73fc5a50b520e0273ec1bd0376086a6bdcb8f07622e426bacd751af60ebc6bc4d75876a0eec6ba4e7b888e39e61b383a29c13382473c83a9074e10ec1b084209cf30f141e384209c13111c7044d4b836e06cc6a782091a9539de3bd81dd0ca139d60df803481ab02f406a4e738242048c1878e718a321942737c0bd1cdb043c06a4e6b8ef201940338e6983b219ec733c3e70ca1133e72982588993133c26486fc9ccb044c0a34e638d821212730c20d04ed397e10880649cbb0b9c16f87190575396e03280670cf6086a72cc0a1028d395e3b286c305ce00c430c4e5587aa1d9436086189ca7207c402c8ef1009393e0dd8e4e9ca3044c0a74e4f82ae067a42cc8ed10b139363b68835107a1f5c3e988f1112e141428386cf0c421e22725c1dd0442086c18c80411c93028c03347a18ede1cb41a587a09c8f0f5401a4e4591b223a441c4e438176036a720c02909e938fe24484db096938f648088349c7738a42b74e3992022272240c7d1120511f623e802d090138de22983db080d38d614082ba9c67136c2b74e318b4a1702717c77907ce146a716c76f0d160f7c3cc86d50a0538ae08d82fc9c53384444e4e2786f60062712c70d0cca0c943c14e238ede1e743cf86cb0c3a1e0a710c903106f23d441b4e1f84fa0bd270ec4530add386e1e886189c331dbc44788910fae1f4447889030f0218743cc42e38236074c28286dd05f90b86171802f05c1385e143819e9c2b1dc424585270a05384e1b083c50e2e0e0a708c90111fd383e3e989089c1b146c37d83189c17146c24b814d893200620a5c14b00520532704c3670755184e014802f04ed184630880330c25) (ReplayFast.packedGroup 6 0x35a1d0c69b0e7e0e842ed505b8696228a468c32111a141663ab85daa0af1c2c3c2505583b2087a829c1d9049d41460ec8650a09f046c17d504d89161412825c3750b6d41261408f791d15411e1ef868f0869411618386fca0870f7478750419dbe194281fc821207b20bc16c503b8f0220743ce50399ef20c6281bc5a7206b1cfc37e50338e3e38c2818c62d0a0540863868665204140be01f8018a05b19943c0502b8d161e82814c0e1204f137425b502589ba12aa44bc11b11ce14143158896a047060c2e15021864a1e2280fc281062938ae3478e2aa03b07a418b501b91361d2280cc12d0262347280bc61f0f01405642187f701a1404e3118780a0231f84478500f8066403601784fc89e70384399848909e5402e327821ea013042c07549db868e0cf44ed500787c61572802c1bf0341400e0159001805e0522785c5e50b853b0e08f811d061e3c2a3d2c7a90f4a3b0c73b4fff85020ada109c2130ca13ff608380e49ff7060c33a85c69ff319cc1c14ff786561e527fac6a30ca13fce18183549fe307741894fef85021bf27f6c1e306b13fae32e87090f013fa602480809fcf07747454fe5808601927f1c177043538662458e189fc30d941bf4fdb8e26236270cc70b0a4e238470c850312063f6a770cee1096d3f7e44f889d0fa238443c0861d0f313f7670885031fb718a43cc4fd38bca0e242ed4ed39c5a14122f0c5db0bc218d434e8ed31fa6066a7ecc81d0f053f5e34e85da9fab056c0c24fd382ae170a7e8c36107453d162978f9108a63d1447d4fcf825a12da7e6c7831e260bda7e5c883102d3f2634c873b07920f5c2ed4fc785fe0d527e2c1c103353f0e45888e29f8317943a24fbf8fa221fa1bec67306fa38c27dec8d712053eee16882b49f7338b440b4f998ce23e62292c3750a493ede02380789f6b1f444724fb3838a0b9a7d8c0c31f5f04240724fad8e0617a43a3457191c215c27d5c6131f53072416f4fa7904a1f6a7d2c1e306253e8e7cd85069f430a2c00781209f3f011c0404f9d8bd23a1632f8e848a4b149478888c29f373a6c3c448e19d9e1f444704f998e3638c27cbc0471e093e56023807a9f2714841ee88c69f2314bc7c7c6630f013cb633185291e5a3e3674d87809f17027c03f4f8989c6147c2b74f87815205227b6c12f0ae53d163e9856e9c6714b47194f2d891e14a41ee85029e57072c30a4f2789163c861ef85029e2312ac43d88929e03030c0724ebf8e0a138c3a24ead8fb6209412f4e8586ea16c2730c1d305f9395e43688810969392e04e807e9c57073c4604e1f86c20e9a706c7cd0f9d352e26e874491870f7446149018ef23c9a47ac1e31d7d23be3b98f2a844f1a3c11348ed8ef6392a171c34105c523a62d28f6c91cf0cf479048e18eda3cb246fc72f1e0123760dc8d4a91b7072472b48d58ef63832469c7731c5523463b98e1e8b9f167c2e748c983923d12463c7711e21231608482de91471dbc45148c38ee23ab245fc4bb1d0922f60518e6085f31dcc17c45b18b3a16c23cec76f0f3921e647a8878915323d445447e192021f821afc90106bd22c648088b09013232440447e991921fa2452c8c9117d208e464882290e72324439485d91c222f2429c8e110a51fde47087f69097238442e482b909620aa441c8a5110521f6452887c90d7229443548c191a62312455c8d311a1226e47488e6904f23a4413487b91d221ea42bc8e9115521264248856911b2124461487590922232431c84910e92186424886090a3226c46048479136211a412c89b1049204e44d88129017226c405400b91de002a426c8ef10a12106477884083af23b40eb47cd91da1f32407c8ed101d1b7e46f86de902f237436f47e391b61b7a3f0c8d50dbd18ce46386328787218c1e1435f909a0d7a0ebc81703ad009e3f180268fb71f8401347d98fb6009a3e7c7d9004d002e3e7800a907f20fc425890b1d5122461a2811b05ee1b743b782f90c621b5c3158ea9120623d4448850a9dd71dbc77542f58ee60bd217ec77305f90bde3b982f685f71dcc17d47818eda1e023c4c76d0f111e1e3b687868a0f1dc4283450b8ee2142a281c7710a0514163b885048a131dc428445b38b3a16ca2dac59d0b6916de2ce85b69eb7169c7ad4f3183b23cc2747c0a31d1d3b4e2d28ed29f0b1a2c75c4e8b8ef63a2a740c1bb1d0139560e68e549f07010472f431b8ef60c6a28dc7790a35058e2d5816286db16a41b645e38b4e178a2e1c5a50b8517162d285c48bc3169c2f045df8b4e177a2eec5a70bb9176e2d385da86271dec18943158ef60c5218bc77b062d0c663bd83189c4b1db471245c78b4a171a3cac7750f29170633485c09e071de478147cd8f9a002a7c0c0790092012c3284f7f804e03443fa87da9efb14440924369874e16a41b486fc9ef71bf40668f749ef319240f481e70dfa3dde249849500313dd6324864700a23aea7b9c09f08723dc6025807a9edf19840b481f89e2b1ce434a85a70c0e3c527b6c5ab0c92062410e4d2b822a054267cc7d712d931de63b8cf9027234aa784cd3119fe04e463e47d78a4a266a344c76d0fad17462cf86890e621742479cf0911e517460c985d091ff1db447f4f6b8e1219743c1c76d0f053d9e2d38f669033234c40c4e1587be38527b4c57f029d1e163b687849c3f074c70f4f678c0e)) (q (ReplayFast.packedGroup 6 0x28fc2f48a40a3df1eac3e451ed97222e6432385a50b5600cc1eb83cf03122e6c2108b8d16fa16bc1fc8a3ea3d71e448e5d1e91732472c5ca51e9a3d215b42b58c30a3d330ac2b48c26a37f1e448df51e78c6214228f2c5a50b56071c0c451e388b60dd460a51e1971a477e2538b94a3bb110c41d51db891e14128ecc5a50b520e0a8ebc02b014a02ac47451d590a21f6a8e9c5a70b5212fc1d351d18456096a8e7c413079a0e028dfd1bf0f72255a8e6c2c516a1472e2b38b90a37f46fc4ab51c997622d3414b8bea937316942d389af1372471e2f389b4a37f19e43d6894f065e46fa8e2c10f01b9470e2d285a71262470649785e7125946fe4ad91bb0b4a169c4a9895512a2179c32a91c1186a1d8c8df51c18d0a47045cd8763172a159c89451c18d0a15ac89451bf8d022e64618856d225344a478351bba35a1bac37291a5237605448ded1a70ed546ee8d28d2aa37326842f389a2a20f029488351b79f4e09628dac117006a07240e2821ca367029423f51b1838a06228d7cb8516fa0a5c59951ada34a39428d5c0bd2353010475d51a78b4a169c018802f0c29469601580a7014223a2283c3df0a0d468e1ea86c5234302ac241519f8e361e528cec6810e423aa2811c71f2045466e31a863d049d466615e918d232f19d471844d586c20e0a266c4cd09aa1bf28cac7f501a1464e89080eca32306fc0cf518f81760414074518d82ae06128c5c0a300c936761178d9ca3130a1c0f38312a30f043406c51858bc63f142ed51838b8e071c71851818cf6088280ec11f203944ee381913aa0b31cdc82c86fca2ff028c0558424a2fb1d3c3ad86fca2f719b42398379084945e60538d2aa037406c482512da25a238a0c6c1c5031915c629184e30ae145de4718748a2eb3f643cc48df8b3e237a639c13f18e545ce37d850d0a2e382c18d51719c723e228b7c27b0e661f827b6c45707be1a0c32b85230f0223e447888fb10de3bc43e984331eda141a2f7c1b30bdd45b68ab86aaa2d7042407548b1916223c28b4c8f911561aaa8b3c5171df93d463ee8f50a2cb0f6c21851638be21d128b0c36f0b61457e89c85b2a2bb07748adc35906254566047825900aa3d2440f449f9d5218ac17a429d904e226c46c829d093e1d228abc89b119d1f8e46087e2a2ab426475448af90d622ba8a9c27b0fc14546302876aa29f0e347c2890710de10c28a6c36f0801452e2ab847ca2931a0432c845b0d55451e0e882f4a28b07341734fbb920e2414456889b0b661d1c0b28fbaa2871bbc15a5131a262241a8a0c2811c6a0ad408780d6a27f060c33a821aa27b22a446650bba176241289dc5f10b6144e645488e4a26f04547c351359c223aa2899c223043e05dc0ef8018a26322ac356512f8dda1daa896ce110f3144ae38683210f053ac67588798a04719d481150498ef64122894ceb10d55449e296875d8e161e02063c0c5018e1d743a886fca24b0a5c0b5512381d2448606380c50df9447e01f809900ca019c41d8079223b0f8c3519100885707840cc869d0495107e215863b0845104620f84110ca1446e14381e70631446641987faa22f043406b511590162152889c5cd0329205604a887108be10b441d43958b9a06541ca88611029444604887cea21f18f43278426a21b044c04d8efe8be716440a5425b8fb6209412d45ef82a617bc0ca880f10061f3c2f9816ca1d743ac40147ed90921fb2885c02f09f544260558484a20f10642425105814a120a835c02f20d5440e0d68f5ca20319ec82845ef8bde179c79f50ff806600ac24150fd8bce0dda87dc0c31d194006053900104e943e60508d2a9d6b195c75a50f7876a1f7287ac0ab090643ce0198274a1e319e438e8794a1df103c20d8650a1db03240208307025143ae4078194a1d3032437e50e782b60622872c58709e9438e0dd819aa1c3008c00f802502d6202c3fd87eb21bf03440008054a1bb164c27e50db817a035a172c76905c9434e8698650a1b310ec26883a2a1af010403350d5809a048a869c04900f5434640587faa19f19d432882030b85394e00f802502e2394c12f50cd807201ca41dc03f013201ea3cdc7732196230441d89070f35432e36986db21933aa4863ce2105e943160e181889d6b3ad43c050c3838a061a860c70b0a5a1e1285fc0a71ca142f61de856d012a3ce2566c52d0a4e2b3285dc89b0e8d42e630e8ea8a16f1f8447146d78dae0bd285ac3bd185942ce08782baa1631eac1ac50af983e2f042e68c32a15b202c3ed50ab8ef2157a854c7db10a21802853c03100660b9a84ec02b213942963b286c8a14719943858782a14335646e0856d1b7d427e7da87848b9f1ca476c88b50b9d427601482e6a13700c41734e1f878a387a84cc89b1209425e0a9816aa12b08240c3509385322eb42538ba8a1232d3414c8bb0a11f24dc18f890ea11b08fc04e826e9dbb1c2476e508b88a6293a7f6c3191fda0c52844c6650f0d421e08880dca10b077418b508385120c62840c3b11d5941fe050806ca0fb041c075507b813601fa83cc041024541de0238122a0eb1a347544c75827231d2839c827053941c63808784a0df1224814506d8cbe412a223c44709ad41ae0148274a0d3078c18d50678e421e72832c0cb093600440915063818603a2830c6290a050b3613d82cca0bf1c8481d505d8052) (ReplayFast.packedGroup 6 0xa345a680b301f23b4680a9230908726e460291030cf21b943248795214e2b143de863f0b4e16ac0f5877d0d9207241048ed117622f140d38153129e481408b82e9051a05ac4038843064d440e33c86e5137219243ca90a7158a1ef432385a70b5607ac110821f038a47ac15586c704ca0a340ce9103084a0b9c92280ef022e492c9238b4ca497492c9278095077e15b460b8bc1161e06b41fd8f5ca20716ac33c89b90c9208840e285a70dca1e548538ac5043e09940ce91eb0d8e0aac3de85a50b5207ac92983f707060eb41e79255249a493c91680f924a2495c2b68b0d22062efa92bcbc122062c3a92acb9b15f62ccc5c88b7f172a024402e81ad01fa3d4a929c5a50b520e12928c08d012a2c32927cae313494936902894ea4972d1c60a8b0d177e03e41dd808d035a49263ee87d90fce437e3fa90dea48b16942d38b9b15f62e445c683fb23e225aa853c1130b22054405380a1043d2b1633c86e513721e5432490a7248a086c11081c9158a043c1735227883a0e12562c6f90b4a16a437282bb244e0ba408b8109158210741c04ac18dd61bdc26b85a524922d145a68b3116862d2459a84b30b5e2b1456185ed158149268fe92479836129c61951e1a3c22cca922c16505a216942d391fd12ae25444a989550e061954391915f1f59490e8fe82732472260c4d284dd186548fe42387daa14f19e437289b90f2a19248da90a7247e086c920c2ab23d548fe33c89b90dca1e548da90a7021e48f60e482e6a40b30b42b68c32a36b19242d385a90b1a0f1c1d391070442087c0e280ab236a481401a5157807e01f2853c5a70b52455c85383a4a46715dc29e51578cf226e432485a70b56455c73ece7d033d455e33c86e513721e54919923d0aee095416885a50b4e47f44d289a1133e268c391867f1f5a19548ab86aca47b48ec8e99238a47747f45cd52338cf226e432481eb0efa086c8f5828d0896474c91b9232a47348bc2b691fd186548de91783bf077a30ca919d235246e48cc5ca8b3317222e045bf8b1901fa025c8e8c6a923a148ce919922ea46f2e6c9198c2ca46b48d45ea81a9178948d60db81ad176548ce04a8fa701f21f7442191fd24630c9c6024fa7812a2d2491881011f4d474e1e491d2a46302545a68b390d52097a917d1fd185948b65a4856d168d48ae5a284b3166148a6015802905d1489e018803305d135ee61586a917a52b162d285a7157e2b1c2f88ac4937326e46bd832f0f760b82912c107028d486e08680dca3f3179c54649b99af61ef44dc51f58b9a2ed24dcd21b137235ea511c0bd01b526e62d285a70f7618445f589b923ea47e250dca1f1436179c5114a1d8bd22872911c7bb24431ef48fed1fd1371487e2d78a1aa43b251c1ba8950a43735ec19787bb242d48660968b62a42f248c1698956a2631954898521587621f628d2c7410b4a169c2d591a502a200c4017810d0312185c8e489faa4270f348ec52118b4a169c0e6861700620ba28f5c5a50b5646c2571c5a50b4e2b7e4d085e9133d2b7656f8add0be22b8a56fc5e90bda2b7a6bdcd7b129d46fe2d385a507ae4842729c00d00cd35ee8df87410b4a169c6bd8e5307a647ac908d00d0c2d483e21f83a4a41724bc2f4892ca40716bc5c651ff96c62f141628beaa3ef045c17451eb8f220cbc2d285ab1af6394c1e991bf0e8213f40178189022e042c07790870b520e0c8f5867923fe47dc5ee8b3b09522fa28ffcb4d183612a461a51f78b5216941c186470b4e07ac0dc91ff0852083490591f723fa11a41d2920f07764844901920d17a548469068b39052e2e7a907c1b918262f341da920d81263ab2901c5a50952480c59a520b971a482659984a9173147fe2d485a50706475c32484850d8e08740338041007e47fc5c68b7d235e480e2d7892ca3ff1bdc323851b23fe480628f894ca3ff2d848f9c1331659394e8f58d7b237e1d041978e53006200cc1ea83cd05d203743c891ff24061d0c9004e53a3d635ec8df8741065e16942d385a903d60e0c2718b95182e47cc30891e50c2e07340e586a5175a00bc0d28be517a2037407f809316923ab414b83731ca547ce271832f0b4a16ac61991fd23e606243638c33175a16bc32485a50cf208743c88c310a3e12a44c98b4923563c0a8f9c32f005e03745a4879123e5480e3c89202a40f16942d386c10c21481608491aca40730d42b48b9aa4032e142b48be8a3d719e41978d7b23ae46fc2d285a91a560544018810d0f220e0c27191fea35b1bac37b85a70b52135c840c43b074935ee8df8741065e16942d386791af646b48d28d2b02a200c4017810d0c2e1e442d285a9070642048f591ff982e2d248f9c4a9186147ae3a18be90ace2f82840cc35185a159c6194d7ba3d646fc3a0832f0b4a169c33c81eb0f2235ec84091f323f747ec4a951fda3ee47e28fdc5e912a147e62d285a7136617a44d651f78b4a169c8fac5ed0be229f28f9cc350ad630b28f6c5a70b56067a840c5a50b4e184436183d70c2e1a9401781a5039a070427d908117d215ac5f0508181fe42045df84c3058a2d72840c0950ad62f4c8e99081184135ee3a085a50b4e07ac5c891ed23a635ec8f986110d86185c3528b81005e06940e6809709f62e142618b5101ea3ab28f9d1ed0b4a16a45cd838317222e6432385a50b4e10845c683f923e3))) (q (q (ReplayFast.packedGroup 6 0x70c86282b724be3e9c3de9115249d3e9e33c89b90c92088410f81c31582275c42191fd24be2faa560c9b90c9219e49058ac10442070c10f4ac18cf226e490581a5005e00ac2d485a50dca1e542da838313ae2374375863f0dee169c0f5804121ae46ac75d83f70a72106406184fd1582070c364922f246e48e404a8fa701f21f74438845f085a0e9426b9242958319242d385a9043609ac3e48ac1074e15641d2520b8b4a19e437289b91086192437c85ab24b6482c01480a324d5482e33c89b91086496c2d485a50dca1e542da838313ae23740f5877d006a4884104804121ae46ac75d8419015e482c932923117d6499c5a652218cf226e4421925b0b4a1b944eb88dd0c921be42d581eb0442062414682b7017a044475d803724d22fac910924ea4d349a46028bfd23fa1d0c3de86c7220626922dac9d711ba210c33c86e513721e5432486f90b4a16ac3be802d006200cc1d685b524b6482c935c2210312436c15b52698efa0c9c42287e923f62c4c0468054a49f2fac5f291fd249e1b1c2b68be0a4171be437281eb041201048d582b51d7602bc93290ad24ce2fac5d082992415499e07c8a1f202b405419352658df21b9415a8c0517b2287c90550ad83d6082486b91ab166a107420c8b4d16762d1c5a181b1052616bc07f80952159496e32486f90b4a16ac372821f043646ac92d5263801a035a2dac03313ae210c2da900d24bf26e44eb88dd108607ac3be91fb0b4a16ac6028b7b24be0624930cbb10526248a92fcc050df216942d586e5051a0ad41939095108a2c4c3f4925d811a491601d80548b6b19244dc83ad0066275c46e88430cf216942d581eb0efa086c0b28189051a403407f85b523fa30145ea81b5247f024c91f83268b6b1ebc2da91f5a3f630122dac6f90c920c642cd85a50b4e47ec2da8b7aa01b47ec5f549d791ba210c33c86e51372192437c85a50b4e07ac2f286110d821a943de87af0d86087c10d816523ca071c15b8617075a0f5c8d589d717ca2f842b6894e93af1be432483190b3616942d38ed70b6a2dac0da89d69daf440c4a745b592ae254449b895312b61c8c381877305de0bc476c8907120a22b444d88d90b6a12743a249d781fe48345b548dd8b4a169c46e900d1dae210c33c86e51372275c3ca8589201a192437c88dd222a0adc8628221014634ac8fa50c58b4a16ac862500d8b4a19e437289b90f2a275c2c488dd222a1be442182b70c9216ac10d900d031147d637c86e5056e2e145c48b9b16660a549055115822213f246ec5a90b4a19e437289b90f2a275c92c88430c921be42d5802d006200cc46e9115043e086c0338189001a46be06b82b6a22b0f4c1eb80330b1216942d58eed1736445484a9244a22b2e245c286f90dca0ad45be8293241523764eb83d307920f5c1d680330b52169433c86e513721e5492c85891086191c37c85ab07ee10948fa82b703123bb45c68b8f235e2df41ad8b9b03d623742d78171222a0dda8fac5a90b4a19e437289b90f2a275c92c864707a610942c483c907ae00cc018802d108618fc37c85a70b56421c15a90950d9249745e38be117d62f7c3548a87033e47d292ec5a70b5647bc0cf815117160b045bf5259879e0e0a4ebc67913721b943ca925913ad496e15b8188a4b316942d48385070614e4016803107a205448fd8b9aa49b16942d49226a43730441608bc4a3c3041405d80d693df49640868e91043d275e42186790dca26e43ca91e113ae17cc5ca8b8d0df21b944f782b724361644925c0a7247704340a8521b8b4e1694308923a93df16942d589ef0be62e145c4829505262ccc5be91a5a49606224f7c9ef243646924f7c5a70b4a18445c289ef173546962d385a50c2246944f78a1b894e2d324f7c5a50b4e1d0c50d49d7a3c2210c33c86e513721be42d285a70b561ef4361826b0d8e09b4132819d13de0544083810d056e06244eb8be517ba46962538b3a93af1be437282b7143e275c5e082c516bd275e8d289d7177a487e1628b5aa34b1d0c27191a4943f287c59f82931669287e14a82971749275e2d38a1f13ae129c0c98b3693df16ac2d3819d0c8e16945c28b95171a2e6c5c88b7f0e86487c84a8afb084a0fec55a819313dd487e5c48b850df216943728b7d056a0a4c90f51e1908619e437289b90f2a19240f5821f23c249645c28b95171a2e04081924d077206d4352925b1722025c756525b8b4a1b0420c8b9b0e86290a926cb85172a16942d38611173649343a184191487290c1ba8a80a4b31644086925781420542926c5a70b4a18445c28b9517022e6c5c886a90e862a32925c02f02fa03728f0c6790c9226e410d88430dca1e5437c85a50b560adc0c4802b005e15dc0a891e0a20f1634883510397f215b45fe48439086426e2d385a5039a426c30b48438cf219244dc85a70b5639f44214ac58832019a421c6790c9226e43728795214e210c8818ac50c7e2dfc92586c7083202945c08067007e2c64126822b123d492e33c864913721b943ca90a722062b1431f86f92495210e8fd8842a4971b240e482092165482e2d285a7241624ca859c2e121660b9a923c1b3035a2e72856d0ad02e148c61df83bb18293cf60a98f3ca3f716942d391fb12ad210e88186790c9226e43728795214e2b140f5877d10861b1c20c80a50436435c8f582ab16f6) (ReplayFast.packedGroup 6 0x24dc4a6870f143e1dbc34087290f320bc43f142c78cf21b944dc85b50f721bac1638aed11da035c8d391ba91db19e44dc86e50f2a16d43dd87b90f5a016c163853715da23b40be86490c7e191c37c85a50b521df415b82dd0eca1d9c5dd8383079a0f1420e821f1d7626cc5fa48ed91da075a5ddcbbb0c922bb437586470dca1dac0e291eb05ba2f7c10f8425236a2fd281ecb53153b2dec54e8b4c97eb1bac32386f70c92429a5efc1c50b56169c0cf91eb03d646e25ddc6491776087c030812297772bb432386f90dca08240e190c522fe109415b82dd006a119c2b04aed8c920884476c0611d750b1e2d285a9070a016c33c86e5137216d43d687b90f761e54375877d1776441c47691e323760b1c8f5876b23a640f45ef8bf5052a2d12163c6e50dd6441c8f191bb0df207ac14682b722622bb43b391b50a2223742d285a716a6287c91682c72205478e37c86e523c6036c06b82dd0569478e37c85a50dca0aec81e921d17e22ea414c8b42a07b169481e51078c921be42d285a70dca1d948d380d7056e479410d84a51e560f5449289311256478c49648ed87121bac2d285a70b561b9447691bb22620a348f581d703120af43b58033005e441c27a84c323fe2d4c4aa895123c6251a8ddc0db01ae0aac088876aa2631be42d385ab0dca07ac576851123860adc16e817d033e1d9c89891b984120bca898c6490dd6191c37b821f214f3aec028809d01ca09d426b80770ac53b460238eba95db2d3454e851116f52a7607c81eb01663b42476c6490df2169c2d5821b044223b473e8a9c9547179c4a94a9d8146019c01f8a9d051a036c25281c9118a3ef42d38aa315d93ef68488c04953b028c033803f0c7e19247de81c9153a09d281ed1c3124a24b41ba8c1a9f7b1be437282b512452f668e1920512552eee33c86e5137216d43dd853d0f292d4e8dc899e95db2d4c0998b1c954717344a94a1f96ee15b45ba49ef894a248a0ebc64903ad26ce023844f0ac1210e5ed8bbb058a2d62416c34b067a28ca3f1c48b1f791a9e88191f50c032f842e5c56d17c9123610485a70b5612940e48765033e1232252ca1f17422f6414c8b3a891b11741048a1f03d63d7c2468b4d16862cdc59d8b350b5e054c0e4876702da09d446e8803100a089440787d9222602545a291b5168d123637286f905761bac2469107006200cc1e982df0ed5123650f8ac105322e843b3909286bb021c59442f38df21b9414682b705a21d943b38843246a237422e82f306ba2f345b9809301663dfa22ec3ad220e3e9a1aec8dd05e60b1c2538b7685e748fc59c42c78166405202dc6790dca26e42da87b90f761e5432486f900b646ec85389ef056d075e11090c5043d016e33c86e5137219243ca85a50b52016c11081d7244e2e320ebc05b16fa07ac4dc86790dca19242da87bb0f72086c11080a308ba2e6c0d98aed17121eb43a087950df2166c2d385ab0b5e0eec41681c90ece09d45ca822513660a3415d82dd02e2436c0cf8803101a0c645b28b7f101e22344248153032a1804889867f0b962e3c8da8b910d4e2a8c75d806701760fdc5a88377058e0014246835d094a1f8c17981d6954718fc324803f153b0d5412949b3971226cc14c91c5166526ce2d289fc905b2e6c5be85af17121be42d286e5170a0ad414989fc88bb2df45c487410df216942d386e50eca3cac3b18b85056a0eb41ea8b95052606c45c8810305b228044fd883108ba1f7a02dc9b90b6a1ee43a085a50b4e016c1048b81105a2e6c3b291e5038e2e1414692430c2a06d416c83ad07aa20c45c880970fbd20b64d98b8d00b608245c089b9171219e437285b50f721e542d285ab03d61df40db8a9d170a20b49058189166600cc14a9107140221063548b90905b2e145c48741051a490c16c882d10820c9a54ed1eb0ece0aac54ccb95094e2cca4d9c05b04122e042da87b90b4a169c2d4838307a20f341e28b9b17222e3c72786a916fe1734543405b937219e42da87b90f7619242d285a70b5207ac10f90c52486016c15587650ece2ccc5cd8b951c9e0f045bf84a7171a0e0c1e683c5172249545c785cd1342116c4d9405b851a19e432489b9043e095457d86e50b6a1eb43dc86eb0c8e1bdc37c85a50b4e07ac15b8b8500b62e543b585e51e560f2c1e883d5171e2e345c8842507f6491c06f84b309ae2a6c5518a99153a19fc8988f0680b71ee43dd87410b4a16a43b1925902222e6c5c680d7037202f45b2803b207a1f9c918805b17220fdc8fd52438df21b9492182b7170a03d4923d1e116a1490e155876724732ccc07e8b94a4630fec048805ca44317b453e51fb87a6442255ac5e7156947d6933900d815e3aea7d3d23118360edc6164f5fa48e3d7c5d84f3f8532425a560cc05174a2cfc5f88bb917f2491c91880f90b5e054c04a8f3e93af1b0c30848dd820203e45a448458c92169c2d58e7c908730145e58bd916e22cfc5f881b7012647ac07c80b307760a347bf45b5937207ac3be884311ba275c56085b51f4e40348fa91fb17aa2dec0da8093025a2d8c9108327108a208c12c812f044a2cbc91bc099245f00fc03c5221851a0a547218b4ca41716942d591a49f4f1be44dc88430dca16d410482b51582275c806925f04d647f49308c048b6b2b042da89d711ba210c33c86e51372192437c8221043e)) (q (ReplayFast.packedGroup 6 0x4a9614292a4a58b060c7fd841d2301182e132905486fb182c1be50c9a36a176a30ec61d0c464322961c2330c6210d2960c3d709f93cd60e48f348bbf1a742ef42af821e037415782aca4d70dfc9358382a57f029403652bd8cee1e521d4c3c708760ea2905c3d124154aee07b87dca0670614819818682db06b42d7815302d94ae638b85c2a56f1a5413a47ed804a007402e87ed06ed4ad604f84431f294ace351844e8b7b16f40c452b18cde1b22957c0d701ba003401a817d00c94ab60519286a55702747db47e58fca0512954c0a50832435a4cdd27d132214b44cd420983960822953c04f009a19422eac0a9090910f62ea843d07494a961418018a1c7055c87152a38886027c23f52a18d2a0f8c33686509e87041c7a14fef8ef63fba94fc239253b02747c0529b87b6100294cceb30d5d09461e383a4849309443228248a33f19c48cf52979d161c7494ac63d0f294a4e3869174a523146c2488562a51f1de420d80411e062d8a93fd27f08414a360bc816292770c8c49d4ff99ff2109a211c423084e19cc26a4e139d76384c1b086fd25170a1c00c52898022005424b81210a354a1e0208064a4fb147c93e52858cae44aa941c06103be0142940c53112c549fe33d8065083d49f629389a6a4f71f7c93cc88909d549de04a8f50a4eb3d4c898527380f603ac2a6814e872b01ec03c842d044a0e52938d1d50bf949be1d1869b074d43a606590e8a4db00e40428056a4d719cc2e1526984061942004c00902d9499e017802b028d49968778066a4c304441e980348ec30f2401a47558eaa1d8406050d9878e436292fc5830291496e4308026958b029456252558886027c03d524f8eb21d348905243852e0b6291fc43f00f5088e3a082e08433086431e8222a45315f4139520b8b7a185a172c11705c947ee288853ea3eb0f441c15197830a465c0c451e3883a019a8ddc859072646e625880eaa32b465442d51b586c20f141bf518d879e13d2898c03b00ad441e1d8838ea1e3073401a50df8136053a856c1bf05bd429e3fe8144a12700fc04c806685d30734174503d87a6165427d50158082396a7e8c0bd0b693ef638c82811d0d056e0ad828a97eb2fd406b42ad8182035a150c2ad05421bf2744cf4921bd398e014802d09f939268908e8c9c8f1d9c9148d2a9c830f4c054847e9167235c45985d299f303645face8901812f7e1ea858d1cc52f6630981d920d52eee0e6861696db036415182af0df91a6e34d85dc96d30aa47364b6380860114328439987a6042c1cc4aed8b7a0e02567c1bb231924f649e892d064226c202cc03907f60162560c10b20c52a9604c8064887310e4222865095470f4c2c98484953b0cbc878496192c22b3c2968aa492c3149c567424399f2149c2988960847308e41218650937302cc14b80d0936707cc02c48458af20522353c4491ee116d608880d68ab7112c1d14467805a39021ecc1a702a605ba179c049047201f2163c3c508963f42104c0ab1c8d016e33c85ab0b4e1be432489b90b6a1eb402d82c7001a08241ec82f3017a02ec18c845d055639f42338b4f16d20b145b64467825a04c41aa8b5888bb086c724822085e719e44dc82c7001a08241ec85b50dca1be41798767056d0f6632485a50b56075c033802b0146062410d42f384120b1c057805b0cf21b944dc85b50f721eec3ca86f90b4a169c0f5877d05e6030c1ec81d7051a0adc16e8765153a2d4c4d9847d0a7a154c07543d9858e0bcc0618209001a016c33c86e5137216d43dc87950dd619242d285a70b521df4033802d0056028c1c1861504362f7c3b542f384120b1c33c86e5137216d43dd87950dee1be406682f18a2214f2104c2c700b619e437289b90b6a1eb43dc87bb0c921e5437586470dee1df429b82f10412030c17987650ece0f640e291eb05ba117420c8413236a087c26b917f006a119c2ad445d8efa19e44dc86e50f2a16d43dd87b900b60b1c178820905e602bc3b2876707b247ac146845c891b12cc5b1445d83d6253c46e922d202a440a1ecc6490df21b9411082bb083a10645ec85a50b4e3ef45a9922d2126440a179c0c3001a192437c85a70b561b940f582b703ae1074031841905e6086c73e83d90ec6129437c86e5056e24ac353922c87b3129437c86e5056e07ac22e8ac1215a470c8fa8bea85e71be437282b70b4a0af48f283d8841302bc37586f70c921be42d285ab0dca07ac0668209043e086c20e884517be0bcc0c491e5006600bc3b58399898613d2104c3f703d60e643b287670212072446e82090832104c05581d7006a211414683ad153a123459b8af5035a02347ae448d91ba03443fc87e9091a29d6046805c891b2c242538b0e84130e643b387650df216942d386e503d6123414682bb041240f44d9c8dd143e48b406887f90fd24974462cb0d0ada2c3a246c1c911890e6637c86e5056e075c20e8063091a248a178c6790dca26e43ca8537058e016c2da87ad0f721eec8f080bd05e20e643b386f90dca421c15a85a71c9e0f62476ca730bce29d21ecc5a50b4e47fc4a88aa312a90e6632486eb0dca1dac8e282db021e0aac10d82210146107420c803507b2157c1cc85608fc730342b68c0885e31be42d285a70dca1d943b191a701ba0ad40be861507aa1be432483190b3616942d38ed712a225544a7895b12a6) (q (ReplayFast.packedGroup 6 0x28227c7c5311f1d4ea60338218a74f241445144af8cbe12ba505ca1708aa282a9d2c06b235e011428d53a38e7a1bf29d0c96306ea267a825c2a50df9215e8f084d6895f0b441ba870510ae21ec8258e8502ca1d0c15980cf095d4e7e6a88d0b0266321277dcefb0f293b1e76388c2a193180c8648e30a73b38b4461539b8a6e1e529ccc8d920633b3c818536b8d2a11a436446df8ede1b7a9a4cf032692146a99bc46926d64e3289dc5f1227612843a25135a26a23c2865c9a71fd6267a41cc7790d2e39a224fc839093d1b7e31786df11b23c6424fc905093d3b6676c9337120518be31790caa72f1a5c77948ef8d2e23ba9cac7770d423bca9c9c11f023a3aea879c02d21e54e463bb86a11cd13e362938f8d1c294d9e9b3831a86130c24328538f8c061b229a4c49709324d24328538d8cda11a4995538b992e347c0998d70a7130f341c34dbd8ad636f284ed09d02a14e1e3098e90a6534a9c994439f873e461295ec32b233e2a7438e832b05021e5431e92bca2e3115c8b89382a70b0d3c7d251538e4e454a9c1c51f1e4d4e0634c85daa0a319e402d9050a6ff37a43c88e02a6fb0f3c1c3488f8a56114c44788c29c7338e4461537b8bca0e828a6c5e5229914962458524a6f307648298f051076055c10e537787ce109a9bac745094216c29b9c4dd26e3352c9b7d35b09554db634b8358a6d72a9422753699eee13340664471884e11c4214536783ba0cda9b2d2a50df94d8e18d831705020cda9b0c5af06ed4bce0f18ecb86360c5c14382891d964bca9afc5272099460e38b9182a6bb1c5c3b5512f8dce44ba9adc5e506de38c29acc7370bb54d5e37486ef0ed54d5633992b8a6a70a9c199449d8e8a127489d53518c9e087214ec727053926262a38988853b09ec14e534f8a4e265a9a6c28120d106760ab819ca697030406d4f65802a005c7b2534983ca078400c534788aa4a6a9a2c0cf09590df638f837c90fb19842d84817895621f440b534389221bf29a0c01706f6460a6a5c7051a954c1e3829306a04b122481253378e0a4cda99fc383083d352e3928d4aa67b1154355513d8d0617c432a837508aa44ec89e86aaa67720e4284862d11b14ce60c1932d0022117299bc59f0e464baa99ac5e520454cce34c873b0bb937363b988931132236478c862f05f90a76382829c99830f3c1bf4cbb9b9a32ec66053318c76193c1104423883e0f14211532f8022005409050278e4a409a238c47107054cb67fd902307a20dfa995c3e3084d4ca6874812a9ccf19b473353278e7e3d6a992c66711814c8e0e4826e9b9b330425184a91b9932ee65d84a1197d4c860ee828106520c627f3c3291fcd4c7e0968d0ea63b0d3c98dc1e3062d05ee38f817a99a312a46685069869e41a298ccb6300cd4c5e22e804104414c563f088a6a627028c03653118c6a190c21052bda57a0c6294ad29506314c3e6488d6b026634620bdc6731c6205ec2e1514da29a38c2762c0111d894c361b1837e8b8b170c2e283c506c219cc1bf530b805a4c260188146a60f1c9426e8748a60b17940b285c2a4e30efc9385303822203621cfc39f00314c060529286a5ff3a04125825303864ba297ec24b04921a8c7ca52fb814e051a97cc1cb04ed374e87481229b9f4bd437e4cc19ba633042538dcea5ef02ac13b52f586d6126a979c6fb060e146a782c24b1e0a094a978c287228e0c6a977cec9084d4bb600a926aa5d71dc424588d68b8f170c70d85c6a5d3027413b48b38e66167c1c688b3102e0b2444184b882f705ec71351838b8e460c0c252bda28e38d28d7c04100d514e629c92bc9c6b0a048d780bd1c6a430c15b51af850245040c3802f038a46ba8a1c6e122853f8e0ed8fe2a5cf078c74552e58cba1c242d952e385023bbc08e84911d763fba970c67b08514b7e1f38eae9e2f42cc15a4f138f063c4c78b52dd8cde077410d52dba28e446a85dc5f1217646727b7c1cf1edd17462f485d091df076433786508dab046c3cf879d0c5618a436a88eea5b3207482d4ee98cde0fb47745147801e004c0914fa387ba14a47d15099801e076c22e4fd9a13246727a7cfd91d5111e623c8f4ea25744ac78988d0863f09f418f9146a5af0b4c39387469167167c45950398ef640e2761c77b1d852db60878b6ca0b3169c82c50cf8b4a433a85ec101217940a639990289ef31dec7bc42e38ee60b8a41fc72d107d4b1638f92c49f7b1dec7de514f8d16453a8b3c50d22cd432e31290caa0df1ccc83745258e1e1492474c63711d14b2613f92c8a5ab1a043cf49b981f626e2947c419251d26ce04789b280b3022c02c52d38b0a052a944c3f12511391e2cb8e469e7f069c79f510d839a4432889c1ad222544960d89124a5a30c7c49152cf864a243a470c52711c13eb63918fac86bf16841af520b838e482a7c5c4431f1516f60e385bc887b0f2c21e529786564a5a81ec11520794a0e1f49282873315ec1cc42e5839a0b92576c3d115d939062ca8e40a12f069c84b517b87ca45ea8ebc63723ad44ee32a913a83af18dc0eb48df8d0e237a866c085219942560e190949eaf06f47ab48bf86ca22fa45ec1c911792a9601f8aa4a59b043486d42f3813a0bca26ac3c509a9455e04c9156a5970f3c8ec4ffb8e3e3fea749c3c51d2520fe19f883f1d3d4b260e8833f05e94b1e30286030f91) (ReplayFast.packedGroup 6 0x2a0c54586690e3e1cec30190c9270217742e1837d06ce4f042ec823521c54dce19e82fca6df21ec44d9372a67314b4522516da2da155484f532d92b214c44a352d18a56251a7e5cfcb1fd54a6e1ba9184a33b00a423f51398bd2391489c8ebe9f9717a47e5518588a64a6a76cc67f0bda3b628b6c94d0e4e1c14245916d129e147c4e2516d8a9e427a85bc68308ae1aaa84fc29d12b542666b7813319293f2e7da8ebe91633fac45885d09f873f0c75f450b8ce21c6c271870510f6226c2854f6386de17947cc4ed9a2da3afa6e6c72705a60c8484f8748938b0cf46e6453584fe3d8a285d36f1d7d12be2ce90b720a10a7614e8f1c893b0994958429d8e0a271439384af053a14d4285894c853b271414e833f04fe467c3de849c895f27147e5871d120a226c14e87970e4e1d044a78efb233a138c28e8749129a14dc25787271db2253c8ce894d120a226c2718ebf0bca1d044e28fcb0e3a1e5c14e8efb0a3a21ec483867126e638c41b784ab0db21dcc29b890f03a2251c4a58f9d0aa625227e5ced9120620dc48792d125913b6638289c50cf2241444d829d067e1c9c13f8ed90e3a3f2c29c87bd213212764a8849d12a942663a0818320463fec99c932d213217948da864503b21d1c8c282d122853f2e4a7919d129a3b6439389051136253c75f85e52046138c3a489c5153a147438e829d273612be4a884af128d3b664e2833f04fe4fbc4a78ed90f7a4dec1698fcaa6f7241476c937b27de253c44d930727d94dee9f292d78b3a254276cd3ef129e271433c89031d9e241444d887b053a0cfc13f871b233e147429a9373129a248c4a58ed91e4e4b5c4a9937b12914fbe39389051136138c3a4932585a6248a7e5c9fd093a28024e2c959264a243c4ac89c506421c0448187d1120a226c19f872704fe1dcc4918fcb129a4fc42f2902312a2167432e88d9224e12249f753f19d7e352c9f7c94f27db151c4a553eb86c20e029f4c4570d5d4f9e22d86590d5d4f8634086aa9f3b1a2c7ce53dd8ef2169c34e8e689573115c55c516588a645929c7c691271d4f0634886031c62104c364535b8cc619744b251618d9210842f29160a0831a5482044058d564d6c2025325864627128cec7270e0a43aa8a6c45b229a1aaa8b1c70725ad43ae13f87730a3e122c99250518e06458a503c45b140d40d63ba90509123137c2b746d59122388436a4a4d83b21a5c132824a93931a5c12649c58e4e1c049e548d382a643ac0b7483fa5923c644858f1c853b0a743cb87410f8a0a7418e870527ba1c9c13f833f0dbe122c5378489093f151c530429d938a127c382831d067e1c9c13f86df053a122c4fc8a6b065e1a049e089c8893f0c749f3832f11a62714382833f0e4e09fc3de894f09c61b7c24f848b0912226c4e48a570e8a07442f2883f07421a1453449c591a60fb49f3832f0e0a0c7419f872704fe1e4436f8553090e12248ce89c691a74f9c1978705063a0cfc393827f0dbe121c245848911a6292c9f089c891a70cbc38e8775063a1e44469868b107e074448748d3938a29240e8883f11a61a1432383f307e240d452653e7863a0a7449153e58e0a1c9c13f877311b2122c4a653e38912252a9f0c1d10d1620fa9efc4570add4f7639393caa7b71a2c75453d9812e1f62837d06f131927ce34689f2a79709fc19f8e9f8c3a1e0c74f93caa7af076412653d5a12609324e8d3a71591082e9d389d083f707ec105865093e71a2c4f948178b3a0dd440b5035a54a40d29d3c34b274d4f4e3398ec900320dec21053738e0a4dca166c2d305994f460ee826ea79f14f495e53cd8f561f129e5c61d1e9d3f2e2458fca9d3f23c43158e3d1d3d4f2628c8ec2a0a31a8c828533b83063fec20e82188bc31cfc2f051e784fe0bf289dc7052275373613f87710236373499d91e6a26b03140764fcb8a4e3f2c30f8625226a1e029e3c64304994e9e8378881274d4dc638f93709fa71a447e953c583923a0a8a0c281057602f48a050118b3a40447f5439b87360db29e1c289023a0c529d4c4fd09ad4dc626e870526e1178671891b50bc140d62489034853b0b4c19f827f0e421dcc24f862f05394cb67fd932d2046060c70d80110056072c9d4519d83a2234e19f827f0a360464469879c893b12748ce53c183a220fa459c68711654efe727821aa77b20ec95a8426a27f076489f51e7a3ce0bf2992cf1d2732241431288d8a04f236481382bf857e4c1a85cc77303a23e761ed93249c8b1c147ce48d39c420bf2285c33d04fe1dcc245811b1b9a142c318862d1c8a234a7e5c76d11ae236448188f72171302e13f84dd09121c9c382833d2052302c7e54dcd867a09fc08d8dcca7771c8477c53b98e3a0cac8244eb98d023ae29ccc7710f3224149cc8902a6e712249b953718fc221dc4719370a73719dc9cd53b7a54e0482147c5f10caa1c843828907120a1274456889b0b660a3c3a3450391b2224c281449d8be21674390876f0e0a241c48288ad1136127446c53b58c9e093a9d9c645043d4ec63348e30a75f19bc10e50b9a1721e029d6c66f043d174e34285d29fa71c9426e84891102226c25a8fd31a954eae1a080711929428e19190a2a58f3a6c9af512b8caa2302735c3412255282e77481dd0ef24e5c34b826507e64b7410f883b1cd609340528e4f057a4b1c9584a099416))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8a36eceb3216d141608d904f0dba141244ac54b02b91c7e38f9320893f1a0c24f487d80e22254793465f8cbe2e4c29588ae8c1719bc3054155835e07b40aa816a8faf1c8c2968fca8e3f3b0c7f3415d82ba256a371d29b11ee226c3938ebe89ff1c8427f46538a4e3faa27fcfd920a1127e2f8933c84773bc47ee420b89c6253a0aec15d0416416c4818ecf27ee24147938881047650144a7871d12fa1534837420b84764fdca02894f27b61c74105905b151e29bc2f884fe841708ec38e905b14de057411d93f7280a253c9ed871d0dfe241c48288ad10f6082c24f86530dc617a427f46e3956e2b2433684750a660f9c26e84891e821082329c3751c8a4094564449fa80a253c11d84b10e3a127a105c6e127ee24142e49405129e08ec38e820a89ff241444d8d4b093d082e24f8fd31515057638e93f7280a253c11d815d07ee1f5c9d385470ca505760ae871d09fe17120aed3db27ee082c11d9409280a253c38e89cf02ba28dc2a393a71469082e89d93ba82bb08ec9fb9405129e1c74105815d154e4e9c2a38aa082bb4f6c33081eb0a3a08ec9fb9405129e1c843cb871f0e321c7437f86e50dc61b84336847510fa416c4838905115a226c9ba85e50bd22b543488f5b25ae176c0ae84d50ca2107c1f4918a90fb4fdca02894f08ea19b49ed866103d608ec390871d0dfe1b9c37285490a8e0f9c9f19029084227cc1b78799120e22b4864887d0d2217a44e849cf95ae4e9c2a38aca841708ec9fb9405129e1c7453789cf0652082a4e7c79727ee1c7437486e51fda274c1ac830f0d2e399ca0589ce93a73f9c4e9423ba7ee4f6c37f823b0cba1c842f48f07120e241448188ad11361f449ba8fea847708ec1a59405129e4fb49fb87210f3a241444d888127b61bfc3b7859d204d08ee11d822527b64fdc390834b0f3a240c3e88f6b063a1bfc32e903b120e22b4482889b26ea179489d85311c3250243cb87190e3a1ba43708995145229ac51d83590d223d6c96b815d062508ee1a5895327b64fdc390879d12061f447b5831d0dfe197481d8907115a241444d93750bca220489d85311c325024a02894f0f2e1dbc2ce823b27da409e244902684771c6438e86e90dc228a453589e314761a447ad92d704763e92a05c66f1d85502614e93f6a80f19ec21054058aca1e5c38c871d0f89500e395898aa537197489348af915e4a6a6d5cdb9192208ac6d546d7868a0be2315c79f0f3a18ac36b54018cba3e329ffce150a4e3e6a9fec879113d4fee295848927f520d641a8d8ea7f7136c25548658d0221944784eb78caa14c41ba8eb71815219670887a087bb195428f837507ba230c22d8864a1d71cb487553f98e5638629fbc71912ad3c4e0e883231e254fd62f388de9c67115c89388f31c6517d62fa91589d6f3adc9a353f38a6225aa963d2c7224d4f2e39693ca85c73bc471e82e2a7e31a5c73353ef8cae449a823c4250a893b0e1878ec3262e05dc7664e9b9d36302a44ac89510de411a9f2c66d20514f8e2998e2ea7b71c7c4a853d5898609ca89dc907120a22b444d913a93a7274c105c54704154f063db934f172d17162e2895892730b5449c51d5a3aa17fa147c28f277544ee390913aa72f116c71d538f87920e9a9c0c7390ed53db63868f6ca1e30f54878537b88ae195c2b788f30f014de63908798a6e309ec38988d6a6c31e7c4708902903b207460542358d9219ac3e2415d837a057411a819a9e7b069c79e5341841a4ab295bc09d253a4adc03f532581d6039439c9120a5e30f3c04e8f34a5cb028c13b52d78cda1b2423a87c4a4ef0f8c8b6c469084145869538122a29b1dc47c9848f1f713fd60f18ff49eb34b947ac8feaa193109c9569160a13f3d4c92e506d8d2e076413293d5043d1b561a286d491a7069c46950298ef64e5a7ddc3bb26c139a63bc8e689f1f19cc9a04e8583ce4bc2733c7791ccd3736334938e985f1cac9ed4c258e1e41b22e9c7290ba5302e3858f8e97271c3c7424a838b2e45e23d2c77b0f4927163818fba872b06b41ca461b8056186a467c26526f1231e245852713891df639d93808ca72634298895e8b8b149c4a642d585aa0a742e285270a5a256c4a6861f8a96253a2e2d16d0e821dcc2e2909f0a9609cc4a587ab1815171616a909f12b21ec41b3d201129d0b5e87185c485ab45b49f1870506ce0b5416b894f09c6373449142d785aa0d9c382872704fe1dcc30f88f705ae236230fc7850a170c8449142d58e0a1c9c3b9827f06ce40443be916d0e82194c4a7827309c6142c2cf861f0b4230bc3c0854511ee0fdc43d889b09563afc3a483bb05aa0ddc42a88510bf6219e35287ca8ca70d9c8b6872704fe142c16bc70506ce187c3c088f710f6226c5c984dd260e352c25582d705aa0eec541450b8e0a1dcc80888d911ee1e04329894b26e225421b3d16d0e8230941b382e10a16253c13984e3264a2f8a285d029213d0d9e612909f22da1d04814894f04e6138c4a5850b06ce1f2a285c4e3185e1894316861f213e1c9c3d7871d0f1a4b5c28588671126233c4638955229a253429b8946a0531ec44ac4c258ee61c9c13f870511ae2e4c43f9028972f1ec43db8a8e972745b44a54a838aca2a0c2c4858d0b22309493b8b929507159461785930b2e30a493b8b9686fb1edc52e43678d261ddc2ce859f185e) (ReplayFast.packedGroup 6 0x47845ad49ff858a2d6ca059405171a0b44a0082c1180e2d0c5d482970df21b9415c80fb035616942d389d513fa27fc11f8b25010e1f7c79e883103d60b6494d85e91835502e2d285a7075a50249ed8c1aa8130eb484d83b51d9f3b3c6095405858a2d6c0539224a8031be43728ccb056e43129fbc7410b4a169c4eb53ed807e462a9f1c03f1d1d3f0e2d285a70c223f0c352825d17994f6e0e586c30c294eee92091eb16860a3407c80d0a7530da460949d9867e27629bcc5a70b56089411781a317794dd65f58bb1052630129b3c08701262c7a8fcc5e923f14d0e9a19365825a04bc58a529b8d864a6a3f1c7e317154d7e2d385ab037a067a8cad19517094d0e5a8813916314cf6324863f0b4e393c7a552f98b5616a402380bd00314b0e27680eaa537379497c52038b4e16ac0e0819ea39f179c7ac5195a39a2dfa8bbc03100660b7a796c7091e59453e2d284d4a29b044c16f802b1ca144ae8958c1ca19343245c750b5a16a0f041df8c26a16b42d4619513b876a0ecc61951398b4a16a48e7512b985a17345df50c996fe17345cd50c787ee0e12852c03123b1427e2518b4ca1370eec1e08c16a1072ea41ec8bbc9477043c51d506f822e1d9c173504f8b4e16ac8c843a78b4e16a41d38553074926a64e0852d135141361d28c12a09316bc59acbad094e2cd257acb09161e129c57a503ba47a1b22813c791066d3b7631b86490c7e00d413692b11dba086a812c1c925ed404615491c49fbb16bc5d64eb59d6a2e6a7edc765213539161268358967f129c59f4bd19c8a2f427ecc109006928ce19d8a329f9702a47284fc383961b72664c5a50b5633227e0cb0907fa30527dacb8103e22e227d6c63f0c6e42927b0cb0517e20fec5fc4f5b9f6a3eb25a7cafb170207cc5be4b17969e2c5c0998b649e9f2d9c5b581f315f13d061eb86dc9e4f00b401586dc97b706c40da8b9e974f2e9c5ed829716813c4e37586e50d821daa785c1b50126097a76ec6490c6e087c0be80a500693b4620b83809d9f169c2d484c5074d3b0e1928f609d6b480c5be4eb3a2062e22754c72f22993a8614b8bac9c8b2ce42538bcc9bcb16942d38de3805a00ac30a4d7b8cfe1c2475a4ccb8b4a16ac1038cc98386061a608cd7b186921065cd884117012f7e5d785af18312e4e32385a50c6e16a41e68ad7884e0e12565cb8d16122dcc04680f9213d2b260618ed0956f2cbc608822d17a92a9e7318aa187a6120a547c3d50db929ae0aa90488903195c24045d39e0e22d42e945cf8bce173a52bd3670629292e33a860525712926390851f0e0a082c11d917694770aa416f4a378c1a183c01a4a3587b6453a518c68b26f1181e303935893e71c8c89c49d38e163d3a4e8c3330441273e3c887ca91ff08e47c048af81ca4ea244ac6790f2921f66f28ccb094e37b2439c32303a20d0c365c68d0d951b6677886d91e41206e1e383a68e3f1cac75444ad8e5e12b238ec1550ef2191c1f993648dbf122439586de8e33199478946ff89163f6a371c59d22551b8647887868d131a2417d4409814a2f7a201c4090c42100a36ec5a70b4a185a365c8ff0d961b4486346cb9d521b2c47f46ad867e4b5234cc6570f05194e0e381868bef0a1c0f3831a8bbb2d8c74744b5991e35940998d16895b1a1c75044598f1e3c2c356439181b6288c84143718cba3b7216bc3290e3d0afe3bc9342855f055415a82af0575057639d86990efa0b5c2ee4155851a1bfc9ed93f702aa1c9424484dd02ba1dc422c865d0a4e194c80888f911ee23c4456887b1102226c77885b1095612b43a4874506e202d407d85e91c2a122425a9195072105769ed93f702aa116437f82bf129e05742a5894c8ba333242548de2896f31ec09f8cfc857f122439284dd0eda4a6c296901111ee220444d82bf096d149616a8a2a82ab05544a5855502b9055629293f727b61b744a785d1253623dc44d86ff04161c9c3a285e520a21f5c0aa815d0dc21c645258a6b11f221bc40d8a69068e1df47ad8389031e17da292d3db27ee1b744a785250ba34f6c9fb81550dba253c37187270bd23f0c2e846e38e321b8c9fb86dd0416253c4a5815502ba1c7437f8a8b0aaa1c9c537851f1e4e21f4449838911363f043be4719929615640ae46e38e3a294a36ec15d0a9e252a347c5f10bd22a1a2fbc68f00e24b0a267c2d5144d05560aa815d099e153c1be457185aa28b2267c94b02ba155422c84cf0ae1149694d88f11de223dc14686ff0a4915c69ed93f7129e4a6c4788ef111ee0a3437f85710a4b4e0c292457192724fda267d3db129e4a6c4788ef102ba1ba4267906902324d7c4a644cfa7b64fdc4a7929b11ee0a3437f89e32802149222cc71d12b105560ae87190e3a1a940aa87cb0a9e29820f6c2d5146105560aa93db27ee17c432a81ed08b2253c36e929a88b3057444a854f14ad07b60aa815d03da15442b88a4a83db4fdc9ed85f10dc6253a0aac6ff27b619549fb85f10ca623e445685b31156149c3b6859d051a17dc34183df1d6a1aac46081ed035e116426781548bef05742fb894f0aa2153c52445f7a7b6194c47c88ab11ee4fdc2f88655051a1bfc85b85248b630dcc2fb85b08ae3155c2aa8a488a4b147c271848b10f612ac1b984ad0a4a194c2b888e111e203e444f8ef11f12413404a80b301a21fe443984610be2)) (q (ReplayFast.packedGroup 6 0x2ea40018f57177a27fc11292ab164a04cc5ad90fb21b2305c60983b31e7a1b1c0f58270800701d406786f90dca0ae45d48bdd01f62f341a8800326022c22001c1f300aa3a2400190e10fb10d46324863700b608749548c190a5a24d212cc075019e16942d59401179a0d440c582bd03d6475c5de8259044a08ac7db8b2486a301d4067940117ba1be437282b7060618fc32485a71c9e2ef41628b5b159209341a8446380ea2f7407d882f0fee0b6406884e30162305c87d8b5a816b01d45ee8af10b361ffc400882308c62ea405b828d016902de03a8bdd019e50045e681b501f616942d385ab0b5247940c582bd0312306c0f58bbd006643dc12c8c1304560e9421f8b24816b01d45ee80cf0b362bc42318ba928022f340da87ff105e1ff43fa80fb01a20b6405880b7016a1c9c38287dd16b6235c273940911ca1d12231c7ff105e1ff440287f501f606c414b80d105b2001c05b80b50e4e1c143ee816b02de1f8433088a70b61051e09b904c80eb01d42d289510b4e254c60c81471caa1fc460d894f0bce17a4296895512ae1ee44ac407595962f3472c8b8d012603e4231814700ea1fd47a486490c6e4aa4584881f00aa3a24000828d27762ea410e8299204e2fc21c7c42d071d1fc60a385930b1a1fc272cd06f028d2b2e23180750fea033c37c85a50b561b945658b09008242549a08ba917e20aec14c8e59171a03e480680d09597051c0558acb011a505a565c14708c601d47a48acb00aa00e4826d2b516493f0611f8fb69597051c0f58a8e88c7118c03a8b730166051c3fa80d101fa03c460b839916b5118e03a8f4916e6118c5848fc115962f327e0c08f103e4912565cacb171a0a3472cc1131f512b2e5b984631612051c03a8f4924ba07ac40f8bcd151f072405586c704ed118e2318147014a39442ca858f0fe3305c2518c1888c72e345b98463025e2c92231d1dd028f01d4402904f177a1da43f88bcd03522a3c5c680f91cb208941158b25246e118c547904f177a1fc45e681a9028e2c2440f8aca88c71fc45e6904f177a01d4402876903522a3c5c680f9182a051c72c822b164a0894a0d87dd10e23edc7cf802d005210b485e8463182e15943b384fc9cb33054a0d81471ea92a3e08987f1179a01d4402904f177a1da47a48e59103e015401c8b250136399240fc5a50b5607ac0f990c317511fc6a0987f1164a04dc6039415025e2d6c7d88b728fe301d4402904f177a1da43fa87f117524bec5c680f9103e00fc75d80af27c62fc453ac29901a1207e8278bbd00ea20143b487f11752069c0a392fb171a3d2432386371612109440f81eb00b62b2c53a8fc11832236e2888542903f02740e4908d04ee301c1648b5b021248f43d988118696256a3f8c1c900ea3d242d285ab23d6061c84a828d03d62c24744924501e22dcc5648b5a8ed330542d285ab012e022c0488bcd164a2c249f1909527da2fc45d481eb1e7d051e1d6814680eb413c5de807516b603c4a0787690fb2020c5de807516b603c4a0787690fb20b246039415179a024ca0b47698b4e16a41d681470fe21da460d83b52102304a3b4c1cd0ed22a3a3f8c3ad0dd61be437885a70dca305c1d991ad2751051e2d285a726f2305203ac7f10212207c60388db00ea2f340a3881116124854592823f00f2003407248118fe2236c03a8bcd209a0eb40a381c9021248f45de8811019e1be42d285ab212a2ea472e8153034e22f40ca8a371836173460983c9078e305c60a80fd28321f6290ac7f111b601d45e6904d075a042491e8bbd010a03ac2778c1701fa5072826c14703923f620a3c5a70b5200b404e80ab01462c9460a8b09219a10b4217904c80eb04245de863f0c92169c2d482550352051c12680e5001a4b0c939802d00ea026c04f83a5171a305460980f9242949ce08486490c7e09540a3824d01ca00349618bbd035216942d39273171a03e43ec83ad2812508ca1052738212192431f8255028e0934072800d24e54b0e041809700f6110c60a4147828e020c0478089161248bc5924147977a06a4084941f028e508c3ec80f901fa2e3460b92c3029d508ea0487651835051e2d285a7028e1f641d6940928432eec60d4147821203e40a38b8ca83f042401582e7177a04243b28c1b2812504407e8c172817130c0755379877a3e9c60b87691775236e40f8c070f5608941ac481f82122ef440f822526f208a45928bcd013a236c1a4895a91b7072491e87b304e9207e5de881f11b62f340d4940b182a025c12e941b8b4a169c35286a918361d94308540b977a236c5e681a90212169c72a8c1b2812502c3ec80830126497c5c6540b81f22e34837c5991f95236e19c8109177a18fc32485a70392506c4ad88db2816306c173906f035a1ecc3da8c1701fa1f64041941904ee09d460a81eb04a64ad48ee8e9115955076a0787d8a837072419c8109177a169c46d940b18360b7c83781ad182e03f43ec808328323054363902528363f9c60985cd067e28aaa0dc3c70069506604a8091171a396672c8b08a81f06a40d68bcd281e306a9ecc57f0b06305c60a83bd27b15056a0a8b25013a08fc7db8b73025a505e7328b8ca82b04cca09cb8d25f7044c97d5411835a1f62a07c5a50b4e1d944eb540d96864d7c5de86f90b4e1b9416889ff2802064c5d482b9052e24ba4ffc9ff058a) (ReplayFast.packedGroup 6 0x16942d38463136a26bc3d791f90c22306a3a2c53f078616c411a43e18a7e0f82274c3c3046a13a42d8c7ad12ad0f0e11a85a50b4e1d041e186110d821ebc27443c38e8208d40018b43183616c460b909b0e862f749208ba903660f0c8fe87ab180e000c5a186a50d8e033c5e68b8d012604049068f5503d607cc1168b09154a2c921e1c0031686306c2d88c170e862f7408787410c7e18dc60a903b00062d0c3a18bdd021e1d041e1856d213a2e322d8c2350e8216c41e984e90f5e47f2274c94d0c8e18dc29f84e9183116c60018b430e824452274c4210b610f0e2d285a715b908d61e187410f920f0c3a0823509d230643e285a50b56016c3298ba90e82169c4eb8791179a2fc40f8890e8b6b02ec75d44e9846a253428e86470c6e1b04210894f0a42251a11ac3c3129a16942d38c1b09d2306411a8ae30a4626c42f489b68b63149c554423589d2306460d83c3129a191c2d286370b4e08d4214859b0a422b7a2cdc5a50b4e47c2273c56b12c508d602d83c30e8218fc2739313257e08d2273c4e909ce1582274c3c30e82000c5a186470c6e13a488a853f0b6a00b41e9805b0a7a0034032842489d313a460b4501a4c60192274c20b0785139e323863722d9118e53c852313790f0e1e1895708c60f0c4ab87b90a7d118e3dc894d07c349f460c43c38f92256c2d285a7129e254c4a889550d0a3c1c32a85e7120e306c4558de5234e1d8c3558151182e15b45c6438b8f221f1a1afc28d1c8509762f38c1a84b30434422423d88324afa0b5cb8d019f04347c340b78b4e16a440d40b5821a02ec86f8f7480eb082c27540558a22001e3c8853e8007000c03a8bdd019e06d40d88bcd28022ea2001c003182a01d45ee80fb000e2d6c05880b5161202dc06887f900aa202412c40b780ea2f742d285ab051a0a5c14a8ba917e208440c540b5800e2d6c0588003182a01d45ee80fb0b4a024402a80d1051a0a5c5d482bd058a2ef202ac07517ba03ec3fc87df1f4e0b149018bbc800f000c60a807517ba03ec06780b5016e1fe411e87d9100a01545d48297137203445b980af000e05ac8d48b0903e650345e640558006305411e80b500ea2f7407d825d164a1f647a480b70ff2033c31f86490b4a18dc2d585a928022f341af828d01a202bc00080b300322dcc0208b0900aa07ac3298e8118361b245de824d0d5208ac490435f80ea033ca008bcd17ba03ec2d285ab057a47940c58bbd183607ac8e8425d8006305411e80b70ff202d403a8bdd01f616942d5835f179a09745d48ac916e602cc068828d052a0af48f2818b17e22ef460d81eb042250445848f4906a1097605b87f900ea09745ee435f80ea2f740679401175209764dc8ac916e508f603a8bdd0106025c0458091012a2f345928b09171a501401f8bbd047a01e205bc003182a202405b8259812e022c3b48bcd164a2ef40b8c1bd02cf08f470740b78006305405a807517ba03ec3ef40b5875a0ef41d88ecf182d000e03a8bdd01f6033c37c85a70dca02d40018b73016602dc14682b901a250043fc87fb179a208c4198167164a02243ef83ad05b21d047278bbd027208ac5ad8fc32812306a0b3c09f00ea2f7405b80cf0df21b9415c85a71c9e2ef41628b5b02ce48945c6416780062dcc059807517ba02dc14680b5019e1be437282b90b4e393c5de82c516b603ec06887fb10660b643a087f50ffa50045e687f9012605143ef8565075a13a460b810b098613ea05bc00316e602cc03a8bdd016a03ec2d480b701a21fe44118167171a05c45e68093025a04bc5ad8b25088643647c5809f00f6304c112800d04ba039474687df0d4a469c89d417180ea033ca00800316e602cc5ee80fb016e03443fd88330ff2202405a85a705b24fdc9af8c1b21061b1c2f88a1c82cf01d45ee8167280a4d7c5de416784b22ea40018b73016601d45ee80fb016e03443fc87e9179a059c58481f306a1059e5e68259175202a40018b73016601d45ee80fb016e03443fd88330ff21fcc05a84510c7e16942d38171121a24bc49692bf154a0194231816708322c9401b928f0f9a3064044892907c21f7c28084a307160d7c1e1417184b22ea40018b73016601d45ee80fb016e03443fd88330ff2202405a85a703d605c484b8bbd125e118c9018c1a88c701d45ee80fb0bd20b6212cc0a90b4a16ac12c43518076023c02a40b780062dcc03a8bdd016a03ec06786eb0dee1be437885a50b4e16ac2d486e5052e0a545d48bf1280206248f2818b04222f340198c1b03d62c2404792450fce1f7487b94091826483c7bd400380ea2f742d285ab00062e3405480b7051a0a5c5d48259831200bc92f414783ee243205bc075019e1be43728147057202dc5ee940d17522c243248637179a08740f9890c828f01d40679401179a000c5c68bdd016a09640a38b5a84b302a4912414780ea2f7407d80b101a21fd49ec814a816f000c5c680a900ea033c37c86e5016e0ae47c182b6816f000c5c680a925523064943805b094624d460b852d0b2a24aa001c003010e4132001c07517ba02d42d285ab00060a3414b829517522fc40c582bd042207ac5de8b09016e015401b8ebb0186487a05bc7e70fd6209405b40b58b4a169c0d281b9036a306c5e686c507aa1852001c07517ba03ec05a8147180e05142d385ab0b52118c3f3882104b2))) (q (q (ReplayFast.packedGroup 6 0x17ac87b89b2904700b437b91e90dd61da494384d700b620bc4118989983e128c5a24823805a4a1c02d88dd216a18fc2d286370b562624364909504ca208c7a849898b4a169c5a98953114f0e3445385e7136225d429385491325229e4dd89790a924d3a417c5a50b4e201c4c389851306179c2f489890f7e262a40ac5a500061bdc0b584d502ce23743f087e9216a47a43758c31184220545bc876909ae20bc565481582ce28ec52d91b902ce000c3f091e90fd242d40b588dd24a60fdc615881518622b2c03a854d1076229c59648159e9a20540978b2c959716942d3898713fe261252dc12d16c127fe2f585e924f505ae51d90db147605ac06e49b3825a4d945ae909307ee20520b5c16b00061f843f490b502ce47a44d98a5b23c227fa52dc63f0c6e000c3f086c92482059c52d8f5f1ea1296e0e491ec936705ac92080030fc21fa485a816723d226cc5bd8b7716ce04040d98f50936705ac15492411476000c3f087e902ce47a432485a70b56296c8fe874105b6067c7af8acb0b6a27fc8ec802d1cb626cc13a823f025a04c45ac4acb9ebe000c3f08167001a00fc4d980e513fd26ce85a8167114e26cc5954a5b8b5616a452d80bb114e006401f8b2e82d71fa40b386eb0b5616a4372876b159605ac55491fd01762dec00c803f025e2cba0b5c0030fc218fc37c85a50c6e16ac37286c9212a0ad4747800d02d52b2e51d80dc955347f452dc81302cd28ee8528002834f069c5d94a1d8126023458049ff820203cc5af49b5905e30824d9d27b0962463c9b2498d8202260607f8be4914f04bc0b34823834a383c7af435d812a0d72409d21916f51236619848d1845118e36387ca82cf000c2318166900f263429389808fd3097400141678fd2000c2d285a9163247d40b3435f8b4a169c9ed4167a4262e6c0b38b7d0366169c2d58b91077e208c9658b9510262e0442088a7012e26cc40392bb16a202ec75d803f169e46445bf835f212d26ce04b92f916ca1f9c43889b3136a2e624d9c5a50b52489c1c28afb07ee00ec4d949b5a5962e542b3846507ee0ff48498afa9027208c5c885ab0b5205c45bf881301222bec01f801901762d444da82c5170926d641185a90b562e44409809115f600fc00c80bb16a24b2c5ca8171013a1bac37b85a703923a0c1e28b8f2192135c4bec4b314b5204e0b3817116fe027441192f90c921be42d585a910262bec01f801901762d4416482c517162e1411f81c9021e28ec91e82750632245e3d9835490272e444098b8516fe47848e6481397360efc5be81b316fe245c3ed881300a6054c32481c91d060f145c7911324a6089451d918104dd245e9658b9501ee491a411cb9b17220efc599882315f6024448b897d01f603f45c292f1172925f60b38b7d173606cc2d285a90fb23d244be8b65218e44c24bec17116fe02745648b5105923f045c549179046059c31f86490c6e21043648b4f043a245a4bdcb8b02e22dfc1648b509047424c20e92cb1045229e5c28b9b0dd61b9426c87430ed6229a0b3cb9b02ce2e140dc921317220efc37585a50b5616a437292cb172a1dac0818743114e42546648afb03d60e1404883f71eb9229e31f863710821b2454641679736484c5c885a50b5607148f59241030e0a341538b3325962e5407e882302ce1074849416783d60efc324863715f6087c0488e892822059c5bf4823972a2ccc2518b98903f073474147fd856247923f4c0030ffa1fa42d3842d1d262e3c21788a68ffb000c3fe881f229e2e3a40fc003242616942d4800323ea01bc31f86470b4a18dc2d3881f021a453c2278c2312ee25d42f385e912f225ec41186c8903f01bc31f8647229e113c611897d014216942d390a512ee25d42f385e912f2207c4bd497d80de453c5a28c230c8e18fc2278921011616942d4897d07020f3c60f80fd077e16942d3897712ea179c2f58eed0aca3ce24becb0b12420efc323863f00de113c04585a50b4e0fdc93692cb12ee25d43f38c1f0bd603f43ee49218b4a135460e47fd80de000c375863f0c8e169431b85a70dca0e243fe88a704ba484c2278c2d259625dc4ba85e70bd225e44bd876b0f7e42fc36448d78b4a16a4251838518560fdc20e926d161920ce2d285a71065229e9098b9090671b14795482f986212cc5b0482586461e22411c0a7103f1efc0a8481b8a3a1bdc323851b12e2169c4bb85a512ea16a48fa8b7b0a4e17a44be87bb12f520063d585608ffb191c1c4863f00de114422789488ff702843f847f78cba1c2476d47e98fd2000c2f98b9323b11fa63f480028fe71a148ba47f18afe34aa3f4c0a1261247623f0c5a50b520f347684769818646a23a2c57b226d118e98591d884bb16942d491f4846b15dc3c8854082d7476401880d6816b067c5e1400380062d0c8f08b5b016a08d45c640b58b0a02d20a4cacd15ca147c56a40b580062d0c2318b8d021a05ac12e851116e60524050809b016a2c9409c8b5a84bb052c5c68003168605ac37b86470a364be412e8b2489d3087419b446380062d0c8f0823516b50f8620c854487870f4c88a425da3c204cc5ad423580062d0c096813316e64be4592416b80062d0c274816b078608d44a6825d14f21eb41f0425d846a25342d285a70e8a30642918569182e118c3d687b30ec626c44db825d1375118e11a83c3129a) (ReplayFast.packedGroup 6 0x7c0a7857b0122006c2cb8b90829f007c048801b0dd61bdc0a784d70a9a09442c28b90829f007c00d814f02d60bbc1ae82590b062d421aec58317290bbe000836f0c8e18dc2c6842884b3023c042801b000216942d3858316322e045c7825d02e212cc8648a9b06ea2afa0b5c01f0122006c5c88579184e00042508c2a829f007c04280910b4e16a405b83ab08962ca2043c3c72359007e00f800100362bec1b7814f010e15fc57a414f80020dbc08a8af4810f006c57d8083029d007e00d8afb021a020c0008259162212847b48b0e80370234043801b24a22bcc00f8af7256a04b457c401f811a006c0438af31592006c046816b010e2bcc0b88aff24a20974589838f1616173432486f90b4e2be41ae8b05063228ac177801e86bb006c046816b010e2bcc0b88aff24a20974589838f1616173400085a50b4e332c57e85af14f9007e583823f1f15006e0b580950106007c1ae93e3007e05c45fc8bbf0036172c5ba8003026230222e5c5ab0b4a42545d591ab168e3cfc0f592ac82db00fc001401b812a007c2d5816b0b4a42545d5835d02e22efc01f8ebb015e4f8c00d808310121fe40b68b5d0592000c604416d97f216d453a8b46803f05ac9af808723ba172c21f8b27000205ac12e8b2f0b56169484a8b1b0b5e007c00e8b1d0b9a1f843f485fd11761b1c402902503d605b23f4c1c90b56169484a86f90dca1d0436388bd21651f865958b2f0dd616942d386e50ed62c843a18ae88b97021c8ee816b01060f4c1cc8b1526be2c7479a82c516410f6600f801d101621441ec82d30bf910fe21d8250871f10fc128c5a70b52094212ec3d5106505ae0498a1d26ce02548ee8bce82cf169c2d581a5033e48d2002c10b2815000e11f80788003000c96580030b4a16a48fa825d0002001461981ad209e2f02002c00104ba0e3c002405d8b4a16ac91a90951ebd00160008005035a017412e800302d644e40b387e1177e15b42e547e1a09e09722e5c021003a06942d285ab209e2cdc57f8f5f23d6061c14681eb0fc1001602e8001004200740d2825d000605ac89c81670b4a16ac9028b4d000a47ac0c3828d03d6172c58987e19d12429a3eec09d1f81172e12e8001071f00142d285ab212a0516827923480bb000412e9241000b413c7af400184ba059c0028001021e436c5bb812d23c22d7a000c0050fc2307c0008167000605ac89c8c27012a30cc46e90f7028900064038005161e059c001816b2272309c04a90b5071e0fdc8ec800116ee04b48988b5f0fce1f748f088dc8003000c0b59139216a00144038b0f071e0fdc0b38c27012a16942d580310066436c46e922d0fb23d243fa805700ba00040f580d1030e0a345d681f7204e440a1c7d25300050016001816b2272059c40d81670fd2000c0b59139216a205408085a50b521f640138f4910c20e14001816b22721f840b3856d183a159408086eb0dee0fdc20e8b0d0b96015c9368511000a2ca456484db09ae0e3c2ae47e9800605ac89c8167103605ac0019139216a059c08087e8828b1ffc0a281669037020c1ae9251007e478a40ac167000605ac89c8c2d012a481408090b50b4a16a44038b130fb2009c7a4886323b20e1401683f700ae49b422f8037165e10b403d4807800649340b5425d800605ac403825d02ce263489c90b50b4a16a41c2841d161e2c342b680950fd1201e32485a50c6e169c2d581a5100e06dc0dc81b3035a2f1c5d08bb5030e332c73e4807834a169c2d58beb0356067c5e247e99ea2059a12ec25d02ce02344c6800302d644e485a8f5084bb059c4c6800302d644e485a85a5240a097491687e917ca201c26a8c1e900f06e40b3808d000643dc3f387d90fea16942d585a923b20e1401983f700ae3d7400081eb01a2061c75047e982ce000c0b59139240a0974916808d0dd61b943b5898d0dee169c2b68be10e8606e42e587e1183a43dc3f384db11ae47645948033159247b426b912b158d1f868a780028b97059c001816b2272023450f8921007616942d490f70fce431c02b425d82ce02344c6800302d644e42d285a923b20e1426a803107ee436c50f803b00ae1f9c12e90f7183e15b460e425d84ba06e42e5416b8006484c0b544b98b4a169c25c86dc8c2b06dc0d781b5176249045f545eb839a3bfa25ccf130c2905ae00185a50b5218dc0b5864715ad09760dc81b317c249045d5416b82ce000c3f0816b012a024c1ae8c2b184e2f3c12e84b909462d1a25cc7e1154a016c0b88c2b0c8e1bdc2d285a725f2146c26a912b105d05ae3f4816b097230cc84f8c348973169400186f702d613548ec816711ba1f843f490b523d2191c2d388151046146c2f580df1312488c40d882f0bd2179c9e0895b1e0e1ca44828881100e229c24484b8914f229c3df89990a4e26f2417c9b70a4e2652403d1e90dee191c28d8989100e153441749898b4a169c4cd8ae3134a1ee45a9482f8dee191c28d91e90b4a20ec911882f13fe206a417cb77025e2caa40dcf3b1361201e2d28985105e17a43dd898a8bd71bdc323816700061f843f4816b23b2169426a88151046146c46e90b523d21bac31f86f90b5616a406684d7003200fc2278989136617ac403881b130526ce37b86470a36059c8f485a71342265429389b710371eec3de8aa88bd7000c3f081670b4a0e344b989751036)) (q (ReplayFast.packedGroup 6 0x1341274ed3822a13d2768c1551fed3b3e26d8e3b1d713a8626d93971d7136566ca8dc9052e334a74ec00f1d3931b60af819e81bf037c784812d026631b261cc09d006930de7508c39012a30da750c091011a32c274ec00d05153a6e71092d49d27070401a4e8d920e4b52744c70f21d53a0e71d92d49cfb07448f3497388b6422a4b1c9a312c611544b945b38e1e16ca739c1f71cd716bc4e64ba78e5a0b2a56bcad7174e249272dc033005e13d272cc5af077642a2122c2451ee6194272bc653056939560aa828106564a5271cc70d06424f2a71ac513024538ce2488b8a9c5306d47a842f983a60d0c17c4e1d82aa0cac77d4e1587e21c722b9c57311e61e1a707c2af02aa00bc0e282ad056d0b7e01482de9b9b38e47c44d2185a61c9c3a4486b90d6100236fc71304fa1b7a67bc1c7039a0ae265fc5c11509321e15381849903076c94649e1814a080c5b192648c5327842ac89de8a0718a4312850298eb169438b86fc985f3b4c4514c21a73a228a60dc6752571306607c80930f9d0e3e0db838e982f130c8c74c158a3e225a609c34320e930260e182b4980f4dc448148a39212228a5f8c59d05320a4498a85b697bb0f5424245d78bae393a035c06b00da003482e46738ce61dec3288eaf03d23e3c00c4bd18e9a09625e7c60920452f36020812091bf071416f48b591be22d47c24bbf81c23b843d04bbd81824c0a5d9c76d09163ee470a44ad869212b21a8c08f03523d4c1a846878e5e0e3434383df091e395c2184ba98f7e052a256c19309592e4e07a903f04bd2e36349936c965f013c1fa48e3a2c62cbc4714b8b8eee4e8a256c4ad116a30ba379c6f70dda1bcc373919296ff0f4c78d41ff83fe00bc01980d701ba00540c083829493159452448cf8cde233a37fc7710dfd1f9604687e4801306cc0044b7ba0920002273c3fd09cd127e32a849e96ef1c2c7c64b738cde41b2463c70b118d2d0e34a8b4296cf129c0004b5b8de60962448c521112127663bd8ff4869b0d344ec44b987aa12e2412c665104921160838844964f1c0c5934b1d81e22c7253ac09f247d0fbe1408a7480a30fbc0284003813a000a1cdc49307352d660aa8ffe96a705547f742b582aa0ad215dc15505750ade0aa82b6938b05544e248cf8d2e233a40bc70f102d2d3e0aa8e34872b0ed41ca4b45a54e39ca391c7231db12d0e1f19336966b1dbc7ce4b3182aa4502597c70722a52c9e39090ba964b19649a34b2187ae072c7a34b1d8162034258dc69508d219b41f387790a6e154c9c6842106de000488f8b63089e387c26a8dcd1d1e467a58ad3931e052c2e38a8794961304bc62e4b078a560dd46fe4aff826e04fc67d4af38656467a578cc9b02663482574c7631f312b9688f844e8b1b08e495b415382a61632571c44d0892194215cc15505712b7608480e501d6134c8904ad780022c1c1fd8c0895ab392c226929c959b4b3c49147db81221f6a565c3b7012a03fc3ec4ac9810a1f3a563c2090d8a184a55fc74f0eb643a212cc11104b12aa69c982be953708b41158db09507321c6408229192d224622d8f931de222744484a7d8dea3c8c7794a7582aa0ca415a4a3b82aa0a1415d47e58fca4972028c1e500ee0142284c83d1e3238b447e85090c421e1a515c1e30495287610c821f02b206224ffc6690c124ae24d9c6350c8a08824d2c2571edd263632b8e6a931304dc09f8cf08d970d0c36546078d22181a365c1d30d9525f638593fe91a30d0c46848c39d36230a4bdc5270e16198c7cd88c28c5738f470883450c5524862c487c691af1c247c84249849e3a5c124429b85a609ec14d48a79c3a38a45184815902a10a2318c6570f0d141678786310a0920ce3318fa2905f34a463a8cf69047195c719481b8cf6087240ac3e30905201e07f8cbe8fff0e3474e47e98e4617b475f47e18a32048a2e5c55700f500262d780091f75165e1e293ea8b1b44942bcd0d113710e3e35483bf1ea90d764ec89ec84b3421c0aa82ac83ff00bc01980dd01ae055497641718eea1dec199416d83fe3f920b5c05b0a89007e0b5801f0036052c5a8401f803605ac5a8801f00020dbc32386370b062d740458b1521261644210416b82d605c42c1816c82e305ac00f8171010600041b786470dee18dc210907f2126435c02d851b048630ac0458b2c82e305ac2bc816d829605ae00d808302d605b45c8808b012e2c645c08fc112f505b600f816b003600049548b99235202f42548b3282d7007c00d8b6502d6053c9a1416b82d6006c00f80830c8e1bdc0068065158a016c5cc851b0b8905ae00d801f01062e44045809716322e040b88b7f02da0b245c5414f8b5616a4817401f803e053c0b58259011e006c5c080832476023c177c00106de2f4212cc25902d6021c05b814f0036020c2d3825d05de4d7c7288b51172a43244be8b8e85df09640b5814f00364d7c8ca82ef1d21021e37586f7010e135a177d35f04ba00c408691ad280202dc177800116be129c59842ef8dca1bac3b582ef0002169459a84a704162d3491585af15850bbe5f282c5178109660a7801f011e0214048801b01062e445ae8b29179e05c45df8e51058a2f820b5c01f02d6024400d8b91011e2a0c5e7416b8106053c695816a84a3110c87f416b87a6053c00f808f010a006c0418b191702110c3638482829f) (q (ReplayFast.packedGroup 6 0x7f265ac20f1d31080665a8d871b0a06cc6da41fd87061ddc13987630ece1d343ac87ad0f56119c35282010cea396c12c86870df635fc10781fd04ea194462589291e5b1a9c1294c4b9f92312a6bfca0f0a36362a100c2730cea396c1008ce70a2a362a673cedb1a15317e62f8d7e870709cc3b184670eb21eb467383cf0eee39e427a810b070649ac1f291010cf61eac7c0882e87071ddc10083630706408c1998f230f56295a73cc3cf26fa0dfc60d8363040137568498da7105d370e4ac8951239e254a6d7c0332215369614b89229b47328c5a04d99839630e24a0c9bd12820c844994d3199fe35c409d8d3095372a6c5414d91a3a6093a6c6c3e325c1362e4a8894d129625647968946998f096431b86f90c92331c4934d8980c2018c93f452f95d62fe44a3894f129225644a8852f0e124dea343c2b90d0d331e158821c997b03fc74a4929837a31b2493c0d50d0f295c19942218c6e19241104299a6620acc5fc821305321a1c492892d12523cb449343a3a6660e8c00b819a8593084c1644cb78c6e192410f4ca3923e0cec49b4c45a4fe019a575c63b20152b4631a93b2955b17c42f68aac8bb33f242ec4973994631124b1c77721d24eda109c6a512c625cc22b895c840308041094529a1923ad45cc8aeb0a522b422ecc77726661df473c85d897f319ec2134a2183964ba2508c6550e06457c828415f82be1bf210ac21524d1283e31d93508533283c14c8cc7052e3642507c299052a0a4c65b4a0d8cae45a434c4687941a28845088687141d281e2d384a5140e2eac5fc8be11baa30b234cc70d0d310a666c48cbd0532370a6b1c3c924dd342e8cb90e71ac5338635390d2992704d40998c92988b311465080f5195928265048131025a342a504cd37026a3382503c6a51412115c5034cdf99be48845404d83a1fe4bda65acd87196935ce35285a70c222102693c3d310292c06000821916022f2c5ea8e73173d34466b986a91ad9341609a8d109a03362c0d881b91b310b261648dc51a360b146d742c9859234441608d0485930b0c1648da293230b0c1648da4905f264441740cd819a3aea674c5a91ec9337e2f891c6996304ec6934c6799e21aa46804c5f9ab21aa46c14aff98ce04cc674497198b22bfc68d482f905e25c462f813f19bd32ae6558cb0994703e46514d87836e06bc0da8c4d1b1932d66268cb49ac716ac37e4c4d834a46646264cb5836206e46c34cab99561aa465a4d4f9a9e1aa46b14dd585264702564cac90fde43326c5cd8b036637527a9c1bd00693146644813518a1310e7a98c4f026a1eac6424c419882310a73dc69f2651201e76c880699db33b409a8d40988b03ec07c80f119e517be07985ee98833114097812d188131166508139188937063b187ca989739ec3be499192e2264409b8135189536fe6378cf1027e35426decc7915fe35b2651c0ff01e6328a4f8c5cd13e1026604c8034994b32946de8dc0994b15b42b48dbe989332946248c409ea726240998d0a902b20542424ca98c72192c2134c9f81f23d4a621cc43195204cc64f4417882e2bb27b1c13319d502b605680349ebf07cc4e64e6b83e639aa7a9c0fd01e233f2653c0f30202329a652c133026e329279dc5ab0c6e1be481982b89c63272c12b89e49b4f493c0744c49826a31226d0c0a50909366e26880ec9a5319b493b46758cea1c5c71844fb821613ea673c115231919063bb86410c721dd43e287c70ec61b22632c7772155315631b8647084916fe2df8386989b313462a81b70352369a62acc4d1b3606b46da4c4d835606e40da8da08de7132c379476182161d82617c1b124852efe3958bbe9493122c5244c15891630ba4d7c2d303262e9a4cad08f124526466738d29026631924b8c971027a04c409d8c4c92e320bc097812d18a925ae49b811b129922a64b18973128d1bd629090428d5b251c4a58f9312991a6e79d85b38f72255229ccf3f12aa1ab44838f5f0a720a940b28eff05061bd43298e81121e22b434087730dde1ba40e8865b12a2167437185b307be42e44a6939b128d16ce4a4869b12a6179c2d946f591521ab47af8903106e241c29c82a51dfe0a0c0c0919f0f76147437a8537129e25342458c148deb19c44558869121e1a0432d92c9129e1bd44a348a99dfe3d7c14e89568deb116c8a486af0bca07d47a990328d5b3d7c3568efe8a733bfc0b28f3f1ebe060c54e82790e5a14e44d6859d1e3a240c37a89690a6e26bc4cb46f59152309229ccf5f0e5a3bfc0c186ad120e240c48488ad0fa625443748eff02ca0a9479f8f5f030614e43dd8a9d0a3a1bd437786f90df60a8413c859d12d614dc4b889af132125c632a81650b661be437782790dea1ba42f285e70ed613649ef899512e24474871869a92e316744d78970932b16744ca89af8e1e4baa4b5c94702ca309229cc29d151a26bc3568907115a3d8c29c8c2512d53d8e3cb87c89ebf3cec7abc7ad12b53d4e1b784029e9b122c28193989e7f1ee479dceff05aa255a411c94912aa253c4a5882312b13ce61e684849e370cf477fc281126d100632c88ab10d210047b186aa9de73b247574ee1822602a48784a7d8df229f23cfc34b0a4e122c4709057120623c43cf8ef120c114a629489649db7055482548738cca21ca76cc0fd0202040c656424f8c8e18fc227404d808e) (ReplayFast.packedGroup 6 0x11544a44bbd839247da58ed2a505752c5e8f289ee961344749658d8c95ff010418381208937016c874436586ca126a572c3e7200d2b5e33d82050ca12b261f192b295471b9437c86f71ef52a6e9a18b16924f447c01f80cc82bf057c493812f1ec5249e634812d18b108fe0d58dac81b308fc72540bf81b202fc49348ff889223fa541cc7715fe04bc0968c56947b08349894a0787a612120afccfb18f204e469640df82be037c5848f0883f72a6c54181fb1b7527d69b1833491c308b45644823826a04dc62942a5854a3f52343c0d919f2003403283f48bb32d4c5de419b866e0c62022c5d90aa209cc3ac804510461a9472d82771a561a1c6e088e115821e8c3d585570d3e1ddc092853f1336066c21d84430efa3a940d0891f1536310c6df419ba28e3b1460890e9024641dc76f804d089e066c6b149d199fe04fc63e49cf884a04aa4b9c97312ef35b467d813b1a5925ce63388e90d52344409d8d3291d3354409d8d2291c31eac2ec8551029623842218399105d23862ec8551008a208c3528e5b04ee1a1c6e08557133614fc0a587ab09b2317c80489590cae20bc225877d129a252c4a9894f09162384963872f10fe3f3a45fc6a504e208bc504482385921ed423347618bce2452343c7ad0f6209ca30cc9f505aa280a2f7d2cb09a90fa620f801107d23fe22ecc57d04e61eb435288228a5f19fc34189768a5316244e744d58c6e191c21043f58c6e191c214422f921e095c48f41fb845e367a095c5110a810116022922880c71ddc6e9404583f601143da8e5b025614a43d58062819b1be437b80cc80c71a7c3ac87630eee0f8c86780630f6a34ac3d6874d0ece1a942ab853f09aa0e6422185ef07ea20ba26ac3e31b124b2c26a8ae48a531a943da87ad10450fd633d877712c643a48c48ef285674a9415b4045a4521eac0fd87b508ce0114695811121b6463c849882e853320ec417427584ea4ce451e42758a5614c453d40458f6a119c72d876303f634ac86b9093008a1df43b081fd8f5620ba022c1fb0f6a119c03380452126435c695876702561ddc3d587a704ea07f4085882e84eb0adc15986f9042907f60fd87b508ce019c02290930d4a2a8c008938f0f4e113c3d58763198219d400790d71a56396c3ac876702561ddc8cb8a071ba907ee095857d04e6396c3b387ad03f618dc37c8647259632dc0eb82b702222dfc21281110b4a436c1fa41fb8afa09cc3ac84670f4e1e8c3d587770d4a07ec1e98aa315420e64769867b0aae3b542218e7b105d07ee2be82730eee2f442be82730f5a1d6423387a70f461eac3bb8d2b03f6151429f867b1cd214447c08e49105d07ee2be82730f5a1a940fd8bf907c6208a0fdc57d04e604ac3d687590ece1d8c3d387a30f561a9429481fb0efa46d433a85d91b1507ee3bb90e908ce396c13986a509b207f433a82750a5e07ec2ec84d9053241dc2278ec5271d14be10c852f0aae451c09290d51d16465a0fed37d07463a8c0fe45298afa09cc09587ad0eb21d8c3d187ab210a1ddc35281fd0a5217662ab88228a5309cc33a8d8a84eb1a943278aeb266209d47278f2c83fb0f3c9be8fe106fe408c674412b8d4a04ac2d381fd0a520834965863f0c9215f43d5846704e6396c3b38d2b0bde17647e891e123da092c69345ef8f5615f402d83d3220a2a8c20c855723da266c5e18c0f05822fa22ecc21100b6191c37c8687008247ec62241fd8ec607f2294c12b0b4e16a49c792cb0c8e18dc2be87ab08ce396c2ec811109ea0f4c2128fd10222016c96586eb0b4a169c0f587770d4a34ac843854523c2331c1588f03003e47b413a89610a5208945b08bc3175e17bc61a45d98afa04ac02d92cb0c8e18dc30c839921f610942ec46198256169c2d4938f0afa396c139876723da119c3d5805b2596191c32486f90b4a18dc3528d2b0c322a8c2a28fa7117e081c15c89d115ae2c544b08529026a2d8245fc973003e18fc32481eb11d248d4125828d06521f7c6d192490ff22c7457b46199afe10a22ecc5a507eb15147818d8a825715f409543c99956317c2548d791aa61aa46bb43a3879e4c321c1d147024a0ca40c442c9805a00a427c41fd87ae186401784f882bf037c677412b88ce09cc3a6875903fa04ac102821721ae1ddc87487a712c6194496f83071b9d04ae3bb827303fa1d643a690e90ec6119c3d587a7025607641c18f950592094c9c891011d924bd40af43838eee43a42ab907720a6083c8b042c98eee07642338e5b1f2a414c129820f254e19442ec851907ea005c0cf412b8f4e09cc3ac874d0eee07f48748e5b0ec6119c3528275059219ec95383830aae3b5409543838cf6396c13984670eee2a841d18675070610921d1c67b0eee22fc37e830712c50b263528e5b08ce09cc13a87a703fa1d643a687630eee39e433a838305923edc23386a51546396c13987a70e9a1d8c2ab844f07923b148a3819b24dd0b26233827303fa1d9c87d87630d4a2a8c72d87ab05923f241d1877c859306841644383a1d2146450792f519cd07f63d382730eee0e0c3d5846703fa08143bb82170ca209cc69587630422083472d87ad0e9a1d9c6258d270496096463686869a4f48dc41743838216369a0fec7a704e60e0c3d684670d4a07f433d8d271aff14fc1f3855715421092693cd27083d07f613987ad0a8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c352878b0f961e3c3d58559097605fc403ce630eee4f543d38ce1105d1fee0568aa08f4b003c4674761837a3af2394c0f9100d1c7628f8c148c9703ec61746418cae42da31cc0a118a5176e07c8ca68b23164480144bf838a321a1f5c6ed16b50e6e1f5839a880b196420244af861a1e9222cc71b08b1126e0099368890b1c0c2574439811a49d21c7c097071d0e7e39f839e8743055497143838ef6384a1abcd051b890bde1d080de83fb4e7c4c48c4f026a31ba0b8c34505ed02b63b380ad02e2190439c825909e231346088fd11e060d9a0b8c6a502e211f42a984ef0e7202b427887451b42121404f81fd12c21f1c3bb878b23c20ab45b091f3173107f67e8877504b23dd405d8a9a82e302b435284ef02e20294882864b088905c605684f1189a13bc31c40ad897602b43fd81710e7213c43528c4d0f1619041ab87c70aaa07f421c899b182107f635287c70ab220ec0fe435782e21904352878b097602b43fd873906ae0e0c21c85ef00b646ba21cc6fd21d22bfa1c1c5531076130c25d8e2f0426057a1abc7ad02e21904352878b098612fc25d80ad0e7215841ab90ed1482364474343578f5a0d5c55a87fb2126057a1abc7fb0c821a943c585ef0dfa0d5c19682ff154a20ba1abc56114822b241ab40ad870602b41e4c55507471a943e3438389e231340b883a302961c54056855309220e0c39c84ef09861de410984390792011c24d90e918b2048224dc001182212a45a344399cfe330462c928887930f241618af087471c54056855309221de41c181710e7213c428d8f0307460fcc1f886fd097e130c5748c4d0e3a052c32185db0c9e084c0af80811ee200ac6858c6d141e092c17f8330874312ec0bfcc59024902b635283a1088a0e0c21c87ad09e231341d0817102961e3c05686410d4a1e2c39c84d90976130c0bf8c5906ce30420bfc49b089205fc4b988bf13b20144066449b9ef60bfc417443989e231340b8812506ce25ac47640ad8d4a0e84056832d088902b61d086a5088a0e841c184c3024a052c3d684f1189a05c427784d9015a112481a8c1a815b02b406f8c4126fa106e2548a8287d31ca476343a187061364447438382e21a941c193770aaa0e821c1c14b02e21a941c1932b0ab20e8633b87c687070e0c0b88ca909de0fa42f787390d4a1e2c6e9817109e231341d086a50f8e1e2c65484ef07d2281c0409069069e3c8c53443a1883e0cd41998bf920460f9492c43838f5a15821aec35d069a28ca0b8c6a50f161ce42778171014a44142a9838315ae11121c1c4f102e202940a583830df20e8415c82111cbe2a94006840f81ca2a6a1d0c3830d4a13bc0b891050aa60e8419b899b04222fa45a58da5175d0e861c18171029629042618a9a87071a9427781711b42106c882840f014a0e843e387770d3e0e0a1d0c6a509de05c48828da10836103c052877508820e0e5b18ab682e313c462684ef0d4a05c41d084390c6e169437c92cb07ea0ae440a847d0056154c1c18f3a88730e840b886a50f1613c4626873909de126c1958439024a154c23e449b87421a940b887c70aaa3ef40924439824e1e3c195932f024a12441f38edb24d610a21d0c6a50f161ce427783a10c6e1bc437c86f72596205404f84c31ef50e860b886a509de10e4242847d013e154c1d084458ab21f1a1d0c14b0d4a1e2c1d08c688873052c35284390f8e1a942ac849b03f910e60a5832b0f5a0dfa1d0c77509e24c921bfc4c318ce110c1aa882e82e31a943c584f1189a13bc0b88439088a121423e802b013e154c1d08125228e3b14181837f0ab2465c3e38ea7065a2a8c31f80011d4a247c0d0876103f612a459c4aa38aa6049435283070f163a1a222c4390d4a1e2c0b8873918be43a425d8e8718b23e8217bce9b05ed10e60b8814b0d4a1e2c27884ef088a0cdc1998439090a11f404f91d70aa631da21cc1dd0d4a317c33d8a070872126a503c6a50f8e155462f8caa83fb130c0fe444582e21a943c78aa31ee6126c04f8445140e317c7c089d916120cc2551c7ad0f1e1ce466386a508fa05c40a5878b0976130c21b84411ef62a8c3288305066207641abc357105d331e3d6817102961a943c58c5f18ce154c655c4f118ef4c94634c36701bd319e25d8e2f0ac12f4618183528c970444843832f0a01139e61684e7162518e63ac8111210e035c158801524d60fd45e886390c9610a262fd2cb07e905fe19c817e8b873c6c76d82850506170c977937d042637c42548cce989b1d8c960488f928e253c4a6888f12912a8635287c88937027c55041298eea0cb424d812884033134100478b8f161d643e54c598ef6411256dc51f15b50b0e968894e85830b0c1608d0695af4c0402d877521d20104943832d02512ade56b80649563193c0b18ede955b4ed49a44a6997f2443c4fa4a67955a2ac2520c83b246e424c55283e3206923b64768d46947f353c6ae426184c6098401a48ed9a721aa46a44521947e23b42908a670bce29a251fca3f0bce29023b0cab704ae1d8260dc95b126e05fc1a1891e82ff256c4a78947156a25342908e82815b306c0bf82110159315e75886ae8cab195432d89cc956b251c22d894e8ec31d844e64ab1956a2ac2629ce53222d312e19a833304220ae22c5c58b21f109161228f809887310c08b82b698870adc7d982ba88ab) (ReplayFast.packedGroup 6 0x11da344d357056917fe6f68d6b0ada37aa23bc47708e600d22e4c0312339170e3b286b10d72182415a865102b2194a255c4ab0ad215ac6f443a98abe0ea47748562875307ac35285210b8637b46b587c5020215b43a08deb0d8e1b046dc8def01260f0412fc1b704be208442e85ff0b920ea487b8de68bbb06cc72c45c38f8a19bc2af87790ac60fb434a8901254e256494493b7017a2afc15985b392460c8449b45218a5a2562277c7791ded13060bb82ae897741ac7d444ab9ad2159c6b343a38d6a0e8a222c66f1dc5109e21389be888315c4546429d853a2702213c2d512890fa600083ff07f22c321e4c51f1e990e8e35e865085e71994179437f87ae0f4c36442f383a21a2213ac2751a610a9615281350266325a152cd1f026e317213ac275026a04b46a1427599de04c468f426d87a64a8a135c00107760ebc61142698bd23d62103c7210e0e416c169901a815b02b404285b2815b09a405684ef040e476437c84f10e820214135826d1e062c547e887630ece0a9462583f525022562136c0ad0f66256c134831d07d22992135c269015a13bc103863f0c921be431b86e509e21ce429f85450aaa256c3b1826d15520c7432486f906360ce42d285a7134e26843fb899e84d3081c134826b1e063f4405684ef23b21be42788741010a2c543b18767054a312c1fa827484d7151428e8207015a09a42aa895b09de476431f86470c921be431b85a70dca13c439c831d09b21d8c3b3826d1552154c18d833906fe15bc22886c918aa332c179826b22fe140415c437f913e22743e88e111e0e388c7758abc84db0cd4199826d0d92106423b821d02fa00d2134c53f040e266c0a58b99003602b40008741010a1d8c3b387b3186a2fa40dc80ff04d2332c72c8bae854b30d45f481b90c7e18dc19a833304da07ac14686c917a61d145cc80ff207e3c2a134c95b015a0c74152837e840f02b43dc8269015a081c27884ef1f7a0bce135833684d302b43dc80ad040e13c4277826c84cf099c134803484db0cd4135c26b04da00d2103c2070f6602b2103c0ad0f72253c10384d905e6154c4ac870b128e3d144a442f392b602b410384910e720c741f382f316a64f9419b92df0d22256486088f11c223b9478389e885e70c744ac90c111e218ac49b4207815a1ee4056820705e629941bfc31d14de0cc696c90c085e702b4103831d07d20a963cf82a507923c541988a8b06fe2912152d3831c5a24248154207863a1ee453884d90916081c573870b0a4e0bcc55d833105490bce293870b09163c844be88930cba21ec57084ab06de1702103c2f309b22a5c1d1870b12fa081c32e836f197d0fa63cf8a7a87931e7c52943a3952e29c452a897b0662291a1bfc68507d10cc63b182f78cda4daa179c52d15b50a9655586630f1223dc43d84ab06de0dd42e08ae084c30b6c01a420789163c449c140ad92aa021635280ad010a081c433805b0791081e0428207015a13bc15282f30d4a16942d38f2b0ece1e442589179147a0bdc2a98ab504c10bde2d385a9074a084c000836f1f4e30b46158be1161a2e4460e81b901fe0ffc00d88be85e700041b786470c6e1e4421042a58d4a02142d280ad0b4e13bc795820700020dbc66583a3054a28f42a2855512c230d46158b1117be3cda152c00106de191c31b8989084109862d285a7185a1484615425390262e6a103c0ad0d4a0f4c8d08559040d090615c8336840f1a9405683d323420214055845100020dbc31f86470c92169431b825512b61a041d1805b146609c432a8f530f221abc40a88cb154a3844129833925a9021604285590d4a1f240428553015a45e417987750e721c5425d84c31d0e05fc7e382070d4620bc04e878f11fd081e3ba86a504e2083c56a882e810b1a9417984c1010a155425d87ad0f56201a042c44109820bcc3ba8241015a1a9412c82a503d6083c106820705ee1f243b1876709de13c4753838704c22b54109808485ef109c20f878b0f921d8c1b183cf24d50a9617987750882090405686a5079213bc38a8e870f1e1d8c1528ea705ee28f4056824105e61dd422084c104b21a941e484ef04e21e3c3b187151d0e0a9475382f7097615847e3837f18b20cc21bfc25925e60cc61bf8330854b070c15244418f220bca042c2c301090dfe37d8f1b0426170c6fc42f785ee462c2ee801124b24c4211ccf7104710bde1bf842685e70bcc352844485e71a9444780ad22f21a9429f899b0f161f1c3e5873d09de13c425d84c30f5605fc17b82f31c9609844fa43e58d42078c49482528793184c7318f0d09f902166808dd1193630fc6cb8e051bfa335c04283bb01f60a5c924437f87ca4cfa120c7450d4a02b41e991a122120f8c50786770ab228cc1e487750976130422085531d0e05fc32883050f220dfa11bc23704821942519c613206a41aa507c6a5015a0f4c22291a0940f195c94c863087931c5427e40ad879202b24c4c5550a7d1e4e3c991fa92e7154c29e48ed90b20e4a467c7910a8922fe3ec8027109a21841ad90fd07250f263c883c90a7d223e2aa87c68ff700041b7910507ea11f22f7c0c320f1139e2488e2e815b1fec05686a50f96016c3e4814b0b4e16943088e630ab22a9c2f78d73182201b466f84e68ff71fec05686a50aaa1f22403c14b0f161f2c0bf878f100d1fee05687fb0e7a)) (q (ReplayFast.packedGroup 6 0x15043e28555231d13ee31f863709f52b9e91b8ae19efa2a6a56dc00106de191c31b904693b7276c5c280f516a1276e07980ff16a9210e2d385ab0346276c42141e183c209ba56bc51720c9134e26984cb16a508b611683a895a3110c23e4abb98ca2aea27dc4c309f52b263bc8e70957b2b4410c8aeb1d46062255dc55f1dea158a504ca09027604d46924a0999e604c467148e9941223a467844fb86fe13ea55ccfe9105d27a63bd89e90d7e19423f0c04f0fc12aae21b83a295532aa45558cb119e92ade007800d03be410255ac6b719692aae09a813119c92aa66b28d17025a34f2553c41923652a8e1d783b9183d2a7e05e8bcc952f19bc5b981d9277d2a4e0428044951b1a4c34a856094db3de418d4229845229b23a4c72122aa1d22545c0310c2d2a0e396895a940b2a4c1698a0493231d9c5de423f837208fa0b6c77500b6028c0b69318858326441608d1294ef15b46b24229845229da4e3cda91b6e08ac64743098ef60c222edc6a51aea3ab45c18b810745085e2ed89c6840b081410b865094ff380c66b84a71bf9294666e8e07094e380249dc0011696129c61848bd841a22f449d92e4938f327c4e380f71941119635484648e531ca476c8a7e944b289416a8a508a8714f43dd854294ff357c07d80ff196529de1168c7e81bb471406e9087237a4d2a537c05b14dd29c60df8e9689d70ef42754a6f83ba19e45688aeb0ca129b66ce8c8282db028c0b6841085bf00ac16f4a1d8cf62872534c333066e295c2fb8a658df20a2477947ff8e5e1ffa530c02d00cd297622b8ece84af095c5034a5588a62ae2529c7071a41292e08c91da81b7036c032802901b9036e00680da91c729845cb8a0514de2a2c549848f0bda1dc42cf88e293f327e41698a6c948b1c345014a418cca38aa51ec69d26b1284616a8a6c8f3717c4508434383a60d0c3cd443b83c210ea519d06b041122ce9a9821c83db07b454945e3891209ec38988b283331a740cc85e2945b060c525417982f2389c2e046ff920a240c81886fe944f3dac7998782941f1cdc38b915093d3078c9e8440d881a0e8a12fc73304bd17663bd85d893a338c453b4895865a225217cc2f9182504a60208129250d0be671082f8906b20d46db4945928a11f24e3c5db193e32ca387c1b503ea1c3a4e0ccb503924ba24c4cd45026237da4bec00106de3152347ccdf14fe1a3c546497b838a06124bbc6f919920aea494c4db125125166c1939121e9120e01880290905250e3638f38927f4bdc812893b83961daa44ec89d12ed24a62718a9e90fb21f46978d6f027633f2387c0970e1e116c75649018dca1bac3b54835906a363c7af8c3a914f229c638487b90f624046b74913879a3f82480c87b1a5e04f463d48e18c76190c364470f812e06d47ae46898d1237ea25bc70f096d1d7e05586c517b91d4e3af87530df9236656892b0917f18f432286c8914f349409e8d5a913f0424891489d913a04c40968d1a913b34fc09a8cea911f1b1c3e3487da03233b243dc87b1a8204bc64a487b826204dc63545d18ba221f2433c5f113890a9615289d1271521764d3893b122517462e884a109463312410ccd11be5205e26d898a9027029440992be900f201c64e48139fca43ba403cc9b0ada31f23fbd28f00c91e7e1a3891e8f1732948508d550ace355a3c4c7570e961bf230dc93113760c8449f452b805a186a1d4c52b0752159c2b48d6c8e1f04d409b8c5a8d13327409b8d808bff05d415a45c3856a450c37d8e150a3514ae1d48df70ad635ba21dc19904990a764a1829d13790ea66fd8df90ada35c2187c70120bd0a46390912d0e8d07ee4a781fb0dca18dc3ca87c703f6158c000836f1a520b0c61884db129507ee0fd894e84bf09fc46c41fb8abe256c4a581fb04be3bf4148843b0cee0b0c4a38ea112a90a46395876f233e19ac1d484db1da20b0c5118ded124633644a8894705220c3a267c4db09c6297a255c45b0a563b3a227c4ab0bfd100e29584e3114d0dc66f18bdc84bf07ec12f843b233e0dc452e8a2714b2298c340834525aa241c45688691156100a21dcb0b0f91100e33c8677138e28e4295837508b64f9c61281f308050dc612f81fb0f92467c585867709b60b0c21d872b06e224243e9856f156a255221dca91150a291c22d870f0a560dd49fd93fd0add0dc677c879d067e28b212fc55f03f61ee477d8155233e256c3b7825f0e560ea426d837112450ea658d856286e324dc1618951128e09f4187c489102d097e3dc84cf14bd07ee0fd87c682f305e44ff41fb929e157c1d4852104be3bf40fd87791bda35ac2b681010a32158c6f583a3085a11a421d84430d8e1b0418791af1bce32446dc8def1bbe30f41d981b711c107ee12f83a90abe16b41408efd0a421de48b385190ac61a545a981fb0f8a170c3a787370d120dc435f929f03864f2422791891c3e40ca1b8c6950d9218f43348e8b0672256c4ac895306e225420fdc25f0abe158c34a8521075207ec3e2426185ba09820fdc5ad22ce3bf495a8b530a321b1c36086bd0e9e4f24814868921c607ec48f45ad959a256212fc52107521a943a28ded1ad61f14080856d0e8237ac36386c11b7237bc04983c104be158c6dc81b70e821a942348443257e30f47aa90a903e636ac2d68e811b251d1649b890f06462562351c2dd05b6) (ReplayFast.packedGroup 6 0x135425fd1cb146d103e3b28009248200042d28aff240a05141c5c5af12a105165d6856d1755002654c893f00020dbc32386370012051205bc5ad1435002649f805f11ba103c1c58769010e02dc31b800916161d942d385ab232224ec29085a716822682004c765097e4c0402d8008897f00041b786470c6e0516214852e8013006c2d580a50ed24d0425f930121ae021c0f583f7016e18344c18a07000216940a287d916f600244d8852d175d281e61a85691865260e2d2899f13062dec246493f8eca24fc02d879112ca281a50dc0010b4a2c145d28e6b1809281e37c82bb0b4a2cfc4a8892316f6424249fc38b00be47ea1c5caff07162a6400088cd92761a8e2b48b2a811f006c5c0808f15f50e2e20786eb0c921be4372838b00b61e4418c87b90eca24fc59f8965143514be00085a524390e2e02f853f081e0f8457f84510c921be41c58319167e1d1465b8255111e1b1c2ab85a712b2255432b852f0d5e23343e893ee8717017c2a2853f081e0f8428e84510b4e0c741c58255111e1b1c2ab895912aa14bc503438b91661eac1c586a309d3192431b91eb09d122ce32486f90c6e0c6c45989f49683000425090ae924f1ecc8a5440f881e472c4934b3789422cae2548b48924f103c000836f09aa017c51b440f881e017c3b28511000e1be48fd853d00b625f49438965005600a472e440f924e017c57f8765081e05ae000836f0c8e169431b85ab16524254664842502d52ca675986490df20c64000836f0b4a0aec4ca805b127a3ad45bd9204962f13440754b0f800249149188b74918b231457d440f80be1e44493854512fa4f8c1068e8f066e003416e840e95ff017c4a74a37800216949d048bd80020dbc37586470c6e1b944be917f146e22f2551cb19165215b4595496580020dbc31b85ab038a40ca493c7651f5a017c000836f0c921be431b85ab124e259418c8b3f14360714819805b0a7e1f1c2aa916a92cb04243c8853f0f8e155407549279f5a1d9402f800106de192437c86370b56259418c8b3f14360714819805b0a7e1f1c2aa87ab124e32da50dc6490df218dc15d821b132925963c8853f0f8e15142aa87ab12fa249e493882e9223006c5c8809717011f965b38b4a80bf160402f460d9546000202fc05f12021efc8d3860d21b62442306c05f12021be43068965056a1efc2d585a50ca61eec2f291a71bca244450d81eb130200041b786470c6e10943dd85650aee3c0c1218b9916221f945bc4a1b8df20ad40b285a515fe14744ac89679eb225424b2c9110f7e1bac37886e501b9244630686f900be240430dc2b7162d064625286f9056e248a02fc1912482043c306800106de191c32486f90c6e017c21282210aee2c2c86d83191e061d141218c0088bb0884000836f0c8e18dc21285a51ec22e944b2892502d2244202fc1912482043c306857700020dbc324863709aa2bfc035805f08b90d365c4810117f906465ad834d0b4e16ac3b2861b23222cdc31b800106de071481981eb16aa191c21288dd0aee24ec1f4896703222c3a30dc7bb0c1a2cfc37c82bb044216b21a6c00106de1bac37b86f10b4a18dc2d385ab0dca1d9430d8a1b038a342c819909523222d6c3b48001003e237402e87d90fea0a343da860d06de18fc37c857709aa424c1a693d722b90d364ad863f212646a49eb80af069a0d4c0688b409437186c306804100020dbc3238a1b014615dc6224a1b8df20aec32482df2029186e3b287b50f7e1eec30686490df20c6430d863f0c9216942d385ab212a46447a58b468c372cfc32486f9063200042d285a70576186c4a9893d0bce286c6194b3f80022cfc5fe4b6391ba1e7e7a88a988c1b1efc3cf860d1202469c86d8b62961f00047ae84a1161d2d8e3cf800106de191c31b8b63084a1eec2bb8b72909b21345ed81af17412dce78191e10486093a306cb630f3e1eec3064b638f3e1efc8088901234e37942bb8aff80020dbc32392631889260657f898117292d6e00083b70772309a5a3c95b06a60d345a348dd91ba48e25aac0010036477c61b4b3780022f042538b368f3f00041b786470c6e1efc37586e50f3e22f4212857712760fa44a3479f80020dbc3da895b0f76192431b857709aa1e7c5ad8b551202090410e91e506524cf45e8834d168212a46074b558f7600041b7857709aa2d6c3da85a70b5646445aa4b5b92763c0c121479f80020dbc2bb84d50f761be43cf8c4b162a090c49d479f80020dbc2bb84d521261ed431f86490b4e16ac8c8824d06b21e7a5aac63f0c923fcc125879f8f3e2d1a54cca9900012d1e0008c0d094e2d02421c05b231e18fc32486371d1e1b243e380450f56155c8f68f051085249e378916b124d2ce68498d90963708443294b0d8df216942d5805b0f22395a52dcb7d17122bec7398b9a8c1b192431b810f24820aa458643a7838e0e9a204c6f90b4a16ac02d87b90ca6469c1d3c2b501a904ae3c8812a84a3240478982510971093e5cc8a5b16f1053e20c84088133240437586f70f8e183430783a709ae158c127814f01a60262586c3371f5208721f0c3e100b608f2584c6490df21eac18d8c4a95ff040c0808b84909b2f6c5e34009900a213400444bf842212fa120c6f90b4a16ac329824095bf06bc0d48b9c94f32b7c53c4af1824a43547454aeba79a27d2574c5b500c2))) (q (q (ReplayFast.packedGroup 6 0x19418e85a500be1ecc3dc895b12a2254c4a589590cba1c2439787f280bf02b422885a50b4e017c02d87ad12a2254c4aa890f12b619842f386852251017e004805f03e602b41e987fb0482019412842218b4a16ac108822084a3253c3e380450aae26ec2918996848302b402f800900ca2e648048b61025a04cc5bc92b516590886158818a83e700242bd80ad80be00041b784d50a5d017e004805f00cb13b4056405f80be002484382b12022044406b800d0aea119c72d84f524c20f5c467800712fa01941f7884280bf1e44004805f0b0e02b4228851d063a13642d281c112b601143d989a3135a26ec2b788f31ed507062d281b10b4e3c1c4d589a1130e26dc2b7872b0e123f7a0d8c90312121f443e9856f2195054e108823c80bf015437c805f28020ae400485890f2200041b786470c6e0cdc1069046828b2f845e386a917d5026607c809880bf18dc31f805f0d9200242c480ad028a01144aa414580be1e4431b863f0d9224840044139815e03a204cc0ff1675017e3b1800880ab1d9c004c00106de017c0048901013201540a2814f097204e43b4414f8df200bc1d3413980aa02640048901028a102409c414580aa0264004890100be00041b786470c6e051486d802f235612e421284be828b015400489010ffa026418e92f90c7e192431b85a70a3a1e440a2845109723c4c12e814f03820874126895912aa243c4a9891f0cfe095a0a2c79100aa026409cc05f01bb00041b786470c6e46ac4e740558012015448086f90c35015606e809900be000402a88cd15310376004890100be1be406e82b723ca129449540dd8132002402f8055063a24042f2800106de1be431b85a701ba114425c8f1307aa00ac67b8815260226844d1892b00b619fc50689a681bb00041b784d5146d026602f80091202026406e84b90382071c789814500020dbc31b802b07aa205401781390a02054c54c86a30001054e04c893a828b3c0c0f5805b13362fa45bc824f175e2f0c8f08153169504e6000836f013218dc06e805f00123c4c48084b900560f5440a802f0272140402f80091202026406e84b91e2604e40e0825d0c7e192417789d104a2093209ccf0300b6266c49d91e1049d037604c805f01a300041b787688133002448086490df218dc04c831901a212e412e814f0382071c10f81f300121be448084b9038e0512068c099001224042f281390d860d7c1e581b101a24a6c462800106de191c31b842516b614744c081eb00b608840b280dd172a2e445c7809107f648c41ad8f5d0fce1fb44258f5909b6295488340dd83d6231400d8b0f0fd6211c0eb828d04420594759851d0b4a259c19340d18012240437286eb02721b0c04c80dd01a106c609c800912024a6c02f800901a2026409c81b1120214742f285a500b608840b2899f1eb2269a0d8c6e50dd6240436180dd8df21bc42d285ab212a0ad406e413996b6192437c809901a200244c089010b4a18dc2d58aff1d6604e410f88c50ca60ad41208b91170a1c3c5c0413981322bfc75980090c921be418c89010b4a16ac09c8653028b0ad44ca413995fe002404c80d11202192431b821b23ca0a3409c8145170a06d45c04145943e47840d8413992222d6c00489810e8204e474a8b848273287c09681450b6a00fc1a8409980be0024068809923c2094454d409980121e44480805f01321b0c8d388bd0a8902663c8805f00020dbc3238637208e0024068879101320cdc14689010ffa21344888b5b13021d04552813915461f7c41882d9025e287a09cc00901a21e4404c8337051a24043fe884d12222d6c4c087410fbe20c409c82d985b22e1209ccb5b1ea1026609c800901a224043fe83ef0c9218dc10e879100be478429f80990aae20ec570413996b62444068800912021ff442686490c6e087457f81eb04822e445b28b81172a390c5a892bb10e21b9437580090f22260402f86f10a8a03741fb86a50272096c2308b19044a10b48ab42419c86287c0d8c12d028b2d742b68b5e81a3147400489811202017c000836f0c921be42d286370b4e090415b91e5094a034425c8f1304ba053c0d2837104360fdc54c890d125a3d3c1b9843915e90346207800912024a6c00489010d86095437c82b723ca12942f2898100be016c2748a9916b6006c9168a1f028a02cc06887f50fb206c430044e98b4a169c5098a15142e35ec50c440f96b6002448086f9056e4794488884d15322d8c004840e86a304bc55142418012240432486370f220d4425c825d029e071c10e8009048224021a8c79100be00041b786470c6e411c004879100be24042d285ab161213a458d835089d31b0c3e3435180122a6400d8b5b109a0d44207c741000248b450f8145094e2f944dc91190c950d4600489810f3d0026004810f21b60d421c5cb7d1d6a3ed44e6435186a20024808805f0c6e2c2c3b28f03248200042d2899b175e0e2c61a4351881e0024920805f0b4a223c1a882210eca2a3c5808a1b0eca192437c8319248216942d387450f7225444a9890f12aa179c0f88bb086a3223c08782a90f223ea427441f380022ff45b8834d160a2e945e58bb9077207cc1a8488fa482192431b8ac50832003411e8b6900b6086c2a08927111d260e9028e73028924fe11080010b4a296a207c40f00124904000836f0b4a1d9475a89508ed3) (ReplayFast.packedGroup 6 0x2431f8637016e03743e589810d4a1b2421f860d00ba08f40478145025716944268b0103ea286a02ec6370c7e1b24352800106de191c32485a703d632dc10d8ac52356106401f8a9700ba04ac5c08b190112176a02ec5a7034a067402e412ba41a2dac0978b1e81bb02dc02b80070a3a002432485a50c6e169c1689241043602fc06e823d1602286c0f989cd1236246448a8f5b1fd503762bb80090c7e192437c86370d921f043d5831323fa3014902885c819b15dc06e40bf8c9218dc10d800106de16941c540b78012481c02b80070aee192437c85a50b564f3418980b7017e194c3a282b51712440c12040bf80ae14743248637028a086a05bc6f90c920c4c31b924104361d1476b8b8880af18dc31f8577000e059c02b86c9001219249e680bf016e47ec4fa40b7801215dc9e680070c9218dc05b91ab043902fe000836f0dd61bdc37885a50dca0ac4685802f017d02de00486490df218dc18d8333056208745628ae9007e2b8202bc577000e002490380b7001219249e6805713e902de2bb800106de191c31b812b2356109202bc0090ffa18fc32486f90c6e08748d58ae90636480c1258ae6800f001c05b863700b618fc2d280cd02a61b2402b823d03832c0450d81f3121d054e02d86f90b4a16ac16c8653064d033600485a50b4e184402b8152816f1e44003c5f3000d015e37c85a50b5609a40c54007800e033402b8577001218fc37c85a50c6e16ac0e082b70f960dfc36480b70316062465b82ef1b5d07062bb800700ae033431f8637022e059c1bf80b712ca47ac0e28edc816f18dc31f86c90c921be42d282bb043608f405b8b0082cf00243e541538012192437c86370576086c8fe8bd5180a2ec484881f11219033602b800700121be42d285a707ae1b745dd8cf7038e27ba02bc57723f615dc003835106b6474c13580090dd618fc37b86f90de218dc37281c105721b2427d8153003e276c0668f7b006e09b40b383f70fb23d2402b8afb15f204b457b42b9801214a20e0c577000e136428e863f0c921be431b82b9066e08741af837f0d92114420c8aa70a820d342ab81c086bf1be415c80090f8247f454991c912610d6e004863f0c6e045c3e5837f09f90d462bb8009237e001a1a6c5770c9218dc10e82ef8a7e154c55342d980b60b62003c2ef000e15dc00486f90b4a16ac1a6805b06a20adc0c584a5126624b41058b7b18650d4600480070df20d3402d82ef12ca0aec170434d85de001c2bb91fb0c921be418c80090c7e18dc3e586c907c2087c3a28b3e85df15dc00482ef1dda400c36e42ef8b4a001c37c85ab05de016c32982d9064f0aec4f742ef8012481c00385770c921be42d285a723f60c644a78eb31fb60adc8f2893d1282129449a81a78fae24ba003c0070f2215dc28e854523f6069c1f080090c7e1be49e68a691166051415c41a78012253c31f86370d9247f40a592051735001e2bb80070a221e442a2814b0012253c9038b5b11ba2444177800106de002490386470c6e109431f8649279a29a44fa828d00c2084475d9203015e069c7bf42efa45a2cca100c93f00020dbc7b0834d0401069e56f81a7173d0b6600486f90b4a16ac32982bb242109a64b282b684bb332400486f90dca095e0e490b2828b05940a24253a3fa094a0a2c0090b4a169c4a9895912a209a44ab40ad8df20aec00484a50c3102668fe8009801216140a5800880bf2cdc000405580022e942d78c048013026402a86f900be097415a8009028a04440e18b7f0b4a16ac84a863704ae2c2c056876321b600041b78fa70c8e18dc2148f0312c22e6461a8be918562c445bc80ff03720fec21c425d828a421c00442578012051405680550132017c0d841ab835606e40d68bb483572fac0d58bc4840300046028b0516e20eec21c41b182221be42d285ab210e0ad484a81c319922dfc02d8ada832316942d3892d125e24d48e18d7b1261051602a809900be50040c8409980be0024000836f0df214bc0a284d507ea0f4c052805501320adc15a8111255d02662d285ab013206c48d2818a83630514000836f0a5e0fd404c800902221354052805f0c6e1bac32486f104361a1a04cc001028a48240a280090a5e00041b784d50b2616942d581b1031607ac0b280550dca1d8c100805f0c6e2c2c04c80010b4a25444ac894f06e614b45e982ef241906c602f805513dd0516297805f0012192437c814500aa095c15b8fd10632161c1e9811109ea16940d887ad0a6e25444a7894d126e3a244ad41b18b0e114428e84d90b4a169c29f855512b606c4783895284af0024843852f028a106402f86490c6e087c00487630b5616940c58b011436095c3dc85ac84af01542d5805f0c9218dc29781450832087c2d2818b094a00041b786e500121d8c100808f0002169412b83731259051602f80090e8218fc37c863705b20a3402a82b70ec61b244aa814504ba18540dc8bd485b31474004863f0b4a18dc2d587630d920b640b2818b00b62554177c5a50b4e370a16cc00106de015437280090ec608047d386370c7e1b2402f89110a5e192410d82d9094a095a16cc0db12f90976000836f1f4e24444208cbd0289095e3a091c317d632f45cd4251973232f45f441c18382256a120c5a513f629ec5398ec3139507d675681f383e207d457e40ad8afa002202fc5a70012)) (q (ReplayFast.packedGroup 6 0x602e800700020dbc004801f00aa006c1e184d480ab01542f2800700020dbc02e84d500360f4c02b801f00121bac37b86f90de2169431b86e5201e13f408b805b0f2a0adc4cd8d0b162a02b202dc01b0012001c000836f00ba13541e9801f09fa042c02b83f5014a1bac372805f1336016c0948aa51535017e004800704e600041b784d507ea029431f87f70aaa016c3e24055800e00041b7805d09aa006c1e98057003e002488a80090002403c02a84a91699017600f82c300af001c00d801f001200041b78e63201e017401a83d309aa007c00485a70b4a001c8078055186a29e4615800100ae166c1ba845307f625d459c8b1080bb001c2d385ab022e042c5f48b61058a02d202bc00900021694521405580123d0200dc01f000e0024000836f0b4a18dc2d386e500aa29e400d83f500ae14b428f84a100be46ac781805d0f2a08847ee899280bb00242d285a715b205242f48ad280af0004003801f0012169c2d2805514f2472c61884db094e082c5a5800923c2021c4c5401b803e0b0c02a801b000e007c00485a70b4a015453c91cb186210fc00086eb0dee136c253820b06ea2d2c42b8ac28037001c00f80090b4e169453c91cb173230c421f8101003600041dd86eb0dee015c53389290d8e129c10584d717a62d2c2ee81b71c862ebc146924104a1015602a8007003e2e6c503894e80ab0024903801f000e034200fc5810afa000400f80090b4e16943de861100b6017405b800700020dbc26a80570942015202ec00700020dbc26a80090b4e16943088c2b186a017402b83fb00d62c4202bc0090b4e16945338aaf23f22aca00fc57d0b02007a02ac3f9184d007e003800106de135402b8073001216942d3824300aa3c0c00f83e900be436c018802f0c2e166c05f401f800e3c0c000836f09aa18fc37b93a521ae028c00f40578b02015c04c8031000e30c406691e121b6093a066c0070fc9026637586f90de2169c2d486e506d215341d2405780ba001c000836f09aa1bac37b85a523c226d426b8056803f007c95840738b020264003800106de135403982430b4e16a42a38549075502fe00080b7894230ca039c00700020dbc26a809900e6090c8f08f030a8e2c5454f83e90012169c2d2861123fa12344af4099800e00242d385a50c22026461a407380be0176003893a80af26141ba895e80ab4fcc4de401f80123c9a003c0070aee007c039805500b61b1c9c34055800e02fc862857700e6007c85f805d00ae02dc02a80cf094902de86290bf0a3a075c05b8ac5094a00348c340bf80e6001c00f8577217e017437c80cf056d01ce003801f014e21142bb90bf26be017402b80090b4a169c03990c5017e24cc496892f0bd247fa05fc577217e492c2524055a18a169449a892d159a015205bd0c504aa00242d285a7126a24cc496892f11620514132891c80e715dc003801f217e017437c82b51992016c00385a50b561be402e8577003e42fc0a782b4803f017402b800700121be400f807300b6332411e86c7151e0ad48fe8c0517624dd40a38b1280e702dc00fc0bf00ba001c2bb80dd0362033402d8cc900ae1be415a8e4326be2604000836f1f4e007c0d587cf0fde036c22e86490b5616a44ca812b0626144405e92f90f5615841ac8019085a089401b80731546253a095c93f02562e9460281b3040104ae00085a5129e260c46240cd817e017400385770b4a16ac06680dd036204ac0a7d09515b504ae32486f906320ad409580db033904ae9af812a828b1be415a800923fa4dd40c8412b80124f343e5894f149a328c3f140dd817e017400380090df21b949208256817f017402b8007001202fc06e805b199225dc11e8a8f0d8e12948fe890d180a2ec40fb8b1281bb02fc05bc577016e001a047c0ab011d02fe2bb800700ba015c00485a50b4e02fc02d8cc912ee03744be825d094a24ac499892d125e27cc49240dd80b625dc66486490df24ab418c894f015a264459440bf8aee001c02e80570a3a051400486f90b4a169c15d80bf094a24ac49a8933034e24b205fc991129e47ec0b540b78012118a02ec79100b9023e1e98f3480bb001c2bb81670d8e1e442bb800700ba2b6c004864926822baa02ec0070aee083456d40578b4e1694003800913ad001e2f980570aee001c05b879100b6002437c85a50b4e16ac05f83c3087e08f4306808f01ba1a943d7895b0256260402e818b121e255c4a989510e423c1c33085e9138904ae2d292410381037602d8791047a002431f86490b4a169c8f7812b24824bfc34780dc825716940e040bf8aee001c02b80b70f22002431f86370d9202fc7e891e104a502fe02d86370c7e1b2400486490b4a169c8f780bf25fe1a3c5ea8b9b240a274205fc6370c7e1b2400485a50b4e02fc3478bd5180a48145d881f1139502de00380570f2200242d385a5016e04ac586814f1516035205bc00700ae1e4405b8009240e169402d85ab0ca6192437c8319033a054c586419d932a11720a9c007025700240879144816f016c00485a50b4e036c586810f177600b42804057800e15dc02b80cf016e15dc004863f0c6e1b243e540dd8b4e16ac0d1921b17d502de02b8577001216942d385911dda185a02ec6490c6e087c0954057800e15dc004863f0c6e015c13991150a7e15541bf87c080af015c00385770a3a) (q (ReplayFast.packedGroup 6 0x15dc4a740538a3a25241ed868308aa014c4a887ad12b6100437240538f5a14742cb894907b61a0c22a895b00a624dc1ba81d103a60754196822705da3a321bac76f0a3a19641ba432d92b60f6c32c8937010e07440ea86e5044f0f6c32c88691156101c8a485f50c8d014e3b7859d07b61a0c32c86e510d222ac3718053080e191c19681ef121d014e32f890f07b61a0c43788ab00a6089c48f465f8cb21bac39684f70ca6241c0f788691c6d165e3c687bb129e0fdc352847d0ce2254431a894908aa197c58385e50bce165c9ac89528dd72cd4372c90709ed14161408504898f1a7c1b942d7865e19e4263869d05620b5a1c6c949071a254a370c26503b24eba2b3c567193215ac63d43e387c60f2a185c30b1ef104a630481288dbb1c0426f8f448d87116c39146278c4e253a024c04925051a8e2bb8a9c8c673b7c81a43758b3a0dd4435863280a722ac4348659080e1abc029825520a91a7632287a91d151a3e1a79172848b027c122468b953a15dc3e440638d26018a343c6930a51131e0aa84c6834725642e281a28d0b191431e809f03e919fe0858b7e8823042c20842f58aee2bca08bc27f05e9018e99081550eee19bc0b58351022e018a339cec9043919a60608e6c82d71edc0a5816a8acf15a42b38c7882d71edc33687ab0f460a848b9816b0f5e0a040aa87770de619a418a826915e119a60aa852f133614fc13a416b85421a4c3bb866902d519ae0aa840f0a7d19a624a83510245198e12c82b68cc31a4c0d546538d02315a328ce3b0f31192e3908e9e8a4f281429389f88c9308dc1ac42e9894a0ba2323c68327d118fe064928b024118de4a38957129622444a6462b969e407a2ffc155254a069a130c00f254a09842ff42d393ee0b4c52f46278416205a310c1e702c516ce2d989588c3b1a4c177461ba1ce119a30ccdbd192625c230ac11b0dea3c7c73e461195020b4c4fe460d92b6253436a8936809301241eb46059aa232140978d368c0322a444e401b8e26122c396827b003517ce3ba866b06fd131e19592db0cf207de7f381f7264109ae13584c7201109b60aa826d270112f62aa8044817702ec25e80e88bd30aac56745e1848e055c7e2417f8f2605fa2eec10f11bd12f626384bd04a10f561ea8e928bb7030c7fe45d982aa0fba06dc51101b516d61b090d889ab19bc26a450582aa4ee481c83390a0916be06f8303261d16ae28589588a7701949c042cd8a76258406f40e181c20b32171c52304fe074c47386cf0a46046c1718e6111e220f43c08e2d0c423c3a2d4c3d321b9169e3b68a408b4b3ebc9ab417f8a2205fc39a87390abd08e611c80ec82bf1ce415f401b8036057a2cdc359062d164e8338fd31209141608c871c8103148c282404b9fd2012c04045918c3a18ac370458d8d6e06aa22cc7b90a8902fe05f898f0e4a26fa20ac16508b1102e20a840b035516260df92fc833b256c0ce894c8347256c0d1894c8b0f3f8463a452fa0ca05fa296c1551e2d14962928a888a5319bc0d942cd8e4e0b32281c6050bc1140639c8f77054113ee34093608097012c0d544efa1b62d62276c5131d8a2cba256c949129612b44a944e9813e3e52000c0011591134e00084d289ab000455b44cd80022aaa264c00115751036000840c8983000455a44bf800227a2184c0010611081600082048973000444f44af80021762252c0010ea5126e0008944891b00044e0448180024fc2233c0010f11119600084c088c7000440943a380020e8a230c00109dd1116000844488bb00048be445380024eda11bc001046d05fe000817e887f000462c42458002091221dc001196910e600088fe80c70004031421580020852214c00112c510960008ef2882300046d3440f800238ca204c0011c1d0fe600089e087eb000433943ef80022b721f5c00115a90fa60008abe87c300042c643d780022b8a1e5c00113b10f0e00093e4875700045c543a780020faa12cc00104b10afe00082be855f0004157438b80024c921bfc00120810dce0008ed486e300045054369800240a21afc00110710d6e000849a86a30004953434d80024e521a4c0011cd10d0e0009390864f000488e42ef8002399a16cc00111dd0ae60008ee88563000496f42ad80024a82150c00116a509b60008fbc84d700047244269800243a212ec0010559095e000924e84a70004150425180022db2127c0010ea909060008bf4847b0004266423980024482110c001223d08760009100818f00040634201800210420fbc001095d07d60008f8083e7000447a40c1800203020f8c0011d5d075e00084c88383000474341b3800239da0d8c001168906ae0008650834f000437e41a392aa12044a4419da7f2252a0c8ca11145105ae0aa828114d9059e1408fed25b62d3a0afc6ff0f41054e32b866312d1053e55c831a82931a5c24e4147914a49e20a2c1371a1d04ae1a5879c822f19bc08b41298cd21b2208bcfe7171a0b5a06ec3551551036e05e907681b3392c000809d047103460af80d9113903362ee8d8e817f1c84a0140b78e421d1a05ac957015b0b5449b40a58d021a2c4bc4099877e1192043c68d0685007e13d801e80e71b14519405f8156250a02ec27f26e5016e34e843a80af466c55640558e222fc200fc349135d006e313850280131c2c5d94001a5a60002003c8ed0f9d) (ReplayFast.packedGroup 6 0x2cf40018bc915de041c83e8ffd002a004c00680c50146300c02f808d17ae0acc40485bd0ff2022a051d07d0962041c0018bc9000e2fdc2d0859f0b3a06dc1df86a90bf622e442c8393162e2fca046c00d0026005459e8aef00be2f5c15981b501ea16f45d1408b93722e8a02fc495094a0ba451d82530e7e482a012c00523c22fec05d8b3c803b478459e80031792001c5fb80970042176c7d890fb1dce2e1c5eb8bfb096215b40da83bd011a1f7c4444007800e0e645fd4007879a000c5e4802100be2e1c00e808b02122f5c01281b501260ecc00384db1c51001e2d0859f0766001a045cb87006a3c0404f8b6f025e2c8a012c5b517e500760d2802f0056017c5c383cd00062f242d185a11e02039407591e116de003405780c509622cf400e8bd70bd639d46018bb70782009460c8b23007a1f3202fc3cd00062f2401085a30b42041c7a185db015206945b7907d1ffa4784258800d015e031400e8bd70bd639d46018bb7078200945918089007a3832012c5a314ea0e545f9401d967a00340d2859f0b3a007460181c707aa2e8c5db829711a6089411580791645007659e800d09620f3457785a10b3e0f0407988b9117621644028393094603d45f98bff17460d6c20985be8007000c1e6802517ae00745c381071e8608240d281c318062e8c02f8bfb01e622ec40280f523c22cf202fc10715de022c074825720790076001802517ae00748c78b3d00be2fec33f8ac1034a070c5b780ef1745017e001805f0b02253a00ec003004a2f5c1e6808b17f6007402fc5650ad22ffc209805e811702ac085867f04123d4c0d281c318062edc0598ba2804b072407c401d80060f340458b3d0962007404683c1180608240718024811b008403a84a30aee2ffa012c3b31b362fca00ec4d900060f340458b3d09622bbc44588851016214442c80f318060824362801d004a0ecc07a8bf317460d8421e8aed17b2102a00ecb3d0282000c2d0859f018e0e4c00e808d17e603d45818361082e2e8a045c4b10156008408293c5041200d47a98bd7180606940e18bb7174602cc5fd87430782051c07940038116028c00184b1170e2fdc5fd856d077a02548f080c797f62e1c0108b3d09462ffc2bb888700e902ee25181d517fd000e0458b8701762c8c0768ee7001a2dbc00180fc817703b45c380c3025e2dba051c08b170e03ec5eb8bf715de042c1e780a31806130c07480c709f1028e08580950042168c2d081b9077e03fc5d181c3006a30e40518b231606444401c80bb02721f3207fc1b901762b048c78b6f167a03be2bc80f4811703ec5eb808b17f60f3c5908f4701de300c11f81c3176e2e8c80480b38b3e167405980bb07b2217a045c0a7020e03ec5eb8bf70042168c2cf83bd01fe3d4c01a8bb7034a072c60180f3117222344288027101e1f6c045819516062c8c112922e81ff0ef408385a10b3e0f441e28c0317e603cc8dd88b881fb04c45f640fb82123ea457785d881f30f340558fd881eb168c2ce829702dd03ce2cf859d0e8606e41e085fc81e30f4c87240ef837a3d1a05dc4c517e6008405983b524b502ce2d0859f096213145f983b50725008e0d481ad17922c84601402180422e1c0798b5701f22cf407f8bd702022fec0778aef0175008601085db16ae03c49668b3c804300845eb810301f603d45fd8b3d182e2d5a010cb6f15de168c2d08197167a03f40598bfb0046008445c803b8f9a00f401d8b2304422c0a011c0f116ae03f45fd8aef02aa09aa010c2e51806008c010859f0b3a088c2fe419780462bbc2d0859f03de216c0cb8b57231e390c258815505460e4c11e8bf2832f008c01080ef0b4616842ce80f701722fec7238197100620343e68849007a00ec5918b030136424c1fb837717de0f3c88681ff006907be0108805238a065e2d1859d051a0aac0b78ba2830b31246574087914e04c409b8c62810b4e143368a7c80b708bc4aa405380a6256402d895b103a13da037c2a106a9016e02983f700b615dc2a2405b80a6256402d806f0f6a255a037c053129211541fb86a508fa1db41ed86830cb21a9475b8531181630a447c88691156230459284070d561abc0f7836f0bca1f2c4a88675121d016e4a4805300b619644ac8b771299016e3a080530d4a152c3e540539292115402d805300de44f44a887b1129e0f6c341919f0a3a1004450820b0add014e029895700b625240438577233e0212043c0531541016e02d894900de1c6c042d13d12a1016e02d806f80a6255a02dc05b0a3a0c74029845507ee1a94043847d00de0214105937e810f15dc02d406f8a3a253c271827326fd016e029894908aa01bc18e805b0f6225344ab9171129d01be22a894900a60c7402d895707ee1a942a5847d129e2a4c2aa814b1296137c3c787ab0f4e1e8c6be89890a2e10fc214405b92ae256c39083db0d0619645188653120e0954043886910de22ac11284330862127c9f0806f071225442f285ed0bf219c4753840512a600e42ef805b22b2065c05a81eb1da20612029c9490d06115438a859700a61e543dd87ad129e256c196916507120bb42b0432d90de1b92176c65905da179485b88cb1c2213da176c31d0e2a1dd41ed865905da252c3958a350ca6021c51e8952810f08bc48f8895010e24da176c73900ca4e04113c49107de135a029c05303ab))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec1bf92a30aa6435429e8e550599009e35e86b50ef6009c36086c702aa04543ca808301c5045635a86c10d8e025496b410b8b02172204ac11102aa025416e87b302161b049c0410b8222025416e8b59021a1ee4085846908da03c2085c09505ba2d640698281056a044408581770f7e1ad421285c8821700bc3bd810b0d761acc3048187231206c488d410b821a00bc3bd87bf0d7a17240fd80e3881a104c0f39032812b04441408155022a042c16d860f02364e047b387b3012a078c09382f701c5049e08a82db0222183c3d982810f7e1ee47f68b5902aa4e0406788db03f50256307811105b61ecc3df815527022d64019802b012a1ee4140877b06320e8c5d480bd1d923b340934115850205543bd8479022a1ce47bc903902be29ac363812d0576075c95a8a8d0c0e393c12687b306b104b639c877b0481049e2a081fa822b11e414081550ef6049c01a846b0229049e14081550ef611bc08ac55d22ce069c39a856282230a0408882b70ece0a046218111822204542d4411b837e06ec15a41158e9a1dec12c410b83923022083d31b03c64bf2081c7ab25222002080c587070d03fe8878bf9033503f68c48abc81f700ac2c440f98226237a07ac5770f8d03ce0e3877b0542186a078c54503f503be0298946818f3ec40638fb1096d03a63bb866081c7256c256891e81b737742518cc281af1dbc3968c070f41031e84c8d1c817745cc15040b98ace201a059c95b12aa25444a9894b071a173a042c693010902c647b889b09be294a057c1d10646046c726808105f638b436888fb104902ae08d90711c9a23c47788080814f0cfc13f872d0b21028e4b68053137502862349388813b01fc34a81f481371de411340498cf6012204cc77304bd025600b826081270cf430a40918b02249a047c67902d9023609384528073113401c408b8e0e0a6a041c77b14dd01d61d384ae80e715dc8fd406b9c162352033c64d0d09017e337837080b3086441a4057869e0f9201ec771079100ee3bc80568073027421c40379d920fd2013c3f908c5008e33684208043176c010400b8582002a010c31505123ff200ec0e501d6125406283aa802b4a942ff84651eed002e6d882c11a3e0b146e4400780e62b1c3af83272345000e0018007002a052c5c34007800600542c18b868007000c5ab8007170e00740138bff0a22002c5fd8575026a2fb40108bf70b42167c3d588010abe10b422584b117e60ec41cb88610045009e0038b8717ee15ac0058bfb0afa253a010c007170e000c01c8b56803b001c5c38003006e2d5a003c00717de002c5fd8115079e2fdc010859f0b3a15fc92b84fd16061d040488767189a009c5eb400b80164b4c5c3400b97ee0ef42b6800b167a000c5ab802302662c8c00e84a317fe008443a857700e9002e5fb800316ae2bbc096813316de2c8c06d8bff04422c0c005801d800e2fbc0018b57096212cc1638bf28017000c5ab813517da04b45b7813316461f745e4856d012a0ef401086d30c4a18b436683fd004638a4431886110ea117c04c800b09d610d43a3889b10d9002e2d0859f09660e4a003c00316ae16842ce800700162fec1dc84a706ee2cf41fb801d17ee0fec58190930c722c8c0998b86804b15dc178401d80162fec2508bff094e2cf400e8015170d00762c780ce8017001c2d0859d00162cf40128bf707a600ec5c381150b2a00741bb83f70952175427e845917fd007600e803b804a00545fb4027980606e493840258b42167400383b706ee0fec581800b167a12a45ff80250b162e1a012c5a10b3a001c1db837707f62c0c1fb800316ae424c01c400b800e008457785a10b3a04440128c0307760ddc1fb803b170e002c5eb802717ee0fec04a8b0301ae421c12c806b00260034127828d055607ac03382c917463cf4015873f033e2eda013c0210b3e16740478bc9036e024c013888d0bfa1d042d4400b804a300c0dc803b170e16742d0800707760ddc1fb811115de168c7e880d704b22dbc057805917ee0fec5658b030016424c01e8b2280b30f4c2bd84f50e7213f201dc59d0b42001c0128c0307760ddc1fb81110c722c0c1fd83ff17ee2ffc2ca8e4112e603c2012c11115de00945fb82590ea216a2012c59d0b42001c012837707ee04440018b5707f62c0c31c90db170e00de0968b6e804b0edc5fb8015003b00745c3401580062d5c096813316de4ad4591400780062d5c4278007170e00941d683b9076e0eec1d78bfb17ee300c5f98037167a005404f803982662c8a01bc00316ae168c2d080b10f9a04cc01b8a75164500560018b570222207c00a4025800e2e1c424802380062d5c010812d026604d45b78b2317da1f745e48093004e06a40db81af176e300c2f08ba2800f008c5fd84a7167a043486d800716dd008e00e88530fce2124427800316ae00842d185a1004a2fdc3f88083014e026c050802717922c8c5818023036a06bc02c8039176e2f5c5d181eb0f9a17a40588b3c804b045442a801d10a2000c5ab859f0b3a02a41e98595006a13f40d287410bfa300c77080159d26005200ec00316ae0ee41db83bb17f62fdc601811501520f547708015976e0b145eb4007909e000c5ab8aef0b46168405c803a800700548f08b3d0006129c5f74003800e2fdc0128003170e15b400ac00517f5000e00e8b6f23c2) (ReplayFast.packedGroup 6 0x2820b7c5370cee006c768892282db1ebc4aa40bd868e02f20b2c01b1245055e2ab808b129e154c4a5895b0e560d2c3ce8905110213ca050c08b0296055c54e81551296256c49b890f06961cac3ce81d1120620dc36b82fd063a09e477d808b0eea02820abc08b1c3a022c3ba832b0502028605081fa829f05540fb4089867609fc0e987d5105608cc11882cb059e02240da8b9281af167c754401b827e255c045816505861ee44aa814f12b6006c0ab816f0aa6252c75c890710321a0438a8677273605b418e889507c6243c48f805b134a073c06b895082df053c4ad801b02ae1ee44aa871501de4e6c0b7894b02cf057c13c816682df022c3dc895501de25240a7895b0036055c4a787150e563ae44838905115622040b68895121e196c32390b71c7e016c2f28389147a0e320b6c01b0e2a4e6c18e814f12b624dc40886de82cb022c0a7895b0036055c3dc8955129e1c540b2894901de4e6c13d816714ba252a0b3c31d0e721244273843f023205c449b41658f7225540a7895b0036154c4a58eb9120a2204045894b02b313cc4a741578f72022c4aa894f0a6e251c07784ab0aa6252a00dc14f011625344ad83670035053e2d8813f8116253c0a78157027e15542ac894d22e2252209fc94b0e82053c0ab8725099e01140ac4105820a33cc638813f1ab50566244828d05c2485c5f38be326e221fc279415792aa1ebc0a7c95b0116082c10341478116253a09cc0ef12a9035e32d831d103222ac20a81f881171ef44aa804712b61a0454187990aee035c8cf831d0e3619c40a380470f76256c09c8957120a022c9d389f68117226c4139163260a022a06bc7bb028e04e40a7890501ae226c5408611260e29620a7c04712b61a04541879881af051c09c80470f76256c1a5814f1406035c52f414f964e13fc26e82d2828f051c3dd80471506256c2bb86a306564a5c14082f50caa0ce4755895110ce255a09cc047028e04e4195814f0a8e1a8c0b341398272053e2a38147008e1eec4ad87bd0aee2bcc8cf831d06962a0c4ad895512ae248c90b894d0d023aac383827b00361d2448284a320e5051e3dd80b4828b011c4ad41398f761ef4023895b124625544a8828f12ad04be3e180470f9504b616b868a824f0f9c299867b00c211c206bca9515021a04244859d01ad046e528811b1bfe12a466d411b8946128466a41158f0a1e1c36786d10c46142417d4047808e1ed408a8551144904563da80470f6207b43db84410cae2ddc2a58190822308a44e340478b0a011c3d585770f621ed408881150a96154413a8527050241a40a74115808e1ed43d1854f242e2b5c15041118222153c77341118f561ec43d1854f0de644d41508a56808f161402340e38d423a92023c57d008e04443d585770a9e038c6b08c711ab6357c09f8cf3231e128c65640e38a9e04148c780e3026e323462384a31915038e6e48dc7094632e2043c8a7010e34ec0978c88808f04443d580470aa2153c0738f9f0229011e08d80470a9e1a840f1811101c61eac3db85770f6a1ddc2be85810aa21e8c2a58f971f2a3c14015802920c6035465d82c7024e386c29585bb033216e4134834d06c60062093c7b70aee1ec43da8fd7024e393c47193c1150e0df45278a010eda178c6ca4127947e049c1ab86a91b9604d468a41279a1204d46d9411b8a9e04443d59069226a04565048d3b263e356a088c0e30f6a0b82087c13702623182086c5c50549041662881330289038e3db87ab1fce038c08282710aa2153c7cf8ee70217016c0fe41058f564b9c2a781550f46152c29740e38f560a0418d90691fce05543db877701c615447f440e384e220bc1f7808700b636ca067c2b1228e109205fc155053e069a05ec34b13d902a61a88e35035502863a687670cc5027e105803d8a3e1c14390803d0916292413c823b05a20adc43b9344812b476c9b78892810717c43818ebf090a1e6c472827902ca21e49a282ba80cf0fcc00c40358d621ae40d54033856a073429640278066009c04a811108a21af401a858103f6147426481e3129e247c05f895b0c4e019a03dc77b1ee6027c1b4809c806b0a042cc80a9019e394415b40338f461dec0aa8281034e459c3bd81550502069c01380330c7a419418c4033804e05540b5877b0502069c3db89130d26157421b80e90a52079c36087ab276218aa013c28102aa009c0b583ab081e1cf42498f7920721af40748559165d009e1408033063202540aa877b004e11ec23786bd07461f143ca85130ac1009e3bd80330d7a1b1c35a828106323a2c0138095048a00d423c811b1c8900d635e83a302aa1f143ca840d09da11ac01a811b01062ac40ba85f28067078c1ac803280cf1a343284033804e00cc04a82e709de407a019d26703d2079c140901f010600640158033004e3c0404a80670f8a407c0aa8af1273601ec5984083817a28ec0e282b680cf078c03387bd08ea15dc2a38243054901ee01a847f030202841cd40278052025414081550ef61ad436386c10d7a009c08782bb0106038c745831906a20d6403d824d02ae393c7bb903681c700bc0ee81e7206616042e487c508261e52041c1550d7a025423687c501061e52069c77b06fe07a400c408388da11a44b94027805e0a043bd8b59056a041408680d3004e042c04181590999020e23686bd0062)) (q (ReplayFast.packedGroup 6 0xd4c1ae8ddb1bc237741de80ad1b6e025c0db80170516117415f84970972345c07b807d05de4ac4094838112f603346eb407d8d4a1a545388f291b5237642e691d4802f37846ed917705be005c00780c5024a1a54348807d200a0e946478da90222376421789f0824b0bbc09480690702063402c40c5801e37846db81b71bb6025c6ee83bd22ee0b7c35281eb0cde4ac4230821b02e61a4403e80f90bba393c7ec82170222096a056c0150f660d4c2d9835d006245dc16f87791f521adc35f88c9264604240d5846107e601f425a403185be00b43b288bf039202b401881db03c102b600a802d0eca22fc7d4810922ee23242d987b30ef21d3c3ad8269015a0d4c55440ad8c9e18f411b8aa88153376c53b8ddc8063072416f87790516117424b8f2500320794137402d802a1af435a8031005a16cc0d985ac805b1efc3b3802d0f663f2c0fd87790d7a1ad401881ab015202b4286845c815b058404f40a98f7e00b43d98fcb0eb61d3c3bc84b90d7a1ad401881ab06d207a40f383592786006424b845d06222aa2016c2df0d7a1de435a8031035600b43df87b30e9e1d6c0af80a9015a0312054cfcb015103162a9847e815b00542d981f10b5902a60b0809f06160a241888faf1551027e1458355019203145544031805a1efc1f683e705be11fa016c75b0e9e1efc3d98767078e026c00a8767005a00c43e38473002a05440784073802a05044a7809f08a201cc1d4409f813e04cc0a0894f014202a41d48569256a3252054c2a5256a37e2050c01500e5027e00a894f1a3a15a40398d1e80870054747820d008627d2033c36b0932019a04ac0150e89024e7c58f7324aa2b4404981e50ef20e8a049cf8b08863dcc92a8ad10ac2079435e80e8811f130c208408ba7de3efc2794083802a0cda030c5af0549012635b86bf06a101161ef902111f223c436c85a68067257402989788037148400ac01b002a243a00dc0330f5a022c4a780490916147c022801b02c901164ad8897126d006e019808b00361eb44a58739129e0124195850512b500ce00d894b12ae04fc49180490116253c019806106560112030c13f1246022c4a78061063a011604f895a806700cc4ab813f12460114056406181421832022c73d02aa19dc050877506560a0495e869d054240e47bc8495015100ce02489470cce051c041808f008a00cc03085250f5e1b0c220403380660592022c94702ca01140478033084d023e4a380451ead020e0418947008a006c3d68a63128e051c0b280830f5a1ee40228155011e2a441ee8a84811f19c42814083928e051c0b280450066109c3d780610ae2116c6e64061812628ba022c79710223082019c28d0142022c9e789228037022c03087ad12ae02b4045894f014212c43d687af12aa18dc33b89570066006c4918f1b02aa253419c801506564a5c8c483150a3a04640224033814200cc4a64045812a2d3a019c0330036248c02286a50d36020c0478937252e0cac18a851d1495023e02282eb011d020e71688a30f5e256a022c0330106022c4a784b10142255402289470c6e3e4c71688a31ead020e00a890f0036248c0e881cf126e3bfc48f832b1f4901164aa848f006612c439980451106022c0ac40458cee022c00d892302aa1dc44a7883d11d6228c4ad8045024a0c743ca87ad0a3a255c313808322e23afc16a87e912a225242f2893712a60f8c0ae41258116006c4918117126e0cac3d686271bb900ce04580330f2e018625880a10abd0126050894c80671eac4ad401580660054050808b0abd00ce3d6803312ad00f62c6821e8067022c09f892302da02844a680150116255c09f892300661ebc313832f129e00f44ad4033811600544ab813f1246189c09680330092022c00a894b091e1dc4392813f12462a7428e832f129e2544041895480931a2c54e832f02aa19e43ba8ffb2046060c962933b06f6072c2e381d903be41ac39d825d163900ce0508938802b059433c80a10eea055454e832f00660054024868b0e72059c0d385430812125424980611eee3b2489983e1250619245784049802a0cbc54e81550cf20284045877505ae1cf41d5812502ce125424980611eee14f4204913325063b241f04015953a1bbc1428283050200540b885590f5a028409286fb0066022c33c87750f4e48cc0258ec925064a94024836d083a0de40b7906b115d012600a87a705060a1454e8281009205c405081250cf21dd42ac804b0116052c6cd882e82e3028404587750d4219cc29e4049802a1564050808b100100560508281024a1bbc1978a9d0eea05c40ba8015009248ca0bac7750df61bbc045806f00660284140812505060a140a58a9d0cf20e6c3199233083a05bc83583eb01ca20ba019c32f0066182c3d783591fce023e3dc80b480671ee41978a9d02aa1dd4030817509aa1a54562808f25623cfc0d380330e7e05f40c182030c2e08045304061865e2a74050808b0eea1bb424a849302ce0064030853c82eb1ebc0b8c0a1011615820b7c32f0a7208620b6ca9d014214f20b3c017001e00520abc28308c902860b380a102ae04e20b3c7b90142055c0b3816f01de05b20b7c08b0ac5059e045894f0142055c2aa895b1292255c2018946814302840b780b48143055c1f3808b0a6e1eb494881190cee2c2c3dc87150036248c4aa895b02ce) (ReplayFast.packedGroup 6 0x16201dc7670eb61d3c00792d3006600ec3d980730ef2013415080bb092e145c28a916707de0c7415389ff06b2040c1e1838500a22a94161806080a3382c1508497050201440528163048e310420d806080e71de415480c104a212440fd404d8ece1d6c3a7800f25a600cc01d87b300da02540fd809b0922134470a851b00de20b40398d64807700cc969800f05ba1de43a7875b0ece025c1c587ab0f4e155c05d809500da253c2278aa9093613a40fe805b01c6466c214803a8067028c18e800f0eca00cc81187670e9e15dc02382dd021a3f9c4168fe70ef209049448157014a049c02640a58ef205342ff40a3801e1d9401990230eb61d3c96985770ef2151c25c87bf008e16042a4810d1fce4a2405183e7024e2fe42ff883b0a2e20ba019c5810065028e023881112b602940514033a5a615243ad874f0ef2151c25c8047006620ec06d8355105a01b404a84b481b74b4c0078549006620ec3ad874f0ef2151c25c857705ba09043df80470542121c28b9167063a252c4ad80a500c231042518bbe8147011c4ad872d0146054c4e940338ece1d3c00782dd0ef209042a485470f7e011c3b280db054245cc8b3833906b20a9c4a5895b014a00cc38f89030fa204249aa80ef12d104263df800f0e9e15dc1509167063a14542a487650226042451e84230145036e2bb804706aa20b4036809501b6377a089c5490a8e011c1509173067202ca088c77904824a24026c385009904361aa806f0652459a085c047029504263858a26820f145470a4015802a043207ac01501e9028e00a80a2820300540d140ff802a19aa07dc0150b5503e600a829c81ef00542d640f1802a1f2a06ec0152799033600a8a56818f00544d440c5802a4d8a056c01512c102a600a87c4813f00540974097802a1f1a036c0150669019e00a89ea807f00544ac4019802a14fa00bc0150a89004e00a867c802300542a0400f801e1d3c3ad80670022145c21f40118eb61de41f78067001e1d9400b8013008e1ecc2aa87ab0f4e45cc016845d0a1e0b7c8bb8305007e394441785cb00fe0044125855b037e1df46364013802a005c3ad877900ce003c3a7876500da0bfc22e82bf092e143428a85630b02006404b83370422004ca034097802a03fa00cc097002e1d6c3a78067001e01b417f82bf0ac61efc18e8a39148e1cac00c8924812f005c3ad874f00ce003c03682ff057e158c3df8339006700541fb803312b6028c40e8eea80db005400b875b0ef20fbc033800f005a143c2bb80f505be3944417807f05b20cda00bc01500ce003c2a48557002e1f1a035c0152659019e00a8333001d013602680671bea128c6664067894e1284669404d904237ea01fc43b1f5500b67058eca802f0ae419b4013a2ee49aa007c015007e1d6c3a78779005a011c00b80130b66003c3b387650f561e9c2ab83ef0296253c2278aa901224ad487f849b04d204845e6935503fa2874026805a807f00b4023914d002a00b400985b3007e0424033403f8a1a005400985b3005a1d6c3a7877908ba33a474e8779071618fc01f4069808e253a033c511007f1eac554402d802a1d3c3bc875b001e03d400992890cd2005c2d9801501ea1d6c3b3876522ee49ac2e84019802a029405181532525005e3a787790eb6005c134801302b6145c22e4017802a004c2d9800f0ef21d6c00b854b0f560fbc0a58aa8802f00543bc87c707de16142d980dc802700540078013002e03d400c911b0f5642144bd40198a22005e00a875b00263bf43a7877904d20714007802d0eca0b7c07c8fb100ce462400c8189232e0dec036932d0549004e00787790ece0b7c034803f00d6005c3b0801308b901ae25d806b005a0b7c77e806d039209dc7328fb1012e152c24d83431152186204bcfb105be399415282df1cca3ec473780c712b60d2c251818480d700542ab806a80db00547ca85cb00d715243e3403f80d23bf400782df0e9e1de43ad8269005a1d9403581e3007e46247d2810701f6006470b8249147a0e747ca406ba1623bf47db8e651f621d3c3bc875b04d200b48c48019092e117418890150432042a034c015001e0b7c01687790eb615dc07a8e510a221eac1f785cb105d019e007803f8ef2005c8b3845c802f00541448287005a00641f8830d002d00b600a83f3203a047c00bc06b0f5603d2009c6fb0932125c77786210031003e01687b30ef21d3c3ad876505be003c01f88bf11c2004c03382690082405494390d7002e05e41ac91892361019e45f82df062e2e3445f82ef256201b201fc2df0d6e072425f85190a1e3bf2009c2df005a1efc3b3876511b2004c7288015129e16b4018c511089d004e00a87b30f7e003c0168765117e0c5c470806b0a8a12041ac400f802a1de400787b30f7e126422e80130b660b7c728809e802f1de424082d900d1003e01882df005a1d9400b8697090200fc0078067093a01a2033c015122e00fc00b80310b6600b43df87b30ece025c30584810d2e00b4094842b049606340df8c6d00cd025e8bb88c9102201f6054894e80cf00543df87b30e9e1d6c3b382bf02c642b408980f0807f0054018801709021a5c2d991770f661de43a7876505161174080849700ce170400c81ab23621afc1aa8f2f007e20b402c4017802a00c42d99177005a1ecc35287790e9e1d6c3b387650e82))) (q (q (ReplayFast.packedGroup 6 0x196c3868003230600dc1b782c313ba461403c8628804342144e1901f13aa019c19291890316279c0b48d351b1e04c409d8d4d0042340a014d18914ca3fc2002c225000a09c401493210976011c80090f320d6027c4aa87ab26424214066802f152636649ab402f819a20bc14480e480531eac0028225008e40041388029013e077410792ab008e1e9c18480010fc2030c06580a306ce0a92014c005044a41ac13892ab008e40040ee83131e020a243d380cf004a0b0c152400582161eac002400b92aa00fc09c892312920ac47b6894c800b002c002802900ee01fc8428f01005e17bc057407f92aa08941174077a7861554076402992aa1e9c014855722e6016c15880ee80b71e8c036402992aa089402d831d008e253c01f894d008e0d9c31888f11de21e9c01480738ab24e0c4a440298aba0dcc356400b801600143d3809f105e255402382250052155c28882a500e60ac400d89d080e7011c10980910c3100a6417804706ce0284152401d845a02e2005c955013e011c112877b1f16002c44e800d050200a4549801c8053421407b8aa8803b011c0068289050217dc3d38083084a084c2ab8347046a0ea44a7400d862a01dc066400b8f4e011c7cf8fb70aae112c01590770192032c1f49059034202841b3800a800b011c11280050f56042c0fe88e91f3e155c050836700b100163d5810b008e0894002800d00e63b9c78085590aaa253c24180190f150036006855900a201fc37480290039003607580ed00520032060d147031102ae29180aa817f1d2c07940af9fce03f2031c7a300c5010e9a080428127160404940a7869e038a052c19d007d028e2bb817e80f312248b7400d801a01e201cc03901b1026632793c6812b0c8c179408b8e2e0134304809680db022c036408d8c263eac00e853b144220ba045c2a1010501a6034894a80ef023400c836702960a04990877b063a055404a809909a609d418087ab0116158448f844900ee091c06e80970a0200d40b182a704d902662af80990f5609d204cc7a30ef608e204ac14b06ce00643bd815501be134c2af87a30471023618e894f011a0cc401f408d807e0c744a7801b129e4c84487908912b623dc2aa888109e6252a045c36712b600fc77289030fa24224487406980d224dc01f895b0116247c0468873121d023601f870b007e01a44ad872b0116247c49b8c1312061f4404680990d9a405a046c08d129a022c48f8937007e01a44ad872b1826240c41b88d112461a3419d851d013602542ce859f0d9a1b6c317895112a6398418e9023030628b408c85e50b86255c16882908137006c4a740958a3a02344a6808b123e24dc01f806912b61cac6098903106e234449187d1120a226c440833b01361b2c17c8f6b0cae04644a889550a922f3c04a8956813700fc3bf80998116247c49b806912b61cac609890509120262046c08b123e24dc01f806912b61a3419d9360811701a401f84b1033a01a4045894f01360234052808912ad026e03480970117022c2a4895500d2256c01f8937129203bc7c289030fa24a14491809b2146243a04dcf85120e22dc9ee8953116a4fd404d408b8f7e02d2034c0a30c3e028c034808b12aa00fc49b87b312ae1c040528719121d029601f835f03b2251c23086dd1291028e034808b12aa00fc49b894d12d6011c4a7920123b602bc716890f11f609947f5811512a20c7489f80fa80d3247c0518069129a24dc1a082e3007d028e04589550962028c02387b304e5028e48f808b12aa011c4a784b10f66255c26f893701ba155c05189488117022c4a7803f126e1ccc2a588c71299022e045803e814710b411293ab01ce3e7c83d887c81374cd44a840958cba195c6a584dd0bca408c4d6935b12ea38bc3ff86ed0b2626aa044c7bf0f6600fc04a8089123e1a5c4a78937013638e478e892312062f3c3e889511fd6235c9008349128d02564088937012a028c48781d1022e3c644858f1d018d028e053895a81371ecc4ad408d92b6025449b883f121d022601f808d03d61d04352893701360c844ad868d0e5a3b944858089031e064c7b389528137253c29a8f1911fa4302046c937012a14d478c890b1dca256a03eca7f071e046a039c605021e348c302810f027a31ba02ccd591a1a04d46dd405180763e7c18d404d801e1daa024c5f726360c5c18a864503d20a241cf403b83c63fa2019c5770032003e3a7875b0ef2003c16d92d3006600ec0268107009214442868253017e01443d987ab0aae0a643bc82190936034441788a90cf60f82028d321012e0d54337882f04420f8410c40498076012428b849125a61d9c3ad894b0066253c24c84971e4a0134028809708c2158a028c7ab09b621f2024c051001e0b743a787790ece041c3b2803b204600cc150845d04a602fc28d82851366086478d8121011a012433d80970f560442028c74f001e041c01d80330ef20144150845d0a360a145e64051820e1de437d84910932125c79280510c6a1e9c264809680a3081410a82ae809b1de41f7403b8ef200ec286874f001e02fc129845d054200cc96982db05ba1d9c3b28017012a4d54026805101ea016424081e5117e17fc8c5917b04cd01661a9835d00f9014600782dd25a600ec28887790a1a1d3c05f82a1012a1d6c3d5838b1551013623b8a8f0832104c07a8f1b0f56) (ReplayFast.packedGroup 6 0x1d64134807516b2048c046805f00463e7c27882bf061a020408280bd012a248a013c01303ba1dec02780410079008e0ee80130135007e0038029005e004c0ee809b000e00bc01481dd0ef6007c02c85610e721dec08e811f07ce1244048851109ae0e0c011401f800e1ce4014802f0026077498b801f001e12441d0808b017e017c9ab915a803f4b6c00ac0070e7207743bd8561013e01fc7bb844680170c0c18383290026001c0ee877b00f608840288643001602749558f9f005602bc05c808d0181002e00580a700da02bc15e4007800e009c90b89230ef600dc0a2872d06961e7448288291136255c38380b70bca005413d8ba7031e01dc01c891f003e254a01cc061001602647b980ca802b009c4918007028a255c1a5872d0f3a241441480e11295001e01380070152000c066921705c2052c3d584490029001e0a5802705c2485c0ee877b006e02a406e80130042033400a8221015600e4025807b014e00ac125800700f206240218e4e802b041400a808680a307743bd807f00c20142002c03f12ae252c900800501621e12013c1dd0ef64c841948e8b006e004c01380bb0126016c7f1814f0442034c05180571d82018c03785d7019d034e0ee832900fa3a2a05dc0370016018e0ee83291d16018c1ac40ab81761dec1eb8f70812b0a3414a80d50309020625a882318e633d2029c937124609f40298089012a02ac069870d0642036c4cc80811339036e49b892301a60c8405586d512b5034e055805301a502ae04a8053011224dc034854f129e00fc285894d0156255a04ac0690aaa24dc4918053007e0c84386808904fa0252069c08901f102564ad895701030d14325405380a601a42a78081126e00fc285860c8103034c029c03f00d20204248894f126e248c13e870d064238e432b8699131a23e447888ab1c7a03642a9805312fe25bc22b86410c8e06dc06d8e2f0a3a4dec2b984e109ca050c8db809502620c7a06dc657126e04644168fcc81b315540344081929e248c49b803f06421a644788ef11c7a02044a640d38a8e01a2068c1c10abd033e4e4895480071a94001402380462552066c68712a902260448954819705244aa403d807a2552013c02712a9032635280f4818f18744aa4035806a2552062c0d312a902ee074895481671a94059407b80f62552042c08512a9027604e895481734ebc4aa406380c62552057c12912a902b63528100814f1b844aa40a38a522552050c16b12a9027e26a8954813713244aa409789822552049d3ad12a902461d18954811b11844aa407f888a255203ecb8d12a901e63d2895480ef4c9c4aa406d949a255202fc05f12a9019e5a1895480c30b644aa405ba5ba255202cc2ad12a9015e9588954809b3cc44aa40438c06255201bc6a5013d00ce3528096805f1ecc4aa40298f7e2552012c6b512a900863498954802719bc4aa400d8cda2552005c26512a9001e3648954800b1c0452240038042002c00280070ef60d3c350804700060c740098263087602b411a86a702960184006801581861f82006c047069e000c003800b046a02b403b800c802700143098047069e001c748802f000a011c04f800712aa0d3c0018a930d42002c3d1877b002a00a431d8025091a004a012c007000a002c1a78003063a011c3098e91002a1bec834802501d602b403040298ef61b9c3d186fb20d209a4023855d0fc20f2a00ac34f00b6000a009c03914424d74009400b800a001c3d1877b12aa00841a781f30d1e000c04f800f097a083c009871718ea283c02b8a2100990016002800b069e247a005c00b000e011c00a8029002202b42ac800d829609d489a800c8017011c00a8021069e1a840f1934d018a002c4a740298296001c3d1855708fa1eac2aa80bb019a44d430040158f56000c3d1801500da032c8b99077014e008200ac09f0006001400a87a30ef610fc134917320ee00a200ac00712aa00542ab80ee802b000c1948a23008e001c161875b0e2e1d5c0a5802512aa2a4c0028ec5070a0054014c0a7123d0056394809320ee030c03e8058800f1e8c3bd8021069e1a840f180670006027c0218007014e28ac83b822104d2032c0aa871700da0af440d40078042011c021814b12aa0d3c0018a93063a027c03380370f46001c00a806d0106184c065912f0052418c83b803300c1005601080470086052c1a78003013e019c350877b098e08747cb8e85084a3b0406180a30029010e0f186a1069e41a4062867b14f9001e01080470ef6001c04f8757069e000c02180670d421e8c21f826900fe1094041802900f101fe1a78e8480f3032c0508365083d00de0028037123e019e3d1834f06861a3c0368002806f011c1b3402f8aaa011c2ac8003063a00bc0128f97015a01842698082805f09c402380f100064d3404686e920d100a602383670df603fc24a84cb029641dc1524003806e00bc7f38047000a2554001869f0d42277c03389e513aa3db44f14003808e00dc0178029015a3fc41448003029641dc01282a51dce01de2ac8138806f00bc4aa85570f4e00a4077402f80424b9c07b80210006011c0a580a101364e141448ddf1ad604dc09a8c911a3241dc2aa8ee68043001448f4003a312011c0028955263a407c8428317062a027c31e86450dd20a244f289c313aa019c3b68e25064a23e447888690042)) (q (ReplayFast.packedGroup 5 0x26396800592b60014034893700060224023801306ce25344ab870112d615644a48507113238b478c88fb20260172002c00312b6011c0098367129a002c491870d029600144a380110012001c04180f71ad620cc06e81311bbd0026007895a800b000c4ad8013129a002c491800512a6167c010800d06e62524398827b00110036001895b00262534023800d0016248c1b38083121e02142ac8025123d00360058923000a000c4ad8013129a011c1b3894b003a251c006801f0106243c00c80851c12247c0338025808a252200fc04715ca033200ec00312b6004c4a68047129e002c491870d000a254c13d80d68017256c00180a1128e004c461894c800b000c4ad8013129a001405088c3128d00164ad8003008e253c00989230016003c00380f70009003e001802e8017000c4ad802f0006256c009894d008e248c3868367000e243c041902d11e21eac2ac8ef10092252408c85068007002c00180690aaa002c0018069008e253c01f8657129a449c4788ef100e5002e01f8657001e00cc4a581451d72240c3e8800b00d61d72005c03f0016003c4a58033028a3ae448187d1019200dc03482810ef6195c05285490e161e0c18e8efd1dde459c08e82a108ce05ec39b834b0165003e019895b0696151c01f84fb1299002e005805300060514019400b9246002c01f88650d31002e00e800b028a003c01f400b8016014a00ec053000600cc2a3805300061534056400f92461c3432b876f063a014c0018033006e032407b894b03ba1cac00e801f0a92003c77e80ef129216042be8a0f0256146433d93dd280e254448393bd0722247c1b788ad091201c402a85b70526311a00fc0530006029200ec94b01ee014c0018037014a254c00180c900660c742a4800f1dfa03bc4a4838d0b0215f408f811d116a174c2f285e7031e4d5c4a88c8127a5005e0a28957274e252a00ac029000d004e2a580d90026005428b87a30542052c0108519014603dc04180170a2215544a7802f0f56189c00d8688802f4ad4018894e802b03643d5802d002a007400b4015805e052c00a401d8aae1554063803b00d100563d585550026189c43d4013805e155413940018002002e00180328003001c3bd8013005200bc00f830700023b148a3800b002a030c0628560802b00542af400b8eb20342000c01f000e00a401781dd011a000403285628003004c0ee800b004a0002005c511000e00a400f814b0ef6002c181804d0a32025c4a7878b003a247a00fc027003e030c0918519000e1dec00f80c30056077401a80a30b4a01f4189402b8ef6023a00fc027000e00a40a5802f03ba1dec00f874d0ece) (q (ReplayFast.packedGroup 2 0xc0148016800b00140038665001204ac48187d1224d001e003890f000201a40018014800f000403480050f2e000c011890e8003002c002894d0a8e253c00d800112ae02d4003890f069619941874001800a002c4a68547129e000c04484910e720a843cb8331063a2b340ee805f0002166a005c0051c32) (ReplayFast.packedGroup 0 0xfc0008005129e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31967 : (runProg 6 (evenMask 217) (s31967,get4 s31967 0) p31967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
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
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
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
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h79 h91 h96 h106 h111 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u15 := (R (R (R (R (R Z4738 u14 14) u32 32) u78 78) u79 79) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have good : Claims4 f s31967 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3472,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,(R (R Z5348 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1945,Z6554,Z1945,Z1945⟩,⟨Z2692,Z7813,Z2692,Z2692⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),Z3719,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z5640 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,Z6967,Z2080,Z2080⟩,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z564 4),Z3881,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1475,Z5982,Z1475,Z1475⟩,⟨Z2302,Z7200,Z2302,Z2302⟩,(R u57 Z2947 57)⟩,⟨⟨Z905,(R (R Z4868 u14 14) u78 78),Z905,Z905⟩,⟨(R Z1761 u66 66),Z6302,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u128 (R u111 Z2488 111) 128),Z7479,(R u128 (R u111 Z2488 111) 128),(R u128 (R u111 Z2488 111) 128)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3547,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1127,Z5410,Z1127,Z1127⟩,⟨Z1971,Z6638,Z1971,Z1971⟩,(R u53 Z2724 53)⟩,⟨⟨(R u68 Z371 68),Z3761,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1316,Z5678,Z1316,Z1316⟩,⟨(R u42 Z2147 42),Z7038,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u117 Z2847 117)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4780 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1507,Z6058,Z1507,Z1507⟩,⟨Z2350,Z7279,Z2350,Z2350⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R (R Z4884 u14 14) u78 78),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨Z1808,Z6358,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7576,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3599,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1164,(R (R Z5593 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u111 Z2011 111),Z6884,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u65 Z422 65),Z3799,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1346 27),Z5803,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u111 Z2221 111),Z7124,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u128 Z2902 128)⟩,⟨⟨Z758,(R (R Z4823 u14 14) u78 78),Z758,Z758⟩,⟨(R u15 Z1567 15),Z6134,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2398 u78 78),Z7365,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3052⟩,⟨⟨(R u68 Z1006 68),(R (R Z4903 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z6430,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2607,Z7678,Z2607,Z2607⟩,(R u128 Z3311 128)⟩⟩,⟨⟨⟨Z264,Z3651,Z264,Z264⟩,⟨Z1209,(R (R Z5623 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2053,Z6920,Z2053,Z2053⟩,(R u53 Z2760 53)⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z3854,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5842,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u42 Z2253 42),Z7176,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z854 65),(R (R Z4841 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z6218,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7440,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3094⟩,⟨⟨(R u117 Z1062 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),Z6510,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2663,Z7739,Z2663,Z2663⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z5356,Z1114,Z1114⟩,⟨Z1950,Z6578,Z1950,Z1950⟩,Z2703⟩,⟨⟨(R u4 Z340 4),Z3729,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R Z5644 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6983,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z580 68),Z3885,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1481,Z5998,Z1481,Z1481⟩,⟨Z2320,Z7227,Z2320,Z2320⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z914 u66 66),(R (R Z4872 u14 14) u78 78),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1765,Z6310,Z1765,Z1765⟩,⟨(R u128 Z2492 128),Z7516,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3183⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R (R Z5513 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1975,Z6657,Z1975,Z1975⟩,(R u53 Z2728 53)⟩,⟨⟨(R u68 Z378 68),Z3776,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1326,Z5691,Z1326,Z1326⟩,⟨(R u42 Z2154 42),Z7053,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z2878⟩,⟨⟨(R Z650 u78 78),(R (R Z4791 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1531,Z6078,Z1531,Z1531⟩,⟨Z2356,Z7298,Z2356,Z2356⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z976 4),(R (R Z4888 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1816 u67 67),Z6370,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7588,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3613,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,(R (R Z5599 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u111 Z2018 111),Z6892,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z430 65),Z3823,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1358 27),Z5809,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u111 Z2226 111),Z7132,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z2908⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u27 Z1571 27),Z6150,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u111 Z2429 111),Z7393,(R u111 Z2429 111),(R u111 Z2429 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z6453,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,Z7701,Z2613,Z2613⟩,(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3675,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1218,(R (R Z5627 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2059,Z6926,Z2059,Z2059⟩,(R u117 Z2780 117)⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z3861,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R Z1446 u96 96),Z5854,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2259,Z7180,Z2259,Z2259⟩,(R u121 Z2934 121)⟩,⟨⟨Z882,(R (R Z4845 u14 14) u78 78),Z882,Z882⟩,⟨(R u65 Z1700 65),Z6242,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2467,Z7448,Z2467,Z2467⟩,Z3098⟩,⟨⟨(R u117 Z1069 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z6518,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2668,Z7754,Z2668,Z2668⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,Z5395,Z1119,Z1119⟩,⟨Z1959,Z6594,Z1959,Z1959⟩,Z2713⟩,⟨⟨(R u4 Z347 4),Z3735,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1294,(R (R Z5649 u32 32) u96 96),Z1294,Z1294⟩,⟨(R u121 Z2121 121),Z6997,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u68 Z587 68),(R (R Z4756 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1490,Z6014,Z1490,Z1490⟩,⟨(R u111 Z2325 111),Z7242,(R u111 Z2325 111),(R u111 Z2325 111)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z926 27),(R (R Z4876 u14 14) u78 78),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z1788 u3 3),Z6326,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u128 Z2496 128),Z7525,(R u128 Z2496 128),(R u128 Z2496 128)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3585,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R (R Z5519 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z1998 u47 47),Z6674,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u1 Z389 1),Z3784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,Z5695,Z1331,Z1331⟩,⟨Z2189,Z7076,Z2189,Z2189⟩,(R u128 Z2890 128)⟩,⟨⟨(R u15 Z708 15),(R (R Z4795 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6102,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u42 Z2365 42),Z7303,(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u4 Z984 4),(R (R Z4892 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z6394,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z7601,Z2581,Z2581⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z225,Z3633,Z225,Z225⟩,⟨Z1180,(R (R Z5605 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2030,Z6906,Z2030,Z2030⟩,(R u117 Z2752 117)⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3829,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1394,Z5823,Z1394,Z1394⟩,⟨(R u111 Z2233 111),Z7140,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6174,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2435 111),Z7425,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3086⟩,⟨⟨(R u53 Z1032 53),Z5163,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z6474,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,Z7719,Z2635,Z2635⟩,Z3331⟩⟩,⟨⟨⟨(R u15 Z301 15),Z3691,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1230 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2067,Z6935,Z2067,Z2067⟩,(R u117 Z2784 117)⟩,⟨⟨(R u4 Z548 4),Z3873,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1453,Z5923,Z1453,Z1453⟩,⟨Z2278,Z7190,Z2278,Z2278⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z890 u2 2),(R (R Z4851 u14 14) u78 78),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R u42 Z1720 42),Z6254,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7457,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z1087,Z5263,Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z6538,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2677,Z7770,Z2677,Z2677⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3531,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1123,Z5401,Z1123,Z1123⟩,⟨Z1965,Z6614,Z1965,Z1965⟩,Z2717⟩,⟨⟨(R u68 Z361 68),Z3741,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,Z5674,Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z7022,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u117 Z2843 117)⟩,⟨⟨Z599,(R (R Z4765 u14 14) u78 78),Z599,Z599⟩,⟨Z1498,Z6042,Z1498,Z1498⟩,⟨(R u111 Z2336 111),Z7253,(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u121 Z2976 121)⟩,⟨⟨Z956,(R (R Z4880 u14 14) u78 78),Z956,Z956⟩,⟨Z1796,Z6334,Z1796,Z1796⟩,⟨(R u128 Z2500 128),Z7562,(R u128 Z2500 128),(R u128 Z2500 128)⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3593,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R (R Z5589 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2007,Z6742,Z2007,Z2007⟩,(R u117 Z2739 117)⟩,⟨⟨(R u1 Z398 1),Z3793,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z5703,Z1338,Z1338⟩,⟨(R Z2215 u47 47),Z7119,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u128 Z2896 128)⟩,⟨⟨(R u15 Z716 15),(R (R Z4818 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨Z2388,Z7339,Z2388,Z2388⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z990 4),(R (R Z4898 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z6410,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2598,Z7648,Z2598,Z2598⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3642,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R Z1203 u32 32),(R (R Z5619 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,Z6911,Z2040,Z2040⟩,(R u53 Z2756 53)⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z3837,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R Z1420 u32 32),Z5835,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2242,Z7163,Z2242,Z2242⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6198,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2444 111),Z7430,(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1865,Z6494,Z1865,Z1865⟩,⟨Z2658,Z7734,Z2658,Z2658⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z3708,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1235,(R (R Z5635 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2073,Z6940,Z2073,Z2073⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z557 4),Z3877,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1471,Z5966,Z1471,Z1471⟩,⟨(R Z2292 u106 106),Z7194,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 Z2943 121)⟩,⟨⟨Z897,(R (R Z4855 u14 14) u78 78),Z897,Z897⟩,⟨Z1739,Z6278,Z1739,Z1739⟩,⟨(R u111 Z2484 111),Z7466,(R u111 Z2484 111),(R u111 Z2484 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z1098,(R (R Z5344 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1935,Z6546,Z1935,Z1935⟩,⟨Z2684,Z7783,Z2684,Z2684⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3488,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,(R (R Z5349 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1946,Z6561,Z1946,Z1946⟩,⟨Z2693,Z7833,Z2693,Z2693⟩⟩,⟨⟨Z334,Z3722,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,Z6972,Z2081,Z2081⟩,(R u53 Z2809 53)⟩,⟨⟨(R u4 Z566 4),Z3882,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1476,Z5989,Z1476,Z1476⟩,⟨(R Z2316 u47 47),Z7205,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u57 Z2948 57)⟩,⟨⟨Z908,(R (R Z4869 u14 14) u78 78),Z908,Z908⟩,⟨(R (R Z1762 u66 66) u106 106),Z6304,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u111 Z2489 111),Z7484,(R u111 Z2489 111),(R u111 Z2489 111)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3548,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1128,Z5412,Z1128,Z1128⟩,⟨Z1972,Z6646,Z1972,Z1972⟩,(R u53 Z2725 53)⟩,⟨⟨(R u68 Z372 68),Z3762,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1317,Z5679,Z1317,Z1317⟩,⟨(R u42 Z2149 42),Z7042,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u117 Z2848 117)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1509,Z6061,Z1509,Z1509⟩,⟨Z2351,Z7295,Z2351,Z2351⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z4885 u14 14) u78 78),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1813 u67 67),Z6361,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7582,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,(R u128 (R u111 Z3243 111) 128)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3601,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,(R (R Z5595 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u111 Z2012 111),Z6885,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z424 65),Z3800,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1347 27),Z5804,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u111 Z2222 111),Z7128,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u128 Z2903 128)⟩,⟨⟨(R u15 Z767 15),(R (R Z4824 u14 14) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1568,Z6138,Z1568,Z1568⟩,⟨(R (R Z2399 u78 78) u106 106),Z7366,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3072⟩,⟨⟨(R u68 Z1008 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1839,Z6434,Z1839,Z1839⟩,⟨Z2608,Z7691,Z2608,Z2608⟩,(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨Z270,Z3652,Z270,Z270⟩,⟨Z1211,(R (R Z5624 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2055,Z6921,Z2055,Z2055⟩,(R u53 Z2761 53)⟩,⟨⟨Z523,Z3858,Z523,Z523⟩,⟨(R (R Z1443 u91 91) u96 96),Z5843,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u42 Z2254 42),Z7177,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 Z2931 121)⟩,⟨⟨Z859,(R (R Z4842 u14 14) u78 78),Z859,Z859⟩,⟨(R u65 Z1692 65),Z6226,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7442,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u117 Z1064 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z6513,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,Z7743,Z2665,Z2665⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3495,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1115,Z5366,Z1115,Z1115⟩,⟨Z1951,Z6581,Z1951,Z1951⟩,Z2704⟩,⟨⟨(R u4 Z341 4),Z3730,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R (R Z5645 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6987,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z581 68),Z3886,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,Z6002,Z1484,Z1484⟩,⟨(R Z2321 u47 47),Z7229,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R Z915 u66 66),(R (R Z4873 u14 14) u78 78),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1768,Z6314,Z1768,Z1768⟩,⟨Z2493,Z7518,Z2493,Z2493⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3579,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R (R Z5516 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1976,Z6658,Z1976,Z1976⟩,(R u53 Z2729 53)⟩,⟨⟨(R u68 Z379 68),Z3778,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,Z5692,Z1328,Z1328⟩,⟨(R u42 Z2157 42),Z7070,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z651 u79 79),(R (R Z4792 u14 14) u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1533,Z6082,Z1533,Z1533⟩,⟨(R u42 Z2359 42),Z7299,(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z978 4),(R (R Z4889 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1817 u67 67),Z6378,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7593,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3620,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,(R (R Z5600 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u111 Z2021 111),Z6901,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u65 Z431 65),Z3826,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1363 27),Z5812,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u111 Z2228 111),Z7133,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z6154,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨(R u111 Z2430 111),Z7400,(R u111 Z2430 111),(R u111 Z2430 111)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5120 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z6454,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2622,Z7703,Z2622,Z2622⟩,(R u128 (R Z3316 u96 96) 128)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3677,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1221,(R (R Z5628 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2062,Z6927,Z2062,Z2062⟩,(R u117 Z2781 117)⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z3863,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨Z1447,Z5855,Z1447,Z1447⟩,⟨Z2267,Z7182,Z2267,Z2267⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z885 u2 2),(R (R Z4846 u14 14) u78 78),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u65 Z1703 65),Z6246,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2469,Z7449,Z2469,Z2469⟩,Z3102⟩,⟨⟨Z1076,(R (R Z5245 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z6526,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2670,Z7755,Z2670,Z2670⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1120,Z5397,Z1120,Z1120⟩,⟨Z1961,Z6602,Z1961,Z1961⟩,Z2714⟩,⟨⟨(R u4 Z351 4),Z3737,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,(R (R Z5650 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z7003,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u68 Z589 68),(R (R Z4761 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,Z6022,Z1495,Z1495⟩,⟨Z2330,Z7244,Z2330,Z2330⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u27 Z935 27),(R (R Z4877 u14 14) u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1789 u3 3),Z6329,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u128 Z2497 128),Z7527,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3203⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3586,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,(R (R Z5520 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z2001 u47 47),Z6682,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u1 Z392 1),Z3786,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1335,Z5698,Z1335,Z1335⟩,⟨Z2198,Z7077,Z2198,Z2198⟩,Z2891⟩,⟨⟨(R u15 Z710 15),(R (R Z4796 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6110,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2376,Z7305,Z2376,Z2376⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u4 Z986 4),(R (R Z4894 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z6402,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,Z7634,Z2582,Z2582⟩,(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z228,Z3635,Z228,Z228⟩,⟨Z1181,(R (R Z5606 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2032,Z6907,Z2032,Z2032⟩,Z2753⟩,⟨⟨Z469,Z3830,Z469,Z469⟩,⟨(R u27 Z1398 27),Z5826,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u111 Z2234 111),Z7141,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6182,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2438 111),Z7426,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3087⟩,⟨⟨(R u53 Z1038 53),Z5170,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z6478,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z7723,Z2639,Z2639⟩,Z3337⟩⟩,⟨⟨⟨(R Z304 u3 3),Z3692,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R Z1232 u96 96),(R (R Z5632 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2068,Z6936,Z2068,Z2068⟩,(R u117 Z2785 117)⟩,⟨⟨(R u4 Z551 4),Z3874,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1455,Z5954,Z1455,Z1455⟩,⟨(R Z2289 u106 106),Z7191,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u121 Z2940 121)⟩,⟨⟨Z891,(R (R Z4852 u14 14) u78 78),Z891,Z891⟩,⟨(R u42 Z1726 42),Z6262,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7459,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z1088,Z5266,Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z6541,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2678,Z7771,Z2678,Z2678⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3540,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1124,Z5405,Z1124,Z1124⟩,⟨Z1966,Z6622,Z1966,Z1966⟩,Z2718⟩,⟨⟨(R u68 Z365 68),Z3756,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,Z5675,Z1310,Z1310⟩,⟨(R Z2131 u106 106),Z7023,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u15 Z615 15),(R (R Z4766 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1499,Z6046,Z1499,Z1499⟩,⟨Z2346,Z7259,Z2346,Z2346⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R Z4881 u14 14) u78 78),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1802,Z6342,Z1802,Z1802⟩,⟨Z2507,Z7567,Z2507,Z2507⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3594,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,(R (R Z5590 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u111 Z2008 111),Z6839,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z415 65),Z3794,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5737,Z1339,Z1339⟩,⟨(R u111 Z2216 111),Z7120,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z2897⟩,⟨⟨(R u15 Z717 15),(R (R Z4819 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u27 Z1564 27),Z6126,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2395 u106 106),Z7344,(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z999 68),(R (R Z4899 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z6414,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2600,Z7656,Z2600,Z2600⟩,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z3644,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1205,(R (R Z5620 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2044,Z6912,Z2044,Z2044⟩,(R u53 Z2757 53)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z3839,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1435,Z5837,Z1435,Z1435⟩,⟨(R u42 Z2243 42),Z7165,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6202,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2448 111),Z7435,(R u111 Z2448 111),(R u111 Z2448 111)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u117 Z1056 117),Z5231,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z6498,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2660,Z7735,Z2660,Z2660⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z3710,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5636 u32 32) u96 96),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2076,Z6941,Z2076,Z2076⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z560 4),Z3878,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,Z5970,Z1472,Z1472⟩,⟨Z2293,Z7196,Z2293,Z2293⟩,(R u121 Z2944 121)⟩,⟨⟨Z899,(R (R Z4856 u14 14) u78 78),Z899,Z899⟩,⟨Z1744,Z6286,Z1744,Z1744⟩,⟨(R u111 Z2485 111),Z7472,(R u111 Z2485 111),(R u111 Z2485 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z1103,(R (R Z5345 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1937,Z6549,Z1937,Z1937⟩,⟨Z2689,Z7787,Z2689,Z2689⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1110,(R (R Z5350 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1947,Z6562,Z1947,Z1947⟩,⟨Z2694,Z7838,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z335 4),Z3725,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R (R Z5642 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z6973,Z2082,Z2082⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z574 68),Z3883,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1478,Z5990,Z1478,Z1478⟩,⟨(R Z2318 u47 47),Z7221,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R Z911 u66 66),(R (R Z4870 u14 14) u78 78),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6306,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u128 (R u111 Z2490 111) 128),Z7501,(R u128 (R u111 Z2490 111) 128),(R u128 (R u111 Z2490 111) 128)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3550,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,(R (R Z5510 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1973,Z6653,Z1973,Z1973⟩,(R u53 Z2726 53)⟩,⟨⟨(R u68 Z373 68),Z3763,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1319,Z5680,Z1319,Z1319⟩,⟨(R u42 Z2150 42),Z7044,(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z2859⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4787 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1518,Z6070,Z1518,Z1518⟩,⟨(R u42 Z2353 42),Z7296,(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u57 Z3002 57)⟩,⟨⟨Z970,(R (R Z4886 u14 14) u78 78),Z970,Z970⟩,⟨(R Z1814 u67 67),Z6362,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7584,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3602,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1169,(R (R Z5596 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2013,Z6886,Z2013,Z2013⟩,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z427 65),Z3806,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1349 27),Z5807,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2224,Z7129,Z2224,Z2224⟩,Z2904⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4825 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1569 15),Z6142,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7383,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5116 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z6442,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2610,Z7699,Z2610,Z2610⟩,(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3671,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1212,(R (R Z5625 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2056,Z6923,Z2056,Z2056⟩,(R u53 Z2762 53)⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z3859,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R Z1444 u91 91),Z5845,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u42 Z2255 42),Z7178,(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R u121 Z2932 121)⟩,⟨⟨Z864,(R (R Z4843 u14 14) u78 78),Z864,Z864⟩,⟨(R u65 Z1694 65),Z6234,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z7444,Z2454,Z2454⟩,(R u128 Z3096 128)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z6514,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2666,Z7744,Z2666,Z2666⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,Z5371,Z1116,Z1116⟩,⟨Z1952,Z6582,Z1952,Z1952⟩,Z2709⟩,⟨⟨(R u4 Z345 4),Z3732,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R (R Z5647 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6988,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z583 68),(R (R Z4752 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,Z6006,Z1485,Z1485⟩,⟨(R u111 Z2322 111),Z7234,(R u111 Z2322 111),(R u111 Z2322 111)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z916 u66 66),(R (R Z4874 u14 14) u78 78),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1782,Z6318,Z1782,Z1782⟩,⟨(R u128 Z2494 128),Z7520,(R u128 Z2494 128),(R u128 Z2494 128)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3582,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,(R (R Z5517 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1977,Z6666,Z1977,Z1977⟩,(R u53 Z2731 53)⟩,⟨⟨Z384,Z3780,Z384,Z384⟩,⟨Z1329,Z5693,Z1329,Z1329⟩,⟨(R u42 Z2159 42),Z7071,(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u15 Z706 15),(R (R Z4793 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1535,Z6086,Z1535,Z1535⟩,⟨(R u42 Z2360 42),Z7301,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u4 Z980 4),(R (R Z4890 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨Z2560,Z7595,Z2560,Z2560⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3621,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,(R (R Z5603 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u111 Z2023 111),Z6902,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u117 Z2750 117)⟩,⟨⟨Z436,Z3827,Z436,Z436⟩,⟨(R u27 Z1364 27),Z5818,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2230,Z7137,Z2230,Z2230⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1573 15),Z6162,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2432 111),Z7401,(R u111 Z2432 111),(R u111 Z2432 111)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z6462,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,Z7707,Z2623,Z2623⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z3683,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1224,(R (R Z5629 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2064,Z6928,Z2064,Z2064⟩,(R u117 Z2782 117)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z3866,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨Z1449,Z5895,Z1449,Z1449⟩,⟨Z2274,Z7183,Z2274,Z2274⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z887 u2 2),(R (R Z4847 u14 14) u78 78),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1706,Z6250,Z1706,Z1706⟩,⟨Z2472,Z7455,Z2472,Z2472⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z1077,(R (R Z5246 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u117 Z1911 117),Z6533,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2671,Z7759,Z2671,Z2671⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z5398,Z1121,Z1121⟩,⟨Z1962,Z6606,Z1962,Z1962⟩,Z2715⟩,⟨⟨(R u4 Z352 4),Z3738,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R (R Z5651 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z7004,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u68 Z590 68),(R (R Z4763 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1496,Z6034,Z1496,Z1496⟩,⟨(R u111 Z2332 111),Z7246,(R u111 Z2332 111),(R u111 Z2332 111)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z940 u3 3),(R (R Z4878 u14 14) u78 78),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1790 u3 3),Z6330,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2498,Z7535,Z2498,Z2498⟩,Z3209⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3589,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1156,Z5557,Z1156,Z1156⟩,⟨(R Z2003 u47 47),Z6694,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u1 Z395 1),Z3787,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1336,Z5699,Z1336,Z1336⟩,⟨(R Z2210 u47 47),Z7080,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u15 Z711 15),(R (R Z4797 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6114,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2377,Z7310,Z2377,Z2377⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z987 4),(R (R Z4895 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z6406,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2584,Z7641,Z2584,Z2584⟩,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3639,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1182,(R (R Z5607 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2033,Z6908,Z2033,Z2033⟩,(R u53 Z2754 53)⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z3833,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u27 Z1403 27),Z5830,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2235,Z7150,Z2235,Z2235⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6190,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2439 111),Z7428,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3088⟩,⟨⟨(R u53 Z1043 53),(R (R Z5195 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),Z6486,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,Z7728,Z2645,Z2645⟩,Z3339⟩⟩,⟨⟨⟨Z317,Z3696,Z317,Z317⟩,⟨(R Z1233 u96 96),(R (R Z5633 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2070,Z6937,Z2070,Z2070⟩,(R u117 Z2786 117)⟩,⟨⟨(R u4 Z554 4),Z3875,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,Z5958,Z1469,Z1469⟩,⟨(R Z2290 u106 106),Z7192,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 Z2941 121)⟩,⟨⟨Z892,(R (R Z4853 u14 14) u78 78),Z892,Z892⟩,⟨(R u42 Z1729 42),Z6270,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u111 Z2481 111),Z7461,(R u111 Z2481 111),(R u111 Z2481 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z1090,(R (R Z5327 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1919,Z6542,Z1919,Z1919⟩,⟨Z2679,Z7772,Z2679,Z2679⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3543,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1125,Z5408,Z1125,Z1125⟩,⟨Z1968,Z6630,Z1968,Z1968⟩,(R u53 Z2721 53)⟩,⟨⟨(R u68 Z366 68),Z3758,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,Z5676,Z1311,Z1311⟩,⟨(R u42 Z2138 42),Z7027,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u117 Z2845 117)⟩,⟨⟨Z644,(R (R Z4768 u14 14) u78 78),Z644,Z644⟩,⟨Z1500,Z6050,Z1500,Z1500⟩,⟨Z2348,Z7260,Z2348,Z2348⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z966 u67 67),(R (R Z4882 u14 14) u78 78),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1803,Z6350,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7568,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3595,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,(R (R Z5591 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2009,Z6844,Z2009,Z2009⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z418 65),Z3795,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,Z5745,Z1340,Z1340⟩,⟨Z2219,Z7122,Z2219,Z2219⟩,(R u128 Z2899 128)⟩,⟨⟨(R u15 Z719 15),(R (R Z4820 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u27 (R u15 Z1565 15) 27),Z6129,(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7353,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z1002 68),(R (R Z4901 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z6418,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2602,Z7673,Z2602,Z2602⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3645,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R Z1207 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2050,Z6913,Z2050,Z2050⟩,(R u53 Z2758 53)⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z3840,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1436,Z5838,Z1436,Z1436⟩,⟨(R u42 Z2245 42),Z7168,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z849 65),(R (R Z4838 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z6210,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z7438,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3092⟩,⟨⟨(R u117 Z1058 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z6502,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2661,Z7736,Z2661,Z2661⟩,Z3353⟩⟩,⟨⟨⟨(R Z330 u67 67),Z3713,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u57 Z1242 57),(R (R Z5638 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2077,Z6942,Z2077,Z2077⟩,Z2805⟩,⟨⟨(R u4 Z561 4),Z3879,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,Z5974,Z1473,Z1473⟩,⟨(R Z2294 u106 106),Z7197,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u121 Z2945 121)⟩,⟨⟨Z901,(R (R Z4857 u14 14) u78 78),Z901,Z901⟩,⟨Z1750,Z6294,Z1750,Z1750⟩,⟨(R u128 (R u111 Z2486 111) 128),Z7474,(R u128 (R u111 Z2486 111) 128),(R u128 (R u111 Z2486 111) 128)⟩,Z3158⟩,⟨⟨Z1104,(R (R Z5346 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1939,Z6550,Z1939,Z1939⟩,⟨Z2690,Z7804,Z2690,Z2690⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,Z5352,Z1113,Z1113⟩,⟨Z1948,Z6570,Z1948,Z1948⟩,⟨Z2697,Z7844,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z339 4),Z3727,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R Z5643 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6978,Z2083,Z2083⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z577 68),Z3884,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,Z5994,Z1479,Z1479⟩,⟨(R Z2319 u47 47),Z7223,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z913 u66 66),(R (R Z4871 u14 14) u78 78),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R (R Z1764 u66 66) u106 106),Z6309,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨Z2491,Z7510,Z2491,Z2491⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3566,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1132,(R (R Z5512 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1974,Z6654,Z1974,Z1974⟩,(R u53 Z2727 53)⟩,⟨⟨(R u68 Z377 68),Z3775,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1325,Z5685,Z1325,Z1325⟩,⟨(R u42 Z2151 42),Z7048,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z2871⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4790 u14 14) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6074,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u42 Z2354 42),Z7297,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u4 Z973 4),(R (R Z4887 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1815 u67 67),Z6366,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7586,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3603,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1172,(R (R Z5597 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u111 Z2014 111),Z6890,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u65 Z428 65),Z3808,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1355 27),Z5808,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2225,Z7131,Z2225,Z2225⟩,(R u128 Z2905 128)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u27 (R u15 Z1570 15) 27),Z6146,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨(R u111 Z2428 111),Z7384,(R u111 Z2428 111),(R u111 Z2428 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z6450,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2611,Z7700,Z2611,Z2611⟩,(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3674,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1215,(R (R Z5626 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2057,Z6924,Z2057,Z2057⟩,(R u53 Z2763 53)⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z3860,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5852,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u42 Z2256 42),Z7179,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u121 Z2933 121)⟩,⟨⟨Z871,(R (R Z4844 u14 14) u78 78),Z871,Z871⟩,⟨(R u65 Z1698 65),Z6238,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2465,Z7447,Z2465,Z2465⟩,(R u128 Z3097 128)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z6515,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2667,Z7750,Z2667,Z2667⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1117,Z5388,Z1117,Z1117⟩,⟨Z1954,Z6586,Z1954,Z1954⟩,Z2710⟩,⟨⟨(R u4 Z346 4),Z3733,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1290,(R (R Z5648 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u57 Z2095 57),Z6992,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,Z6010,Z1487,Z1487⟩,⟨(R u111 Z2323 111),Z7239,(R u111 Z2323 111),(R u111 Z2323 111)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z917,(R (R Z4875 u14 14) u78 78),Z917,Z917⟩,⟨(R Z1787 u3 3),Z6322,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2495,Z7522,Z2495,Z2495⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3583,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R Z5518 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1984,Z6673,Z1984,Z1984⟩,(R u53 Z2732 53)⟩,⟨⟨Z387,Z3782,Z387,Z387⟩,⟨Z1330,Z5694,Z1330,Z1330⟩,⟨(R u42 Z2162 42),Z7073,(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u15 Z707 15),(R (R Z4794 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1544,Z6094,Z1544,Z1544⟩,⟨Z2362,Z7302,Z2362,Z2362⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z982 4),(R (R Z4891 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z6386,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z7599,Z2576,Z2576⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3632,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,(R (R Z5604 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2026,Z6905,Z2026,Z2026⟩,(R u117 Z2751 117)⟩,⟨⟨Z440,Z3828,Z440,Z440⟩,⟨(R u27 Z1367 27),Z5821,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u111 Z2232 111),Z7139,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1594,Z6170,Z1594,Z1594⟩,⟨(R u111 Z2433 111),Z7423,(R u111 Z2433 111),(R u111 Z2433 111)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u53 Z1027 53),Z5136,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z6470,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,Z7708,Z2634,Z2634⟩,Z3319⟩⟩,⟨⟨⟨Z281,Z3684,Z281,Z281⟩,⟨(R Z1229 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2066,Z6934,Z2066,Z2066⟩,(R u117 Z2783 117)⟩,⟨⟨Z546,Z3868,Z546,Z546⟩,⟨Z1450,Z5914,Z1450,Z1450⟩,⟨Z2276,Z7184,Z2276,Z2276⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z888 u2 2),(R (R Z4848 u14 14) u78 78),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1712,Z6253,Z1712,Z1712⟩,⟨(R (R Z2475 u47 47) u64 64),Z7456,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z1079,Z5255,Z1079,Z1079⟩,⟨(R u117 Z1913 117),Z6537,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2672,Z7764,Z2672,Z2672⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1122,Z5399,Z1122,Z1122⟩,⟨Z1963,Z6610,Z1963,Z1963⟩,Z2716⟩,⟨⟨(R u4 Z353 4),Z3739,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z5652 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z7005,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u68 Z592 68),(R (R Z4764 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,Z6038,Z1497,Z1497⟩,⟨(R u111 Z2334 111),Z7248,(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u121 Z2974 121)⟩,⟨⟨Z950,(R (R Z4879 u14 14) u78 78),Z950,Z950⟩,⟨(R Z1791 u3 3),Z6333,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u128 Z2499 128),Z7553,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3211⟩⟩,⟨⟨⟨Z175,Z3591,Z175,Z175⟩,⟨Z1157,Z5564,Z1157,Z1157⟩,⟨(R u111 Z2005 111),Z6733,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u1 Z396 1),Z3789,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1337,Z5700,Z1337,Z1337⟩,⟨(R Z2212 u47 47),Z7089,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u15 Z713 15),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6118,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2382,Z7334,Z2382,Z2382⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z989 4),(R (R Z4896 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z6409,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2585,Z7643,Z2585,Z2585⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3641,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1186,(R (R Z5617 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2038,Z6909,Z2038,Z2038⟩,(R u53 Z2755 53)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z3835,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u27 Z1404 27),Z5833,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2239,Z7159,Z2239,Z2239⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6193,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u111 Z2441 111),Z7429,(R u111 Z2441 111),(R u111 Z2441 111)⟩,(R u128 Z3089 128)⟩,⟨⟨Z1044,Z5205,Z1044,Z1044⟩,⟨(R u68 Z1864 68),Z6493,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2648,Z7733,Z2648,Z2648⟩,Z3341⟩⟩,⟨⟨⟨Z323,Z3707,Z323,Z323⟩,⟨(R Z1234 u96 96),(R (R Z5634 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2072,Z6938,Z2072,Z2072⟩,(R u117 Z2787 117)⟩,⟨⟨(R u4 Z555 4),Z3876,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1470,Z5962,Z1470,Z1470⟩,⟨(R Z2291 u106 106),Z7193,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 Z2942 121)⟩,⟨⟨Z895,(R (R Z4854 u14 14) u78 78),Z895,Z895⟩,⟨(R Z1735 u2 2),Z6274,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u128 (R u111 Z2483 111) 128),Z7462,(R u128 (R u111 Z2483 111) 128),(R u128 (R u111 Z2483 111) 128)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z1093,(R (R Z5343 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1924,Z6545,Z1924,Z1924⟩,⟨Z2680,Z7782,Z2680,Z2680⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3546,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1126,Z5409,Z1126,Z1126⟩,⟨Z1970,Z6634,Z1970,Z1970⟩,(R u53 Z2722 53)⟩,⟨⟨(R u68 Z367 68),Z3759,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1315,Z5677,Z1315,Z1315⟩,⟨(R u42 Z2140 42),Z7037,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u117 Z2846 117)⟩,⟨⟨Z645,(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96),Z645,Z645⟩,⟨Z1505,Z6054,Z1505,Z1505⟩,⟨(R u42 Z2349 42),Z7261,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z4883 u14 14) u78 78),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1805,Z6354,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7574,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3596,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,(R (R Z5592 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2010,Z6870,Z2010,Z2010⟩,(R u117 Z2742 117)⟩,⟨⟨(R u65 Z421 65),Z3797,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1344 27),Z5802,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u111 Z2220 111),Z7123,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u128 Z2900 128)⟩,⟨⟨(R u15 Z722 15),(R (R Z4822 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u27 Z1566 27),Z6130,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2397 u78 78) u106 106),Z7364,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z1004 68),(R (R Z4902 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z6426,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2606,Z7674,Z2606,Z2606⟩,(R u128 Z3307 128)⟩⟩,⟨⟨⟨Z257,Z3649,Z257,Z257⟩,⟨(R Z1208 u32 32),(R (R Z5622 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2052,Z6917,Z2052,Z2052⟩,(R u53 Z2759 53)⟩,⟨⟨Z493,Z3841,Z493,Z493⟩,⟨(R (R Z1441 u91 91) u96 96),Z5839,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2248,Z7173,Z2248,Z2248⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z851 65),(R (R Z4840 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,Z6214,Z1680,Z1680⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7439,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3093⟩,⟨⟨(R u117 Z1059 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z6506,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2662,Z7737,Z2662,Z2662⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z3718,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5639 u32 32) u96 96),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2078,Z6961,Z2078,Z2078⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z563 4),Z3880,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1474,Z5978,Z1474,Z1474⟩,⟨Z2295,Z7198,Z2295,Z2295⟩,Z2946⟩,⟨⟨Z903,(R (R Z4858 u14 14) u78 78),Z903,Z903⟩,⟨(R (R Z1760 u66 66) u106 106),Z6298,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u111 Z2487 111),Z7475,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3177⟩,⟨⟨Z1105,(R (R Z5347 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1942,Z6553,Z1942,Z1942⟩,⟨Z2691,Z7810,Z2691,Z2691⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31967 ok31967)
