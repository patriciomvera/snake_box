import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29151 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3408183) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 138553095848026) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 7969741114352389636108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315693645)) (node (node (lf 10805715087) (lf 3260777) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 9298240002412830916708) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 846759199492243478) (lf 118211661586583) (lf 118211661586583)) (lf 2007267)) (node (node (lf 14563942553) (lf 1884262) (lf 14563942553) (lf 14563942553)) (node (lf 136901614297269) (lf 1044959918186889238) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195735) (lf 828753597075750950) (lf 123710025195735) (lf 123710025195735)) (lf 136905641238713)) (node (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 1044959920468590648) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 140753058463836) (lf 1908841) (lf 1908841)) (lf 1157564759124345056))) (node (node (node (lf 598041) (lf 3178821) (lf 598041) (lf 598041)) (node (lf 34637904994319) (lf 139654083887216) (lf 34637904994319) (lf 34637904994319)) (node (lf 16175079625) (lf 999876089399181324) (lf 16175079625) (lf 16175079625)) (lf 7584211047)) (node (node (lf 5570224147) (lf 3424627) (lf 5570224147) (lf 5570224147)) (node (lf 103915996995749) (lf 1022421578413490188) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901705) (lf 7231871362397781671968) (lf 8120901705) (lf 8120901705)) (lf 8121131109)) (node (node (lf 12684845197) (lf 125358956118106) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 1022425977802244128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401323098144) (lf 7969885249331675054128) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 1007675)) (node (node (lf 1035927981128999074) (lf 125356540198966) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125357748953282) (lf 140752723607612) (lf 125357748953282) (lf 125357748953282)) (lf 136905372803303) (lf 3178765))) (node (node (node (lf 11476770955) (lf 3490133) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 9150621000632472748108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 846754801445732366) (lf 14698569875) (lf 14698569875)) (lf 1144046262788341934)) (node (node (lf 98966248267922) (lf 3473789) (lf 98966248267922) (lf 98966248267922)) (node (lf 1499191) (lf 846754801915494414) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 8191201133424225517600) (lf 52232909840411) (lf 52232909840411)) (lf 8523817079)) (node (node (lf 1297089471455625232) (lf 102266124582956) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 1022439172210409508) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 1153025970828460092) (lf 1876195) (lf 1876195)) (lf 1153060609606975676)) (node (node (lf 12416524455) (lf 123157785346106) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1044959921408114758) (lf 4899528773) (lf 4899528773)) (lf 909421) (lf 3227927))) (node (node (node (lf 13758734477) (lf 3318163) (lf 13758734477) (lf 13758734477)) (node (lf 1080961229026328720) (lf 8412724223781565628506) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 8191327227616722354196) (lf 1761367) (lf 1761367)) (lf 16175145137)) (node (node (lf 3825410071) (lf 1474612) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 1022424877485293588) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 1153049058693939232) (lf 68725718605901) (lf 68725718605901)) (lf 17114783927)) (node (node (lf 10773132750418941878306) (lf 112161863598126) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564735) (lf 124806381666352) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 1153030369411907652) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 9445881521099734106302)) (node (node (lf 11611234443) (lf 136353133035596) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 5534662810227242549260) (lf 1663051) (lf 1663051)) (lf 1958115) (lf 3162407)))) (node (node (node (node (lf 1161964990027153418) (lf 3227961) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 103915728511117) (lf 138553498501216) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 7231952416195958210572) (lf 15906480325) (lf 15906480325)) (lf 7315497005)) (node (node (lf 11879456909) (lf 3391851) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579221) (lf 9298276037806919712880) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 1153040261929697302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023651)) (node (node (lf 12550627475) (lf 2080894) (lf 12550627475) (lf 12550627475)) (node (lf 136901614280857) (lf 1022420479841370138) (lf 136901614280857) (lf 136901614280857)) (node (lf 1144037465621479638) (lf 855775194840023078) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141303956054201)) (node (node (lf 10846928735012546469922) (lf 131953475846196) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14161600707) (lf 855787289937690684) (lf 14161600707) (lf 14161600707)) (lf 66528037642343) (lf 3195139))) (node (node (node (lf 1384593) (lf 3162439) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 8486466156383682871372) (lf 97318524510351) (lf 97318524510351)) (node (lf 131955087179920) (lf 6125039686479826386958) (lf 131955087179920) (lf 131955087179920)) (lf 8523735143)) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 124803965747212) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043081) (lf 6789194540624220913696) (lf 136903762043081) (lf 136903762043081)) (lf 1024117)) (node (node (lf 12684796045) (lf 125359358771296) (lf 12684796045) (lf 12684796045)) (node (lf 105016045559987) (lf 1044959918857977888) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248821471) (lf 8191327243009885143088) (lf 17248821471) (lf 17248821471)) (lf 2056379)) (node (node (lf 2751782949) (lf 138550679928886) (lf 2751782949) (lf 2751782949)) (node (lf 5839069255) (lf 1022435875420307518) (lf 5839069255) (lf 5839069255)) (lf 132506789388489) (lf 3162383))) (node (node (node (lf 13624270987) (lf 3178841) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 9298140915524447191126) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973368853) (lf 1153049057485979662) (lf 5973368853) (lf 5973368853)) (lf 13577312605488510992432)) (node (node (lf 10256777044238889312274) (lf 3383707) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 34638307581975) (lf 124804099964942) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 882793494069411872) (lf 122610245066907) (lf 122610245066907)) (lf 8523800679)) (node (node (lf 123156108083344) (lf 123156845821996) (lf 123156108083344) (lf 123156108083344)) (node (lf 1423205656064114732) (lf 846767996055027750) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1876069) (lf 972880879779774524) (lf 1876069) (lf 1876069)) (lf 69826438225983)) (node (node (lf 15637749925) (lf 136351925076026) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1022439175700070488) (lf 7047028805) (lf 7047028805)) (lf 909411) (lf 3162395))) (node (node (node (lf 95667176464522) (lf 3490145) (lf 95667176464522) (lf 95667176464522)) (node (lf 3691421747) (lf 8486529214475047567450) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 6493974572352735019030) (lf 52232641372183) (lf 52232641372183)) (lf 958563)) (node (node (lf 5972893717) (lf 112162400469046) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 1022439171136667668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 1153018272636338212) (lf 8389369933) (lf 8389369933)) (lf 2039929)) (node (node (lf 99517413499043) (lf 131953073193006) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672815) (lf 140749300523056) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 140750642446404) (lf 57731273252903) (lf 57731273252903)) (lf 141304359002361)) (node (node (lf 12550758563) (lf 123159664394326) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 5903633720499123699724) (lf 13758980291) (lf 13758980291)) (lf 1859787) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 136354743648356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 846753701934104588) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175177901)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (node (lf 31339638464533) (lf 1022399588180606988) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 1153024869035114522) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056403)) (node (node (lf 14698373275) (lf 126457528238156) (lf 14698373275) (lf 14698373275)) (node (lf 9150418326558640242840) (lf 1022407286104293408) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 139653010940118) (lf 8560118009296671146032) (lf 139653010940118) (lf 139653010940118)) (lf 9445854497302812229816)) (node (node (lf 96218610196643) (lf 8265123228703135580212) (lf 96218610196643) (lf 96218610196643)) (node (lf 5167980613) (lf 891816086956720188) (lf 5167980613) (lf 5167980613)) (lf 66527500738633) (lf 3514795))) (node (node (node (lf 1646761) (lf 3375437) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 8486484170782192386124) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 720654011879129102) (lf 1728595) (lf 1728595)) (lf 8523735087)) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 140754333827084) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570696) (lf 1153018272367902752) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 958517)) (node (node (lf 103364831690892) (lf 138553766936676) (lf 103364831690892) (lf 103364831690892)) (node (lf 105015911276699) (lf 1022413883442593828) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345441441) (lf 140749300269104) (lf 141302345441441) (lf 141302345441441)) (lf 14020088513050675347516)) (node (node (lf 3288670245) (lf 8486529194683838267446) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 124807723843652) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803273) (lf 3293455))) (node (node (node (lf 42334217707533) (lf 3293529) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524526737) (lf 8486529212276024311894) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241853461) (lf 6493974571253223391252) (lf 6241853461) (lf 6241853461)) (lf 17248952559)) (node (node (lf 118209782145171) (lf 3506559) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 1022399588717477908) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331803290) (lf 8560181050895361425440) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 7986798647)) (node (node (lf 11476967587) (lf 138550008840236) (lf 11476967587) (lf 11476967587)) (node (lf 12685107373) (lf 124805710577702) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076771388835266596) (lf 1044938474623041596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 14093884496544365527102)) (node (node (lf 1400875) (lf 8855419042361449857082) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 140754334449752) (lf 14564270279) (lf 14564270279)) (lf 811051) (lf 3178785))) (node (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 9298194960918998990938) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 720658409925640214) (lf 119311441748119) (lf 119311441748119)) (lf 974931)) (node (node (lf 10268893333) (lf 117660227125306) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 1022405086409916438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1153024869706203172) (lf 69825498701915) (lf 69825498701915)) (lf 13872496543863466164280)) (node (node (lf 125905692598437) (lf 8855419035764380090414) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551833775) (lf 855785090914435128) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407277777095) (lf 1153049061244076102) (lf 131407277777095) (lf 131407277777095)) (lf 141304358969569)) (node (node (lf 24741897609229) (lf 136353804124246) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504331) (lf 6125039685380314759180) (lf 14698504331) (lf 14698504331)) (lf 1663147) (lf 3457327)))) (node (node (node (node (lf 204817) (lf 3522875) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (node (lf 16174915785) (lf 1153029266142167052) (lf 16174915785) (lf 16174915785)) (lf 16980484301)) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025196665124454420) (lf 1022408384273760268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901719) (lf 140747823874074) (lf 8120901719) (lf 8120901719)) (lf 1728691)) (node (node (lf 10805797005) (lf 126458199326806) (lf 10805797005) (lf 10805797005)) (node (lf 34638710399027) (lf 846764697520144416) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332690051105) (lf 855780692398161968) (lf 53332690051105) (lf 53332690051105)) (lf 2056315)) (node (node (lf 127005875298467) (lf 102266795671606) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 124807186972732) (lf 125907840311491) (lf 125907840311491)) (lf 108807751488355205353373736) (lf 3227913))) (node (node (node (lf 1812045835) (lf 3490127) (lf 1812045835) (lf 1812045835)) (node (lf 131404458745999) (lf 9298167931624653324364) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 747675609643401230) (lf 14698602707) (lf 14698602707)) (lf 16175194287)) (node (node (lf 1243022086067363858) (lf 3375485) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 9002857885867424759956) (lf 1022407284896333838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9150593986187843141784) (lf 8560118000500578123808) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 16980549861)) (node (node (lf 158331889188880) (lf 7527082324569524437036) (lf 158331889188880) (lf 158331889188880)) (node (lf 9224227824150619963546) (lf 1022424878559035428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827491) (lf 1153024871048380472) (lf 827491) (lf 827491)) (lf 141304224719037)) (node (node (lf 7046832169) (lf 9298239977124063477814) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575462789314) (lf 140754334285892) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8855486620552901755048) (lf 3277077))) (node (node (node (lf 1207006484530069517) (lf 3440987) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 132503030833321) (lf 9150621006130030886998) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262711205956) (lf 1153009475469443092) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 17248952557)) (node (node (lf 117659959230615) (lf 1425454) (lf 117659959230615) (lf 117659959230615)) (node (lf 135802505339063) (lf 1022418280415428628) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332555817037) (lf 999887084515459104) (lf 53332555817037) (lf 53332555817037)) (lf 16712130775)) (node (node (lf 12013887651) (lf 9298167914032467279916) (lf 12013887651) (lf 12013887651)) (node (lf 139100905971885) (lf 846773493613166640) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644005) (lf 8191327250706466537534) (lf 134705812644005) (lf 134705812644005)) (lf 141304358756543)) (node (node (lf 3959775243) (lf 123158993305676) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 17181728860) (lf 15638012101) (lf 15638012101)) (lf 1941731) (lf 3178789))) (node (node (node (lf 2214731789) (lf 3424615) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 9371972933313251541088) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 8560081966206000955414) (lf 119311441649815) (lf 119311441649815)) (lf 679987)) (node (node (lf 10805780629) (lf 1753174) (lf 10805780629) (lf 10805780629)) (node (lf 94300641405253634983526424) (lf 1022425977131155478) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6376087639) (lf 6789194543922755797030) (lf 6376087639) (lf 6376087639)) (lf 136905775325369)) (node (node (lf 1026915284316102818) (lf 9150404814656219037748) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 139650796044462) (lf 101161714286648) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394310) (lf 1153043564893814872) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304224686305)) (node (node (lf 33538124849165) (lf 125358956118106) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 8560009903114404757516) (lf 51132458639373) (lf 51132458639373)) (lf 8389533805) (lf 3375413))))) (node (node (node (node (node (lf 286731) (lf 3424567) (lf 286731) (lf 286731)) (node (lf 103915728511141) (lf 139652607492186) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980293) (lf 747674510131773452) (lf 13758980293) (lf 13758980293)) (lf 7315693613)) (node (node (lf 11879456911) (lf 3309929) (lf 11879456911) (lf 11879456911)) (node (lf 6863008549520194945170) (lf 9298276031209849946212) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 1153024868766679062) (lf 135804653068487) (lf 135804653068487)) (lf 2007251)) (node (node (lf 14564139161) (lf 1966192) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297257) (lf 140754333909014) (lf 136901614297257) (lf 136901614297257)) (node (lf 140202833862875) (lf 8560118003799113007142) (lf 140202833862875) (lf 140202833862875)) (lf 136905641107641)) (node (node (lf 30239724216359) (lf 123157382692916) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624713411) (lf 140749837197368) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 1153049062854688862) (lf 62129454243941) (lf 62129454243941)) (lf 1157564758855909600))) (node (node (node (lf 598057) (lf 3195205) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 138555109113976) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079569) (lf 140746884349964) (lf 16175079569) (lf 16175079569)) (lf 8523751535)) (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 1022424876948422668) (lf 103915996995733) (lf 103915996995733)) (node (lf 103972048137830297584074776) (lf 7969741125347505913888) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 991349)) (node (node (lf 10805747853) (lf 131956025983066) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550600218) (lf 1022435873407041568) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321433) (lf 891809489417191472) (lf 15101321433) (lf 15101321433)) (lf 2072827)) (node (node (lf 1035927981531660455) (lf 126456051843126) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125358017388738) (lf 140750105829436) (lf 125358017388738) (lf 125358017388738)) (lf 132506789404873) (lf 3195149))) (node (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 9150666036628746534988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 981902380672499858) (lf 1153024868229808142) (lf 981902380672499858) (lf 981902380672499858)) (lf 1974385)) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 1022424877082640398) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608357357961290) (lf 1153024869437767712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8121147495)) (node (node (lf 1297089471455625232) (lf 112161729380396) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 1044959919126413348) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892579) (lf 882808887232200764) (lf 1892579) (lf 1892579)) (lf 1153060609606910140)) (node (node (lf 15637749927) (lf 125356808634426) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 140754334302278) (lf 5973286983) (lf 5973286983)) (lf 893027) (lf 3277079))) (node (node (node (lf 918828891648401546) (lf 3375457) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1080961229026295952) (lf 8486511200076538052698) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775721031) (lf 999880487445692436) (lf 52232775721031) (lf 52232775721031)) (lf 17248952497)) (node (node (lf 5972893719) (lf 119858847760436) (lf 5972893719) (lf 5972893719)) (node (lf 105015642742935) (lf 1022425976996937748) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 6789194542823244169252) (lf 6510321741) (lf 6510321741)) (lf 16577781975)) (node (node (lf 10773348923201055662114) (lf 117659421818926) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 34638576148527) (lf 1044959919931719728) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003056068993060733092) (lf 8191327254005001420868) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 9445881521099733975230)) (node (node (lf 11745452195) (lf 138552156323916) (lf 11745452195) (lf 11745452195)) (node (lf 630859) (lf 5903597691702104670220) (lf 630859) (lf 630859)) (lf 2056431) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 139653010145376) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 7969822179145682452492) (lf 13758931085) (lf 13758931085)) (lf 16175177957)) (node (node (lf 1187981) (lf 3441003) (lf 1187981) (lf 1187981)) (node (lf 33538661834773) (lf 138001326563388) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191327264458147414166) (lf 1044917583902113814) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023635)) (node (node (lf 14698111123) (lf 119860458373196) (lf 14698111123) (lf 14698111123)) (node (lf 833265998702641304) (lf 1022424877887946778) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123160269373654) (lf 1153040263003439142) (lf 123160269373654) (lf 123160269373654)) (lf 136904835801273)) (node (node (lf 10847144907794660253730) (lf 136351522422836) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14161633475) (lf 1022421581634715708) (lf 14161633475) (lf 14161633475)) (lf 62129454243913) (lf 3260675))) (node (node (node (lf 1646737) (lf 3211591) (lf 1646737) (lf 1646737)) (node (lf 105015240155303) (lf 9150548943038434689100) (lf 105015240155303) (lf 105015240155303)) (node (lf 131956429389968) (lf 6493974567954688507918) (lf 131956429389968) (lf 131956429389968)) (lf 909415)) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1022439170599796748) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043033) (lf 7305703374689027883040) (lf 136903762043033) (lf 136903762043033)) (lf 8389566517)) (node (node (lf 846764701211852940) (lf 138553498501216) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105016045559979) (lf 140752723378208) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321377) (lf 1153040263674527792) (lf 15101321377) (lf 15101321377)) (lf 2072701)) (node (node (lf 3288670247) (lf 8486421108292781178934) (lf 3288670247) (lf 3288670247)) (node (lf 5839052867) (lf 140754334236734) (lf 5839052867) (lf 5839052867)) (lf 132506789388457) (lf 3211535))) (node (node (node (lf 11476885643) (lf 3211609) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672337) (lf 9371927891819419615318) (lf 62125695672337) (lf 62125695672337)) (node (lf 6241804357) (lf 5903633724897170210836) (lf 6241804357) (lf 6241804357)) (lf 1657386792662171696)) (node (node (lf 1252047979033067543) (lf 3408255) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 93696104730989123407855654) (lf 1022439170734014478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245001371) (lf 8560172043696106668064) (lf 122610245001371) (lf 122610245001371)) (lf 8523800663)) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 1022420480646676518) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139018789) (lf 8191327249606954909756) (lf 57731139018789) (lf 57731139018789)) (lf 14093884496544902529118)) (node (node (lf 12416589993) (lf 138550948364346) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 1044959922616074328) (lf 7047159881) (lf 7047159881)) (lf 909387) (lf 3195163))) (node (node (node (lf 9664848010) (lf 3514795) (lf 9664848010) (lf 9664848010)) (node (lf 3959857203) (lf 9150612001129799385178) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 6789122477532624715798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 958547)) (node (node (lf 3825475609) (lf 126456051843126) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 1044959918052671508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 828752497564123172) (lf 1826911) (lf 1826911)) (lf 66528440295513)) (node (node (lf 125905692565667) (lf 138550143057966) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911309487) (lf 140754334122032) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798918) (lf 972886377337913414) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 141304359002353)) (node (node (lf 12550758539) (lf 125358687682646) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 7231799293808627335180) (lf 14698520779) (lf 14698520779)) (lf 1859755) (lf 3326247)))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 138553766936676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375923727) (lf 1153024868095590412) (lf 6375923727) (lf 6375923727)) (lf 16980484325)) (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 1022401787203895308) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 7969885237237047148570) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056371)) (node (node (lf 120409073868947) (lf 138552156323916) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116994424628641944) (lf 1022408385615937568) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 139652943790294) (lf 1153022671488221232) (lf 139652943790294) (lf 139652943790294)) (lf 9187586568371679461560)) (node (node (lf 127005338443943) (lf 8486529193584326639668) (lf 127005338443943) (lf 127005338443943)) (node (lf 6778593349) (lf 972880880249536572) (lf 6778593349) (lf 6778593349)) (lf 66528037642313) (lf 3383707))) (node (node (node (lf 109962438312080) (lf 3457357) (lf 109962438312080) (lf 109962438312080)) (node (lf 131404458762415) (lf 9150566957436944203852) (lf 131404458762415) (lf 131404458762415)) (node (lf 712787) (lf 8191075022739054264334) (lf 712787) (lf 712787)) (lf 909359)) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 1022398488803180558) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905540248) (lf 7231952427191074488352) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 16980582645)) (node (node (lf 103364428988556) (lf 138553901154406) (lf 103364428988556) (lf 103364428988556)) (node (lf 105015911211163) (lf 1022418281489170468) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248821409) (lf 1153043562209460272) (lf 17248821409) (lf 17248821409)) (lf 14020088513050675216444)) (node (node (lf 3825541157) (lf 9150611981338590085174) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1022439174357893188) (lf 127008023044291) (lf 127008023044291)) (lf 136905372803241) (lf 3178773))) (node (node (node (lf 1206988890464952330) (lf 3342681) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 132503030849709) (lf 8855464093750886432854) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973254165) (lf 6789122476433113088020) (lf 5973254165) (lf 5973254165)) (lf 16175194289)) (node (node (lf 100065759912082) (lf 3539327) (lf 100065759912082) (lf 100065759912082)) (node (lf 101717107957911) (lf 1022405086275698708) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020317460381850) (lf 972865486616985632) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 7986667575)) (node (node (lf 12013838499) (lf 139649520484396) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021037) (lf 1044959919260631078) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132933) (lf 140750105575484) (lf 130307766132933) (lf 130307766132933)) (lf 115457101795695841518534718)) (node (node (lf 3154485291) (lf 9298239979323086733370) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 124809468690524) (lf 15638012103) (lf 15638012103)) (lf 614443) (lf 3211553))) (node (node (node (lf 1140973581) (lf 3457381) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 9371981937213971415130) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1153009475603660822) (lf 122610110881991) (lf 122610110881991)) (lf 974899)) (node (node (lf 10805780631) (lf 119859250413626) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 846759199962005526) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 882795693092667428) (lf 6510338135) (lf 6510338135)) (lf 13872496543863466033208)) (node (node (lf 125906229469349) (lf 8855473078959908634670) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015844192430) (lf 1022424879901212728) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407277777063) (lf 999917870841036888) (lf 131407277777063) (lf 131407277777063)) (lf 141304358904033)) (node (node (lf 33538393350181) (lf 138552827412566) (lf 33538393350181) (lf 33538393350181)) (node (lf 981896882577490058) (lf 6493974566855176880140) (lf 981896882577490058) (lf 981896882577490058)) (lf 9224444023323630321834) (lf 3211569)))) (node (node (node (node (lf 335889) (lf 3277117) (lf 335889) (lf 335889)) (node (lf 26941189349415) (lf 138553901154406) (lf 26941189349415) (lf 26941189349415)) (node (lf 16175079629) (lf 7969885229540465754124) (lf 16175079629) (lf 16175079629)) (lf 16980484269)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447603) (lf 1022413881831981068) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769431) (lf 1153049058291286042) (lf 66526963769431) (lf 66526963769431)) (lf 9224480056518695862450)) (node (node (lf 12684894363) (lf 138552827412566) (lf 12684894363) (lf 12684894363)) (node (lf 34638710399019) (lf 1022420480244023328) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690018337) (lf 7969876242132420296752) (lf 53332690018337) (lf 53332690018337)) (lf 1024123)) (node (node (lf 127005875364007) (lf 112162400469046) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 999902478013808700) (lf 125907840344261) (lf 125907840344261)) (lf 132506789404901) (lf 3260681))) (node (node (node (lf 1812062219) (lf 3375445) (lf 1812062219) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 8486529206778466173004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 792711605917188110) (lf 14430134467) (lf 14430134467)) (lf 17114718439)) (node (node (lf 10268876947) (lf 3391869) (lf 10268876947) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 1022408384407977998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454455960) (lf 1153022670414479392) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 16980549813)) (node (node (lf 1297089471455625232) (lf 8043591158634331406380) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224218816401005428890) (lf 1022425978070679588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843875) (lf 855785090444673080) (lf 843875) (lf 843875)) (lf 141304224653501)) (node (node (lf 7046897705) (lf 112162668904506) (lf 7046897705) (lf 7046897705)) (node (lf 126458200129735) (lf 1022435875957178438) (lf 126458200129735) (lf 126458200129735)) (lf 9150634525732254580904) (lf 3293461))) (node (node (node (lf 11610988683) (lf 3473755) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833297) (lf 9150666042126304673878) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308438262711205908) (lf 1153018271562596372) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 16175177905)) (node (node (lf 1253401) (lf 126455514972206) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 846758100450377748) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 1044923081460252704) (lf 68725987057755) (lf 68725987057755)) (lf 16712130743)) (node (node (lf 8338730055520019054755) (lf 98967723868206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091061) (lf 1022424879364341808) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 1153049060707205182) (lf 128108474179749) (lf 128108474179749)) (lf 140204310257855)) (node (node (lf 11745468587) (lf 125358016593996) (lf 11745468587) (lf 11745468587)) (node (lf 1777865) (lf 17181925468) (lf 1777865) (lf 1777865)) (lf 2056429) (lf 3195173))) (node (node (node (lf 3288473613) (lf 3457383) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 9372081019704308629600) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 1153018271696814102) (lf 135804250415255) (lf 135804250415255)) (lf 111830139851395718072385586)) (node (node (lf 12416393365) (lf 1785946) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289750265880) (lf 1022435872735952918) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451415) (lf 792724800056721446) (lf 69825364451415) (lf 69825364451415)) (lf 141303956283609)) (node (node (lf 1026919682362613922) (lf 102266661453876) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 139650796011694) (lf 124806918537272) (lf 139650796011694) (lf 139650796011694)) (node (lf 9076870068535266394278) (lf 1153049062452035672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303956250849)) (node (node (lf 59927477723149) (lf 126458467762266) (lf 59927477723149) (lf 59927477723149)) (node (lf 59929625468941) (lf 1153009474932572172) (lf 59929625468941) (lf 59929625468941)) (lf 7584194637) (lf 3424565))))) (node (node (node (node (node (lf 286739) (lf 3178809) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 125359358771296) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 792710506405560332) (lf 13758980237) (lf 13758980237)) (lf 8389501005)) (node (node (lf 1187983) (lf 3342697) (lf 1187983) (lf 1187983)) (node (lf 1482805) (lf 9298240003512342544486) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 7969885235038023893014) (lf 122609976533143) (lf 122609976533143)) (lf 2007219)) (node (node (lf 1269787) (lf 2031736) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 1022405086678351898) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202833862871) (lf 846767995585265702) (lf 140202833862871) (lf 140202833862871)) (lf 141303956185305)) (node (node (lf 56628540153895) (lf 125356405981236) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161584323) (lf 140752723574840) (lf 14161584323) (lf 14161584323)) (lf 66527500755045) (lf 1157563659344281824))) (node (node (node (lf 1188989886728962064) (lf 3293509) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 91277957943850287122169894) (lf 139654620758136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131956429390024) (lf 1153049057351761932) (lf 131956429390024) (lf 131956429390024)) (lf 925807)) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 1022425976460066828) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509769) (lf 8560036935707285307424) (lf 123709622509769) (lf 123709622509769)) (lf 8121131061)) (node (node (lf 12684894357) (lf 138553095848026) (lf 12684894357) (lf 12684894357)) (node (lf 94905178115550791936065562) (lf 124805307924512) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 141302345490649) (lf 1153030368069730352) (lf 141302345490649) (lf 141302345490649)) (lf 2089211)) (node (node (lf 1035927981531652258) (lf 131953610063926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125358017413317) (lf 140754334220348) (lf 125358017413317) (lf 125358017413317)) (lf 132506789404841) (lf 3244301))) (node (node (node (lf 10403045515) (lf 3424599) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 8265123247394833252438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241853523) (lf 855762000700489742) (lf 6241853523) (lf 6241853523)) (lf 1657386792662171752)) (node (node (lf 1252030384833749010) (lf 3539325) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 34638441930775) (lf 1022425976594284558) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584825608357357895706) (lf 1153025968949411872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8121147479)) (node (node (lf 15100813465) (lf 117659287601196) (lf 15100813465) (lf 15100813465)) (node (lf 68723570860077) (lf 140752723410980) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859779) (lf 1153029269363392572) (lf 1859779) (lf 1859779)) (lf 1139548161054703804)) (node (node (lf 11879653541) (lf 126456320278586) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 118753900331096) (lf 7047028807) (lf 7047028807)) (lf 893003) (lf 3293463))) (node (node (node (lf 1215997189231337482) (lf 3408225) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 1080961228892078224) (lf 9298167939321234718810) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775720983) (lf 140747421220884) (lf 52232775720983) (lf 52232775720983)) (lf 9445818464107210014896)) (node (node (lf 2214797333) (lf 131953475846196) (lf 2214797333) (lf 2214797333)) (node (lf 135801968320663) (lf 1022435872601735188) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 792723700545093668) (lf 8389402717) (lf 8389402717)) (lf 16577781943)) (node (node (lf 10773348927599102173218) (lf 119858445107246) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 69823216705591) (lf 140749300326448) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 999906875724759108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9445881521099197104318)) (node (node (lf 12550791339) (lf 139651667968076) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 6493893502061884063756) (lf 6107537483) (lf 6107537483)) (lf 1958091) (lf 3227943)))) (node (node (node (node (lf 1335435) (lf 3309881) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 126459138850916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906480269) (lf 828739303424589836) (lf 15906480269) (lf 15906480269)) (lf 16980517101)) (node (node (lf 11879587985) (lf 3457387) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 124807724097604) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 140747555438614) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023603)) (node (node (lf 12550627467) (lf 123158993305676) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424628740264) (lf 124804905271322) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1144037465621479638) (lf 1153049059096592422) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445854497302812360920)) (node (node (lf 10847144912192706764834) (lf 138550545711156) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8338874188302428700867) (lf 882808887701962812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66528037642341) (lf 3293443))) (node (node (node (lf 1384601) (lf 3293511) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 8265123241897275113548) (lf 97318524477583) (lf 97318524477583)) (node (lf 131956429357200) (lf 6789122473134578204686) (lf 131956429357200) (lf 131956429357200)) (lf 7449927727)) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1044959917515800588) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930377) (lf 792721501521838112) (lf 136904298930377) (lf 136904298930377)) (lf 958565)) (node (node (lf 87971266199692) (lf 139653010145376) (lf 87971266199692) (lf 87971266199692)) (node (lf 105016045559963) (lf 140754333990944) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248821465) (lf 999895880608481328) (lf 17248821465) (lf 17248821465)) (lf 68726792364093)) (node (node (lf 3825541159) (lf 8855401025763917086774) (lf 3825541159) (lf 3825541159)) (node (lf 6912925767) (lf 1022425980218163268) (lf 6912925767) (lf 6912925767)) (lf 136904835899593) (lf 3244303))) (node (node (node (lf 13624369291) (lf 3227993) (lf 13624369291) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 9298167937122211463254) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241804309) (lf 6789077440436839301140) (lf 6241804309) (lf 6241804309)) (lf 141303419363561)) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 1044959917650018318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868874) (lf 1153029267484344352) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 8523800631)) (node (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 12685107381) (lf 1022424878693253158) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 1153040264479834172) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 14093884496544902529086)) (node (node (lf 15637815465) (lf 139650460008506) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 140751984681048) (lf 13490512069) (lf 13490512069)) (lf 909355) (lf 3244315))) (node (node (node (lf 11678122127) (lf 3375461) (lf 11678122127) (lf 11678122127)) (node (lf 3959873587) (lf 9298185953719744233562) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 7231844335302459260950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958515)) (node (node (lf 5972959257) (lf 1523770) (lf 5972959257) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 140752723279892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 8560118002699601379364) (lf 53332690034775) (lf 53332690034775)) (lf 66527500640313)) (node (node (lf 125906229436579) (lf 8855355985369596788782) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866551) (lf 846777891659677752) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798886) (lf 1153040265150922822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304359002337)) (node (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 7969669056758351577100) (lf 13758980235) (lf 13758980235)) (lf 2056395) (lf 3457325)))) (node (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (node (lf 8707709974640019669132) (lf 139653278580836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262754990112838) (lf 1153025967607234572) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 15906676941)) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1022405085738827788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 8191327230915257237530) (lf 1777753) (lf 1777753)) (lf 1859795)) (node (node (lf 981886983751221386) (lf 119861129461846) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 1022413883174158368) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1843297) (lf 846773493143404592) (lf 1843297) (lf 1843297)) (lf 9445854497302006923448)) (node (node (lf 100617059360931) (lf 8855473082258443518004) (lf 100617059360931) (lf 100617059360931)) (node (lf 6778626117) (lf 1022435875286089788) (lf 6778626117) (lf 6778626117)) (lf 108807456308923179341512744) (lf 3178761))) (node (node (node (lf 1138699) (lf 3490125) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 9298140910026889052236) (lf 131403519221903) (lf 131403519221903)) (node (lf 745555) (lf 8560009904213916385294) (lf 745555) (lf 745555)) (lf 16175194343)) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1022399588314824718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1117015867454570648) (lf 7969822190140798730272) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16712114405)) (node (node (lf 103364831641740) (lf 138554572243056) (lf 103364831641740) (lf 103364831641740)) (node (lf 9224227824150620029098) (lf 846766896543399972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 1153049059767681072) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 114852565098911132447113276)) (node (node (lf 7046766629) (lf 9150620988537844842550) (lf 7046766629) (lf 7046766629)) (node (lf 117661167575234) (lf 1044959921273897028) (lf 117661167575234) (lf 117661167575234)) (lf 9150666052579048063176) (lf 3195157))) (node (node (node (lf 1207006482650996746) (lf 3359067) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 132503030849705) (lf 9150611998930776129622) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241689621) (lf 7969714097152671875092) (lf 6241689621) (lf 6241689621)) (lf 141303419347177)) (node (node (lf 117657945956498) (lf 1409068) (lf 117657945956498) (lf 117657945956498)) (node (lf 105015777091751) (lf 1022407285298987028) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 8191327234213792120864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114800375)) (node (node (lf 11476983971) (lf 8265123224305089069100) (lf 11476983971) (lf 11476983971)) (node (lf 16980091067) (lf 140754334040102) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132901) (lf 1153043563014766652) (lf 130307766132901) (lf 130307766132901)) (lf 141304358953183)) (node (node (lf 3959791659) (lf 117661435084876) (lf 3959791659) (lf 3959791659)) (node (lf 1646789) (lf 127558583386204) (lf 1646789) (lf 1646789)) (lf 109412288176133264657432618) (lf 3244321))) (node (node (node (lf 2214731791) (lf 3506533) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 9298276025712291807322) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 6789140491931134230550) (lf 135804653084887) (lf 135804653084887)) (lf 811091)) (node (node (lf 12416393367) (lf 138550948364346) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 1022420479572934678) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701911) (lf 7969885242734605287460) (lf 69825498701911) (lf 69825498701911)) (lf 136905775456473)) (node (node (lf 125906229502117) (lf 9298239972726016966702) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019321196298414) (lf 972878681226281016) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 135805324288167) (lf 140751984623704) (lf 135805324288167) (lf 135805324288167)) (lf 141304224751857)) (node (node (lf 26941055082509) (lf 139652339056726) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 6789122472035066576908) (lf 1679437) (lf 1679437)) (lf 1941613) (lf 3260721)))) (node (node (node (node (lf 598033) (lf 3350935) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 136355548954736) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101173905) (lf 8191327223218675843084) (lf 15101173905) (lf 15101173905)) (lf 15906480301)) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 846753702403866636) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288969) (lf 738678305993293856) (lf 6510288969) (lf 6510288969)) (lf 2007157)) (node (node (lf 10403094669) (lf 139652339056726) (lf 10403094669) (lf 10403094669)) (node (lf 34638710399003) (lf 1022421579755667488) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555800609) (lf 882802290162434096) (lf 53332555800609) (lf 53332555800609)) (lf 1040507)) (node (node (lf 819750800968704162) (lf 117659958689846) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 112163609419970) (lf 1044938474623098940) (lf 112163609419970) (lf 112163609419970)) (lf 136904835916005) (lf 3293449))) (node (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 9150611993433217990732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1153018271159943182) (lf 14430134419) (lf 14430134419)) (lf 16040911023)) (node (node (lf 12147925139) (lf 3416479) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 1022413881966198798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 7969840204539308245024) (lf 1794139) (lf 1794139)) (lf 16443547829)) (node (node (lf 158336117121048) (lf 8412526040109193527340) (lf 158336117121048) (lf 158336117121048)) (node (lf 9224227823600260169882) (lf 1022435873675477028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811075) (lf 1044936275599786040) (lf 811075) (lf 811075)) (lf 1153060609606975724)) (node (node (lf 11342766245) (lf 117660227125306) (lf 11342766245) (lf 11342766245)) (node (lf 126458200121538) (lf 124807858061382) (lf 126458200121538) (lf 126458200121538)) (lf 9150666052579047833768) (lf 3162391))) (node (node (node (lf 13758472331) (lf 3490139) (lf 13758472331) (lf 13758472331)) (node (lf 797232803100295312) (lf 9298239994716249522262) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063285182484) (lf 828743701471100948) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 17248952553)) (node (node (lf 1677910037) (lf 131953073193006) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669463) (lf 1022420479438716948) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869901) (lf 140748226527264) (lf 6241869901) (lf 6241869901)) (lf 17114783975)) (node (node (lf 1351717) (lf 100067235512366) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 972874283179769904) (lf 16980091053) (lf 16980091053)) (node (lf 134705543946405) (lf 891820484533469252) (lf 134705543946405) (lf 134705543946405)) (lf 140203773386943)) (node (node (lf 11611234467) (lf 126457528238156) (lf 11611234467) (lf 11611234467)) (node (lf 1908937) (lf 140754334498910) (lf 1908937) (lf 1908937)) (lf 1941707) (lf 3260709))) (node (node (node (lf 3288604689) (lf 3178857) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 9150621013826612281444) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 7305739397988488773654) (lf 122609976631495) (lf 122609976631495)) (lf 2023669)) (node (node (lf 14563877013) (lf 1835104) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 124804636835862) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523604059) (lf 8560081975002093977638) (lf 8523604059) (lf 8523604059)) (lf 141303956283577)) (node (node (lf 1026919682631049378) (lf 112162266251316) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1597507) (lf 101163324899384) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 1044957166320730204) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1157564759124410608)) (node (node (lf 90673421238059478307651620) (lf 131956025983066) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601153092) (lf 1153011673955860492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7584194605) (lf 3473717))))) (node (node (node (node (node (lf 548899) (lf 3211577) (lf 548899) (lf 548899)) (node (lf 130304007577765) (lf 131956428636256) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 1153018271025725452) (lf 112713566560397) (lf 112713566560397)) (lf 8389500973)) (node (node (lf 10805715085) (lf 3359083) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579237) (lf 9298276032309361573990) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068439) (lf 8191327228716233981974) (lf 135804653068439) (lf 135804653068439)) (lf 2056439)) (node (node (lf 1270064574753816586) (lf 2064508) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 136901614280873) (lf 846761398985261082) (lf 136901614280873) (lf 136901614280873)) (node (lf 140202699612375) (lf 1153024869840420902) (lf 140202699612375) (lf 140202699612375)) (lf 141303956185273)) (node (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 140754334187576) (lf 13624729795) (lf 13624729795)) (lf 57731273498665) (lf 3162371))) (node (node (node (lf 1253521) (lf 3342661) (lf 1253521) (lf 1253521)) (node (lf 105015240155307) (lf 139654889193596) (lf 105015240155307) (lf 105015240155307)) (node (lf 123158994157712) (lf 5903633721598635327502) (lf 123158994157712) (lf 123158994157712)) (lf 7584210991)) (node (node (lf 12013707411) (lf 3539315) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 1022435872064864268) (lf 103916265447589) (lf 103916265447589)) (node (lf 136904298930391) (lf 1153012774809681952) (lf 136904298930391) (lf 136904298930391)) (lf 8389566565)) (node (node (lf 12684894349) (lf 139652607492186) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 1022439171941974048) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025179297) (lf 972874282710007856) (lf 123710025179297) (lf 123710025179297)) (lf 2056411)) (node (node (lf 1384489) (lf 136351656640566) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1022424880303865918) (lf 1630279) (lf 1630279)) (lf 136905372803301) (lf 3260685))) (node (node (node (lf 11476787339) (lf 3473751) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 8412697199984778100822) (lf 1450033) (lf 1450033)) (node (lf 5973368901) (lf 140747018567694) (lf 5973368901) (lf 5973368901)) (lf 13577312605488510992432)) (node (node (lf 1252047977019793426) (lf 3359103) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 31339772698647) (lf 1022435872199081998) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584816600607743361050) (lf 7305793446681575456800) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8121147447)) (node (node (lf 15100813457) (lf 119858310889516) (lf 15100813457) (lf 15100813457)) (node (lf 68723570810925) (lf 1022413883576811558) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859747) (lf 1153030368875036732) (lf 1859747) (lf 1859747)) (lf 2089087)) (node (node (lf 12416524453) (lf 131953878499386) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 124809066020952) (lf 5973286981) (lf 5973286981)) (lf 892971) (lf 3326231))) (node (node (node (lf 96216999387275) (lf 3440993) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466419) (lf 9371954915616207143002) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 6051252714582900473878) (lf 48934106488855) (lf 48934106488855)) (lf 974965)) (node (node (lf 3825410069) (lf 1490998) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 124804502618132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 8560081973902582349860) (lf 68725987057741) (lf 68725987057741)) (lf 16577650871)) (node (node (lf 95119098552483) (lf 123156980039726) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216705583) (lf 140752723509296) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 1044942872669552708) (lf 1892455) (lf 1892455)) (lf 9408965512754617893054)) (node (node (lf 11745452171) (lf 119861129461846) (lf 11745452171) (lf 11745452171)) (node (lf 745547) (lf 1152999579327774732) (lf 745547) (lf 745547)) (lf 1958059) (lf 3260711)))) (node (node (node (node (lf 1597579) (lf 3326265) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 131956697071716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1153022669072302092) (lf 130305886822541) (lf 130305886822541)) (lf 16175177933)) (node (node (lf 1319057) (lf 3506539) (lf 1319057) (lf 1319057)) (node (lf 33538930286613) (lf 1022395190134030348) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 1153018271965249562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056419)) (node (node (lf 14698111115) (lf 125358016593996) (lf 14698111115) (lf 14698111115)) (node (lf 1116994424628740248) (lf 140754333941786) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 139653010940122) (lf 828759094633889840) (lf 139653010940122) (lf 139653010940122)) (lf 9445854497302812360888)) (node (node (lf 10847144912193109426215) (lf 139650057355316) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1613893) (lf 1022424880169648188) (lf 1613893) (lf 1613893)) (lf 62129454227529) (lf 3416479))) (node (node (node (lf 1646745) (lf 3342663) (lf 1646745) (lf 1646745)) (node (lf 131403519221927) (lf 8412697194487219961932) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069563076752) (lf 7969714093854136991758) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 1040495)) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 140752723214348) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930329) (lf 8560081971703559094304) (lf 136904298930329) (lf 136904298930329)) (lf 7852564533)) (node (node (lf 103364831690900) (lf 136354743648356) (lf 103364831690900) (lf 103364831690900)) (node (lf 103916399648923) (lf 1022408385884373028) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272225) (lf 1044931877553274928) (lf 15101272225) (lf 15101272225)) (lf 14020088513050675347548)) (node (node (lf 7046766631) (lf 9150548930943806783542) (lf 7046766631) (lf 7046766631)) (node (lf 12027736550504451858498) (lf 1022435875822960708) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 136904835899561) (lf 3260687))) (node (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (node (lf 11216124826914660876304) (lf 9371954913417183887446) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6241853509) (lf 7969669061156398088212) (lf 6241853509) (lf 6241853509)) (lf 16175194345)) (node (node (lf 118209782161559) (lf 3473791) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091763) (lf 140752723230734) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126021967331868826) (lf 891800693324169248) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 7986798679)) (node (node (lf 11208532131) (lf 131952938975276) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 1022435873809694758) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 999902477678247996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 14093884496544902398014)) (node (node (lf 15637881001) (lf 8855401027962940342330) (lf 15637881001) (lf 15637881001)) (node (lf 1646791) (lf 140752723837016) (lf 1646791) (lf 1646791)) (lf 811083) (lf 3277083))) (node (node (node (lf 11678113930) (lf 3391845) (lf 11678113930) (lf 11678113930)) (node (lf 3959840787) (lf 9371972930014716657754) (lf 3959840787) (lf 3959840787)) (node (lf 122610110882003) (lf 7969714098252183502870) (lf 122610110882003) (lf 122610110882003)) (lf 974947)) (node (node (lf 5973155865) (lf 112162668904506) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 140754333892628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338139) (lf 846766896073637924) (lf 6510338139) (lf 6510338139)) (lf 13872496543863466164312)) (node (node (lf 99517413531813) (lf 8855401021365870575662) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 1022420481854636088) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 1044943972181180486) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141304358969585)) (node (node (lf 26941055131661) (lf 131955757547606) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 675616916093714444) (lf 14698504387) (lf 14698504387)) (lf 2056363) (lf 3359023)))) (node (node (node (node (lf 106663500726410) (lf 3473723) (lf 106663500726410) (lf 106663500726410)) (node (lf 8707709976289488437388) (lf 131956831289446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101173961) (lf 8191237151226128269324) (lf 15101173961) (lf 15101173961)) (lf 15906676909)) (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 1022407284762116108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 999883785980575770) (lf 6510288983) (lf 6510288983)) (lf 1859763)) (node (node (lf 10805797013) (lf 125358687682646) (lf 10805797013) (lf 10805797013)) (node (lf 1531963) (lf 1022418281220735008) (lf 1531963) (lf 1531963)) (node (lf 53332690051161) (lf 1153024870511509552) (lf 53332690051161) (lf 53332690051161)) (lf 9445854496202495295672)) (node (node (lf 127005338427555) (lf 9298239976024551850036) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953940561512800755778) (lf 103360737542204) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 108807751456828358694338600) (lf 3211529))) (node (node (node (lf 1006739467) (lf 3440975) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 8412724216084984234060) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107619411) (lf 1153009475066789902) (lf 6107619411) (lf 6107619411)) (lf 17114734831)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1022405085873045518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117012018962432152) (lf 828750298540867616) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 16712114357)) (node (node (lf 1318945) (lf 98967589650476) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 1022420480512458788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 846777891189915704) (lf 1859683) (lf 1859683)) (lf 14020088509751603462204)) (node (node (lf 3825606697) (lf 9298194941127789690934) (lf 3825606697) (lf 3825606697)) (node (lf 126457260597442) (lf 140752723673156) (lf 126457260597442) (lf 126457260597442)) (lf 9150666052579048063144) (lf 3227925))) (node (node (node (lf 9887797121270329483274) (lf 3391835) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 132503030849681) (lf 8855473100950141190230) (lf 132503030849681) (lf 132503030849681)) (node (lf 7852498965) (lf 720657310414012436) (lf 7852498965) (lf 7852498965)) (lf 16175177961)) (node (node (lf 963870386017198226) (lf 119858310889516) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015777091735) (lf 1022413882368851988) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321755) (lf 1153040262600785952) (lf 6510321755) (lf 6510321755)) (lf 16712130791)) (node (node (lf 12013854883) (lf 9298140892434703007788) (lf 12013854883) (lf 12013854883)) (node (lf 12685058221) (lf 1022418282294476848) (lf 12685058221) (lf 12685058221)) (node (lf 134705812644037) (lf 1153049060572987452) (lf 134705812644037) (lf 134705812644037)) (lf 141304358953151)) (node (node (lf 3959808043) (lf 119860458373196) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 17180680284) (lf 14564270277) (lf 14564270277)) (lf 1958125) (lf 3277089))) (node (node (node (lf 3288473615) (lf 3359079) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 9372081016405773746266) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 792716003963699222) (lf 122610110881943) (lf 122610110881943)) (lf 811059)) (node (node (lf 14563877015) (lf 1671244) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 1022424877619511318) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523620447) (lf 8191327236412815376420) (lf 8523620447) (lf 8523620447)) (lf 136905775456441)) (node (node (lf 810742502202319010) (lf 100067638165556) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 139650796044470) (lf 1022435875017654328) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108608413863) (lf 8560289168072744091736) (lf 128108608413863) (lf 128108608413863)) (lf 141304224751841)) (node (node (lf 33538393350157) (lf 123159932829786) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688525) (lf 720652912367501324) (lf 51132458688525) (lf 51132458688525)) (lf 7584194661) (lf 3309873)))) (node (node (node (node (lf 335897) (lf 3547567) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 138554572243056) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174915729) (lf 1153040261258608652) (lf 16174915729) (lf 16174915729)) (lf 1957999)) (node (node (lf 3422740499) (lf 3391859) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740181) (lf 1022420478901846028) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120967257) (lf 6789149504627947126816) (lf 8120967257) (lf 8120967257)) (lf 8389599349)) (node (node (lf 12684845205) (lf 123159932829786) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 1022424878290599968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401457348696) (lf 1153029268558086192) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1007707)) (node (node (lf 1035923583082487970) (lf 119858981978166) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1026932878649893058) (lf 140750105632828) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 128108608659625) (lf 3326217))) (node (node (node (lf 10403029131) (lf 3473749) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 8855473095452583051340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 1153022669206519822) (lf 14698569923) (lf 14698569923)) (lf 17114718383)) (node (node (lf 12147957909) (lf 3441021) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 1022418280012775438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52233044189211) (lf 846764697050382368) (lf 52233044189211) (lf 52233044189211)) (lf 1135043461982748852)) (node (node (lf 158336117121040) (lf 8486313016404165951532) (lf 158336117121040) (lf 158336117121040)) (node (lf 1548349) (lf 124805576359972) (lf 1548349) (lf 1548349)) (node (lf 811043) (lf 140749837140024) (lf 811043) (lf 811043)) (lf 9445872513900345131196)) (node (node (lf 11879653543) (lf 119859250413626) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1022439174492110918) (lf 1646665) (lf 1646665)) (lf 9150666052578913616040) (lf 3211543))) (node (node (node (lf 11611021453) (lf 3539291) (lf 11611021453) (lf 11611021453)) (node (lf 1080961229026328744) (lf 9372081014206750490710) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308438262308438036) (lf 1153024868632461332) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 141303419314353)) (node (node (lf 2214797335) (lf 138550143057966) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841255) (lf 1022421578950361108) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389369947) (lf 1153043561135718432) (lf 8389369947) (lf 8389369947)) (lf 17114783959)) (node (node (lf 55528894341157) (lf 102266258800686) (lf 55528894341157) (lf 55528894341157)) (node (lf 1135011022429913260) (lf 1022435874480783408) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229124) (lf 8191246189211708604484) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9445881521099734106334)) (node (node (lf 12550774955) (lf 131955086458956) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 140753059471464) (lf 15638143177) (lf 15638143177)) (lf 1941675) (lf 3309861))) (node (node (node (lf 9731956877) (lf 3211625) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 9298194966416557129828) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 8560117995003019984918) (lf 122609976631447) (lf 122609976631447)) (lf 2056437)) (node (node (lf 12416458905) (lf 1867876) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974313) (lf 1022439171270885398) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523604055) (lf 1153018272770555942) (lf 8523604055) (lf 8523604055)) (lf 136905641238745)) (node (node (lf 1026919682631073957) (lf 117659824472116) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4765294659) (lf 1022439173552586808) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 140752387293276) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1157564759124410592)) (node (node (lf 90673421238059478307651596) (lf 136354072559706) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 7231871351402665394188) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 8389501029) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p29151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84a5c3ca370d261a1c394867f1d5a169c5d28dd30e222e1c07e82b915de0a3c4c24dd38b4e284c2d38dd29d5b1a1c33f870d02061c3a6e9cdd30686270a523c08d006528de33f86871d6a1c3c7568a13148e28da75ec4df145d28de2d885b3146e2f6a5e1c7bf018d28de2728a370065291e75e867f0d0e3ad438785a10b621c4475684af095603dc58187270e4a14241dd8bdd178613f42348a469d7b3ab43928a149d7714245ee4eb99076116a53cc7db0f2d28de3938725083e108c53c8a371cae298275aceb50e162f447568a131d722cb45ed8451024a2bba75ccbd10e4e2f6c28e84df09d2298420d8a2e9d6f096c0194eb58d0e178c33f86650e1a3ace04883db1d63040c0e580329d5b1a3c2f187290cfe169c75686650ac2080c1af4eaf810a00ca756c68f0d0e1adc2d3870f054e1582191c1d5068a0c8a755c2530c720902754cd8f0d5217143974ea788720e241da4ea581ea0352751ce8309a617cc220843f1d43078474fc1dd002d3a760478149005e10b26c9c3511b253a6e140827f1c9d397e392863f1cbd3a6640c881f10bd3a5e39286dd0c761d8225ac72106ca12d26dbcdb710a939d6046814890af39d43b0484591622112215c42b10ad20e643588389d2b040c749c1cb1d2302440194e25903e206243dc89b10f5231e39083651c49204646388110e9b1c743a68673063d3a3e6dd88b89d1b191c123823c9d1710dc27684c29d1322f4432456f8a7615ba743c6c90c521d2a742c08300d53a0e2f4869509a53a061d6856a9113072c18a488787b200ca42bc8571112221a728c7291b120cec6c5827f0502394273fc60d0f0539f63e887c9916a1f2273dc7d70f371e6c0124d898e5217c40f481eb1b1139e63ea880991522022406c861101939de394836f0ec939d634683349ce7188c3a5488d911a1752738c6370ebd39be36f875e8f1f1e3c45d4e6d83ca17ca735c72903ca0dbc31f87670d1a0cf2733c61d1ccd39a60ef83511ccf01841094e11919221523a8c71d0ea121a631787508f2318dc3b244b58d9a1d3a258c79110d112460128e1105f911b624b846c84c312c401784b484bf0984014825e89171244345848a9ccb1c7436486290e99398e30287378d521cda730c76b0ec1397e1b787609cbb0dc43b04e5b838606f42b04e598a86151c0cf4887898619d42ea47938f26221c2ea485d8f22217271bc7291c6d395e30284e11cab13f438e8e4d0e5e22e43c98855118e3692726c4fd07ce18bc38e86670cd61d2c72684c29ca722f442b4e5187e20fbc00b4e4f87da0fa400b4e4d8856215a725c04d071602cc00b4e4986a6186c1074e4790f22332722c5450a8e005a721c6cb09fe1d2a419c89b1065390630c87429c7f191c71ec8bb117a22523f7c5fd1c5a191c3f788c9112538ee30e8df69c7310d426e84c29c6f0d543a24e358e3a1d32719c5410d72184c2b04e318a82185c6fb4e2f9c32231a43cc8b110f138b60e98249044915be1d6856e908f21ec44d88469c5702241314e298baa216c44d888c9c4f018410a4e2584da0c7a711c1d704da0c9a710c43308d51d2e38e874a9c3f215446488309c3b040c18a4e1b90aa386646488b88fe3226c3f84e17833a18f40d04e1581460302709c19d0c7a373a708c80b0f3722443cd457387020eda117c573045e067a707c1bd029e05ea15fc2d706150ad615a8685057d383645b87d29c1710e426740a980f204e2053c0a9014e1a6a704c2730669381e06986e701a9381613882ea9b0b1b946c24e03879e10a2700c68d0d32122223ac46f08ea1a6a654ce01195206ec6574e01836e06e465c4dff81f600ca241c57707a6120a6fec14f02f137ee0e485ba99a3076c0ee819e999737dc2f987270229331e6638cd10782332a663c3c50792331a6fcc3cf077537de39481df0be537d608183df1be537960ed8de49be707040194df186e618fc1bb4def836e0bda6f6c4cb0be537ae0ed861d1bd30fac2f94de7916e1fca241c1a1002a0ee223ec48308fa1a6a6f2c63d047d378e1e980329bc308241324ddf8a861c9436e869a9bbb0c4c18586b70579376e08b811b0579376630e820e9baf1c1c32f8313005e16f26eac3dd0e0e19742de47db916e1f6a6e7c1bd1b9d374e18485a71309374607f81489b9f053c0d04829916a20a26e6c4170065372e39186130d721cfa6e4c3dd0065371e354871d0d9610cc6e2cdc50e6a22e43c98811113a0c7c2e8867a9b8b170c2e3867b063e370e45088b11029370601384b29b7f20d42ea8791111d36f6219849708d536ee46488109b731c7413686cd064e366c3a64db79192218a215c78f11951096212802b085536d61f183fe9b0f361c26a4db38e3a0d9c31881d70ea2366c1914d978a721abc3018d969b6309cc15e4daf892e147a6d6c5410abd36ae3e088a90f5936a6373869a9b4f1c9c1f584d29b4b1c7431783e70e9619c42614da38e4618641f587450d06134a6d0c3d70e19367e6c688629b3b0e6400b4d9b9196204e45e88129b3309ac18f4d9782be15426cac71d10aa215c3c9878f1172232c39785c10e95364e0ef83389b23127c17a86f2861f09e41bd430d861e00b41864d8f8e3e10d426f84c29b1b23244634d8b89a61a6419d4d8989a6361e21f8441002d36162a1863d033615fa2dbc6e10ecd16d62da80310b6d) (q (ReplayFast.packedGroup 6 0x1e7401247958f2e00923c5c795004900263c580088f1b1e3400447898f120022434c71d10d10c7e390831e864f1c8419343218e420c82192c72106491cbe38d872e8e6b1c6c39a47538e3a1d4a262c71f0989130e38f84c2898f1c7c263454f8a72153a2a8c5390aa13b163928ec4970f1c945c34b558a862d52734c61d1cd1068e39181a29b271ca46c94eab83b63aaa3c8c7250f2139c63928e709cef18fc73b4e6f8e4a39ba117c1bf045d384e0de8e129cb7150472d4e4983be3922720c7231c81390e3178e429c171c9c7054e098e5238226fec1bd1bf9120e0e184829bab073c6ea47638e4a1d8a3b0c7250ec11d9639287648ebf1c943af47678e4a1d9a2dbc7250b6d134639384d0899f1c9c267433d8e520cf226ac72709a9133639384cc89a71c9c26947418e461d020adc54702b50e362a2838c8aff150c2bf45618a8215822b1c5410ac515f62a1857c8af7150c2bd45798a8615e219ac72906690cde394833686731ca419c433b8e520cea2b2c5410ac91d1639187448e871c8c3a1473f8e461cfa39ec7230e79207e38d881e9607182c5814e838e4e3a0a5fec1f703e62ff23c3c78700113bae50f896b04922542774c3b90a8a0e2434d4ee78bd607ac0f4869b1dcb10ec21e80169dc7004c00583f29dc30e2c1f9800b08853b7e09a812f1dbb00fc0314edb8c5215b2024c08500913b661c383b69daf1a04344870c809301240354e198a86066c70c4da18d6a169c386481f8e3e1c7453b4305860a207a2afc6b51b42157a76accc90a963272769c48b091a0e241db4717870e0fbc76985128e2b1c5433e8716913f12b444f4ed38956123a768c68d0d0a21ce386870f02060c2a40fc3030065206640c881f10e53b3e29d862d0da23b42744c1d706ce3b3a45dce8911753b460c3856c9d9f18c4408c71b10213b3635385ff0e631c6c3984ec78a863862762c6d5170d1fb644d87ec9d8333c462f82911a71363e1f38d8e9d77077c10a47338e361cca6ccc1d71b3138662d086d716a9379e31a866490231cc470c88109b870a0c34d4d5f8e42075c1b1831e90e7234c73247fd90e6226c3fe4bdd9b8619ea5edc3ad1abd2f460af8b36977306a45a94a4f949e00925d5c025149e01625c3c6370ec12d5631a857a965b138c6d7485590aa2324431851e961f387c1fe4b038a821ad42d3855e95df226c4394ab18c5215aa3ccc8a90f32009253cc8d906ce23b2523c02514f2058251cc871116222fa51bc0f500652506115819e9093128c06388490f7b22d43de489f895e00ca401c87b10b50afe07f8a4684b722f444f867a8347096c15f8b87146e28e40d146878d0e25041a189368d0f0d141a3897a83471a1c33f88030e2219842d085b30a922dac5e880331bfe03d41828aef1606068c76281a1002a0e842298bb894f704ec52fcec70f81068e392872903460dd45aa8bab059208744ae47b5916e1ed251cca3704b62e1c15f8803083e28e23d1c7a31bce093a51cc54914722f42527cebf0f2d29363ea814294730e945dc844f17b5200e2a487271006022c0478423083e0e9451c8bdd17b62ee45968ab107f229ec26f8a2c94731c9c392850e900716cc4018a38949713a45164a45812a031a51cc7270e4a00cc255850917ba1c9451c869189de1a4427c8a4e94731c9c3928a3914ce13fc5224a398e4e1c9427b8a0b89e6292a4f4ca0b0d2727dc348c4fb13d1178e26f89f6857f2e1c2d085b3146e1c9c39286870cfe3b0415f87111006178c348803309563aea348c41f0e4e2f6c2f7ca5f09ae137451c45e38d0e19fc38888030d261c9439485ef006602142f183788bdf12ac52645e38bde178c348823e94bf29942718a348d231a4c392872906ee0b8c3484a4d82022932348c4eb0d0e1c9c348872914be124c1db800f002604545ed8b0f097e2492761c0f701a529365268b2d14f714645ed4a4d8e4e1c9453d8a6509f62932706ce0d0f45200e2578719884600ca349c6870cfe1c445d587250d261a1c3948361100600cc07b82eb0e31200e1b085ef0bc63b0a15fc5e31d822e1c2d98a370bde0afc1b08803060a00cc761c08504821c9439489cb144e0d9c4b548038e4a1ca438ccec3144d10ae4588802857f2e1c2d98a37057e3b3401942bf857e2e1c2d0825b0e4e1c9438c87290846107c5138a011396254450d8a0913c618a436481d50c0613c41f384d908561d4a15fcb870e163b042d085b304b6152451b85ef1d9a00cc0458213057e0842450c8b1114219ea15fc7270e4a1a4434382a702f60054019842317560edc15f848f14be3aea766c3050e4a1ca41bb8baa909b22a44264ecb8fa21ea645a87a89d9304ec4268ec791521f52762c7250bde178c3948ead86ee08f252fc7270e4a3ab453b84f914bd3b0e4e583651351095e12b8032908f1b3c23588470ad53b063308b869d7f22dc3d14ead89fa13fc5244e938202291a5c3ca370d0e178c33f86650e1e3ab4749425b946e1a1c2f1867f170e096c2d386651ba73a4c387425b946e178c6e9825b039616cc3324a378d0e19fc2d889c387b61c3212dcb87146e3afc5098729174a00cc12d89c29d7f2e1c51b85ef0e52284c5d280330116084c4e1c9c3068a252a75ac08f0065374e5c38a370d0e19fc38785b30b622e946e987291385374e50985ef068a252c019825b00be) (ReplayFast.packedGroup 6 0x1a6a81fc55b074140f68188056a07712141da50398002015281bc165206b06343ecc7e10fb140ce163814d031940c675f87aa9feb02e47fa80c6a05f086403447cd813a041c06387c10f9940b675f8054a05700f403f806aa0531a5c34482ec8e9b1c84813888d102e233c3a650278cde19dc812ce352047366c18f5021838a05ea71fce3f0e5d407e0e38178a03b1b6c174501b8d52139439950198ab60e9280bc687131a25441a089caa02b00f40314a639436139426f8a62a027170471a4bdd97ba229a808c79f1155362e1368d8aa01f0274062500d81f60af2805cbbb169e15a45e545998f2e21842cc500985ae03d418950078c0e1aa439850059e661cca801c6c91cca391c452500190e223327ffc14d02c13ff610281789ff71a1419d4fe984f23fa27fcc0f301b13fde05c8ff58f6a1efa7f9c6310ea53fc61348f989fdf06d43cd4339866e0ce434685e70ec13fb63008fb89fd7009c1314fe986d6079419e4fe787ca10027f2c6b30e193f1e36d8fc69fc7066c1784fe1815603527efc6710b96130a785c3011e153f760ef835106693f6e370836d0ec13f662f3833c9faf186c39f4fc78d6e3f1a7eac3df0b7d3f4e0af86af0a9d3f4629c88a09f9f0d0c4534f0b84e23c2a454c6e10c7e22a27e6c6b30e213f2e36188a09f9309ec0cf4fc786021c427e2c27106020ada7e1c1db04253f0635e869a9f7f076c2f94fbd80f2016214ac15f05293eee31f836f0ecd3ee61ca85509f6f05d415e4e09869a38227cbc34d1f2d3ed61398ee71c113ece197869a9e1f1af47874fb18e5e38bc3a74faf9dce0cea7d6c6e30d353eae35e8dac9eb71ad47ad4fa98b9e130a7cdc6ab0c0e3e6a7d3c6d50ec53e9601e80169f47181c3974fa181e2034a7cfc1750ac13e76371857a9f370d1c39a4f998a761b444504f9784e60cda7cac5810af53c9e17a8f269f271e7c45c4e7b9cf604e27c8c031005a12ea236c43308d93bde34f8ef69f1f17c41094f8d81ee03627c5c101097600ac0a44f8981fe0c4a7c3c027085d3e1613982b89e530d447944f8381e6034a7c0c1750c2e15921a7c34f0e893dfe0888e509efb07541a083249ef7186c7bcc35d0e893dde21984589eeb077c19a4f7384e61a6a7b8c33b03ca0dea144c83d10e2228422d82890de5210e360869f10853dbe3c7872e9edb17fc353872e80df011c0374f6b83be38227b4c169041d365621a8d949ecf03fc0194f6587d613327adc6d71eb53d8e1c2839c9ec31b7431d875e9b2b1aa426f88439b0e365426188cb1085218e43288630f1e363439785c10e953d7e6c684c31087172c3a5483f872a1804356843308b220fc41d8aef108615342358f5d8b020e9c2bc4f5b8b3a3d362bc857d0bae18f472d8f4d03393d6624a86ee9eaf38bc3984f558c7a15e27a9c15302ed3d4642088c29e9f02141204f4d829e15827a5c3810769139e2738ef71e933bc44614f478e623a3c1904f458c02125c356843309c60e547a1c45907fa20cc41f4f41838616fa79fc4df0bfe395279ec1c303393cee3548ef69e73184c35c873c8b5b232437788771155157e2d6855e873718541cd8dac9e6f096c4654f078c263c1a788c3951e213cd602280689e671e3c4564f31820612ea797c6b31ddd3cb60e785b89e571a842c286f09e53077c19d4f278de621c442c4f25869a0cea791c1cb06153c863cb87e903113c7e120824303c6068278ec7f70f2d3c6e0f283349e3301140374f178bae36b278acce119ae1bb465d4f138b0a388e3008e229e23137474588909e1f05d415b4f0d9c361cd26c3ce530f1e361a785c6b705713c2606487bd0f153c1e35c8dac9e0b01140354f038c7e3c0636a875e9dff13641f288a29dfb18fc7374efb8c7e1d9277cc459108221d277bc4e71deb18143974ef3893e135c28f4ef18962147a6d7c4e51b5d3bbe30c873c9ddb07140bf4edb839a16e2754c4351d470f9c2614e8b88b220f442c4e818026034a730c0ab01a53976351849f0ddd38e63cb87f7049d10f62458489087a034a716c5011c4f10e42664e23872a15326f0c5ff0e69375e0eb83269b8b20dc422846a9b73020c0364da589321bba448c3e5112136663938ea29b171c6c6e248478a76211a6c3c71b1d511fbe12487ee95631c9c6c3455f8a82157a464c6cf1d01215e3928856917b072c6eb48b78e52362a45ac4fd1b4922c61b28db8915f14ec76d48a98e4a3972453c7211b31229629d8ab0857f072c15f43238e420c8a451c71f1d1522763138e2c9137187471348998e4a39821b1c3631c45224638f8e38910302246f0454d8a7215322b5c53b0ad51d3e38e874e8adb14ec2b6486f917a21ba3cfc8c90f3d21de46488769087232442147ff91921ffa004c89100111f9e44887e68fbb22443ee47a791221e9a435c89111011fd644887f48f5f22443d747e591521f923e0c8a90f811ede45487b6908321ac420483590d620d2446c89b1119221644d889890e322c445747fb91621fea41ec8b11079209e4588870903b20744134883903a2212429c81d10a520be40e882e90c3218444147f790c21fda3f4c8610fd11f7e43087de8f1322dc3c44823916e208a3e5c8b70f951e1e45a87868fc322d43f0467b914e19ea447c8a50cf5222e451867a8f3f227433d45d5911e17523cec88b0ba900963cf80248f2f))) (q (q (ReplayFast.packedGroup 6 0x3ad28dcc3af08c203628d2d1a501713f061388fc0a36f0e041e6839ca36b0f5c25951b3807201528d8c0df14f6031a8d7c1cf006546b640687c4a357169c3058664a35302b406a51a7827239e417d51a58f6a468e3e98138a34303dc06a4ec58ede3b128cfc3d107690b6605180d4859f0b64167869aa33b07246f1519b8dc21d8a8ccc3db0a5e12e28cbc6b704e611d2156c15305050a76156829d0d35411675f9044a32b0fe402a5193804e00ac25d519187b6023c213439f87060e7a8c7c3db08e60ed28c6c1cf0b750abe060829f055e1a6a021c40b2031010602080430be5462e23b9180a3130f6c07b84770965461e2ad839ea07f0f6481f50eb837a43aa8c2c21f00c9460e014803100c6003c1ce518181ee3f828bfc3db0a5a10ba8bec7cd020e413e00c87cf0f4e0152525c359209d17be8be85ef09ca292a8bec4df0bdd45ee11482350be545e623380c6a2ef07d402b51758ab2383a8b9c0f708ee03528b8c7e9031945be01680310742004c060516d802a00441d0802f018145ae0158029074200540bd516981c60f2c7f7516781be027453d80c4a2cb11fc05780d4a2c702ac7614dc1805637028b0c1a9029a05928afc1cf038e15828aec07d1499456e21684270c1e10428acc047045201a27a5c3cd1e951bf615786fd062937260488dc8a2af0f1c3cd5155807601928a9c6bb0d7205ea580c467160145460228e44a29b17ac8a6514f86022efa779c4351de52cde48488ed06ca239a56ccb3716662dbc1498ad8a29b085482e8212a2972b4c0748b229ef3186c3408f78a293037404a80c4a27316245064a438a8644e41ca8a43228f160c52051398b1a16141ca8a3e977344e45dc8b42a28b0a4c7ff51438cbe16d28a0c0ed01ca2b9289fc07f16a544f603c913b8072014a82ec5410a8e408252dc5410a86296c82e8a54966f2cdc56e828d15a92cde1478291166d4036186900d062544e60da81af165d291e0a68a46a08b1ed48224b6385562efa5a9c03d00d12d1e5a38b6303562d4a5a3c1b9035e2d1a88ec3d1223944de3308f2c95c72b8c2338ad0a26b00a4013831494b300bc018831494af15042a18a5114b2163452b4a198b0628624cac585132944ce039879aa26326141ca897ca25f01e401c912d80a63836706813aa2571f44894c7bd01892efe2a08547177d1fe66dd87f8a24f152c58f512581be031a71cc07d1c71448e34486950a8615141db848e970b2f7c5e786ed170944862a08547039205ea88fc5410a8a0e8288ec5430a8a11cc1dc511b9d7e014a88cc259039e199288bc2c715e144561ea83a0a22721bc2a6481986ce206445351118116109a887c19f05d9270e344868107ba270a5dfc1c702f52bfe5df8bc908ce2bfa886c2530cc9442e0529109807e3912883c76b1ce144161ee866122070244216510186ba43fe35c8744a1fb043c0858016a1f7188c3608e349f3f1af47cf50f99c1e43ac87bc6171b5943d607b847921e70f4425b50f187020e822aec55d074143be05680d2a1db07040d04e1581e23852875c14f02ed43a60df81cd0af909fe13f81e906693cf62bf8f3d0af1439e2b281c91b59439630a83990ac9438e30e8214a1331a8484c465b8cb6194c2f950e187d61342558c5f103d207ac55850df86da16da86ec6cd1c69436e008817aa1b322ac37950d79eae1d2a464c53b1191435607980d4a1a71a642648d89067943463978e1b1d453bce42a8ea29b6f36dc77950cf8a0e1d9a866c6b30ed23bba85ad0b50c8916b6312853b0b1216b2865c0f501b1432643b88b8a18f2304862c8850c89430e21c84889ca313247284a4d8f322932860c5890ddd42fe2c686eea17b363474350bb9c4a234c71a50b98a02382a85bc76b0e7d425e2808f648fe701ec12680531d7e1fca3fdd0970ddd112671a85cd063d0a5e3fd887111420a5c22486f2a16b21c444b50b38dc615e2858c279066942be31b8e6e9117223444550ad9ec60e741c08488a157429c20050a987fa429e41a8874a14b140c3af50a387b20e9239bc4db1d4621744618736a1431c94370909f84e21a6a84ec1d5063d426e2c082470c8d22560a7819c90df21bc44a50998b1a153284bc86f115942560809093811e0522848cd8d1c69423e10b821302d2078400b508d8d161c4a702c6db06023812845c6ab06861cc2844c0fd0965421e08890858872369a7cfc6171f3d3ed63948fb492b31394354872e92af256426b84e512ad420e2d9803292b3255426f89588deb1bfc37a869aa103088c0c4507f85220582056c0af015a1a6a83ec011001a02040798069032a034a821c0f7208541ee13f81e9067541e605c82f7101a1eea83bc569031541d620584268aa7154c204839e8ae315c41db50738cae193c2f9507185560302837c6bd0ac941b61e98577076d41ae41787c6a0d318ec3b35067805a12e281ec037207a0192832c091085d418e045842c9fd700b47f55061818a00140c4505f87a60eea82ec58314b1416e0188029085938fe2fc8e3ea0b30f143cc5057812210b482ac03104c5414e372863d033615ea828c5dd0be2083a827c61b209b1aec3a242ef880a10342f942e785de1a34173504b90f6222a80ac07f202902c6058869aa093054c0bd42b38392004405382b3208f15640bd504581720004029504388f20352820c2dd05a6) (ReplayFast.packedGroup 6 0x5bc6e652bd8bba17c410a52bb870a4aca950c5410c2e3e0495092b2a5034a0408a52b98c7e0dc42db52b1830215ea837d06f256215827e0cf811f3e3f0495bc3852561346e2968d1aa56b105c1d052b39f023e7c958c3d907394abe00981149f6f1af47db4de98c1e37a25aac6e316a90976016802704b94ab608e8214a557182444652a983960972953c0ab23ed3dae03081349b3b0d2c7b54a898c4a192a543c029004e0c4a542c6bd1b392a065448a810b0a2a12207c58d150d101e203840f0be5200629d86d1030e2002952c5f70b1a42644378646a5471e7c43652a1870617ca94fc1cb06254a761eb83a0a537189c32352998b3a1b5c2bd4d9d8c2a36b46ce8560a40b05b400b436b86d6481294bc38307393dc67b883369eb71ad42ce8f5b079b15842b183cd070218541ce52958d8a1264379529381fa0302948c3b3002d4a3e01884b690ef21dc449528d839a09927f1c6e51fc52df65be8b790f3d4a2e21a84c6a5130244132438b8716110a943c23d1d0a0912942cec309254a0e0ca823e9cb7396c0cf50b1a162179c2db5281801e110a93fc71f086a096a8ffc6a323fd36760b68d9ca4fb159487381769e2f3c5c2bc4f6983ba3da293dc19b0dca414c174858105e61bc284dc63d047a426c2bd52798a0a3bf2937c5ff0d4e153a0c8d27703ba09d40b4815b06e208ac0c8905124de1334341900ca4ef49d487e84cf09a211041f88016a4eb10fc1f784cc9e7b0fac030861d082138ee1f58e3a871300541c48f3ca4e709cc7944dcd883a3732937d26f0d321332938c2b520a2083408e84d2a4df13442668683087e0adc0b490fca4db1844935c1df041d49a63b886d50ec13a3631e90530336160474652678c72076c1298611047a383c107526583be42c2931c1db0c2217ca930cd85237a414a92fc6af0b1a495284bc439212d408630e90e32042084a7abcf571c691c662108718a4bb422c7478fcea13b09ac1a0909ca4ab0bd436386f0a10716c48414faf8e523eba38bc38b0e2d17b62f6925480870f6c021512981c244a2157c0fb055d1cde2778736a0f3039c83c45ad8d9e16b2773c7291dcd42ee36690baa1cb0d5c8724f778d523dda8cbc729232d46c604e91b0a3b306bc8ec51fb8d8247ea8c2c03b2309496e06f813aa04f17248134f118d5a3c423f7c6270fdd3cf631d8f3ca1bb188c86e52538c1a494a904c35d241145de03d91769f8315047e0517981c645e28a2c1a922891bf607d86fca25f037c89751198c22446283bc1af20ed41fe0d9907e9b0f137c6c34f2b8d863caa880c615220149160449244a48303dc92051cb8392472a918c1c92461154e1ee8552a09b0d6c82650478392411a8ccc10123310b6607882d8a313148c8c451c9839e47228c3c3d9230d471e0e191c6a32314bc8c84fff83523ffa84cc5f7213149663099100a29b17648a6507181f641c22b8c3d30ae1232631588c8a0770f3c81d4ffd838a3ff2457c6c9115d291606e8a44914b1b244524941837e250244cc63711310d8e39083629103072c44052578eee3cba44ac1bd112945660419158a1e30f3487850698dba41a27c0c6bd1f01176e1e78ed88347176c0d14e13829e384a2b9c3cd0ae542ee1b290bb118d3cf636e8f3ca4ab02c40268114a4430db48584e9f84ee488274dce4f1d36042419d4d9980c215041f58d99082217cc085810f07323a7a7e1c2531f85494e1ae876b0e8549461ae8742918b38944628732a42f1b5490b50e58d7a05d444d90e503c2077400b8277249f02f415e524da36e15e274cce990649492e2e085c720494926372857ea48f0f7c25d5245838a08141325243839a16fa920c47b01ad200612d8801059547ae1ce91eb074148fe1ed84b6a47b18643a251cb87b2472a91dc6e30af93eae0bb8fab02f148e60d7854b246f05340b152358d6a1582919c0851e0940661ec9018a463156c0bd522f8bae179c107522d8fea1f5a915c101011e221a914c08500d147c604591f09b9307346e45227809a012c2f95225811e10ba911c40b236d488613a8016a43f00540bc521d810a109a90dc60f0be5044e089801689c318141f284e107f93ad60798eb4a4331b7c5c352178ede39c27b9c7291ee548567948df7242704340848e449eef13a47bb521187c60ff2907c6830d161c42906c5450a861a543448489124f0f3c1db491d923a13e449342438e4a18fc3af86890be508ee12185e70475482e2ce9052a1ff184c87f52099fba186c3428744a40f134426984390a21481613c8f1aa407020478252018872141c26651ff8d9e12642d651fd8bf2422a8fdc69f21ad211e1d68585108d47e670391650d3547de07a82d701a547d63cd91f3909e128a8f8c40b00c544a617c9129100902c605980b0a3db00dc8f651d9844647628f7c02d005205228f6c07300a947ae30a8560a3d3383402a51e787a200ca8f2c0df1cf5478e37c8703014d47864178024a3bf0f54205839ca3bb0f2473d51db8eb2143a8ecc569031d475e1e8810108e6149c25951d5801601aa8e9c08500d5474605c87bb101a0bf210bc6e90619083610685df042d473e064906b075d473637285baa397156c2dd51c982061c2c18851c78aee06828e2c3cf0769470e0818312a38305dc87b817aa37f040c38583df096d46f61e983b4a25744ac09c51bb87aa)) (q (ReplayFast.packedGroup 6 0x17e438d86a30e5e4efc46088bf15de21c42235389a7123662958c63b0dba4ac29e5c343052d4f2635e87f8a78f18d423553c5a52215fa9e1c5f90e5d4f060e58dfea77f14e47c98f6c8ff3126435187f8a5d30bd45ba92e8a77b36b48db8f4ca7774a8c96d539da73a43ea7d6c4391f594ee61f5923d0ba31a0c266429785ea0d9413686c10e424b342e88296a7630d9413684cd09a613ac08293b10e9d48be9d390faa233075485d4fa9838e48bc88c413f917e22e44508e111f5104f609e8019027d4ed629d93b4a76f3bd47178e42a137078c84d53b58b1248127b7cf6f1159111622288a08f27075c3c944b5896a4d7c46685c91141111e351858d088d4ece22587faa13307541a290071d1e0c7a3fdc58d0ff64262955c3e325553c4e3518f12a763366c19353af830e4bda69fc2f51a7d404e38d825b1142232c45f9012a75b18bc3a553ab8d8239ca9afc71f0e9623349af88caa40b1a8c2199204a647150c2da8bdea64337f4176531188664c8a3fcc79f107622ac990429984d607540af83250ff20a62372c6350dca11aa22ec49908661a8c41e887126221172812c3670c62075c8125311a622369275cc6a3086612643cf8eb8850f16342fb86c10d46233c46693a715de21c42a782870de14ea6450885909854e9e2c685390d821c7435188cf119a2bbc438844711414e9638e853b0c52222a9d1cdbb10d94e8635d835b0e7d4e7e86785e524014e76465881321391e4e31983e30f254c0e1f39302a737297c0655399837639ea9cbc5e704254e563058daca7271dfc6ba5013a0261cba9c8c39907194e3e08783f109a94a1e0ca9286915f1614457538d837641e29c5c61104254e262f38e66a6034c042b54f5da0d213ac235c6c5093210cc422887108d63d746d2538790e21a8c36185891f9611143775007868a401a462c34311894e161358f9321154e0e26f872f117238446c75381825e04d401f8114a6ff0444794537d89d23bd29bdc50725714b8613d92e0a6f340ac11f53778a0e0d5c0c8537583b6094c755902b04254dce90085e526854dc636f869aa69f4d3c6f89342a6df18343b5873c86473a3c19142a185421a6a926c763249a1d9a9b6c4eb1f614dae21c850709a94da62f884d28e9b18bc1f1874ca6cf1d142ee9200a6cb18fc867c6df219d493631b87849cff1d0473f8744a157166c9268dac9f7318041ca860d0e4618e41298fbf03b60f84828821302ba013c8558fb8a6c718041ca83e5220e13ac587cb0f11214d866328d7508a635a2754c4fd1d514d7e4508e531f514d5638e9354a6bb18c471a535b822243829acc58d2132113c3775091a12222e29abc68504ce1d1419f831ea59b205496653558ba219ec4508e25259b233422450279cca4b3446545d18ba2409a462c8c5114d24b649684fd123d39b631c8e6c80af00dc0398056a4c718e4931535382223e5a9a8c3eb24014d3e36f85070ec541560159054a69b1c9431f8deaa69718649a253498d763bba9a3c3ad1ad54d161aa87429b1304446c453438a0e39ba9a0c6e10ec14cfe1778212a67b09cc1a6932ea677094c90ac1db1ccd05a61ab827303be485444d81691d354ce61ea83a4a66f0d4c9324fd9812a03747ec52f1a5e241a27bac3531ee936de2778db726590dae1aa836aa66b04040a4522183be4882999c15d2663076c44d532f86de3c6a996c4d726514cae31d8578a40b1b148088da49f7f186c7bc8fbe9df30f5c1d24dbf9b7e484242ac4e310a92f0e3c480dd178522ce271849f0d464b6c2c68ef915de19c445986ee90ab13bc42a8890a0df48148374ef98d460e5477c92daa65313bc7544f11886a3c42798ca591e614c9e0a78210a64b22fc43892949f9714ec7e5532389324c866d2931fa622116298ec0f51111457e7cf865f22bd4ad695a8410a63736ec33b53199d3e1a6a98bc43325a119de2e88677063d4c5627c8d8ea137065c84d53138a960e5a945c4df25154236341908c9e4b09cc79253118b020e3c6d6530f878e47d2986c6d70af14c2e342868d0e254c261f1888ca60f1f940c65305888a1bca981c6331119111e377844721314c0637783a7092a430a97fc1890fce1f0a6c5c6c71b154bf636f85051f75131e21a84c6852f1b1c1348296a5f71af47b952f986a23dfa97bc6210b121b0c2b652f5869a3dfa861c6df21854bce08890b89d973b2c09d51e9807201e48f44ff78c2a36b27eccff7018909e613c836d1fb2437a858c36d21611fbe0c087eea5a314ec96852f189d62242977c7e90f19370e00980151b853f1635b8fc4a5db114c6694fe7a14e3f9a420c4591082223a975c53b0c562232974d01125294b9e21c869aa5cb14048614fe789ba3f9a8afc3570d7a3e047cf81751f6e3c3c8af83d9041a017c6ff52e3802a0e6493e52e184fa005a6d2c6a31b494b7e372857ca52b1a8c94a52cd8d464b3296ec6250c894b6e1ca9098a5b318648264da58d8a369296bc02f005a16fa96ac6250b1a17dc1ca909910df21bc32252d396fa4362968c6cf114108963f88885044a191c7cac1811f294b3e0c082f305d105be03090e302dd4b3629d86c324fd4b2e3ef878ca59316047cf52c78c761b742bd52c5814a030214bc6a3052d4b0e1eb839ca583439495052bf8a0649da871c357028a02fc7b544c787ce131a0b7c5e721c6) (ReplayFast.packedGroup 6 0x3bd47d185f90686283c4c4894f21ca277a42ac85509ae3bf447e48559dfa23f4483849f0d8e1a8c21a826d0e420b044818b7d11ee21541f285fb0d72184c7e8853b0b923fd47a14b7d893e1b1c374826d0e420b0430c92d9061a23845be82f50d722de47e84f43a77a36b44ee838f1e853f4624f84350d4649fc41d4855893e3f4429c885513b53fd62c090b51cb93f4621a86a3114221649964fb98d4621042c689de96fb1ba4160830d086a1a8c3638f0f115a22ac93f8b7d0a720bd44c24f0f8d8e1bcc17a8989217e261277ec9071b47141436f831705821db477e83730ec5364636382f5068640143794d5f9c224cb23f9ca1513ca263c872895287ff19141ff81b90fe534ee1368d5e90771e7c456883b16e34c7c72e4937942a21044f248e585ea4b4a396c539202242fa2e9c297121111ae2838439271e18dc867831706e6076c129806b047d112e28290ae888b02547fa43ef8bf62a2214bc3650d8e4f6c22586a10cd21a7422283ef119e0a5c390923d21fe252c4ed81d52555112e225844507de232c40988cd052e0d94363826d0ba643fc82685d70bba183439681d5064e041423588ff0a7248bc93f89fc88d71b1c13687211c5a4ec4218868b09a222847e584eb0a72283423589ea8e5b253c917894a8ba7112c1f786bb052e1d1c3748e7e889711141f788cb10260a5c1b2826d0e5a43fc225922f0ba61d3630687790e851cb61b288cb1026111413686c7052e23341f788d1096221c447e9355093e1bcc17a89371302075419381051b4625f427193e88ba7253c84e89888897252c84e8984888b0fbc52583ef0c360a5c222869d0e89111622284bd0dd20b0418688cd10e210ac46583650e8e1b1c1368721062e112c7e8902724fe0bd492a853916e20b2c94a858113d628341ba81811d9d112e1f7829721fd11161f7861b119a21c414b83650d8e09b4222898105ea1bcc24f89f721fe1d0c4fc8779245e27f2222c3ef0c362334438829706ca1b1c136872121fe1d0c9f9844508961de447f8539245e22849828988889721c436388fd093e138c37982f512f9111636383ef0c360a5c3a286830ba643fc9f987430dd20b0418683650e8e09b418b84450ef20ddc69d82f5130a48bc4c4444587de233443888cf052e1d1c36386e90f0611146c888fc888b25f44c28fb9259a256a1f7c90727ce2354483869f04da1b1c1b288e527a20fbc34f88cb0f1e0d94136844513f23db4917937d09ca27f44eb841b13ed11161f7874d0d3e233c4428aef052e1b1c393844507d63cf4809838f07aa1cb488f83a1087e4ec40e885cd1136399c0ae82470cb615443258a0e888b111417983ef0d3e232c3c788cf15de233414b86c704da1c8478789db0a7217fc7b684e51142112c47e84330aa227540ae92bd05693c3e34f88cb0f1e4df2222c3ef0d3e232c3c788cd10e21b1c13687210de64df44ed8539088a3db21f7c69f11961e3c466887106ca1b1c1368f9f0b021bc417983ef27a23c3a1f7c2970d8e0fba787d37d21ca275a1f7c175056a02fc78786991f3e3e041ec861724e207341f792b307d64fc444d43ef87de00cc9d8805f03a20852472c9070e9a0d0c34f88cb0f1e233c442829706ca1b1c13693d126fa26044be872707d618749f990131b321cb427285e70c3e23f473390970836091c32588e4a57b42e4716811d25794436308863922194fde2fd864aa7eb188c32252ab8c5e4aaa9f6c7270a8618f46f545d38ba64fb29b6c6c70dde4db4379501386ca09b4809536d8dda147a809d01308624ec426685c726d948b69168138a7e701841f58f3d07aa0e8400a838520424fc60e893b0a5974b2c8b053ef829e48c2984c60526114b3629c860125994fb61f093b0a7cf0d143a653e38bca10429aac6c70d4612d2966c7210c62075c446524b8d761d0287dc6a524a912d6136872109ae13c421a84b4a17f1a8485f50bb80fa39ea848c7c5018d1d36363869f118d0a5e9f3833f0d464f8c1b286c704da492c14b898d21761d3450f862321f648bc4678a13110a42447cf474d867e1a8c9f193e70d8e0d9413690bb259a21c4812896b0e8e1ba431c874d11fa1dfc24f86ef0b02184488650bb867e42ec4a8474da7ce0cfc35193e30d8e09b41b29355086a28042198297131a0d5c4f9909713c60cfc1368365249625440ea874ca7cf0d6c9f353eb893e23f29f4c4f70a3d4f9e19f829706ba0cfc49b90bb83aa18bc85d4fd19302261421a8fd0a7cb13fc4f353e38d8e231a7abc62f09fe1d4a463c26d06ca492c39888c71ead4f860ed823ea797081c0818534a09717742f286649d9f1b8c31e857a840f48fc29a42018402081c2f94a5d814a4a4a4cbc53b20963b3a2d1c5a30dc618d41d8857891cb0d94136871d0d8e1a8c472899714ba0bd42199295115a22ac12d8d8d0b9238d2472d3cb11c9210629c839510814c1617a9304a7bf16344379358a7bb03c406b53118d464c429edc62f1c694eee351853927754f66305906f8d7a41ba223c8710d4614e42234f57a4963d5a9e8c43527a1231e45c85cd1b76231a9ebc1d7063d111e22388a0a77b1b8c9de45d18ba21cf29acc6a326b14f563e8813ca7a71844332431f863e3a3e7478734a7a3137c80953cf818200b40bd50918b021912809d0130b861724848872e8ff71a8c1ca87faa79b)))) (q (q (q (ReplayFast.packedGroup 6 0x4afc2818499276a3bf400a89dd13b64acc834894306c242624a8c13f0ba6253413686c703221dcc4a788f90e420c5c16088e58932140c7b286950ee6240c9da8efd257e240447f863b11ca41a24a7c4df0e42279c4fe8499276a3bf44fd89f90c761b748728947200e426445f83611eb925364a287ff120d25162e989378eda241a472c72507d618542f981e306e5228e0178f42879b22541e64191832210cc3fcc13f11f11fce3b689f28b8b3d844c341d98eda1dcc50f419191ca04fc374893704c22f1449b88fd0d4606444728d910d8e1c8413693bf027e228412d885910ce22fc4568ef51f461cbc4a787f30bea1714451936d09d623fc3fc81d90d0625f47b28980926f1a8c0c888e51b221b1c390826d277e04fc49b88bf1dea3e8c397894f0fe617d42e1841b13b64f244be49378d462394363872104da22845eb852d1789239609f883b893223e23f9c9eb12fe27548728944856b1dcc4f741d98c162a220c8c2b503b2064409f86a30d8e1ba4136872105821fcc41d830d131a0bd437988ad04b62dd45c1877304c120ee3f982b50322076431b813f0dd220ec29c853b178a284c50d82610c161af436e841b215520ee09f87f313e60ad40ec86a30d8e09b4390883b11fa106c4f188411426182c9e4483b827e1fcc4f982b50d461b1c13687211142096c43388ad09e64db23f9c2b50322076409f86e90ed635d4130936f0cfa148c88342b58322076409f849f093223f43b986e9058227cc30693a1061a34fc4bf41d983b204fc37487f3107623f41308907056a2f1435186c704da1c8412d88ad12a23c3a15ac6c704da1c8435d835b25b21a8c87f904d14962f142eb825b240a3ae445685811f7202dc94a8a0f05e64ed415a82b9129a283241dc6a30322076448386c704da1c843b6856b17ae096c4568f0f0fff0d6c92547f383b2064409f86a30d8e1ba4136872113de27cc39689eb0d72184c2b588fd04c22f1441d456b8eda3ce20ecc49f11fa12640c8813f0d461b1c136872113de27cc3b68f3917ae27ac12d93bb115a275492f92d912fd064614b813f032210cc4fa41918ad604fc35182970d8e09b439089f513ca126449b81d90322289a0ecc1d90c160a5c09f89f509321a8c6c8937d0ffe263a2b5cda3052e04fc0ec8b7904da239430783f50d461b1c3908a27277e364450a898f0fe61af4803856b117d368e14b813f13e92de624c89f491cb1a8c36386e905824b644fa830d131e12644724a898d7a20ea4a8c6b90c2620ee24f86a304b620ea4a6cdfd0d1a15ea3ffc8bf0d7a15ae41e88712621076614b872104da1b1c3518a21027e27d424c84330e5a28543748191144e1df44a78bd71f25064614b813f13ea10cc36386e904da1c8416086b90c261fe4826830d131e0bd45bc413f827e174c36f8507032248041f581d90896441c166c8fd09c613944f141d9827e174c18b82c10ad6174c09f81910a0e48041f585e90d4609b439082cd0ffe07644f18a1f0c4a17ec96a92771426065c7d68ecf131a160485a92548fff174c09f819124020fac235c4e911ed0b3628392010bca39bc1f5876d11fa138c47b41d993c6287c50d86250bf638020c8c13f0582174c0c8844b04da0b3447e86a3093e364431b90cf062e07641b943ff9db248020ecc637219e0d8484c8637219e1ba446a937711c1064609f85d3062e0b042b585d304da0b3409f850708d641a41b090991ec21ba439587850d461b1c48193cd0bf21cbc45c8dbb118222144198219212e0d842838439271e480470585dd07c204140858f47064e0cfc1a185cd03b206444be83ff1511064693a906f0322252a235c2cd0e5604fc2e986e9062e0b042358785269d11ae2e9813f062e0b04235856b86e64e7a235c26d059a04fc2e9936506c2426435186c7120617e49e6872f118222fc45c887b10e236ec2b5846b020a42e2235c5f90d461b1c1368f470686261c23590c08ad74d941b0863f0a0e1c9c35192011c1617c408283270b9a15ac2c493008ad725349608a0c88d71624310813f0ba6141c363849521860e9c2b588791b450b36877813f0ba6141c36f84390d461b1c374826d05824af431b844b220e433c47e898d06c2127c17a86f3115a22ac40987ff213a0b2c16689510302030c246849307a212ec013846aa57b04fc2e9831705824d3c48385d30eda04fc2e9850724ff10e47b28424a4e30bd447050ef827e174c877813f0ba6141c36f9107120d43be28386df08721c9c8778a1f1eca49dc4f1854704ea1a6c35e92d5142543be35d835b26cd409e1ca9210a0271c9c9c45005918220cc9084ff5804e109a6dfc3e31b7d3f462ee87449f5b1c9c35e82751f593d0e01384289e4f18843224f07893e3d2277ec6a327661cb2700c589270e368e44b86449b1700ec3e64b7d8e4a1b7c34d84931c0203dc877413f8ba604fc47d4855871e1604783413f8d8e1a8c21a8855089623f426b849f04da1c845be8d91277e238447f86bd0c163f442e1872f09de04fa3c6c8610f19112e3b9844a96fb215435186c7120e1dac6d1860d11fa4e8424f88e11e4e4cb242ac6a30d8e10d4390826d10aa137c9df894f027e2df427788fc96fb1c8413686a30d8e4efc4a788bf1f321c9418b82c10a0a23fc480863b20d20d841b990991b1623541a181db258223824a7c72f0e66) (ReplayFast.packedGroup 6 0x17fc7668e8923f622fc45c862910e236343a7836111b2239c93d89009a7f21c443c92bd21de1a1433e88af259e3caa3a5c0eb028639e417b43198632430c2e0c34511a90c66861833f257a170447e86c121de1a742ff83190e963ec427489fd883623da3a5c61106c20d9c9ba88d886330cfc95e90ef0e960c6448193a727551d2e95e86c11b2a43bc2ff8297062e170447e87470d3a1a1434186810cfa3ec43a784e91fda277c4d289fd21c605bc6d38d3f212e37341bc8fe105fe0baa378c6c12756400485f45c18b824af487786bb0d3a1b0447689070bfe13947dc8fb1240a23ea2e0d0ef0d761704465878f25f6241a2e0d2bd052e1b04743874b0e9e17043188361257a1aec34e86851202241c46c88e70de22562980ce2f0ea14bee2ff8958a5ef429c81352ab86ce1d420f8c83307c607c49554dbf872a36fa974c1d72605363e6c784df1e19441e3b99106a5c70e5430084e31b7d4a16341867d250a1222969c5b51b054b362fb84e9072a40144ee4b0f8bee135c1ca83e5161d12d636684b4a583188c3a852bd8d6e2412952c7851cbd4a3e2838f649177256445d8daea4e3415492fc0910851495672f8fbb0a061e12928c4e912fa28e439a524b8e3614e426f930311823db28d2c4ef086a135c2ff90d09e6703948d248c78d9a231a378cf3324f515b645f8871118221ec361869d0d0a19f42b692cf0de1401e31c8bcc9abf1874925467987a607242df445b8bf22562193cd5f117109be24f88bf117220f44388dbb064e19e4339826f08b639749c686f29c37386c4ee43238646401a925c16f02d148161b09352843718b429d84df0e3617e42c490c90e5e38fc460821b260547f69a98759230b1a14341834d02220cec2f884d4a20f18dc85247f38d0619f428187f3214943be35e88fea19317e497b90c90e5d433e1ed91029fdb233c4668aef10e23fb285ac5f70b1a42ae32392a5112e113c43890be94471af435b86bb2156076451190c309be17e44ff89f90c4a42d46d289e70a0a41a44fd86c327bd42d62fc90b4a1871aec4834a23a182137c509858d144543064ff858d13f107663b981d909be27f2855c6830cfa140c26685e50ecd422e3be899b20df25144cf50618b12160c54150118d6a4042200cd8d16f107c60f884009e8b0f8c7a250118c6e1b542af4287850e4eaa7f6c6c126b13a561e883b88abf182c2d391ab1b42157c74a870e9fcf0f748d74fdd8c1a1dd47ab4b2d89e62cb27e9c4f51fa31b2c7394fbf8ef636820acc15905053ee62788d949f5b09a4358825a9f5313c43a88d8711953bbe3b68eee9f270fac9b54f6f8d4617e426f8f6f1b49291e0d48a468fcb1f043f290609ebb00dc0324f578d661cf27a3c70308e21a6a7a1c08904c93c3e4be83951fcd22de6c488b69dfb0dec7ee4ecf949e44f275cc3e5111939b671990eb0af5388e1ad90fe9c0309647d44deb8a824c8a6f4c7291cd9368e1e493129b234dec9304d3f8e4e37aa5ebc61525c52f363938de8970701dc8c24b798d963d5a5bac54125f52a263568fec93bb1aa49be49898e463efa4bec6ad1c4525463018fd28ba31db42e848b786aa044419d86851fa222da144c6a505112536307866491cb180481345d18a06239439e85d10cfa179485248e58a06175c2ee90a50d161332455c5051cdd1fe69a185e51c591fce2f284cc8ba719f488345c587b6109a2e1c61b24a10c4636e932a8327064c767419187d618642e8413f85821c8413686c7027e25343f987f906220bd42e181910b8a23f4271897c8b8b17142e94311893210cc35186e90621174e3fc84330b861fcc4a681910d461b1c374826d0e420b0418688e512fa13a44c645c58fe63ce43fc84330b861fcc4a681910d461b1c374826d0e420b0418685d311ca25f44c284dd0a72260490285030b0a17122e1c7f3129a04fc35186c70dd209b439085c311fa098424f8bcd0ff210cc3cf88ab24e24a52188d295115a096c5c18bcd02064a3c18845c38ff210cc35186c704da1c844a885c3129a23824a8c7f908661fcc4a686a30d8e1ba413687210582254417a9295115a096c1868b8292a31fe43f9894d03221b1c13687210932263479c89851dfa106c4c449458a063d922e1c2f5252a22b43c7825b0b86422a472c2f5252a2e0c80847f391ca25340c8813f0d461b1c374826d0e420b0418689dd0fe610cc24c894511fa098427192e912f9251609f819111ca27743f9894d0ee62514274897d12a2277a3f9c9d509c613a43f949dd8dd22534160830d11ca064409f86a3052e1b1c136872113ca27d44c784e30866126417a88fd252a22b412d852d16e91fce3f988fc91cb253409f86a30d8e1ba4136872105820c3447288fd04c2127c3fc843325d22382472c5d303221b1c1368721062e0b044ee88e50ff127762e98773129a064409f894509be26044f389fd12a30bd499291fc929b06444a688fd09ca138c24f85d30d8e09b4390895113c61aec1ad90ff26de276c77e89de92a306444a688fd09ca253e96c8906929b174c0c8813f0d8e09b4160894d12a213a426f8721129e275c4ea92bf0a06005400680111ec2277429d93b5240a277c2c293d913b5253e18b894f0a063d943458a1f8ebe37c43b1494f8836253a4a8c191129a13a426f85d3027e1b1c13687210ee625444eb89d513be)) (q (ReplayFast.packedGroup 6 0x4af413781d911f207c422583191f62187c15a869d0d06268c4cd821b20dd187e0ec81f111f2141422582b504de4af487786b70d761a0c7b083190bee23747d888f7128a187c4cc88312115187e313858d0bee04fc4df90c71eed07660f888f90896240c0ec90c30d3a43bc95e8f6d11822bbc15a858d0c4e3ec43a48e3f24de091c0ae88f711aa077c1a58dd887c316342c28a1683b323e40f8844b056a086413792bd21de1af435b86bb0cfa0f8431484bd09ba187c0ec89a913c6189c3638d3f1dd642d230fc505089608643af8f610ec6175c30f85b5126a163473284bf19361fe41968f19216a31241238eeb043e3da40d28d0c8ff31b0c36389b68c5339e41f0c8f903e2112c15a826f257a43bc35b86bb0d3a1a0c27484df07c2422c363862909be13a40ec89d7115e34fc4a343e189be07c447c87f911f50c6648d89a4856b09bc15a831907c2258c0f8867d1ce24af487788df08964fac47e84eb0adb4bec2728f4887c307c415a867d063239c4275826f257a43bc1f0844b11fa237c97d84e51e0d0f86137899d0cfa4af40f882b51cbe04fc4de4319856a15b413781f1257a19f418c896f135a397c09f89ce86334af418c88fd12d20f8409f89a487c307c495e90ef0d761a7433e8e5f269e23bc8d289d0863307c495e90ef0d761a0c93c850512ea3d844b9858511d60c644b6894512e10ad62b6826f03e24af41f08773056a26944b492fd123704fc4e343e184de4af41f0891b027e267248dc3e1123623f44b090ef25f622e4708932d13cd25861f081f123fa26f21f0c91b12c207c428390ef11fa4bec460883309ca17fc341902707c1258648d826f12c243bc47e92fb1172384499692bd133e04fc4df496183e24cf446c491b8d7625ac0f8826f257a1aec99e88dc91df26e409f89d28adb09bc0f892bd0d6e1aec33e86430ada25ac46e92a525fa27ca46fc1f1257a1aec33e896b1cbe23764e5813f135115b646e90ef257a3ec42c685f70c8615b447e8ecd25f515b646f81f1257a43bc341867d0ada18fc93c90a513cd237e13781f1257a43bc35b86bb0d06422c2b6813f11be279c97e89be91bf07c435b86bb0d0619f44a292551375237687785f7257a16347668f76863307c4877869d0cfa23bc2758e7111b909be86181f106320dc41b692bd04de23f487786830cfa237c48d89e7128a441c800491b91fa246c0f8844b1205246e0f892bd11fa43bc3418fb111e723ec4a288f691e325144df456d92c615b42258fb112d1237e46c88ed0bfe20c60eb924a8adb25844a289648633430c0f8826f11fa20c451190ef1eda0c6428285b720d2187c48092bd1eb243ba18cc1f1257a09bc47e8831144643bc7b688bf10e22304577869d0d060ad42c686250ada0c644f6894520d2279c27588ee906319f40f8826f11fa1d8c2828503122a43bc41881f10cfa1d8c275869d11dd20c60f8826f11fa19f43b185051fd909be13788310cfa1aec0f885150d6e493428388f890633c4c47d426f9e260b040f886bb06c20db41b8826f124a246c46f86bb03e223cc47a850721de1a0c418860111e123ce271920107d6244a418c5070a7223cc418902711e123ce3c988f19eca244a137c8f111b243bc95e85ff09ca4bec4608833204e23dc142869d0d0609bc0828da711f509be0eb84e504dd23c687785ff09ca4bec4608833204e23dc0f8868311e64a3c4784591872616442a64f1389de1a7487788ef21853b3671e92dc9ccb3d849694ab186662ac26afc7731ec134fe1a68d5e951307d41264a398c0225f427192f6935718447e147938e421e4a499c2611ae9244647588f691df17fc9c148eb947225f2474c6650122109a0f8c1f1121122be2ff858d0c4e1d2412490aa8e93163431382491c7d0c6e7a889aa863325f46d289d4852f0d9c1b4899883e3400c18c84eb257a1b0438e90ef0a721a74342868306361d241b090c30bfe0a5c7b288f7072a277427488c1117e2bbc4388a8924f607c446c88d506ce4dfc4764297a0060c6427592bd11ce0a5c4574749a1861d2495e86c10c5e38d4465878f13ba23da3a4c31909d61a0c7b2900286371a0c35d90ef257a0c64801831b0e9122be8c288ec8e9313ac48388f909323d441f0cf6511ed0c6e801831909d64af487786bb0d0a1a0c18d83e106c2241c457829706d2236448088ed0e923c6c19f8ecc915f23ac47489dd115d23a64608aef1e2622be7b288e88e93230445f887b10e222bc1618f2a87c30c6c801831909d64af43a488eb052e46144e2431ba0060c6427592bd0d821a0c18d83e10e9218bc71a88cb1eca1e3c4ee89108e930c6427592bd1cca43ba1f0c93306371aec48383190e920d8480184eb0e3a4af487785390d0617fc48085851a7e15b497d89dd1d9a23f426688ef07c20c6c3ce4933863213ac95e90ef0d7624cc732c5850d821a74341867d1cc9400e47d84fd06313dde26f8f6c9ea30e544ee8f511eed40064ea8fb113dd3fb635d89f29f634b6c51cca3913b93d662c2856c9ccb400c73283a7119a12244388f589ebf38447af4a7b81be29ec06543198632430a744cfed275539e635d8a010d0618a2477d097217204444774d958d824eb2314c11126d23c9218cd2bd0d82365487785ff06321a7431790d7067e23b47bf88fa86334af436090ef0d3a1a1414b83192186) (ReplayFast.packedGroup 6 0x1e541dc8bb5231a453c59c814d21020214561495b85821efc4ad49a388c2150c2a2846508d22ebc74a8bac934308c46dc497985b60b044add14915ed20160d78794858715042a18bb70e0e450a0c0c805043202340c082c1058e0b0c57b8ba701e60dcc0a480d906f639941a8844b04bd06060c09201240a2ed43768baf0cbf040473a4181976e06044ad865f12f20234928497996720bcc34486970d02040407c80f30e262b8415d9029052225e232fc08d100a08640e68bb70cbe098a4adc805043207145db808d0cc6098a402cbb7100a036c07580ef163e2ebc2988e74900b47445da8edb05e606042a08543100a40a44d089a30b06198c4d248059db6256c40281ad0146391401a8a47149e2ce40a68f20949f15042a38ffd1546293c5444a4783021a5c34482f324920ba440280f100e2291c92acb1f24a314cc0a4524991de201276dcedb100947462a08543039a197c8c2c3dd0b713b6e16082c711de2bda4adc5410a860efc5db9185077e2ed47f680910cc614b4216480585e615042a1905d100a0b1c57b895b077e0ee45da8da98cc23b6a4adc95b176d291e03a807915862a8c118803d00e201a24add1d1163e0bcc82e880505862e9c5708b3905221a5c34082bb01ce06b42a0854312b626144c38231158601d43cd8a47101607b417e8da90b0a2ed2916c5410a860efc1dc918517690ee61df8fed078a0ee45d651d185e6417440282c715ee2b8459c829101ce06b404691fb012603cc0a4920523a1417634b868104060ae482e480595c2039c0d68b39029a0a440c487e1100a0bda902d201176a1bb45d78531176d480637485410a86450c5db51fd8ad22ed28fdc2c1058e3e0c57b51a5824e2e3a8c2c1cd0cbe16e2544ca1703da014a0d2c5430a8e06840d28dcf21b2069c10c8a88a2a3150c2a28413124e2eb289bcee91759449e0d682c703112a2659c8a8916b5447e2a185470432088c0d28b4ca22f03ac877c07d245a093255ec07500fa2af27a6c5eb0bb23d3286ec5850b06287271ec6471c7a1fe26d4c65f1b5143662a18547037e068284ad095162d430e2a38545008a029400b4ead8bc217ac2a18dcf1d590c7e0ea831ea17f129c06c4da99b524a3285ec5430a8e42d60e181a0a15701d4852c0650f521f4409c5095a22e2c4a845c02f00620c4a837c02f00620c2a813c5d92099408e7fd8b20a0070f5488f500183ea2eaa7fdcb130ad22ca27f6c3c907962eba7f4cb3922c22d327f2c1030e120c4a7e1c5430a8e43b27dac3b717592cee5d6854b16752b5659e845315a93e8629684ba9f2b147447e4f938d121a04439830c97bf072c9444b4597be2edc2a58b449eef397c5944f5988a62b72356c6ad1eb138fe71f8b5e9ccb17ac34b8e649edb15042a183dd226d25464a893a32139285e2a08547142d3da658a81f316353d7e044820902420d7c7f492a89eb317fc9284b7f952a2c540fa8b10968305e4153821295d32ba45bf829116813d460e1819e9e9b016c10a4f2b87be16ea789c1b3036e2cc2783c52f21293bae34486810e261974388424f836e01f41274ecf811600ca757c5410a8e071475b81788773150c2a2847907712cbe597854b169939e664d85ee97a30d1c5e84e65a4260cea4a0c6890d2e150c2a382eb128240a272fd127162120462f485d91021326e2a38545193539562ec86810e7938fe56b845316b537662ec8681024e1d125b3cb4516ce07d45574da98a82150c64ec02b005216e264dd0fd1d05288e1eb911e840715042a38203142f07140bc410d821a005a505cb3f0a962ec24f6cb1f15462c2c03c80e51d9d278e055915093a7464c4e8c3db0859273e1ee85ba938f129c7f249b98bbe179c33249ad83b23ed24d4c5050ec5267603c899b81ca04e24bac08d255125ce1ed8719097525c61ed8eae92df17e472a496d993a32b40fa8bf692d7185c2ce923492d31b0427884d70d464fac7af90d892c74b846d449618daa1dc485249478c0a1a7c2c490c71de924d621c8f6492371684986427b8dce09ec34d41fb83f6014a479c0e30f9923c6163818c91df028c7d048eb8c361d12472c4e311c9210635684e31081237e1a281d506ce19b6318866c86a7186c1a981df1ff61d1246ed0bd117122be1e783b8913b09ac355831e8adf1b3c2b743f183b21c9c2f483f12631211e31d819983324922408c05d08211cc63908731118222e498d92e88b77150c2a085ba8cdb2044423866d2045211e71a8667102120c61b290dc8ff317e4398444984d611222eac5390c020f8c2ea47f18afe15ec1c391bc8e9307240bc456f8c5615ba35ec72725cd1aee3488a0a8d6f23b433cc13f11cd18a633c857e879b1b7431d83cd0621187e2cd8f4d079b0f342bd41f18c4e17e439788c10fe2092444e8f951c7d076687781d903e2430c7bb88b91c224c52137c7731ce107c687792bd03b21264861826f11fa3d440f8868311e509be279826e8adb18ac42342b58a061d8a137c4990ad9076630f88f903e218a47c9850703b20ad410c826f0d6e1aec33e924d02220dca314d0ef2186076447e92fb118220cc27285ff204e23da30fc8fb21de076447e90c306330c9c97d421b8a724b8a0ecc1d904de4af435d88dd0c3e076447c81f108960ad413792bd21de1a7434183191f6218a409f89c51376086c4784629a1de))) (q (q (ReplayFast.packedGroup 6 0x151c82e83bd02fa046c10943bd82f21a5c05b868105720ee604c88bc867b026408c8b1e8133026403a833c82c315042a181a7037606dc5da8b5b0cc2461204cc17916e6039c09c817916e62a3429b87d502c22ce41dc828501310ee60bc8b73016e41745ad81b701ce15042a185470a8a44840bd8bb50062026e82c8fb4813305e45b980b70a6e2a340b08b3920ba2d6c0db87d510121f4c3da80e701720bf417b80950136026436386a30f322bdc12d84a10772062645686ee82c31f5440487d30fb61ed407381b3052202e417e82f7000a026c04c86c70d461e640b081650f3e180c436859082f32edc0bc8bb108a22ebc081876082f32edc28a817916b6062458f807d01ca150c6ea852d176a06e47f68a4c858708441af418982f22d6c16181891d7e046c08c8b8f154607dc03d83bc861b14cc5db4179858606243da85410a8e05e4551803f1ffa048459c8b8f052604644d1417983123afc4ad8179158600dc186805282f3256c41582c303121ed40bc804512f2268e58f80e50172024c72249799eda1a2434b868101fe39d429785331bb61c34444495b81220b0c0398f05158520ae1618285177e2ce41498b8f105601e445ec11b163d20ae16181891d7e0c341dec053006e0cf69198ac2862708c479a430d83da0c32161c1891d7e2c2c1618aa3067a0c4c5ad433d80f60ef489d431386262c7c07f8e75176214bc2288bae86272c2c1618aa303123afc89e81ed077a2d6c186c1cb012209943318bb685872c2c04b81890f6a22f458f80e501720a145df8b39061a20ac0d881b505850c361868313176a0ee419e430d81162ebc7f6830d07862ed407a8bad039e378a45ec8bd16b6256c8d2809703121ed405c828505262efc59c495b81fe022c0c487db01d203745d78af707b637cc75a8b4d038e2ce40938b8f03e6451245ec09703121ed40e588bd017203a406e8baf15ee0f6c75a48bd8a8e15047fe8b3905264692415cb0b012e06243da8b1f01ca02e41428bbf16720a4c5c7882b16b6072c7b688810cc63e4c72a8f5e90572c7c0728b0b00fa1e643d6902b1586455410f8221169a2e9c16a8fc28ec30f6c38484ba877b15042a381ed03ea407c59c41798396062475f85410a8e2efc0bc8ffd050a07b455190452276037458589e315ed06263df818912f23f0a0c4c18915ee02541de87bf07b60f3c3b08bae800f41dc2b48007075d0ef60c48af70f7e025434486970d1e150c34083bd175e448c7748761a2f22eb21dec18915ee1efc0818a4508c2268c5d9852309650cf62a18545077e0c341898bb5078a3ed2189c1cf0e16273a186c3bf0d121a5c34785430d022ebc1e19123226d063e0398f5c8313062407a818f174e0c345ad809106262a8c19e8ac3046201a400580d286270ef41868b5b062602440e580f503124a7c5a687e3016e1a5c2a085471ffa2ce46ee814d035222040c59083176a15a41e78bac867b0c345ad8313077e03d40c4929f169a01cc06c84a9175e03a419e43138122072c51b430d8bc217ac123830d047e021407a81890bd61784123830d047e4754069430d861a01c403d807715462d4c561430d969a06ac07a818906260c343b0879501ca03a458f8baf217e05223b0c0f5077e0ee48d78bb4861b063c5d381890a82150c1868795077e0ee48c68bb4861b17ac0748baf22c60dcc792830c862703d40c4802906262d340c78ba701ea06242f08761176a0ee440280e9175e1c2406c837b08ee39ba3b0c707176d0ef607a8189169a08641de8b5b043e2b0c069800b24510ef610c818f174e06241de87610eb22eda3b0c18f174e072c8048189169a1a242f085430ebe485c45e922d1fca098c5da8baf00e203a440243bd84320dea0c7c0f503122d341b0818f0432447c10e8ac316b6020c1de8909039608641b092a90616367414b43bd83964a7c7628262831f2edc5a6818f16b606ac2f0836101ea062434485431baa2ed41dc83bd0ece1d843ca807100fa49523b0c0e501d22c7c5d785330e120c34813877e877b0ee43f1882b0a8a40ec5d6856920ee001c8dc418f86c203d40c48b4d0d1217842f585430396063c4848761117a48b45da83131fca06bc3b79269175e03a43ca807104ca098c0f68245246640ac73a89ec831f063c5db433d948e1e520c7c1cb06c203d40c48b4d0fc6150c45e8bb5061606bc3318bdf05ae36745d68569031e0d944e242d78a8615144934189969a1f8c34485e10a82151c160895b05ae03d41de8767176e26945da81af067a06240a68b39229e071c0bc8f790efa1c643bf433d974e1a242f08767121217ac34b8219044608741b38ac316b6020c4768f35067926965db85431ba90ef616b8ba705821f8c2a08543077a007c07280e9163e2ebc8eb9173175a002c4d28bb50e160f7c8c649a5a3b215a4561818f010240ba1dec2d7174e0b043f185410a8e26945238a89176a0ee44028db9029a2ce45df81c702f20a9c6ce8b8f077a2b0c03b8073149d0ef62a1854513c62c2c18e89c50ad22eb424283bc9b7342040c48ac3043201b2544c2d7174e03d416087e315122ce40a68189043a37245ad4a89839e453c4e74a4f95463ff45ad4a47835606bc161cb5b05862ed24d2c0f50a82150c01589a5035206ac0d78b3916b62ed47578f2c934b01c401582d7174e0b043f185410a86) (ReplayFast.packedGroup 6 0x15047fe8ab90a9601c42a183db15862ad455e8abb0ad23ac44a08abf058e26c2561c3db013201d401e82d7158a0dfc51f88ad159a151c2a08ffd1572152c00e80710d1203dc7588033157e06fc55d8569158620946d183f5222210a48c4826f105a2b2c48484ff075d2b0e0a6801d00361fa43ef8861031a458417a8596957b43647588940888b0a4c2224aa381320e3c59d8569165d00f601e8e85147d22b61ee88ac95374bfc0624a3f947e40ac55e4a8d8fa604f2189c1a7037206ec0da831316ad14de2a085430a6d2a2603e814294b70f143cd4a578a82151c5a38ffd17710c4e2f585410bb2151c5988b41177d020e0418312948f2f2c0da8b3c8b7715042a18a470b75294e0dc81b1036e2d0c5b18b80949f073c4434a479dd616e2520c5e10bd6150c2a381c1033e06846f982d501223d3a04cd003013128fe03e8079153527b607680df15f526963438a088fef1fdc5de49a38d2e1a0419f924f0d0d26565e58b01178126462a0899121ba276a4c8c5410a8628fc520858d147525e629986630f09256e52d8a570b12161452949558cba10b249fcb2515a61144591493d839e37fa49dc0f9029124e62939334925b0374222492589ee24b245ec7e90f6122be25f84690f9922b62a085431b5120ae16d8fc28fef2f1c2338afc8e6b0d1439a445f8866117a349c4f70d251ece57f87b308c6119457c47b3977611a457d430d81e63f820c0c0ab221105868188052813302640b0852d176d02660b08515175e0c3458f80ed03022c2c04c8af7013a1ecc063833d8f7a4f5204cc09915c220ac0b080a31c8a00f456187f717664834209833c90570264570830d03021a5458f8aa300f220ac57b8e150bd2176420884d3209a1eec5d8482b83022c2c1868b1f175e058428a87b3236106065d7830d163e03b40b0851501322b84861811f023a2b0c5c78aa300ea060401b912c8fef14a45db47bb8f761f9e26e84e912491eee48984df12150c3618681608f671184233833c82c302645708161014603c45d88c9b105505863d9816109431a2434a81a5891e0f3c89141618f66128423b8af719362ec404c8ae101fa118441580930f4e2c7c0b080df2121058604c8ae10f66128423b8af71762326c3d38b1f01fa20ac05e87e7115a44745d685e90bb2150c3fb880d034a298c2f788af08222dcc1ed812909762e3c3748160834b026457087b3094211dc57b8bb119361e9c58f87e7115a176434087450f7604a45b98aa3058e01e40d28b4c8f4f17a42ec86810f4d20ae2ec8e450182204482685ee8fcf22b43d984a108ee2bdc64d8bb1223a2eb404c8ae101fa17a42a085d90a86151c2a286810fce2e3c3a28a630bde204420883db002e022c03084bb012602f4019817d0dd220ac457cfc3239247f45a648ad8bb21ecc250847715ee1a0416087e70e8a2e3c64d8bb101322b8407e85e90a82151c2a285ef102210441ed80170116018425d8093017a00cc0be86e9060a20ae0d38b3916e60a3489447e797621ecc230809915c2049408f8129163e2c2c55180df00f2027401c80c522ce1f343df84d920591eee2ec8681209a1cf43848f308f67326c28584a08f4f048c09284110e8a17ba0b0c2c101be150c1638161169a0bf46e7828d16711e7e75f91a28ec3198c83244b981fa0f6c25c4603814639122c8c0e1058e449c17d87e7101514de32e85b489432ecc5d884a1161612fc2f48695099a026457085410bb2151c34085371ef241343a2817d024a2ce458f85190b2114de2f485d90a6e10445d88695099a17ba2c8ca611322057c4aa453797662ec42508b0b097e17a434a84cd01322b840918b1f0a3227da250c09915c2430c561915117650ee628c925a867b2eb4105c5430a8a22ba0c0c1ed03f207dc59c8a1716b505e69f584a2813706fc1168e58813305e45b980e7016e1a5c2a1868102c20264585809701360a1415d80b920ba1ecc5ad87a903022b0c83c82c11b9e2e0c5a64181810a0264585809702f22dcc04d8285016e1a5c34082bb20ba05842f5854320f20b046e78b4d058e2bdc0c08b1f23f603cc7fc800b029201a42998f2524f23ab20c0c0991616025c0bc8b7301360a1405b86970d020aec07380b90f6a1f4c82e833c81370264585809702f22dcc073809b01721ed43e98181163e082c19ecb5b00fa04e2105c179016e417404c8b0b012e2dcc073809b01721eec40687b90fba05842a1907905fa0b0490090d9176e2ed47f486630b1a26520c0c17916e6023c19e8181169a43644a080f304150cf619e8b3901322c2c04b817916e6039c04d80b90f721e9c5ad83b915460ef60fa811a87732d6c19e8b3901322c2c04b817916e6039c04d80b90f7620343dc87dd02c20ef41dc81f323490ee60bc8b7301ce15042a1893d127e3ffc1dc8b4d176a37bc16090bc877b0cf42f585d9024e083a1dcc17916e6039c2c282fc867b023c2a0854702f600b4105d251176d046e01c807b00a5026e04c8b0b02f22dcc0b080e7016e15042a185470a8a0a441478b39171e41740bd912102fa082c5ad8031176a07b4551807b2276026c3d2409982f22dcc04c8b1f067a0a3c08d8b8e867b05e405b85e90d2e17642a385450d020cf455183bd16720aec1dc8b8f229a07e487e8bb1082224ec26e8938877b026458f833d02f202dc2f585410bb2)) (q (ReplayFast.packedGroup 6 0x2b1607180c69587186c55fc20d042605440bd4abd81222aee6e48eb10e1d2ae631e920b253243ac7ad4ab78c16169c91a42c5858a452255ac6a909be3c349454ab3801e0fb488a8410955b31246ad82231a192aae355834327ad2a9668b8c0703f233a214ac6af05292a8e4728e1f26590b3e167869b05363b42550c4dd26c52a7e1f38e2926592a6635987770e812a5e0ec8db0952709ac8124a8f8c1a1acc5474a918522316a547c7750e7d19b61b3866c923718d448d466d83ae19b2528ce1b112128a626f86a90c0a3c344484a179c5e4f0a323c6230c8d271e36b85a10e19057e1ca815f19e526de2298d64936b346c68f49b3934638bc77b49b1a7d2367c6ca46718ce239ca4d1c4f71b29268630585648e6f17e439b49978d5217e49c148bb8bf222ea4caccc925da315a4c9ced519b522ee27988ba92f30eb471049418d86162472e431f8c0e0c7a0b0c03700e605847ae46d18eee3d5a190c26b0d6213a430283208b531b9c0ec82710d7915a61ca8d9686430d0c7478320888b1ddc4e3431b8b5200ca0c9c57303263d2a0d2c0df2255049e3688996813700f404c81a501362bc40918afd08aa2b4204dc03d034a049c09185470a820c6c7fe8b11023a2c1404e86970bd604a419d8b1b0bb21a043a28099071e150c4568f7701362adc01d82d716420dfc2b48445165625045899023029a27141a192ca9283198c2a3854521b2005c4a0805b17bd15a62a08930888b06940938123007a2c940948b1b16560474582831b01362adc01d85470a823ff434b85eb06761a542f484d30bb21a043a28019164222bc59385290bde01844d1409b8a8e15047fe8099071e048c4568f770d2e04742f5812906762c6c2ec86810e8a150c04d837105ae408c05e89c513260d0c53f431b834a049c08e803d02462c1404e86970bd604a434a85e909a617643408745164a006400e80990d1215042a18547162a01dc55b837105ae02f4590837f089e2c8c2228b631c1e05f489082ed212a399c7fd89b713620c6c8e744458bb21a043a28b250bd6083c5888f6912ae14b45954127834a00f404c8127023211145694127824e00f45698099088b115459241278d2a1a5c05a831d034a00642f485410a8e04040938dd909a615a403b852f07b612cc23089791ffa26545738b99088a2cfa4cac099071e17bc4088e4492f302645b0845515ad15a604c837115661154564431d81320c745728455178d0c7604c831d089e2b9a1b8c5470a8a3e9218ec45301310b2604c838f1c7d06962b4807b06e206945af8099089e2d820d2c3710942082c0d2856900e600f40388099071e15042a188ad063a25e416090d91ba22bc455b8b2316522c4c8118b210592119c58e8a510462397c79a820316c604aa4bcc31d034a15a4039803d00e225e404d8dd1156d25e618e88ad06e2128410581a5007a006400e801b00e202644bc8dd116462c4c8118b2106fe119c1d791cf105a00148b84979863a069401e80711ba22bc218ec8ad06e2128410581a5007a01c44a090d914520c7434486810e26285c58b431d9282436434488ad0d021c4c250820b0bb20c744d08995170a25e40928744932b15042a189b3136a26bc5518994942f150c5918b2920461bb44da431d942e3de44a08689115a1a0438984a1041625e45c289af063a1eca514c94121b2425473a894121b222b401780f92246417410589a11452026457d845315a128a634086890e2628a404c854115aa114c9f58aeb15c6152c52a4a2996ee0b1c5a749a181321a0434487130a82150c56a8a29201626845e54a298132114c9f58ae3135d26862a589b086e306940388099071e17a41b841a58ad201ec039803d01320e3c2f485d90a8606944d0852f0416148c5788ab7162a2c845928b27115a026c23483f92046104451449a18d121a5429182d7092506963448695034a15a403d8073007a02641058a8f152226842278afc952302642a18b23158e2d7c29588ad01361ecc5e3900b07f228a2547c099071e28fe2f485d90821268603d8073007a02642a0854313422adc58a8b21115a026c233902314520e5452849a1813214cc2278bd88efb0f6c2594569807a2a5404c838f0bd217642088aa92322113c553431d81320e3c34485e90d2a14ac8ad8c9b07b6123c285403d803a01c404c807900ea28fc01e8a8f115a026c5568a9905ae2a941bf8569063a2a449198a93013a1df41d7906b22491df616b8aa501320e3c2f4846908ce2aac553852306e30f6c8ad431d80f200f403a8a8f13c600f403c8a3f00ea2a3c04d8a99115a2ab416b8aa50ad217ac34b854315260dc454f833b138a0c744d08aa086e300f403c8a3f00ea2a3c04d8a99115a2ab416b8aa50ad202642a0854304062a5c2a58a0c807b151c51f85411ffa01d404c86890d0222b401e8acd1572152c16b8abd158e0dc43be882b0e262afc376892e8efb2b1c56286890d2a150455a848f08ce245a1b8c075007a2af416b8ac5013228fc4568acd0a8e15047fe8ab90a96007400d80710d12150c3408abb0ad22b0c1b88a7d0b2e1c3443f86630fb62f7c0f6923886e3072c2a385411ffa17842f586970d021ba4567866311022f7c131900d1ef209141b8877c95872b1c56686890a82150c3408713157e1bb453e4abd80ea00f416b8ac5013228fc4568acd0a8e) (ReplayFast.packedGroup 6 0x32961e28ca49e1f1f6c0b24c6b837e00ca564c0e701ca03746354aa595922a92786c3db085130ae0ec83070e252fce5af8a1e97cb2f94615807317e5001e1e280069c531b6c7144ee981be24da626c0eb01be313276dd181025d01fe03f80329dab23b41b289089d9f0f547674be580f201d45f24ed1920a163447f4ecb9e963492764c145028e00ca71ec5f90d3e38f275cc50b143d340e0728d029d6307dc4a14ea387b614bc2164be380ee01ec5f14dad84420582681c0e901ba31ba627c0df01da313a67ec5470bb21a5c7d582ba92cf2524124896685fb1ba417e4cf980e210b2675c61719731ad46d64ca58f161ef42598461148913de27784f71405327e0ec82a50d3530e661c8d0f036233aa61cc1b3036e33925fecbfd187206e40d58d0298732ff467c81af1a212ff60d681bb036e33f2564c1af0376327a552cca5035a32e24b4c2ef00c5223621a896890ab36149308f4b002a49f2001c21f000519d60708ac88cd72a945fe8c388cd310d427885c98b924d7a1f3c60703a61c6c1f386330cd2223442d88c11d4619ac7d146698cea19a486843fd8bf6221441983fd10aa1912757c76f20213ab629a8ea581fe023c7f342a183b20a8274cc63d1311237e30388de9d23038c23384a29d1f05440bb4e758ab6487c8c340078fc220a40034e4f81160f5483a495587ba25526fec0910cc20e7e1ee8428845f053c11783d90ab637f41008e4f073d39be04a91249ccf04042594e5f8e364e121a7c1d9069d2dc621a86a316e1257e44a81c312bd13ee27d8890852b09ac14a45cf86ca173a723c1c3006538fe1348126967703ac59d4c4582a605f2492c51512491ff6472839518890a5614a87fd1b2d1cbe0fc854b12951aee35d84f509e22452349c5810e5d1a46348869294cf00c401684b28d271a4c35d8a669c6f152c1e485989c5f08dc02485f29c530764180870e86db0db48cd4e1f836e29326f3c27106020aea6f1c19d0382070c3874ddb805e3e1a6e7cdfd1bb6373a6f0c1c9039e0aea6eec5fb1e4d376e2cd93949bb30f641c283a09363072c0e3820c92bf1eb415b82750339257603d879a9093038c42445cb89ee26c22e4c5cb0b924ea214bc29712ba0d944af4dc5813a041a54dc5410d6a1a6a3a8c4f10b8e1d3c3a8885d1fbd1eb613882b680cb039403e878a800706ac3f287ad00ca00040018a9a956b03f48da493780e63b2c0c7475386ce3fca2e7c6cd0b8e2174278871d09ae10d426185cb0b9e1d4c7d688ca90d31ad438745c789e2234443444c789be0f9c55a84c70b8e3a62398c4ef120213ac7b08731126e23f2398c4eb20d20d847b0863b21be150c95c872b11da23f446c84f90ee21dcc0eb88f9120a240c34f85f924ba1cc447085c116be10ec5d788ff21ca4aca5b8c49f16e136e621d908e9b6301040314da987ba10ba1a5c34b24e6077c1398fb70c2e05d495645758aea373a6d1c2492535367e38f8eb887370244882839b0859367616381a49b1f1b642538fbe9ab7022c2144d1b838e0c2a5dac34d1769343636a91069a13029c949472f85e61c521b4c3690e5d33ce36c92e4988b429c6cb44378d9e0eb431584f907ce10dc6e284148e5f061c3974c39982607d46784bb7809a0fca5dace6516ed1a9e3538de096f31c949b8472f8ade391c5bc45cd8b8e1734980872e97670f6c7484bb18062102c8c18171074925a628a89688c3f18d430f4baf8bfe492a5d6c6d91e8d157e2af8894829303fc0a44ae383622b8a0d2c09d03492aae1358aaa877301e41dc4591835a16425d3c0f91ce922761a1889c8d77145435d4b8f8d524e0a089c6a91b1d012e025811295ab288c56a45bb87ba16ea39ac6070e6924963a389248fe317943f8427b8a8e09ea300c6011e1d2e1634f90c885330d0414c40b981ba02e24d4c6df13512e060ec8f8496ef07647b94b7383b245ba5afc1d921410ade0ec82b6857b076415e42b983b20ae235fc1d90d7d2d6e0ec90468cff19fc34086830cfa0aba5a9c61520252d3e36493a4969b182c8af4b438e364c2214cc6af0531231635588c482df0d5c0b745ed8bd217b2521ca4301312d062fd9210967b0f7c0e68e92967706dc8ae40b9812a02e259cc5771dd12cc60ec91748b83241c2e088ec965f13dc4844b2185e20ba40578ea4963f1acc71b4b1d8d661d1258bc35521fd2c5607680eb0de52c4e7b283cf1d4d2c2e22d8e2f1fa5044e0f48112960b04fc482455f8c72373c36b85a1221a43ac6fe81d90abd0aee0ec82ba829344d40a44b019d9205e257fc0f522ca410406980d9090e02b208dc5a51bcd01b60fb811a808f0124036806b085a109c023863924352be61318265043207b481e4af788d246c2571c1f522ee000c0b145bf878a3fba2acc0e705220bda0ccc1c70d360a7482385590b7e463431a819895c3071c15590db20e12b5e039878a8df303f406081d920e20f5c25b91bf0df247ac1c282ae95ab03f41eb84bb09661c0c37c870b23c60abc838843b23d52b4e0808527097612cc37c91e308de0aba568c30320392b3e373850f09112b36345870d241e073c7b342e785ce3f24175476187b61d82215c4ff0de10b2e438842b0d8e0bd487d82cb0b024ac2565c1d911c12b260d682c705f646b40654ac78442087c684421d987630e410e8c4483fb17f40e9824903f9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb40908e410322170473b8a7d0542316a196cf6121c208c2191c1710116190c78642a19a6211544da423191f6240421b88f8840f1b5478084ad1576179c635868505da0cec50f4191988635542098d4682e3407c4bd81710c2e064407b8f8d0dc21d7c25b83d7202506460c8858b0c8605c44bd901f1ec2185c2de8f671eda3d7c1328e7711523bec113861d143e08c4121867d08063fdc1fa8f610c86164c6708c49184a01d457c41918b1605c44bd901f1ec2185c3f983d11ece081c06d93cb083a04b478281350a2a3d8419181910ad64d2c6ef8cbb05410c8e7b083231cee22a47e18a1e86470cb4191889f0bae179468892b48647041444f876306c23d841918f6f088605ac93b47639ec23f0c3b1489f9ec204447b747f382e20982324c3db24bd185e321817107b63db4214432d8ebe1d94370832d06e5162e0b8919888870d4430b82110bce1d7c3b286e106e50a865f186430b6a2ff40018a4d0b1631246b884131b0505c680f897b0e4a1b5478085e70bc205c40ec82a11e16287c5bb8273067602c43249013070a110a324c6d502e2076480f897b1e02178439282a11e16192450f85e704e60cec0588a9716ee0c1c38585d7113e1fcc7d5801508870444221489f8e160f5c7b18ef9053a48d23f9d01f12f63c041508f030bae179c32192710425192680f897b02e20a847858b81098f1fcc7d342a18daa407c4bd8f010bc205c40ec86490e4a131c809889f06020a846f3489fa03e25ec7d38171069a1fce781837285430a841c288688c931c9407b91a8898f05c44bd901f1e060d347d384c706020dca263c17112f6407c0ec86d50e1e0f7c1a6835703b23c042f085d71e063e9c36a8f6117e63edc7df8f6321cd05c60b8901f12f6190c44f8c591e06097c7b5889f0c8625ec80f8f0120260f5c0b88f031fd612cc92b825f048e0e3c62c8f610c4a1b5424a833f06a202440968abb020a1a7435a87f3138a284c50684c722261922263c9870b0609ac4fd84c7143521a694e903f10d105c60b8864318b204d20b8c64312f6407c780889f18b217942f385d71f4e3eb47ab84af025a0cb41af82111a224ad40b88dcc97c72f8c5f24c598a5e3eb24e2c9c5137a10dc4df489fa03e25ec44f8f030c8649c244fd029203e25ec7d39191026a0cb436a8f01199a17948c085d71eae0d7c2f382111ec20f7c32181c90b7205ac3858a1f1ee61a642668f031e322b1c44f80712032316473e87bb1e6a3232666d01f12f63c042eb8f572322407c4bd8fa720523c042eb83611e0604d41968d11258632e46764c59999a337422a8c58a053464409650238aca327255dc4af095a2aea7adcd1519ca1cbc68e42a5854a07248244cbb834222a40cf43318eb60cc2653c8e111aa408c1a3890698e701d403c8be6865f0cbc81444c989924a02156c5e70bae08447ad82ac800732c461b8cbb18e6000c653502985360d7a167c2cf0e1d0c2e014830aa03f148c80f4cbb997631cc1638ca6a04f1c0c6848307113d185635a8615246a029c838870ea04b03945264a7f94fe47aa811c8fb0226241a80fc6431f59231646c88ed120e2314470501d87d6142a5f1c07d17c5404e2eb93e29faf1acc7eb50118e1e029c157475d8eba17ca3a0c6b30e8140260e38f52a007241c51488fa9e6b037c6118f35188d3fee0fa912e9fe739547ef4fe981fa4b0c1d28f6300262a6c15180c09fc30764154870e9fbf1acc1ad8d089f93022455d4e7d9a62316c22a8d1e9a3339f408348738d361c3c14d8872958f190c21242238bca02246d8421d958e08741118d188647241c46a832311d93ed648388d5213223b2500c69905d9262e27284d7140125ee2968fb492ef25ec4bb813f13153f0e3458f651edf24147b7858912013e3e0708f8e9f7f0dcc7db8de704e205b47b94b7587ae3be49618f63246a2a6c6888b751ea53ede1a683731bce09c49904fb584c21da47d2cfa511f93eb66e089d08447088c67d4f6f9ede24127a7c6970d2a3d3a7d2c8f91176241a7c9c0a327b93dbe47c89071ede23ea7c7c2c700053e1e11582629f0b23b433c89049ee74ae48874f6780623d9a7b6c02b004e12da2dec3df0b7a3d9e01684b69ebf41547f584b69a2349d45bf4ced942623b446c88e124ba241a673ccc71755338e6738ced19c606d46884f5d8062419a7adc5d70bce17841508210958f2b1c10e4f279202160c47f449181d61242626c5d90bd6085261ac5dd1f1d096e2eb939683131a9412d8188947716342c48a3a959331345644bf997f2058461a43d187a20eea037c1db00dd311631f823e85070c44141847320d129fe62282ad1535284e2fc85f71425283650689eb086e27e2207d061081e29fa72cc0eb234d377e0068f5a98a747048248f2684830b4434d85eb04812b265648c4b01c2314a673cced19cd2dfe00792ae86630cc434d4a7d91b2092446a4a19810a2742141d2c71bbe055c16f8282925f3ddc5bf894a8b27286489c892e8483090472c458b8b1e164c2c58a7c9eb7004408a4f4f816a39126e1c5451b8528662c68a18989b03946264f4781be4e6c09c4ced837206c40db8f2119d93cd601b80a9214a1f4c124911a99cf3c846734f31a44e005a622cc4502fa3c9e2a3869a9e43069c87c8bfc99cf06cc0dd8ce68a97152c0f9c1f31295261e4c385831309) (ReplayFast.packedGroup 6 0x251c53690831472107c51a49479262420c551841f122524b63b18fdd11fa242419f8495120e139480d88c309624fa2193c32720351cb647e88fb067e1cb245ad00311ed1cb6996885d1186406c48344db89b61cca27bca27140613dc3968952913f1c743648f371d0d1d4e3ba875290e728c41ca8a6889df135c2774819860e00ca3f9c4351d164cb2399ce4d0e6622e47088d8d11691d8e0018902822728a448785ff02251d864898aa312611d4e4a6873b883e420a39ccf4920351cde6cd8752843718bc10d472d8c0e044a111c50f025a1d8c11192068e0747b4818818e8007190c8678002844f089c11985f28df336ac0c746a186fe0f041d7469994be39ba313c8ed11c22424480881911b1185e41483ae89df13bc77945ed8fa21f4c3de8ebf2072031a2f3c09d224916fe73c8bd88b7b146447e458b87b612ea2b2c0fd0975000e001864313a5156603a813a8a9f017455944478d322c82222ca230df110de0df8f86881b0f0c74844078bfa368a1ffc5f925b90fc627e93e487d306cc2ac432f835240ca196c0e5189d0c8e0e48e7485cf06a491b42d187d24e42167c4a719e50ab6296876085431b6422242258c4e089214cc3db15790a0e350872c84cf209c223424d8c42251a11dc6e3278905a630e8168833b17c474d41779316162a0b0cda70599000e254864320c605dc00187030e161c2436c8643033a1c9c21c937324fe109450c905b08e616f46d38873059e1af419782d1047607b430e923b0c8236647938c49184a2ab40b0419d880e05de00187090645000e3218003023e05dc21c8da7084905de19f800302ee1b6412687231fe505de3218425000604a4001864309520cfc2df82990f01013621c86d924ea13341f884cf009a17a439384ab0952163c21b8781016210344b1828307fe2df2001c4a90c86418c32184250b7a0fd419681770956424c36c84a90c86118450c842d20b62f8c2f6908726e649fc23984771592099c0ec86b50dfe0d7c0f6861d1e7a4a748b580150422179c0ed857906f20b9c0ce80030aca153a133d373210e1b6438786bd04ce0a841af85a9166e3ed2150c6bd159204b4087810b26e6421c5f183f508c207b41ab82ad193a41249f683790542153e674854f1522344a156cf3d0c3a1af484384390e4e36641cc8963055917b61968407867e0932196c1770647190c39c41778952190c831864302ee288c51f842482ef190c212864302ee1e0419f8299a6a2093647e890711f610d439b41778956190c21b858f0e760d6c1ae83550ed210942559093025a1b6439180b109521ba4321846102ee10e493f86bd07d6416c239847719f210447a986171c66190c82d8a19212617b41608ac91ea6093453e8323080d09361608ac9049a0cb4203424d84322b241fa8299195209322f6c36106f23614793817082ef1b6425486430bda377c5bf841123d6416c0bb476388de369c28747399e5e109230bcdc314fd18561ae90148bc7135c4cf42a38dfe1bd41518d088b7f1c8c07e84bb0db23f7c2deca23147d16be35a85af0e1d163e382924685431594150458b8bc628222b2c1390aca1f4c75f805917ce088460a4565827243bc3e881b70f52303c0c78c3e8a9f31ec4968c5a88873c8467144378e721bec3c2440d8e523eca203cac9195232bc6348c51194a32aa196c23b065a43ac16083239e8e101c63c81bb1cb10936126832301962fa40fa8c6686471f1440682fb17ea0c8c616429984760cb487582c10532101e09c8f470fae31f463f85bf18e9101626b8a02865b08ec7aa8f1f1c2e384c809801523d50c8e3df87c31d7e1ebc02b8249031d0ac601d8dc4854330dc5fd8dad19890a660db8e58849b252c5fc824d0b1e3c7211cc07500fa30ea11bc86f0a9d022651d808884630e3c04c8239046e101a109c8d511fe23b414c88e0840f039462e417191da2354470895111fd02268a38a3c802300440b880fd247d004680f897b0c8605c407e82d90022081c08e8f030112415425942078c8625ec80f817100223c0478186d501fa415493884b3202610741318abb0d6a2dca008c171203e25ec78080110bca3d8424a811d09a208c2008c17105b2407c4bd8f010bc2179436a8f6101fa1c9424a86430022029406081d9040e0f6c7d69013083a1be43878e470462044415084cc840f05c400880a501fa25ec80f8f610182076478085d70daa125432183db085200a41038c9d042615940b692770461084e96192b7176a3442103c0a501fa03040ec8f010bce175c39286d5023e084c7ab8f031f4e1c3c7148b7520e237c465c811114fa1eec1034011864605c416c901f12f63c042f086d501fa1c9432181310022404c7d683db083a409c15886ff1c8e3424151834d05da287a158cfe10c2a4a4c00983a080230c8c80f897b1e0217840b887250daa04c42eb8f610c8600441ef86ff1fd23424158902308510046191901f12f63c042f081710e4a1b5409885e509a2175c7ab85e71e06190c7f08ac71a124a4c25686b5002210a4014817b042229f43dd8d308647190c62c42a19402287a121c66b2275081e6978f5b180906460478ea282e305c40c8897b203e190c1918405081a018412f8efb044e090a044c4af1e06022412f82630412072c103419192f6407c0b8808b1ec2125432183d10646274420580612056)) (q (ReplayFast.packedGroup 6 0x241c1a188ec899f14745e444ab8e2a1c4435a90a2880b0f2c1e28d6a873743fc5258ac2871b198c881434f81be04e21a4c3671bad0cd61cd842486531b5c3f8427583b2427a127c08b1db9088e1ea83cf07190546111827502a21a042ec874513ee28244f484df049d0c5e502839513b109d60a886810bb21d14111898b164a2f1c28d824f8a122f4a111cc9b02a107e65ec8bcf0a3a2caa0a8c15111f9069629c872104d64a8c6cb4151834a054411186bb0a1a07e44fa8405062d07e628686bb21fe07e44f389eb09ae35cc24f89f1163a2a3c30c89ef161e27520fcc6bb0a1a09d42f190ff0e46093c30c828b069e125c32886630cba19a46948d770a9e07e4254840b03d2358c0be854b19ed07e60fc88d4862f125c6b9424f8d76143412785e304ea109487f87230c1a196424b904d267207e46b1894b072a250a127c6cb0bc609d418b872b03da23ac30d81df0d0a1a74359828b066a125c32183611ae633543a785a5119a198c1a488711a52206c37987f5049d07e660e81f703f234a47768cf684473dfc0d2421398e2333c2338cd2834b054487f81a505161864111821284eb09d430342138d76084c5108a1514062c3c4f2421391f21aec36582131196394c47d8eff11ed088e11188f885171d0c58e8782844706940a88723044639fc3c1868303b21d0c72085c3099e175c2ef8ddb021e042c06084a90269088e24b890902a2069458e85dd0d9613d410988cf110a481c0a88b1d0c32186c2fa85df0bae069487f8723021e144493a8d4b1ae60e8c6b184a904463074311864b07f23ac2109ce731205069647c82130a1a05445478e7f03b218343a187230d7612ac24b82c119aa35cc33186511a5201f41458c87034a32545bf9227022a029409a8c6123be11546b1428b85b20ca4097421382a22a3c73f81d921fe084c4e689f5131e289450a8721092e09ac21986c510820a2c4f2421391f213d424b82130a223352109c151151e39fc34184cf09ea125c10985111a95084e0a88213051714449dc4213892e13d410985111ae5084e08284f50d961c740a88a8f1cfe076487f851d0caa173c10988ff11c223dc145844d1081173e2e7836106ce499c46c465589c626ea2e7c51124ee173c6ac415191fa05443c085110bc7178c35245cf83ba0de41bb863904a6173c4d5415182a223f22e7d02b250505462e78f7f02a1193618488188c0f352465f851b1a9d1726341868b0e1905460a885c91a9232fc28d85111a9d17262e485c08a2f420c38641518b9e3dfc2e785c90a2209d40a8901684eb145c3034151a4ee178c3bf872704ea0b341f58f6502a21a2c8468c2b0612106620f84190065169e0178ff482a31c1c32686550b4e0adc2f981510e91196632886588cbf06d471b45c98b92197c2e4851103da190c5978d7319b203b4331865d1a5a35f40dc83cb1c711a9666e8d750a3635fa32fc511165e35fa267c511099d172628885cf0bc60b341f586110e4e49dc0ee85c88bc7178c32f45cf82ee1a943c086fb0f0227a42e746fb99ba35d428d85ce8cb31964356c08b1b611a960bb86910b9e14246b98cd90cc619746968d7d079606e407690ba8cd31ca40ef933e8cbf337c28e8d788a2f145c28c8cbc8c0f330428e8d4a8bc7145c28c8cd68b9f14246bf45c98ca217ca2d2c4d709c628ca2bcc099071e018451f44f789e2135c2bc44ab92121c744bb84ab0d821a9427b8999133e178c13586688af310d42e444f7827e0bd444689be895727244ff85cf134d011e04280468953022c4b443299bbe2dfc0558f3085470f141e48d5c853718d42d2857884ef09dc656807b17ed09de03e80791809096607e83d70975095e04c83c907822f02111ca0f072a277a026c277009a326c396417f8a0e485a026c8fd009a0d540bf404d8db205fc12b843916ee1d8c394804d09520d4484381110cbe096428392070bba17941118d0905461bec474425982fe044470542578ec605fc1a8834d04ae485c275890711aa181c6534257809a1d8c331817f0a1e095c492898b1afd095e1a8833f09ed05fe3b18fdd0ec6013425584a900ce05fc36c87630ede2e1c02684ab242e11bc254835f16be09541b9417f8ec63f743b1804d095612a40338763121201341af817f0b520cfc48386a911da231c473417f895212ac483817f04aa235446f88d882ff0cfc0bf425584aa095a0bfc98b13961ccc4df415f86be019e12c8eb6809b1b6419f892d0e4a0134033815f0c6e1dbc5c3921723564d0c19484eb08de11d437a86b3129a24ac089891e80cf013449684ab0db2057c31b876f2686019c48f876f0c6e46ac494875315422432033c92d02be485c275876f0c6e4d0c8d5804d09560cfc03386650b0205fc5308a650d5a420c20f8a2c82ff24ac39d811282bf01340018a06809b01341aa804d125a1c9436c833f0ec618dc3b78b87242e46ac9a1832909d611bc8cb86f50cca253430885ef0b8a3be4014817f0536248446b88e302be242a14dc1130ec1013602682779fba1d8a026c277125a141c90b8e270bca01349a14277925a12ac19f84950ec618dc3b7921709d6019c4a384e50e71019e90b8473123611bc31b876f23561b645c38725095617742ef860f0c223be41af838d03b22d7c23a8373053609dc13a870f216a005c8418067047d251e8d586650b02) (ReplayFast.packedGroup 6 0x298c4088f4f01ea20ac7f382d70132113c805424f8132326c2ec8121163a09162f788c68303150418b40d981320e3c2ec8547038e3eaa05ac697016a03642d585bb005a07240c092c5023e0ada0c0c0d90b5616ec0e488ad0d021a243888777016a17ac34b85d91bc2484c1228181058604d2122c0d90b5616ec0d3851501361284105892505a9036605a86890d02091408f8b6301b204744568c4d1dae1dec37d40d9848a03ec05a92c506023984250820b124a254486185430a8e43b45b1811f0a2a02641c785eb0a821764107811d17c603643838bb9149a24ba06cc245016a150c07d92c5060e1a242a086810e1a270c06c4245816a17842f5824f0ef60a5c04881cb04c60a9c953882b13c60912153c6e90a2a25e412787070ef60a5c5ef80b50d2a1ddc2948579054e04d4101809b0942082c12b87b30bd2133416a8a47094621343ea87bb02762c92153c6970a82151c0c081211ffa128415e8e6504161ecc1a1899e852f093c383877712f202641c780b50a2a15042a18547052e04d4909835f06120c041ab82a721da24bc5dc8e6101361284105825714990d7e2f585d9177e0b0a14bc24f0e0e14a43bb8979016a14543748099071e1a2434a868f0a82150c2a386810302026c250820b04ae1ecc14b81c718a6453c14290ed14ae1e548fa87b515ca02e457d4297816a04844d7424f8bd61a24340870d115a17641278135131e08444e185410a863cb42118e55016a484c326835e849f1a24340870d138615042a18f2d084622b42ec841b016a17ac1278121041e193489040b581320e3c34485e90bb21a0405a82970e2216ac2dd8eeb0eee0f74456802903920dd4094841108510dd62f586970bb2083c15b89b6852f02d428a8099071e17a434a85410bb2150c4bb87770a521c1c26a8297082204c41548e150942082c12b87b313321eec48b89190b0e2f5214bc9770ee21dec3bb80b516c617ac094829717be226c7a689b506e302f472242978bd61a5c094833b12122d8c2f085d90a86151c10789b7060202f48768371047e0a5c1ba85c1171526de2f586970676026480b897b972a113c5cc4977816a03ec34485410a861a0438689c3039e036638c8f2c816b145434485e90d2a1a0405a87110b5616ec3b88529034e242426a82d7241a249416a83f1007a2c9a05ac12d0a86151c05a830121da0c1c18486890bc217ac3408f25025e0d5c06c877b0ee21aec4bb823f1b9a405206cc08b138600ca05ac12d05ae40ac4bd86950d2e1ddc3bd852911a204bc4db80b51056002c34484890d021aec04585e10bd608fc4dd841701b126ee4bd812f067e1dc4045806306a2189a4dbc6950bd2135404c838f0a8e15143dd8811002d25ee34485410a861a0438689c31e5a106c72a897a924b249404c4999813625444cc49b59d0617ac34b833b0f7614245cc49af9cca267c4d3c697057a17ac2ec820f202d267e04c8f5917290b564bc8a4d127d090616a824092a7254c78981b1166525464f68950933302645268b23089e2c924c7c5410a8e44841ab874892ef25dc48449878132113c4bfc45515c925ee4688e830f7525de1ba829712ed25e68a0914a8c4f150c313497781322ea42298ade8e5f2c4458d8a950e5e2ca24b5ceeb20b616ea4b3c5330e1a258e756871092a73c4c5ab49519646038c578494d84c205424a3c60d216d250e0ec8dcf1d3e0ada496cb4516ce252a495d3eb120924a63938dec8ebb1ca4199875c85eb238448282f511cd24961e083c71775000e00180109243142c90c850e923f06bc52d490d8db2129c7e6490b8db2483c24748e987860f1c6b048e382aa4c9a24fc5771ea1081e24f80eb040d127e65b80e718ad0cb6196849e91bf19f4341848c91af318c4db8d7291a30264463cae708a62f1a35dc20911021aec7a1449f9a06127c0718c4a914f07d40b1415ba48a10dc0ad48a18b3a32e212dcf7904b5227e0e08e1684b7077c30d825b186a17ca446c61d157d21de08184b29033206475446cf8d9e25e211bc5f7046d21066208c811a6e34542648d0485e30bc41758a591be51d3e2c4874e8c5b14ec3168d9e8f071b2c3c146458c4a162432247838d9a1e0a203c581080d206e29c877e903321744688d9483ff17f412481d303fd1cf630687790e791fe629d889e8feb14e46df47a383b21e8a207c40f15011fc634f86ee8f47193438847838d8226ba3bfc72104d61ac45ee47638d824d723b0c6b50e191d4e2fc869f0b12431c3fc418984d606220cbc63d032e15fa0bac17512d50e1e1c38bb6859709a4165474fa75e21dc20347438d1a1c4239ccd4d190611946aa46938d26200239bc5891c791aae3558e5e8e671b4c13688a08e5b259c503472b86ce1cdc45343499b360d22389c1571bc5132603b8f8e893f0cb46818c54885f31cc0398c36816702cc26443e18b26283c1f08a1c861741bc6ed830b085d10b624b849e804f00bc013842c8df74a245ef86bb839a1c4a24fc49f14550d0e4f989bd068625fa1a3c8d5120e0d1c47045ab8d021a24389431b8b560c6a352c3d51ec507de1ea929681b303d418280d880db07dc3d1806c8cd3023c6e846598b423d4232ac60d0e85181e36d82748beb0f6472345df84e20ae22eecf392671175e11383788b9f0a2c3c0454f812219846d4454b8e021bdc34d450991c2))) (q (q (ReplayFast.packedGroup 6 0xf6c019809b0bb22c742f587090c9a0afc06c42038006023c1018207041225542d54209840619a4001420780061a24340870d1d4a1c42101c0030d121a04295896681b3071c73280d883e702641c786890d2a1a3c2a0868123de314a0a8c2b701b3083c0f940b5889e2f3a04dc00301360404026852f0ef9026e00181250639000e05a80d90136000c1ed838c81b302d4296809b80061a24340809b115a1c3a04dc003016a1a24340870902060a62001c0030d2e0364101809b057202641c7881106e1026e06c85410a8e082410380d901320e3c51f80b50bd61764001820f01361c140c0811d1d0614b458e8150840f03642a08547040e08262bc817c840f026c00185d9163a080c04c838f0d0202d438284430bd6083c103409b8006080c06c8099071e28fc04580b507b6176458e86890bd61a5c340870f2242083c4a9820701fa0474723833b1022405c3018b1b16de2c245a5809b1b3a2bd2103c0990a822b644c689851cca1a1c64d839316362b745cc898b0479080e06c8099071e28fc04580b507b6193405a870b01b202641c78a3f0006176458e85eb177e083c0c08203023a3a0c1038bbf02a1081e05a810301b202641c783db1482080c51f85eb0bb2000c5df820f1022180c04d8697023a0cec3858b470e122c742a185450a2a129c74a82571656293480b80df15e9080e05a870b0bb21c242f0866501b202641c78a3f07b6080c831415193160542101c0b50e16040c1ed8a41168e1c242a185450a2a129c74a8257165608f457641f3a02e2e820c0c5eb0bb2083c04c838f0a822e645b08bd5167e282c0f940d98006176458e80b501b21c2429687050dd202640c08203050a0b345928b6117aa2dec01e8a5307921242101c099071e1a042218e150136326c2f78b2517aa2bf41e491e48303000c2ec8b1d016a1c2404c86970a820ae4166913117322dec1478ae682bf2c942488b7a82a315044c18a09140a2f444a440d980061764340873f0301000e04c838f00060b0c05a80d9055a02d400180fd01b21a2434082988007036405a804d01320e3c3448681000628fc04888ad0412054438786630a5a299c132415187b621dc20d8880800702d402680d904061ba404c815f0e121c140a88dc114ce091464d85ef164a2cfc1038bd5007a197c32180030f0109167bc8fdd04c9054606c815f016a1c2402682030bd21a543b88525099a0544484415f82be17647ab85be82bf02d406c86890d0212bc2568dd3049e02d406c8245025a12bc25685d91eae1c2c10186970576484c0af424f816a192406c4245895a12bc34486811f91036606c8245016a01341544245849e091405a83db01b2013425980f705921dd41538e78859302d402680d907b612cc07b8dc1049e0a9c8bf42c3825228fa127c24f016a013406c82a987b64222127c0b507b6036402684b301ee093c153c099071e28fc09088111e9d093e06c85d91eae39e4122c5430a8a02d40268e9501322c945de803d07822f64384870516f62f540dd80eb1cf5036605a86890d020914296824f0e1e04a45b180d8849f02d429685d91eae091408f8e830a2a150c2a2804d1d2a02641c785e90e16093c09484110f75093e04c8b2516f62ef45b083c11675091605a852d01322f6422a8aec847b00f481242118bd21a540e5c4cd0f75060664d87bb17b10136253804c82a31a5c15d80990a8244c41f88ae881b317ac2ec821101320e3c2a0892c816b02d406c896b0b5503662a1854701b203ec5b181cb023e4b1418090ed023a398404d84a112a2082c492815103022ee473d415181b203ec0e592c5060239842508543023e02d434486951baa326c5da8eb902a1072e0e5813101b22d8c0e58099071e0aa411e87070bd217642088e83016a385407d80c10126128410582410bde3f742124241924a254404d8bc7167e2f5457e8bbd1fde1f0c8bc423d81b23854250820b124a254404d8099071e17a42ec81cb08223a0c05a81f91eae17bc5e38b250fee2c020e5c0d916c602d404c838f0a8204a41208707048a072c11e8b111eee3da44a5423d8a86151c06c81290bd61a5c19d8241016a176458e8707048a0a9c18090ed16c62ee4127823d052e23bc04c838f1fda00f44a88e7a854f093c2ec8b1d202d093e4bd8098848b17ac0948b630bb2083c33182a68483036404580fb0d121a047f3870c847b27044a483451411072e0e586632511060662680990a821cba06cc93f048a090405a8181026a02d412082450e0e08f406c8579049d08f605a8245047a072c3318f43054f15e4212423d816a09041228181133e39942ec8b1d134d06062f085eb0bb20cfc09082a71ef23f743b48bdf209a2c7c64d818105861284953882b047a189a161c6910a1a133c5e9418181320e3c2f485d908220602153c12101320e3c2f485d9082239e4468429797aa14745e54245848202d412281f9048202d409a85410d121a0438688ad0bb23d5c2a3824f133e0a5c2bc8748852f17ac34b85d9057a083c73289a4848b17647ab8099071e17a4090841119360912120c241127e0264468851d12fd090605a88d1025e04b414b85d91caa1dd43408f7b209a02641c786890bc217ac35d82c90e5a09044088f4f10564de2120c6890bc21a542f5868f0d020c2c30a8303048208fa14bc08b1d0602641c785430bde) (ReplayFast.packedGroup 6 0x14243dd884087e7195c33085a1034611d410785db1dc6132c838890a808301041f94113867e13ac08989068af316c42d08565859e3b6471644158ade13ac2b285b10b4216046c7844b094e106c3bd81a308463f7440f85790b06242c1d38ed908ea074420a8a7314ee29bc31586050fe910561f1862f082a20dc41c88790baa22945344583874a24f49b045798b661c64078877b0aca106c6c785b1074a129c9b0456f8b6216cc253877b1d9214d22b2cfdd08361eea2a5c76d1351151e00e813a815b02b47614545894e0042265d381099604ba1b8c25303b61c9416b8ec50c6e0dc462281a1002a0034471806107e5150e1ed8fa0853b2a6c35a856321ee4c2c14e90088a8318dc86f430f9e520c3c6c945378b9e170a296c35d151d149636c831e8a37188439b42038d86080a286c8bd031d13562048403048905860b08176847b08f447d44a9895223ea1c9c6db03b20e4c702436991b2239c48088f906d224221f8c3f1123912862509216899f0b5c0248eaa86cf0d9c4b244ad869a2e02254c901030e23e42b78803262910f621e83cf124e3a0476944a189d62942086c1090219124613486931c7d12362c18e3e830f2404473818711b1000e001892888fb000c3ae4475800641ca231c0030a95111e00185d68887000c64f442f8006181a216c003200d103e00186ac84eb000c13a42278006089a1f0c00309510e4e00191a8871b000c8084375800625a21b8c0031c5d08be001822e86bf000c6d8435780063422100c0030401011e00180468333000c0cc434580062de21a1c00315a50cc600185a8863f000c35e431d80062eb218bc0031bd10c4e00192268617000c9a642ef80062f3216bc00324c50b560018e3a8083000c02042c9800645ea058c00301610a76001829c855f000c15742c38006478a15fc00323f10aee001865a815b000c05642b380062d7a154c0030de90a9e00182b2852f000c17740a78006029a147c00308f90996001847484af000c6fb424f8006332a122c0030be50906001869a847b395c47b421189fa20620b6c1d902da2682105c6672785082643591f2840f000c3928330840714ec2c4818883f30b8c9f0837883ef20ec48241f38d0a1d0a0e5c0030e022bfa0d2c6af0349060626b87f282fb013c217415f8d16111a06cc777121902f620181f6816b135c5b8409981da2c02036c683159900f60db9116800700f40368101016a000a036c06d130e326c03680b5007a02641c787a680db02d405e806c8007000c2c540bd80063e2c01e406d816a00f42ec8681017a2f544688125022e048c3a28b0d17b203643218ba715522e645b0831300d905460799092817b00f44688125022e048c5868aa91732000c2a185410b6a190c45689cf16c2069c036c07b00d9022630b878a807b02d4001808907b615940a88099071e20442bc808907b628fc01e80b50006176434080bd1f2212ec2c0810301ee33f47a7921302421d1480b81f2817b000c04c8f91017a11545754151811202d400191930b8900f6592803d011202d4001826123263e44230815107b600ca0a8c099017a2f541e485430a8e036c07e810301ee2b9c5bd8afd012a06ec78482c1058e06845a840bd80063caa044c0b501320e3c2ec8681040623f40448a3f017a139426b898722163a0c0a881290e89054600185410a8629d4531858514d902f604c838f011215040c08547178e0b5c2298ae70af220447228603012602f40be8240811302d410188fd0112138c04c85410a86135c0af8c9b02a1057e0018c9b0b49022605a80030a82080c47e80990d121a542ec8bc705ae02240af849708a64fac1ca8ae714aa081c247415f816a000c2a088fd164a2f1c28d809927d60e545418a51193629aa044c0b50006150c2a088fd164a2f1c16b80ed007a07e404c83c90d121a540e58089085a198c22993eb091e2d84573865f0372385459f828516c6057a101c181016a2ca414b88fc830302d4001853703f223f205ac00301320e3c2a085d90a861a0405a87451caa1cf42da85290a5a0604101898704120b0c0e54209930e026422783f902522a9a0c0c6890d2a1764468818104161234103d04d1c2902d605a82070422106c10442118a86151449382110a5a148c344800301320e3c34a845515da03f491f84931022180a108c52d07b6026410883f91ab62aba108c003039637aa104c5230421081e05a852d17b1072e001899082a321cc2c28a2e816b17a434a80b502a2081c294841b0395081e05a81510ee624242f486950a5213345e9920d07e1054605a852902a20c7404c838f0bd215042ec8545040e4ad42bc8811023a04a472280bd136d081e2f48695099a000c2a185410b6a080c00185410a86103c52184e91d79080e04c844f179506065e980030a8615042da8bd5178e1a2434a8489177a118c4ad41518006150c2a085b517aa000c2a0854307c102d604c80b517b10366001878481370d1418f40038006023c101852f02a2026c33189d08137080c001808f07b614bc04c838f0bd2026c091915a8137080c0a8870501360364001852f0bb22c740c041f3840e02620c0c6970572399404c85eb0bb207cc1078181202e081e22a8adc82a3026c73280d90006080c080808f07b600cc2ec8b1d0d1217ac34b868105321c3c0e4815081b3000c1018101011e)) (q (ReplayFast.packedGroup 6 0x2f42688914805b34c4658802d0a4601146958d1f046607ec1274045805a34c4291844f1a5500b665880df1a62145469985350236043461e8085005a347c22a8c5b01fa047408f8971180e069c03c83b907f229343e983c907823afc69a8d251f7a4674335402d844a1454016813d0d32316a016c10d187a011406f8d3101fa04744b88c07034e01e41dc87d7032634942348a5b0bda00b469a41938ae648a4878859f0325043606f8d3100ea04343e98ebf04fe301c01b91ed232a0fd42098d1f236e349213fcd3101be04343e887bd023a316c5228e7d08d2488c692411b991e02746588d310a4634cc25f811b180e0ee401c8d18823734c464785231a6612fc658827f0236438420d892300220fc208dccb1191e34c42918d3304fe022c06f811b00c6003c01a919f115e349208dc5151962323c1ed85231a66356c13f808b02360a3457b8d2523ce3d2c07e8e7c851b32c45b58075009230f208dc6110a4634cc6478cb10a2a046c1e8902b1a4a30f403a8af684ff1454230833d0bcd098e69884611a56113c68f826318f609fc69985350916045c9118c8f180e0a0625f803911e509fe1198d2a84c72dac05180f11c2a076413188ef04e20afa131ce150ffe076407880a316d614d408b8f83024604941ea8e0704e2345c85682751f5e17042048db882e70e840b987ac8493113c68f42338a0211842958cb11a6209246038233049f114462d42498a5632c407685151a6201e4124813b191e1f4c9198ebf187a47b41fa85dd0fcd08ce28a8b6b023a40ac6478c3d00ea46c41198c7a83f70f5469881fb180e102c08e8f4b1a4a119c4ea84e909ba3d8c94b933909a63ce452441fb9a6214740768b6916ca013c03c82490276323c3e887d30faa48cc08f87bd1d7e213461e8d17006e24dc8f681fb00a618cc0e983f507ee07b43358f4b0646349469a840d22f21bac351809f0142222a124cd3101da147403c813b089e347c3e887bd08a2316c1248c7b013a46c48bc84611d9509265b5823391de028c07882d908fe121c13a80c0844b11842348eca82fb0a1470a416b80f201d4603902b1879054e13a8e14829b1474698414596d603b407580df01ca34ac6898c7b18b623bc05182d905ba0b4c33f84710481012689f804905ae4052086c5190ab100b61fa81cd039e344c0e48ce9038633fc018802d1a3e0fe4603810d028a1f6c5464145a02a07b40a6814520fe316a016c3f50059051680a812903da345c1468ffe805b00b40148031074a0c6c014839e821b145490e4059839a221a00dc3511efe04340ef907b0c3a0034112819d049e001c00d8e6900c2077c1a8872909aa04d47838e9d0cc6170c0bb936080af23fc483831911f5006e1a8907b001a39a43948e8503be226c0a7816b02a601841fa819d03da045c06080fb22da4a4c01780db2206441433185c30e2a1afc47e85e30a1e4074910828f00360bd460482a11819006e38a801b154a331c0be8baa803701e402c8ebf05ea05dc69e8d0105462012003c10d001a077c1a8907b033a1874112824f1cd23a1413f889b029e05ac0a58015038a3dfc03083f503da14540a28f6b1c2a030407d916d252600bc06d841b000e4b5c2dc86e90652159c2308233003601e470680588037006c65b8cb3089e32d200dc01b00ae30bc6378ca323da0b1c0d693070f49015e2518023003a0f1c02c8ca118da1e9416393068037214442587e91d7e016402b801b185223c461342338dd2036c28a82331fd60864131828104923024150c44f18150a06600844f17fd09260d685910491098e5f48bf10cea2fd2124cbed17d62f8403a930e84672fbc60186751819001e0178007076a3e742ed400781b614540f68feb04320dbc003852909160fc4119824900b23afc3e98143154a339a124c07900e630ca119cc17183a113c61040078a2a07b429a851308c2001c6118c19089e307a003c17d00b21e841198d0b1ada001c6bd423382fa016475f87d30f4a213447484a302763c520a2c35103be226c73481c5028a3732112c351021a09fc734823306a2077c124889a833b0a040848f28821b01841a881df204204340ce8e31113639a40e2861d0e52089499d82271e361a1419a410d86a2067471881df113639a40e280611b9a0514809813107320432124c1c5044b194c0488262843b074c124822483e7325c2948c9883c336346ca41cba1d64b7a089ce89042103362e98946817713a4731406f91f6242425089fc808301bc29584a70ef6010438a806f01fe1b642108423060a37cc763843c80df01bc28084eb13fa363c05d88fb1122216c41984e1072a23fa05dc0410542241a037c4a70ef614d2020c5a10b621594020841b13ae3f7403780411b1e106c4878f3f122501be020844b08362792020cfdd0b6616c47648579082a0f946c7844b0db2129c20d877b034615bc21180330f46198432781130082072c70a80cd019e07cc0978edf27023bf4919926d1c1e4f82020c64f0cae19842d985b1006613ac2d08581034601041af8edf026237fc05d810524660c4c48581150f760e9c1db8ed9098a005423a831710b61964199890910f6087445288da8083193c32b86610b6616c401986d9034601bc0ef825727161c5c020406f8cc216c436c87a30b6616841f981e103ba01bc6688ee5091e0edc00993811bfe) (ReplayFast.packedGroup 6 0xd7445b933706d60c3c08c894d23b6237a0b0c2b10ed60d7430d872306f2076c129820f0092058414b4149920608fc3b5852d0a2a0d744d5835d0c36292c47592590cfa1a140a482eb05da0de47078eba8293052415142b18ed614b41ae92d900c248f499d801b0cfa1a141bc82eb029226c4151c6fd02690a6e29685151f2225cc28a80fd005e14b47c5919306ba04d40308426851f23dc47f860111f508fe481828f14960d741298639131241444d581db205608fc92c8e0e852f454c7bd428f851e1d1c1bd9209120614b47c2428f9206494c48442738dce09d20f5d05703d5086e38e821a84cb0d7430d853684bb1da47eb41eb80c20d7482d839a83d31dac454416d92361b5c2d081d9138e1c3c2398a671b820c248f3413d89b20f941fe41099d8a18441b9910d0b6616841b840079a7e001a053c6312555012e1a0872a802f012c3b980170eb21d545da90d30a160d344d6401780961dcc3b78541021204f400b908b014e07a40b68ed283d33e447f2416d8096150408481d91f76187c31b87730ece05b43b5819780ae23f2053c63702121d9c7dd87250a82012c3b780170ee6422c5da876b04e607640538389076a15fc14d8895069a40320b6cab105dd029e5438dd1014e05b4199832b026105b65da81d9032e02c479240a7852e2ac42548906802f042431b876700961dcc3b5872502da23f45da81d9095a029c0cb8ab1002e0e1432e939500ad065e30782ef0716091200bc27303b207ac0f4832b002e029c15c416d827a04247dd8637176a1504025876f04e6076430787251dce10ec12283ed02da187c2d183a102d20d344a1865d16a905b6256816d1da60f3c245416d81fa150a09ec1090c6e1d9c5da854111de02bc8fb84ac8213012c3b9876b0cba1d5c345813d0be207ac2668f97021223f45428056827b012c3ab8e08817f308c3818c4680970d3413981d90c6e1c94997804b027a42bc36f826502d2097405f873b0e1902fe151804b8c6e3f6c13981d90c1e1c9420d866507ba107c15f804b215e1b7c77383451f5e0a3c122829709aa10ec1898e4b186a05b405f8943056e15fc6fd40bf839e3e2449e8134809718dc20d860f0cca0f7420f82bf032e1e445c38e970672215c345905f017e4634168804b1241065e31b841b0c1e19941ee841f057e09cc7ed81d90e4a0ac4120875b032e02fc0e78f890bc623f205fc27305720adc0e480bf0831065e0cb84b905710ac620d868b056239c215fc27303b21c9436a9217176a1e8c13282b19ca2142a09ec2a308361b5490b8bb51ca204f2151c63704e64cbc7ed816904ba4a7c15b81c508310a863128752853f18dc122428d81be03b4644427f9a0e0b1c69c402d81c200b2131c3551531093e302900512b109260988a5d026908ee7ba82e30afa0f7c7ea924303923922119c76d1c8107ee95d8f80816b20f443880b483cf076474f824083373bc444741979eba470a0bbc6b1262d05ae1bc872707d61874223921482c3184412993e1029e083a0a6cb310481051636e8197108e0dca09ec50b242d04a679e83d500c2416c8818b531119047e278885b119e19c4261410d8a523d9206bc33f26761702056c0ad08f63e32031c6e71d1a066c6c2863d2136079c1d9823b25c203447f1405d81563e0a026c55b1bb2110a022c0a301ae490409e402d835a0b1c7844027804e316c02680451a55009e0168027196203e4849404d804e32c4080802d2125009e0a68d2b07b634c40fd85191a662dac0168047187a018c62d805d180e00dc0268c8f231631ec03c8b6916ca043402a87030f4a1edc3e0844d01724524522845709ca09a436984610cf612cc28582611c4a009c08883631fba23d2086cd3100ba301c0a68d2b005a0fd41fc82cd1a3e3ce477c406380ba301c01b8079028a018c3cf805480c70134647811f1a620174603814d1a5600b41fa83f91a3e09643a082cc80bb0134647811d021901360b58105029a34ac0a28137005a2dac698805d180e04b4098822518f602740318d1f04b2013455a4063807246541fc87a123d21f2426b810680bb0534695802d00ba3ce42e187ff02c23be473e812925261d04005919300c505867208129021b043473e405da05630f401d8d31020a05346958145005a05dc1668161097a421402e8441087e468400b8c7b029602746c582b10f9e467c69283ab0011089607e82d911de028c70a8e0708e209d20a6c02d029a23f20fdc02d11f9064e3e387bd10a61f442a3817882a741ac2f3411b858e037c807410d9c9e00b60168c7b021a054c69580e918b6028c0778d1301da32c408d80db018241c409181250ffe0a7c10691f71a2e0cdc2e04153821a14bc0a28cb08237054c08d8cb082a70514086413d88e20aba08dc10d022e316c074811a821b00b463d810d1a5604f4647918b1a6648cc61e80ab2086104c692413d9a62043469585231a6612fc082813d196200b463d851516d6054c61e803b0ab2104c3e88d250f92410c049810682a703dc042902b00d6002c8d08ec31c0e04b42388152827b043408dc52f1a5504360228c5b092a098c0168c7b008a0b6462d40c387ba391a022c4511a6100b6016852f1a5634c4124852f1a5634c41278045070214bc13191c4808b14bc6958d3108a2316c08b852b1a6614bc6958d310186122c2328c8f097e)))) (q (q (q (ReplayFast.packedGroup 6 0xc3458380970f1200d401d803915822a74040806923422e5c009827d08aa2e341eb92c3096e01fc1188ad0808b006456d80451632021c07483d71cce14c45cf408785b62db417282e100322b6c1608a8b08e2090404380e981b62e32043c47101ee2a2c1eb8087173a0aa42ab92471e82106c77c40e7837e3a4a043c0f7003e021c4168071101a00cc1f481bd1669021e23c8b910012007c1e291e0808b006416d85df16da2b6c07b82c1015a039c5c683d7010e266c3e887d5105220241f48b35003e0112043c0f7010e12da073c01901cb2b6c06dc455172d02b603e8b59037e2eca043c6e91cb101169f78b9c80432a2c0d681bb03662d245ce8b3505c20b940a6401f8a7a14ec230847917220f141d7401995160892004c53f0a76007c0048b1901ca03ac06f8adb16da2bcc00c82c105b638545a49035015500660048b1901be2bcc0728adb01d62db40768b9301b62a2c02240098012006402e8af301ba045c56d4019801200645b680e701c22b6c4778af280332c1c00c8adb01ba2bcc0748b9300122a2c01081d901590086583801915b6037457980e91726025c00f80db0a7e14f409e8a9d010e008443e87e10f0e00ec560811f02522d22010c00923922e74010801f0a7614e4077413d80122c1c00c8adb01d22e4c8e48b9d012e008400f853f0a7a14ec29c80390f1221fc077c2170b2d00660048019151614fc29e8123172e2a7401c88ef15e6038c04e8b930f0e1e848ca8b8d0a5e2b52055c53f0a7204f2004c019003e14fc29d82c100122e4c07480e301de2b6c5798b6d022e028c16d82dd160e2d240c687e31d7e02aa09ec285055604f2055ca8b02462e5c54e803900aa46541fa8b8d0d4a0aba004c0ab15e6037456d80190a7e14f408b8123172e2c1c54e809d00721e1c00487a10f9e015426e81068293048c54e413d82ca2cd2055c2c1003e14fc29e853b02922b0409e80930156028c5838adb0076039c3c48b6d0fc60b6c0c68b48827b0b04010801f01b62a2c29f853d0a7643548218e0708c211c45c88275075e20b43f4818d02790526010801f01b62a2c29e853b0102475486a90431c0e11842388b9104ea0ebc41687e9025204f65a482db16da38540738ada825314fc29d818b031a0864160806900163b0a08fc08103820b6c83e8df523ce3fe4876889f216503562c087ee81a32304467820b1ce503362fd8ecd13b9029e38f8a9e811b188c1f284dd027a047a030c6b306aa48f202fc439271e079a017c7a3005e145a02dc69f093613cc27340498daa1dc415a40318692029a014c61b209a00a4321835d0092006c018825d01a2017c36e863b24b248241b7805b1c92383c31492c680bf00c4068835d04ba012400d88b70052190c391925924120dbc0a4805ba0aa4192018c0290092006c321835d0c360334018927124d500c61ae861b0052190c02d8049116e006c066808d00be23ac1a98061002a454c018842880b7012400d80290c86023402f835d0c362c7402d8a590851016e92c8049003600a4321819d03be0334046805f00b60d7430d8b1d241223ac33e86851dfa056c7248e0f06c21a0c48482ed01aa04a487a823a8253190c09481671c0612220b3c62309d61214960923b119e160486240d5914603520adcfeb02b638ac21b888921d20bb494880d4811b033402481df033a00a4321835d0c361c8c12d821520aa3fac0e280c10066023409a41298bf617dc4ed40cd8092033430d92590252059c294934482cf01241a9920906ba23ac1b58a990036067445b80290c361c8c94283871d32089c0a4c25b009e059a094c049019a48241b0835d153200a492c8909003622dc47b83f12582233c4428129009e40ac0a48e491c1e37940b3c593051d052612383ee8253012400d890911ee03341ae8a990052188c904836106d61e0c71a88cf110a17ec1ae872304b6091c32540cd819a00a2030c641176e095a024c06100922422030c06106ba00a412e80d124b223ac0b3817b0d3a189409489f92182275c11b9333029104a61ae80d10052190c09488f682f7034492c88fd005222cc47f41678c8627fc094842480c30d7492c825d01a223f40148643097a059c0bd806113c105ee5518a1082cf03440b0cdb711f901860308149242a4cc482d817b1bbe04c45d38132829300a432181ea821b0d8416540d18eda170a024c35d0c362c7402440cd8c860992024c9051ef61ae447f80490052188c2fb858d019a21bc4be40cd8b863dec34180290c861d1c132810d11ed01260148049019a26fc13580d113ae4b5492c89f881a31b0401486e90e3a0d7488090c113f248bc13385f706ce225c3238247242903364c0804991c200a492c84fd050e23fa014c02912060d743a688fc8053240c014835d0ca21952014c23f120614b428a835d0c361c8c01480cd0dce034406781510caa292c475925924a6198c2a18e150d061a140b0806100be01240a481dd041e059c0a7831500660ba41e781f9116e2b3a0a4c427006205ec0a4416186ba04d20a4c20d041e414402f805b03ba3a840198ee50445046653c8908819b00a4481852d0a2a0d7408c80cd02a2253208cd2530a2100a6481835d0caa08fc4818515056204640188029084d0466481823f053614540a48f7b00be0ac4296867d0d0a076408c81610b4e0bc208cc76b0a5a) (ReplayFast.packedGroup 6 0x3e408b85f5160e2d2404e803925de0cba044c021003e2e3400c8af300122a2c03c808914f62e4416082c7019e2d22057c021003e2e341ea800901f63a9449e8dc9163201c45ac808902762e4405787d281cb14ac02340cb81160f5407e8bb1006501169018b068043007c5c6801900422bca012c53d0a76119c1d7402188c2119c010401f803e0112011d17920d603d200fc0e501fa008c5ce83c901962c6400f8b6d001214ec29c8eb316b206e403e8025110603a62cb86e901d1007e0658b190a7a14e400f8023173a0f241cb83f502022d641568b9e81df12cc36c84ba819714e429e801f00462e741e48397024603ba011c0fd003e14f429c83df00460e5c1fa8dc916b203dc5b681011632023c29780cb24490406004807d1c3e138c5cb40f78a7a14e400f8023072e03f47f3808b01df2e5c1fc8a9c81d3150c5cf40cba10612ea011c0fd0a7e14e4011801d07822e446e48b5901022c64074808f0fc646743ed8b3502c607d40a440ad960e48cc560408187be00240408ac1010a036c3f087d102822e7c28a8954810303f46e48b5907be00645798081127a391c5b684c91691020629f853b01162a740408b49043e14340c5408181162a7400c8af3001215dc83683d1002a11848e3849f0582086437c80ca803f209441088230fd21ea43e980811632007c1df8023003a0f1c1e483c117262e745c880ad16b2266c56d80db010a022c5608a9d031e086410f8b4920da005424f40db80322bcc29f853b01fa24f47238b6d11e22d22056c01f07922e741e38b931b9203f4072401f81022c6441087bd00322bcc00f8b9301b62b6c07e80f700fa02b40778b5916922c1c759811b16d903de06d8adb103a007c5c98009004a069c07b8b59036e06e40d88b6d173a2cd438582ab1c3903de004881d004a069c00f8b9301b62b6c07e8bb2806b06dc0dc803481eb119c35040ef80f2047454e4081904202045c9845300b22b6a040c101104a1fa407488211052218400c8af30a7614e404783db0a5e00cc25d8e67034e1ba423085970d422e745c88ea51c8e0202074c01915e614ec1e383c907822e4c5ce8b910202023c0618ea50103467402ecb4916da0cbc59a405980322bcc29f853d0246045c54e8b07007202743c340198032016402e80e880ff01fc5c9405d803202045c980ef1632017476188ef0026477c09940ef81022e4c00c813722c63b0c477801323be04aa044c53d0a760f0c04440cf870215c42a991c70aee05542ed8244810300644778080810f1bb41e5820900c9020656d807f88a22e5a02cc8ef15b500867a58b90803300845a4805901ea00640d781ab173a37245ac401980b200640e382c10a7e14ec0108b49031a1f843e8808115b601fc5c683d51d6a28dc58c808b133a2a7200cc2c10a7e14ec0108b49031a1f8c3ed807f171a016407a8019172614e459a82e7010e0f2c5ce8dc9039e2d6476781f5153902be3ed8ebf0a72488c8db8a9d07ea2b8a043c2c10a7e14ec0108b49031a1f8c3ed8539166a0b9c02c82d301020af43f588830fd201fc5c680f500121e5c0388a4f173a165c2ca86e904964c745ac408180b200845a482c10a7e14ec29c80a31c2a41c41428b35035240da02cc0191726016456d808108a62e32040cb6d00422d240d682c10a7e14ec0c687e30fb6016456d8081166a177c00c8b930fd6220c0328b9d07b2156c91880150741020629f85390522059202cc01917262db4160853f0a7600845a481ad031a1fac4418065173a1f843e887e31d7e03c403f8b8d07b22e5c02c8b19022e048c5838a9d1d6a07340e48b59077a2cd202cc0090a3a2a240a18b5900e20162026c3d90f5a01340e4855b0db64732032c53b0a721bb40dd83cb0b2d008616d8b6d00322e4c16080090a7614e40108b9d0dda06ec1e585971106203c17d402185b62db417282e105822a2c29f8539004202bc17282e115161a0c03280f7010e2d6401081c305b62db400c8b93078600241ee8eb5163201f40408b8d256e0e1481f83f508162cd48008a9c80cb021c5ac802103860b6c5b6801917260b04004853d0a7611842408b9107860ebc4168829101a37bc1428e1515b6019458c83dd1d69021e04380cf1b91021e01082db16da0b9417082c1151614fc29c8087015f090413a8b311c2a2cd456d829102ca1f6c40383e8810f0b941708a8b0d0602bc077808701ef2e441e98b3881df070c1ee8eb5163201e403a8a9d158208b489f408780322e4c1e1802105b62db40048a8b0a7e14e40408b8d045e1eb459a8e1515b61e541488f0e810300645c983c30582002429e853b22ae0094405882f075e126422982f902fa2b6a010c2db16da2a2c01081b3036e02bc59a8b59045e2e3403fc019008b2e4c00fc44f172d006654580f70032007c0228b4905b62db42ef8021037606cc0db8683015e11c45ce8b3516b20f7c7238e0f21d6053c11784b704a215544508e5a808b007c54581ad035206bc0228b6d166a2e74373847108f20b4c18e83df033101160d681af006b2db48df8b9c803f00d400f80191db500d600f801908ee11e45cd8b9108262b0481592330255007e160853f0a7601145a4818d0fd620bc545803508ee11e400f8b9b17222e741ef84130a5e01a60238ac0806b0b0429f853b008a2d240c687e300322b6c07b8a8b0a7a)) (q (ReplayFast.packedGroup 6 0x49d41428015088a12dc69c804705f900561fa91b71a8e3be46e58549258600543e987db0faa016424984a70dc6007403f905902ca355c8e58cf080ff0b040d381850342341a03dc53500b21ce46a68cc31aaa016464180df03262b142f38001192204746a98c13077201e43e985ed01323afc1fa83f90796007c0298d451aae461c2a7866a80e301c46a2405d9f263f1c70a405980b201ec03f805d0a69016602c808100ba355423c8d470826310c81592330265020603f807b00ba14d402c807b1db501fe03d8cc300ba355401f88fc80b32e9416c805d1aaa01fc62184131a8e120402c407f80f640ac919813080f705446a98f071a9a114462f807b1aa63c1c6a68ba5089e35141ea8f6300b101ee7838d4d1aa6114462f80f3174a373420b8e15089e01644778d45070a0bfc0b940758246304a038c4551aa5016616c805911dd01a60d381bb00660f746ab405da312017416c806880cb019462f40479a7206cc0238cf080bb017423b806998be3534032c4511aa5013603c8075009a304a02ec0f1014611fc5d280d300b309cc70a40559886330c69c8037009e009c0db80eb00fa04e485587d30faa086410f8ebf1012341c02981ed0cd643ac44a828505820bda026d02b188500fe28c8d52807b02dc69c80eb174a0a14760803d1a820b143de87d1069e02a4038807d00ea304c68b8c43040a00fc11a822906e900f610c80eb007a341c16381ad0fca1f541a7807d00ea345c0418c42807b0864875822b03da00f401340479a722e940d681b70376341c68b80af1aad01167a58d46805b03840d9815d0a4e045c0918c9118260274021802d0f2a341c75f80e70485010e5d28073008e310a01ac63905921992012c4611aaa045c6488123013a354c7058741182612fc2f78039020e1f341fa904e8043113c6a9401f87860f1c6a383811a89007626e84e914e100660e28e92801f0f6c2978e668013007456d807f003a0024007813480130024560801f171a0f54545852f008d002629e853f00322bcc00e8adb012a003c54e80370f121efc3d5878700422e440048a452292063c23083a90582086456b81831692225459a803503662d647598b6c8043003c54e801915e6007456d8095003e2e3429f853d0702467c2308021158200dc5e14021804a007c5c68381001e2a748c78b9b233e11845cb91b707ea0082012c00f153a007c5c68a8b00f201ec03991b716322d6456084030322456415d4021803a2b6c00c8af3001229142f687bf07723afc58c91b30089003e00e8adb00322bcc007882f0f8e291400f8b8d08160f549118b9100322bcc2348b9b0a464442007c01f171a488c5c891df001e00845ce83c500322bcc29e853b075e11a45cd85231c9d008600f8b8d23e207b4045801d15b600645798043166a00843ee87b901720a445b681031fcd008600e8adb0a7e14e4173907f169237d45b6401d803e2e341ea853f0a72008407e8025003a2a74205808b0196477c1d28033166a004c8c1929303da3e7c0b187d901b5007600f8b8d004203f41ea801915e6002429c8065003a2d6475980911b922ecc63581c500ba2db45ce8b49166a1f8c3f483c5058e1f6c3e28b9122c23d2c14284610182024c064401d80ca007400f8b8d00420064579804d173a0f145c88381236e2e5c8c783f5173601543d08ebf00b21f4c1dc8b1880ab01548f6803901590136012802101fa007c5c683d50a7e14e402687b100d200cc06d81c90fc62cd43ed88a6809b019400e8025003e2e3401083d500322bcc3f480db011e2c6402687d1069d01a60108065003a00940478b1901022e440428ac1003e2e3407e83d51516063c20982190442087c5cd8b891692148c55a825901de163c23782a90dfe0b7c389404d803e2e341ea802500421fa406d8085158200dc3ef8a8b0a7e14f43d48787031e024c10c821f25262d24055804d12bd01960128021003e2e341ea80090a7a14ec03288290fc201745ac807b0f2e21840348b9d01b6023c0428b19158202045c88413075e2e6c2308523156901a6012802101fa14ec29c80e880bb008407e801f171a0f5400c8af30a763acc0488bb318d6071402e4065804a008400f8b8d001214ec29c887d0f1601e403d8b1916b214bc59e8259173a1ba42cb4025803e2e3401080fd034e2ecc5ac81b7037206c45b68b9d166a156c57040219726008454e8065172d0086010801f171a00645799223024604745c88b19160e0f0c0a9802480cb007c5c6804f00d22cd403281c7011101960278069166a033c00f8b8d00322bcc545853f0a762db40528065173a40fc2ad8015070a0e0415293cf16b62e44120804d078600942ba882d16921fa447840658042002404380650a3a21f402c8b18814b007c5c6853f0a7a004c04980a5207e2c1c5ce80390f1a0192067c01f171a2a2c0d3808916da06ec0db81ad173a2d645a480afa07e004c117408981f641c405291bb026101a600f8b8d07aa01a40d881b316b22db404893c080d3007c5c683d500322bcc0048a8b0a7e14f404485150a3a2c6408b8b07013a00e43c3849d15ae01a2044c02100322bcc0048089173a0f2c0438b6d015e1f5c4278179173e14cc2948b1907722e6a057c01f171a0f54004879b12ba01c49e08b588113007c5c6801915e614fc29e853b015e2db40448b19011e) (ReplayFast.packedGroup 6 0x960888513170e11f477082068027002c00986530056106c99c877b005a4d82009c77b08461084182853509d6002c02080132466432c016877b2096068c20d86e9065a31940138cd3195a336c0dc845319924ce4012860b04ee00d489f4027805a1dec6ba877b005a106c374851503e6025c2298027191634bc6b3807d236e46c42338d6e804f0f2c0138c771a3a21248db84671a45009e0dc807d004a35a2009c00b0846108418280130846108418280412195004e3bd802d1b0200b43bd8013037206d40d78ce50abe33ea009c02d065a1dec20d86e90a2a004c11c9361004b190c8db93390a9210142cc4013865a334c6568c31079601dc8fa8213236e2652005c02d0ef6068c20d80410a2a03ec009842308423f9c38c864d060a4f046f985c9034e071c29a8f9313723b1c55b8fdd1bf2009c06092c52672002c01e85131b021d1c31b802507c22f8c01c806f132624c2009c1170836048c3bd804100ba03ec01681a30dd2190c7ee8423024a420c2e4803b0e1a3684157801d0d0a2b84009800b074600f40218045202e00fc64040458ef6380438c40438676077c4dc81e512e900fe6778d511a9230446a18c4101c601cc32f403d884601aa01dc77b01f6108c84185c9024a3f7434681170daa1b6c7b880fb210600b43bd8041084214ac38c864d004e0fc470090171a9d00e601c803b079603b4526403b9836321467a8d211ff6324a01cc3c5051a2932001c10b02220564001403788421dec20d8dfd04aa12bc38a402781f64f0496280268067133c97c8376805f11ac483402d883623dc7ee84e9120d00ae55b81c716061dec0d191ab0122108405e82bb0c9a08047474027a096134a012c06727a5008e36a8760804315fc8de857a803f023c783806c803b0764017401b8e421cca00cc72700bd0056274824e801f05a400d40098e420622002c71f09ed00060028d4d00020192002c0050012330c026851500b2320c0008c5f01ba148c6aa8d53027611543e88d450f7a29142308469008900262978005800a0004783812e800b3c1c00284610002317c661800f0012304c205807080130164641800118be025406e8009018d003e002846100b2320c0008c5f012a037406387bd0fa2330c1ed9111133a304a002c005001e023c49c400f998601341ed88771a720164641800118be0254799834f1d8200f43e887bd22920b0416388951a0d00263de87d1133900166a98d55001e16f466140018002007402c8c83013a002400280151a890016002800100b2320c00c8d4d22f2011200cc52f1569005600080050042003c6a64009800a00043df8ebf002a353429783db156a35146a98123182600e400440159aa61efc3e580191886005402c8c83013a00045d283d50246304c01c8d53020e12fc0728d548033000400c807300e9006601d80591906038c3e187af0f7e0274000808f01f2455410c80191a2e37246ab916919e2071401983d5079e35146a3837f0046247c3c485671a0e052c0cf401980b2320c07187af0002023c07c8b831a0e030c6ab83cb037244cc03a400980864652002c0091a8a00140108d4c800b0014252802b12760002002c001022e32440048d4508c201646418ba51aa6048c60983f9003e35542938343000a010c69c802d2366038467887a50f3200640db8026803f00e404e84bf22f9002600080090a5e2e94000800907ae354c08b80f900b2320c12c8ad501de1d04012812308de007c00983832526134c0ec8443071a2cf4106866b12ad007e1eb929d10d21ad42d7922b23d50026000807500b200246aa8d4d08c20004641811719220a046a9401d822e3242004c009182601646418d4d01c6118400080f9022e324404e801d0a2a127404783d50066010c0d3878b0f7a2b1200ec0010a5623f2004c123000100161e383c11a9a11cc6a3400180b2320c66180011a9a001464880090a2a01348d8846108ce351c6a98f4b002b113c6a24009998600040028c911aa601646418d4d01be14742278d450012064c2f340099a9a0164641846108ce0112002c0011a9a330c0028f951aa50016661804d0a2a00046a680591906037c5d180091aa648cc621813b0fa21f4c3ea88290f7a3afc426811d182647b4774803707ea0fe41fd83f70c66014c6a281d307aa46dc1ce879d1a8e0df400f8467081a45e453d83af0d46028404f8f988003000429180fd00022e941ed84b301de12ec237800505860aba002c0fd19860f6c0778001096611bc25d804d1a72001467881b3002a304c09882492466076414c8054802b000407e83db096611cc6a384bb08c201646418cc301be04740458c910bce1f0c52d85c520c61cec6ab40059a722e941ed80fd00b2320c66180df08864a4c1ab824900260a9c2ae808b1aae351403491dc8003330c6aa803f11fa330c02680591906355406f813b0fa21f4c3de8ebf000a11842348d47002a459c0628c91000204746a98c13232a007200ac07b000a11846aa8059190611a46a38cc301be013409d87d7008e293407e8ba521e600546ab81bb1fde34e467882c320e1011e00a8d57079200767a58d44802b0b0402c8c83237e120c13f400580b2320c66180df009a04ec3ea88090fa63afc3e887bd00f603f45d291b114f6449464880930002001408e8d53182646541ed85ed1a8a0fd496180c10d4a))) (q (q (ReplayFast.packedGroup 6 0x3e04284901a804323b448384e50d5218dc2db875f06c223140ec8271169a235439a809b117e19cc05a401b800e065a004ceaf00ad0016000890311da001c47e89090012001448386a909ca006c47d843509fa3ee46c38843096a1b24465890511ce24043a88e1914f1006e47e890709ca1aa448488ed126a421427581050c5e006c19888e71daa1734458401b920e23b4470850904d6406c6d988b911b236ec21681d106490016484890311da23f400284391b4e3f7408289051f0a268c19888cb11c2204c13580291efa2352002c9030c1e23b447e88fb209a3f7447089050d6209ac36080048013001c47e88f9092e242427a86cb0012241c35484e510c6147a004c909000e0004481860f11da3f747c28009119a390a004c905027e1a8c47e84f50d9610cc42288710dca11b46d289010b0a1fe447f826b0d723f6422e400191da001c47e864300122424311800111f21b2c27a8b0b1fa6241c4668619108a36f41d3828b067e1b2c21987210052413446a88e12232012c358826b11ce23649688d851201000600489090c46001c47688fd00422384358826b000223ec27e8005003619bc483802911aa17f40ea80a68003001c00480211212190c47688fd07ea009c48387810a1213942fc80010cda4214090810f23a602fa013c3eb11da001c004802111c209ac48486430c3224d4145908509d60cfc082803111b200a446a81d502420c9420888171c4a0e3c57788d31b2e3a1c9d588ff12022ae44824021921223b447e81d9004223ec19888e71f0a3b5441885251196204c3c7845b120e186491e935706b2075446a4021921223f427e894f0037135c31188ed0d5217e40688fa91f7212d4442836114f21b2447380631201002600388fd0012006c48384e508b622e47089351265223ea00fc1d503ae235418588d88037001c00488fd00364334495401ba6a213bc47d40099f4a00a47d288fd11f200444768619092e10cc3218721209a2384358826b003623ec86689050d8a04fc101828311ce240447f86e10c7639b435c8bd70b023644004825f14fa2d7200dc49709ae2f1427684330e4235d43b489050d8a066a003c027006a241c00384eb00362424281899711f5001e00d8909006a241c00f87710ee62414481803b11ce04fc4768039120218ec36e90691f760d8446c8007212e49d458982d500420c4406a88d4800f1b7431d813f11da1aa447d84df03e2001c46a4039920a239c09f88ed0ace47fc47c92fd11b2061c01c403b806a241c00d8909003e1dcc4818771120a4ae401d90df216218ec19f89010a36001c53e403b8036242495c88d9006a241c00f8773120617e43b8890500762404834803d11f62c4c0a292be807b1cc45c7403b91da075c48391ff11f20a8484b85c10a1223ec8728baf11fd007e483871b1ec2240400f88e725721b848cd836d11b239c43af836111da240c2fc803b0a8a3f1c470826b1f9e2aac40a84df02ee23ec84b88f88077241c2fc88ed120a497415088e102de170200fc2c1003e23b42638b04803f3d8448082c1120e1aa438d8e7711b2061c20d890300723e9c2a283610a6a1b5420b841d003e1e8c4a288e111f610d42484039920e24145c2874f09be235497c88fa803700d4483801b11f6137c4b78026806b009c01a88ff24ae2414768803912121744777876d046623ec0ec833f086a238401d88f903ee13e42b689011d2e00a41aa836102e100ee2e888fb086a1c7c3b688ff0a722414351850524f2152c7b088d906c2240424686c311ce1dfc1b688ec807300d447f9257120a006c47d84fd022500d692b89050d463ce43b68909003600d447d843524ae241479c876d12121b0438e8779120643fc19f8619162e00a482688ed1f0a2354470826b15264e740ea85fd11b20d8401c89010ff23f2c5a7881509820c9201cc62300c6224c27e81e08037425c01a841b212e23e400d84ff1206188c48385f90d521b2c86b833f1efe17048728508803700e44818623120e17e43a386a9212e23e436584330e4e23fc29c84ff1c86435c466833f1efe23b42e08509003605ac871839311cd00e6481909711f224140fb8039085623fa01cc9070d52425c47c81f7120a240c31185f90d9613fc72190d7119a0cfc4388f7f0fe217049648508806b23e427f86cb0c32495c48281f70d46106c48186f1275623fc46685ad0d72211443889011c424a5437783a70b021584711802903960bd2019cf61120100b64828461093200b41309392805b242400ec4ff0039009e20d8902803b0074484890708364edc47b40258ef6000c38a401d9212241c4818a171fa1004e35485030a0a23ec47c84df086a4c5442d885910ba2bbc43d883d1186116422f849503ee1dc436a801311fe008c2c0859d11922402009c5ff0a9a1544353858105262b2c386400b8e4a0a7a001c00301fe004c00e86db00160c1c38c401d8ef6000c07f81470026007400583030e31004e001852b242d002e3bd800301fe051c84185c9001600b420d80411e46346c8258ab70a564ce426683f111ad000e3bd842308420c1420d800b0026193c32b85a10a6a068c001812d025e103c1a8877b008200940848512804b1dec0d180411a1a00cc1b440038ef6108c21083050836004c380864f0cae1bdc29a864d0346010418980b1004a0454059800308c5) (ReplayFast.packedGroup 6 0x1c6c00b836511ce482c480853b0d9205dc74386ab11f213ac218827b24ed005e1358001000a00bc48388f70642371c08290b911f1003e00488e1000223dc00289070c0a00bc46c800d11da0464555400d9212001c47d8005120e1aa4000802f25e6007447c400b91fa0024484800711f6001448386a9000200bc47b8905005a3bd447c88b91b1a002c46c876325e629e2005c001000a00bc48388f70d52002477a88b91b76363400388fb005a23e421c85011212241436088e124ee4e3c71692f303c6179447685091f0a11241b092868013001c47d8503001218fc95c896111ce241409f88ed022239aa004c00711f623840028001005e236400487730ee2240c005939f06c24bcc462400b80020014017890711ee1aa477a88bf120a1c6c47c801103ee10cc3628bc50511002600388fb0a060004002802f120e23dc7b08901001218dc481824d120a1b5435a854512c6008a004c8ab0ebe1d9447c86e106c210cc0044007800223dc0028907000e2772004c8e111ce09a400289070d521c6c7b08f0112020bd44004007801623640048007000223dc1f28435000a241c30286a90e3600bc46088bf117220cc708928b11220414275800f0c7618dc48089030a762d043c9838f11da3e0413c800d11c1003e00588d90012001c3928001002e23841a581fb25420acc0e88373001d005e00088f71172384444884eb1182221445f8435002e1dcc3b88903120a006c480873120d20434473401b800223dc00289070c0a191200bc005120e1aa438d8f610ebe2404370800d9fe2239a005c007000a241c00088f713ba22e47088891001613ac48287711e05002600388d5001207540e988ed11b20dbc0064009800e000447b8005120e00241b0800d11b22774007c00111ee00144838605118222e43168e1125e22402006c005120e000447b863f24d2241470d800b800223dc1f28005120e4a2c448810509d64ae473586b68013001c00088f707ca001448380090016277445c8e112516224408284eb1cd5002e00388d5000223dc002890711b2002c1a381d913ba2364003800111ee00144838605118222e4442862d1c22240444886dd09d61cc413783cd080e240a005c4bd000223dc00289070c0a22d405d84eb118218b448086dd0c7609bc10e89028013235425e800111ee001448386050d5200bc47685c10e6a026c45a88c104da13ac47392b90e6218b446c400792120004002802f1d52000447b80051c36241a002c00111ee00a446a80050c261ae400388fd0ad61b4458b8e230e7a242448288ed1f0a2384481939d06c229e400488fb09ba0842004c0090a0223e442a91ff1201002693b800d03c64a1c0ca85e51c5a057c2664007800a1ae40008515000e24249b78424800f000428a84251fba000447b84e30a2a241449585ca800b000447b88ff000e23f400588e106b6003c47d80091212001427e89031e222a3c4954009801623841ad81d9000e23f447f800111ee00244a38769120622cc482400f8016238400088f7000e23f447f802911aa22dc47687ff209a07543068903116624143b4821b1211002e00388fd11fe00a446a80010ffa23da004c00711fa23fc01488d5000223dc00488750ad21ffc4704009800223dc41a88e4800f000447b88ff072a00a446a8609000e24242e8876d11f61ffc26e83e511c242a42b44007800223dc47f83950052235400388f908661b2c00487ff11c215a40d2886d11da384445b84fb11f5002600088f70eee1de448281f70ff6240a003c8ff000223dc00387770ef2241496a8902800f000447b88ff072a14e401488d50c121ffc4708569104e225c00389030012241406c826315320bcc476833f052900263748ed127e9001e38e802911aa1824306934511da18bc1f181d50f39001600088f7011a13f458788fe80030014000935b000e00240028001210e1442004c00507d6000400388fd0012241c007850711f222ec481860f1b12002a007c00711fa00244838001000a003c90b89031176421c47c400f800a00048438007125623f4004890709ca23e413080268013000445b8005800e0004004800511fa23ec26b932d10ba230c00d890708b6240c31b801711c23e6c00788d4803700040308008800b23ec47e8909000a4cb442e85c706c2230c26b86a91f72136c3668fa3067e239c93288d4801323ec00381611209001603089068003001c476800112060014004801b003e1dbc13088fd120e139447c84970042009e2798d72804323b4482813f11ce1b8447e84eb120e139447c849700424f1c4338dae804323e44808df9268d007e00388fd11da000400280090036241c27288f9092e240c010801f126623f42728497242e3b1475784eb06c223fc97d85ff117e227442288e10d9e05b44804021800e23b400080050012006c48388f911fa23ec2768d8710ca36ba00dc8f90866240c31b876b1e5e2414362813f11ce07a49a088d906c239049a48f39067e238440d88fe80130004481800511da001c47e80090dbe183c9a8889911f60d84996885f1c4a00a482688d5213a2382004c00526a20014000890311da001c47e8009120a19e447d89070002240c00388fd0036035c193401b800e23f40008903000a0024495890511f6241c27286a90dbe183c46c801b004213ac996818107ce21741c788d51186)) (q (ReplayFast.packedGroup 5 0xe3c47d88ff11f2160435a929919d63c5c2b190eb07660062004c9030006000447b8005120e116c4608885120218849fb8ddd1e4e160441980070c0a1c6c017801507c636d4975838f03de33ac46a40078006145400289070d52000447b890512563bdc45f88710012139c275800712061e144a08032800f000447b8003000a241c4828ef7118220cc01786051b6a230c25885151256148403c8007072222fc43886a9001639743798b152731002e004800500061454483800111ee24ac35484e709d6241402d88f90dbe49341b08ef71172384499688fb0872001c1ca88ff005e1b0c363890111ce166c82982b30a822312004c00111ee000c0028907120a26cc4844007800223dc0018005002a241a001c00111ee001448386a9005e23f400388ff0006241435f8fb1120600242c08585120218d40058909005a23e43718f9d047a0c7c280815724ed002e00388ff00062414004858512020014483800111ee3ec4481839511fa004c6af4009800a241c00388ff00022442001c8fd0012010447c800f12121b2c00388ff0002001401788f709fe000c31a86d70b4220fc24a8024800723f40018009008223e400088f7000e23fc1ca8005005e24041d6800b0a460092005d0a320be3572001c8fd0012010447c800f121213fc3bd800111ee001c47f8395000a00bc005800d0006009433e84ab0b6216841dd8bdb1201003e004800111ee001c47f839511fa00144838013242d003647e804111f21dec00088f7000e23fc1ca8005005e002c4e380251202417c8518bda80173be46b24009800223dc00388ff000a241c9668902800f23f4004800b001e23b4006801112060014483800111ee001c7cf85810199001e00889030c4a000447b83e311da001c47d8005120e1814354871b005e23542e081d50e6a230445c8b4325d636ec33b890106c2482c0248b36802318e43bd802b006e46aa007c8fd0012002c476800d000a241c3548001005e236400888d5001e1cd475780411172242408c840111f10046006800711f61c9c00289070d521c6c00081751f023e7c0fd8901236e160421782cf11ce23e41368433024d003e48188d911fa002400588ed001a0a1400289070d52000401788f711aa170412f8a7d0e6a230445c87ed1b7607fc0fe8d3b009e01440ae88e71f8a379c1808d0f024a30e43a5896c801b001c47d8727000a241c3548001005e241409f88e7066223e40fb802d0a061b8495c91071f82240c12f8a7d0022349a005c00911fa001c97a88fa801323f4004800b001a000447b8005120e001c47d8509017622e46c688bf11c223b4135800f0d6a002448487270c0a) (ReplayFast.packedGroup 3 0x480070006000447b80051d5e23fc5518f4511f605fc47c4005801624040018005120e000447b8909165e237479d400b8012001c0018005120e000447b891b236e2c0c47f8395002900260018005120e000447b890308b62304419800911ca23fa004c009000e000c005849711f21b6424a8005120e240c22d88b91c22145400086b50b3a1c343c0872506224cb48db83b111f63a9c14e400b800a241c001890308b6230c2588001005e147c5978005120e000c481845b118612c4000802f11ee147c27588b91c2223044428833000e1b54004863b002a4cb44728b2d07fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29151 : (runProg 6 (evenMask 217) (s29151,get4 s29151 0) p29151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h96 h103 h104 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u39 := (R (R (R (R (R Z4980 u15 15) u32 32) u79 79) u96 96) u103 103)
  have u42 := (R (R (R (R (R Z4981 u15 15) u32 32) u79 79) u96 96) u106 106)
  have good : Claims4 f s29151 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R (R Z5630 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1949,Z6813,Z1949,Z1949⟩,(R u53 Z2759 53)⟩,⟨⟨(R u68 Z365 68),Z3797,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5858,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R Z7253 u110 110),Z2230,Z2230⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1424,Z6226,Z1424,Z1424⟩,⟨Z2428,(R Z7584 u110 110),Z2428,Z2428⟩,Z3093⟩,⟨⟨Z917,(R (R Z5344 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1689 65),Z6526,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R (R Z7851 u64 64) u110 110),Z2666,Z2666⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3632,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1137,(R (R Z5649 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u104 Z2073 104),(R Z6878 u110 110),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u1 Z402 1),Z3837,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1319,Z5994,Z1319,Z1319⟩,⟨(R u42 Z2256 42),Z7415,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u78 Z686 78),(R (R Z5030 u15 15) u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1470,Z6322,Z1470,Z1470⟩,⟨(R (R Z2480 u40 40) u64 64),Z7668,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z967 u67 67),(R (R Z5437 u32 32) u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z6566 u64 64),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2697,Z3372⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3713,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,Z5699,Z1179,Z1179⟩,⟨(R u121 Z2128 121),(R Z6997 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2857 u103 103)⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z3877,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1341,Z6061,Z1341,Z1341⟩,⟨Z2310,Z7450,Z2310,Z2310⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5102 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1505,Z6390,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7740 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z6646,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2721 53),Z3425⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3756,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1232 u96 96),Z5817,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2189,Z7164,Z2189,Z2189⟩,(R u104 Z2904 104)⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4939 u15 15) u32 32) u79 79) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1381,Z6138,Z1381,Z1381⟩,⟨Z2356,(R Z7488 u64 64),Z2356,Z2356⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z885 u2 2),(R (R Z5235 u32 32) u96 96),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1553,(R Z6478 u110 110),Z1553,Z1553⟩,⟨Z2608,(R Z7802 u64 64),Z2608,Z2608⟩,Z3259⟩,⟨⟨(R u117 Z1059 117),(R (R Z5595 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z6714,Z1871,Z1871⟩,(R u117 Z2742 117),Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3583,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1116,(R (R Z5636 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u104 Z1962 104),Z6831,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z372 68),Z3803,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1291,Z5869,Z1291,Z1291⟩,⟨Z2236,(R Z7286 u64 64),Z2236,Z2236⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z631 78),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1436,Z6254,Z1436,Z1436⟩,⟨(R Z2448 u103 103),(R Z7601 u110 110),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3097⟩,⟨⟨(R Z938 u3 3),(R (R Z5348 u32 32) u96 96),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u65 Z1700 65),Z6533,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2671,Z3319⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3642,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,Z5675,Z1158,Z1158⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6933,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z422 65),Z3854,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,(R Z6014 u110 110),Z1326,Z1326⟩,⟨Z2276,Z7423,Z2276,Z2276⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u78 Z695 78),(R (R Z5036 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1474,Z6342,Z1474,Z1474⟩,⟨(R u104 Z2488 104),Z7679,(R u104 Z2488 104),(R u104 Z2488 104)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z973 4),(R (R Z5441 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u39 Z1770 39),Z6582,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2704,Z3382⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3725,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,Z5794,Z1186,Z1186⟩,⟨(R u42 Z2140 42),(R Z7036 u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R Z2882 u40 40)⟩,⟨⟨(R Z517 u3 3),Z3881,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1358,(R Z6086 u110 110),Z1358,Z1358⟩,⟨Z2334,(R Z7464 u110 110),Z2334,Z2334⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5120 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6409,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2560,(R Z7759 u110 110),Z2560,Z2560⟩,Z3231⟩,⟨⟨(R u68 Z1012 68),(R (R Z5518 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),Z6678,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2726 53),Z3441⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z3762,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R u57 Z1239 57),Z5823,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z7190,Z2207,Z2207⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z4954 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1389,Z6158,Z1389,Z1389⟩,⟨(R u42 Z2365 42),(R Z7511 u64 64),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3052⟩,⟨⟨Z895,(R (R Z5243 u32 32) u96 96),Z895,Z895⟩,⟨Z1571,(R Z6491 u64 64),Z1571,Z1571⟩,⟨Z2623,(R (R Z7814 u64 64) u110 110),Z2623,Z2623⟩,Z3291⟩,⟨⟨(R u117 Z1067 117),(R (R Z5618 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z6749,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2747 117),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,(R (R Z5640 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z1975 u110 110),(R Z6844 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3823,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1302,Z5962,Z1302,Z1302⟩,⟨Z2240,(R Z7361 u64 64),Z2240,Z2240⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z635 78),(R (R Z4997 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1444,Z6294,Z1444,Z1444⟩,⟨(R (R Z2452 u79 79) u103 103),Z7641,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3101⟩,⟨⟨Z944,Z5390,Z944,Z944⟩,⟨(R u42 Z1723 42),Z6541,(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2680,Z3337⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3671,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,Z5682,Z1163,Z1163⟩,⟨Z2083,(R Z6942 u110 110),Z2083,Z2083⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z430 65),Z3861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,(R Z6028 u64 64),Z1331,Z1331⟩,⟨(R Z2289 u106 106),(R Z7433 u64 64),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5045 u15 15) u79 79),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1485,Z6354,Z1485,Z1485⟩,⟨Z2499,(R (R Z7684 u64 64) u110 110),Z2499,Z2499⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z982 4),Z5494,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,(R Z6614 u110 110),Z1799,Z1799⟩,Z2709,Z3388⟩⟩,⟨⟨⟨Z244,Z3730,Z244,Z244⟩,⟨Z1211,Z5802,Z1211,Z1211⟩,⟨(R u42 Z2149 42),Z7070,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u104 Z2893 104)⟩,⟨⟨Z535,Z3885,Z535,Z535⟩,⟨Z1369,Z6102,Z1369,Z1369⟩,⟨(R Z2345 u110 110),Z7472,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z843 65),(R (R Z5125 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1534 78),(R Z6434 u110 110),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2585,(R Z7764 u110 110),Z2585,Z2585⟩,(R Z3235 u64 64)⟩,⟨⟨Z1023,Z5562,Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R Z6688 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2732 53),Z3469⟩⟩,⟨⟨⟨Z334,Z3778,Z334,Z334⟩,⟨(R u121 Z1265 121),Z5830,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,(R Z7198 u110 110),Z2219,Z2219⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4970 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,Z6174,Z1393,Z1393⟩,⟨Z2404,(R Z7530 u64 64),Z2404,Z2404⟩,(R Z3074 u64 64)⟩,⟨⟨Z903,Z5288,Z903,Z903⟩,⟨Z1597,Z6497,Z1597,Z1597⟩,⟨Z2645,(R Z7832 u64 64),Z2645,Z2645⟩,Z3296⟩,⟨⟨Z1082,(R (R Z5622 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u117 Z1917 117),Z6780,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2751 117),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3596,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,(R (R Z5644 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u104 Z2068 104),(R Z6862 u64 64),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u1 Z395 1),Z3829,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1313,Z5978,Z1313,Z1313⟩,⟨(R u42 Z2245 42),(R (R Z7394 u64 64) u110 110),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z680 78),(R (R Z5024 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1448,Z6309,Z1448,Z1448⟩,⟨Z2458,(R Z7656 u110 110),Z2458,Z2458⟩,Z3105⟩,⟨⟨Z958,(R (R Z5418 u32 32) u96 96),Z958,Z958⟩,⟨Z1744,(R Z6554 u110 110),Z1744,Z1744⟩,Z2692,Z3353⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3686,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1175,Z5691,Z1175,Z1175⟩,⟨(R u121 Z2121 121),(R Z6967 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u117 Z2836 117)⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3873,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1337,Z6046,Z1337,Z1337⟩,⟨Z2293,Z7442,Z2293,Z2293⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5076,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1497,Z6370,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7696 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3197⟩,⟨⟨(R u4 Z989 4),Z5504,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1815 u67 67),(R Z6628 u64 64),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2715,Z3417⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3737,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1221,Z5808,Z1221,Z1221⟩,⟨(R u42 Z2157 42),(R Z7081 u64 64),(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u104 Z2899 104)⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1374,Z6126,Z1374,Z1374⟩,⟨Z2350,(R Z7483 u110 110),Z2350,Z2350⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z854 65),Z5176,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1544,Z6453,Z1544,Z1544⟩,⟨Z2601,Z7788,Z2601,Z2601⟩,Z3247⟩,⟨⟨(R u53 Z1043 53),(R (R Z5591 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),(R (R Z6698 u64 64) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2738 117),Z3488⟩⟩,⟨⟨⟨(R u4 Z345 4),Z3787,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1274 121),Z5842,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z7236,Z2224,Z2224⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1418,Z6206,Z1418,Z1418⟩,⟨(R u39 Z2412 39),Z7567,(R u39 Z2412 39),(R u39 Z2412 39)⟩,Z3088⟩,⟨⟨(R Z913 u66 66),Z5324,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6517 u110 110),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2660,(R Z7847 u64 64),Z2660,Z2660⟩,Z3304⟩,⟨⟨Z1093,(R (R Z5626 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1942,Z6791,Z1942,Z1942⟩,(R u53 Z2755 53),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1113,(R (R Z5631 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u104 Z1951 104),(R Z6814 u110 110),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u68 Z366 68),Z3799,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1282,Z5860,Z1282,Z1282⟩,⟨Z2232,(R Z7256 u64 64),Z2232,Z2232⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4987 u15 15) u32 32) u79 79) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1429,(R Z6232 u64 64),Z1429,Z1429⟩,⟨Z2430,Z7586,Z2430,Z2430⟩,Z3094⟩,⟨⟨Z922,(R (R Z5345 u32 32) u96 96),Z922,Z922⟩,⟨(R u65 Z1692 65),(R Z6529 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z7852 u64 64),Z2667,Z2667⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3633,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R (R Z5650 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u104 Z2076 104),(R (R Z6880 u64 64) u110 110),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z415 65),Z3839,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,Z5998,Z1320,Z1320⟩,⟨Z2267,Z7418,Z2267,Z2267⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u78 Z689 78),(R (R Z5032 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1471,Z6330,Z1471,Z1471⟩,⟨(R u104 Z2485 104),(R Z7669 u110 110),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z968 u67 67),(R (R Z5438 u32 32) u96 96),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z6567 u64 64),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2698,Z3373⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3716,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,Z5702,Z1180,Z1180⟩,⟨(R Z2131 u106 106),(R Z7000 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z2859⟩,⟨⟨Z493,Z3878,Z493,Z493⟩,⟨Z1346,Z6070,Z1346,Z1346⟩,⟨Z2316,(R Z7452 u64 64),Z2316,Z2316⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5115 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1507,Z6394,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7744 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),(R Z6652 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2722 53),Z3427⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3758,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R Z1233 u96 96),Z5818,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2194,(R Z7167 u110 110),Z2194,Z2194⟩,(R u104 Z2905 104)⟩,⟨⟨(R u4 Z555 4),(R (R Z4944 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1384,Z6142,Z1384,Z1384⟩,⟨(R u42 Z2359 42),Z7501,(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z887 u2 2),(R (R Z5238 u32 32) u96 96),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1564,Z6486,Z1564,Z1564⟩,⟨Z2610,Z7809,Z2610,Z2610⟩,Z3260⟩,⟨⟨(R u117 Z1062 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 (R u39 Z1874 39) 53),Z6716,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,(R u117 Z2743 117),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,(R (R Z5637 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u104 Z1963 104),Z6834,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3805,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1294,Z5914,Z1294,Z1294⟩,⟨Z2237,(R Z7288 u110 110),Z2237,Z2237⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z4994 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1441 u96 96),Z6262,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7626 u64 64),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3098⟩,⟨⟨(R Z940 u3 3),(R (R Z5349 u32 32) u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u65 Z1703 65),Z6534,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2672,Z3323⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3644,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1160,Z5677,Z1160,Z1160⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6934,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,(R u53 (R u39 Z2818 39) 53)⟩,⟨⟨(R u65 Z424 65),Z3858,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z6018,Z1328,Z1328⟩,⟨Z2278,Z7427,Z2278,Z2278⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z699 78),(R (R Z5040 u15 15) u79 79),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1475,(R Z6346 u64 64),Z1475,Z1475⟩,⟨(R u104 Z2489 104),(R Z7681 u64 64),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3158⟩,⟨⟨(R u4 Z976 4),Z5449,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u39 Z1776 39),(R Z6600 u64 64),(R u39 Z1776 39),(R u39 Z1776 39)⟩,Z2705,Z3384⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3726,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1198,Z5795,Z1198,Z1198⟩,⟨(R u42 Z2141 42),Z7038,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R (R Z2883 u40 40) u64 64)⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z3882,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1363,Z6090,Z1363,Z1363⟩,⟨Z2336,Z7466,Z2336,Z2336⟩,(R u57 Z3011 57)⟩,⟨⟨Z811,(R (R Z5121 u32 32) u96 96),Z811,Z811⟩,⟨Z1531,Z6410,Z1531,Z1531⟩,⟨Z2576,Z7760,Z2576,Z2576⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z6682,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2728 53),Z3443⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),Z3763,(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨(R u57 Z1242 57),Z5825,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z7191,Z2210,Z2210⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4961 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1390,Z6162,Z1390,Z1390⟩,⟨Z2401,(R Z7518 u110 110),Z2401,Z2401⟩,Z3060⟩,⟨⟨Z897,(R (R Z5245 u32 32) u96 96),Z897,Z897⟩,⟨Z1590,(R Z6492 u64 64),Z1590,Z1590⟩,⟨Z2634,(R Z7823 u110 110),Z2634,Z2634⟩,Z3292⟩,⟨⟨(R u117 Z1069 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),Z6756,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2748 117),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,(R (R Z5641 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u39 Z1995 39),(R Z6847 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u117 Z2784 117)⟩,⟨⟨Z387,Z3826,Z387,Z387⟩,⟨Z1305,Z5966,Z1305,Z1305⟩,⟨Z2241,Z7378,Z2241,Z2241⟩,(R u121 Z2941 121)⟩,⟨⟨Z644,(R (R Z5000 u15 15) u79 79),Z644,Z644⟩,⟨(R Z1445 u96 96),Z6298,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7642 u64 64),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3102⟩,⟨⟨Z950,Z5403,Z950,Z950⟩,⟨(R u42 Z1726 42),Z6549,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2683,Z3341⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3675,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1164,Z5684,Z1164,Z1164⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6943,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u53 (R u39 Z2822 39) 53)⟩,⟨⟨(R u65 Z431 65),Z3862,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1334,Z6030,Z1334,Z1334⟩,⟨(R Z2290 u106 106),Z7436,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5049 u15 15) u79 79),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1487,Z6358,Z1487,Z1487⟩,⟨(R u104 Z2500 104),(R Z7686 u64 64),(R u104 Z2500 104),(R u104 Z2500 104)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z984 4),Z5496,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z6618,Z1805,Z1805⟩,Z2710,Z3412⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3732,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1212,Z5803,Z1212,Z1212⟩,⟨(R u42 Z2151 42),Z7071,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u104 Z2895 104)⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z3886,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1370,Z6110,Z1370,Z1370⟩,⟨(R Z2346 u110 110),(R Z7479 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z845 65),(R (R Z5126 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1535,Z6442,Z1535,Z1535⟩,⟨Z2598,(R (R Z7765 u64 64) u110 110),Z2598,Z2598⟩,Z3237⟩,⟨⟨(R u53 Z1027 53),Z5582,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),(R Z6690 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2735 53),Z3470⟩⟩,⟨⟨⟨(R u4 Z335 4),Z3780,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z5831,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R Z7201 u64 64),Z2220,Z2220⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z4971 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,Z6193,Z1394,Z1394⟩,⟨(R u39 Z2406 39),(R Z7542 u110 110),(R u39 Z2406 39),(R u39 Z2406 39)⟩,(R Z3075 u64 64)⟩,⟨⟨Z905,Z5303,Z905,Z905⟩,⟨(R (R Z1600 u79 79) u96 96),Z6502,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2646,(R Z7843 u110 110),Z2646,Z2646⟩,Z3298⟩,⟨⟨Z1087,(R (R Z5623 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1919 u103 103),Z6781,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u117 Z2752 117),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3602,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1130,(R (R Z5645 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u104 Z2070 104),Z6864,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u1 Z396 1),Z3830,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1315,Z5982,Z1315,Z1315⟩,⟨Z2248,(R Z7397 u64 64),Z2248,Z2248⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z681 78),(R (R Z5027 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1449,Z6310,Z1449,Z1449⟩,⟨Z2461,Z7662,Z2461,Z2461⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z961,(R (R Z5431 u32 32) u96 96),Z961,Z961⟩,⟨Z1750,Z6557,Z1750,Z1750⟩,Z2693,Z3355⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3707,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1176,Z5693,Z1176,Z1176⟩,⟨(R u121 Z2123 121),(R Z6978 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z467 78),Z3874,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1338,Z6050,Z1338,Z1338⟩,⟨(R Z2294 u106 106),(R Z7443 u64 64),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5080,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1498,Z6374,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7701 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3199⟩,⟨⟨(R u4 Z990 4),(R (R Z5509 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6634,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,Z2716,Z3418⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3738,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1224,Z5811,Z1224,Z1224⟩,⟨(R u42 Z2159 42),(R Z7117 u64 64),(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u104 Z2901 104)⟩,⟨⟨Z546,(R (R Z4932 u15 15) u79 79),Z546,Z546⟩,⟨Z1375,Z6129,Z1375,Z1375⟩,⟨Z2351,(R Z7484 u110 110),Z2351,Z2351⟩,(R u121 Z3029 121)⟩,⟨⟨Z859,(R (R Z5195 u32 32) u96 96),Z859,Z859⟩,⟨(R u78 Z1545 78),Z6462,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2602,(R Z7796 u64 64),Z2602,Z2602⟩,Z3256⟩,⟨⟨(R u117 Z1053 117),(R (R Z5592 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z6700 u64 64) u110 110),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u117 Z2739 117),Z3489⟩⟩,⟨⟨⟨(R u4 Z346 4),Z3789,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1276 121),Z5852,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,(R Z7237 u64 64),Z2225,Z2225⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1419 u32 32),Z6214,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2413,(R Z7574 u110 110),Z2413,Z2413⟩,Z3090⟩,⟨⟨(R Z914 u66 66),(R (R Z5327 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6518 u110 110),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2661,(R Z7848 u64 64),Z2661,Z2661⟩,Z3307⟩,⟨⟨Z1096,(R (R Z5627 u32 32) u96 96),Z1096,Z1096⟩,⟨Z1944,(R Z6792 u64 64),Z1944,Z1944⟩,(R u53 Z2756 53),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R (R Z5632 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u104 Z1954 104),(R Z6825 u110 110),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3800,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1288,Z5864,Z1288,Z1288⟩,⟨Z2233,Z7273,Z2233,Z2233⟩,(R u121 Z2934 121)⟩,⟨⟨Z599,(R (R (R (R Z4988 u15 15) u32 32) u79 79) u96 96),Z599,Z599⟩,⟨Z1430,Z6234,Z1430,Z1430⟩,⟨Z2433,(R Z7593 u110 110),Z2433,Z2433⟩,Z3095⟩,⟨⟨Z926,(R (R Z5346 u32 32) u96 96),Z926,Z926⟩,⟨(R u65 Z1694 65),(R Z6530 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2668,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3639,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1151,(R (R Z5651 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z6883 u64 64),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,(R u53 (R u39 Z2809 39) 53)⟩,⟨⟨(R u65 Z418 65),Z3840,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z6002,Z1322,Z1322⟩,⟨Z2273,Z7421,Z2273,Z2273⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z690 78),(R (R Z5034 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1472,(R Z6334 u110 110),Z1472,Z1472⟩,⟨Z2486,(R Z7672 u64 64),Z2486,Z2486⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z969 u67 67),(R (R Z5439 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1764 u66 66) u106 106),(R Z6568 u64 64),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2699,Z3375⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3719,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,Z5789,Z1181,Z1181⟩,⟨(R u42 Z2137 42),(R Z7005 u110 110),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R (R Z2880 u40 40) u64 64)⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z3879,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1347,Z6074,Z1347,Z1347⟩,⟨Z2319,(R Z7460 u64 64),Z2319,Z2319⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z797 78),(R (R Z5118 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1509,(R Z6398 u64 64),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7747 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z6673 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2724 53),Z3428⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z3759,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R Z1234 u96 96),Z5821,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2196,(R (R Z7169 u64 64) u110 110),Z2196,Z2196⟩,Z2907⟩,⟨⟨(R u4 Z557 4),(R (R Z4948 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1387,Z6150,Z1387,Z1387⟩,⟨(R u42 Z2360 42),(R Z7508 u110 110),(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u121 Z3040 121)⟩,⟨⟨(R Z888 u2 2),(R (R Z5239 u32 32) u96 96),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1566,(R Z6489 u64 64),Z1566,Z1566⟩,⟨Z2611,(R Z7812 u110 110),Z2611,Z2611⟩,Z3261⟩,⟨⟨(R u117 Z1064 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z6719,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2744 117),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3586,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,(R (R Z5638 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u104 Z1966 104),(R Z6835 u110 110),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u68 Z377 68),Z3806,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,Z5923,Z1299,Z1299⟩,⟨Z2238,(R (R Z7289 u64 64) u110 110),Z2238,Z2238⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z633 78),(R (R Z4995 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1442 u96 96),(R Z6278 u110 110),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R Z2450 u79 79),(R Z7632 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3099⟩,⟨⟨(R Z941 u3 3),(R (R Z5350 u32 32) u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1706,Z6537,Z1706,Z1706⟩,Z2677,Z3325⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3649,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,Z5680,Z1161,Z1161⟩,⟨(R u104 (R Z2081 u103 103) 104),Z6935,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z427 65),Z3859,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,Z6022,Z1329,Z1329⟩,⟨Z2285,(R Z7430 u110 110),Z2285,Z2285⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5041 u15 15) u79 79),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1476,(R Z6348 u64 64),Z1476,Z1476⟩,⟨(R u104 Z2497 104),(R Z7682 u110 110),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3178⟩,⟨⟨(R u4 Z978 4),Z5477,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u39 Z1782 39),Z6602,(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2706,Z3385⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3727,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),Z5800,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2143 42),Z7042,(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z2890⟩,⟨⟨Z523,Z3883,Z523,Z523⟩,⟨Z1364,Z6094,Z1364,Z1364⟩,⟨(R Z2342 u110 110),(R Z7467 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z814 1),(R (R Z5122 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1532 78),Z6418,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2581,(R Z7762 u64 64),Z2581,Z2581⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),(R Z6685 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2729 53),Z3445⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),Z3775,(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,⟨(R u57 Z1248 57),Z5826,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z7194,Z2212,Z2212⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1391,(R Z6166 u64 64),Z1391,Z1391⟩,⟨Z2402,Z7520,Z2402,Z2402⟩,Z3072⟩,⟨⟨Z899,Z5254,Z899,Z899⟩,⟨Z1592,Z6493,Z1592,Z1592⟩,⟨Z2635,(R Z7826 u64 64),Z2635,Z2635⟩,Z3293⟩,⟨⟨Z1076,(R (R Z5620 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z6759,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2749 117),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1127,(R (R Z5642 u32 32) u96 96),Z1127,Z1127⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6855 u64 64),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z389 1),Z3827,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,Z5970,Z1310,Z1310⟩,⟨Z2242,Z7389,Z2242,Z2242⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z651 u79 79),(R (R Z5021 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1446 u96 96),Z6302,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2454,(R Z7648 u110 110),Z2454,Z2454⟩,Z3103⟩,⟨⟨Z954,Z5408,Z954,Z954⟩,⟨(R u42 Z1729 42),Z6550,(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2689,Z3351⟩⟩,⟨⟨⟨Z175,Z3677,Z175,Z175⟩,⟨Z1165,Z5685,Z1165,Z1165⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6944,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u117 Z2833 117)⟩,⟨⟨Z436,Z3866,Z436,Z436⟩,⟨Z1335,Z6034,Z1335,Z1335⟩,⟨(R Z2291 u106 106),Z7439,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5052 u15 15) u79 79),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1495,Z6361,Z1495,Z1495⟩,⟨(R Z2503 u110 110),(R Z7687 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3183⟩,⟨⟨(R u4 Z986 4),Z5500,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6622,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,Z2713,Z3413⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3733,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1215,Z5804,Z1215,Z1215⟩,⟨(R u42 Z2154 42),Z7077,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z2896⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R (R (R Z4908 u15 15) u32 32) u79 79) u96 96),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1372,Z6114,Z1372,Z1372⟩,⟨Z2347,Z7480,Z2347,Z2347⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z849 65),Z5165,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1536 78),(R Z6448 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2599,(R Z7767 u64 64),Z2599,Z2599⟩,Z3243⟩,⟨⟨(R u53 Z1032 53),(R (R Z5589 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6694 u110 110),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u53 Z2736 53),Z3471⟩⟩,⟨⟨⟨(R u4 Z339 4),Z3782,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5835,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z7204,Z2221,Z2221⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4977 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1398,Z6194,Z1398,Z1398⟩,⟨Z2407,Z7547,Z2407,Z2407⟩,Z3086⟩,⟨⟨Z908,Z5308,Z908,Z908⟩,⟨(R Z1601 u96 96),Z6513,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2648,(R (R Z7845 u64 64) u110 110),Z2648,Z2648⟩,Z3301⟩,⟨⟨Z1088,(R (R Z5624 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1924,Z6782,Z1924,Z1924⟩,Z2753,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3613,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R (R Z5647 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u104 Z2071 104),Z6875,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u1 Z398 1),Z3833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z5989,Z1316,Z1316⟩,⟨(R u42 Z2253 42),(R Z7407 u110 110),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z2946⟩,⟨⟨(R u78 Z683 78),(R (R Z5028 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1450,Z6314,Z1450,Z1450⟩,⟨Z2467,(R Z7663 u110 110),Z2467,Z2467⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z964 u67 67),(R (R Z5434 u32 32) u96 96),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1760 u66 66) u106 106),Z6561,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2694,Z3357⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3710,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,Z5695,Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R Z6981 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u78 Z472 78),Z3875,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1339,Z6054,Z1339,Z1339⟩,⟨Z2295,Z7448,Z2295,Z2295⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z5082,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1499,Z6382,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7728 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u68 Z999 68),(R (R Z5512 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6638 u110 110),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2717,Z3422⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3739,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1229 u96 96),Z5812,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u42 Z2160 42),(R Z7124 u110 110),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u104 Z2902 104)⟩,⟨⟨(R u4 Z548 4),(R (R Z4933 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1377,Z6130,Z1377,Z1377⟩,⟨(R u42 Z2353 42),(R (R Z7485 u64 64) u110 110),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u121 Z3036 121)⟩,⟨⟨Z864,(R (R Z5209 u32 32) u96 96),Z864,Z864⟩,⟨(R u78 Z1546 78),Z6473,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2606,(R Z7799 u110 110),Z2606,Z2606⟩,Z3257⟩,⟨⟨(R u117 Z1056 117),(R (R Z5593 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6708 u64 64),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u117 Z2740 117),Z3493⟩⟩,⟨⟨⟨(R u4 Z351 4),Z3793,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),Z5854,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z7241,Z2226,Z2226⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),(R Z6218 u110 110),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u39 Z2415 39),Z7576,(R u39 Z2415 39),(R u39 Z2415 39)⟩,Z3091⟩,⟨⟨(R Z915 u66 66),(R (R Z5340 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1659,(R Z6519 u110 110),Z1659,Z1659⟩,⟨Z2663,(R Z7849 u110 110),Z2663,Z2663⟩,(R Z3312 u96 96)⟩,⟨⟨Z1098,(R (R Z5628 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z1945 u40 40),(R Z6805 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u53 Z2757 53),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3582,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1115,(R (R Z5634 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1957,(R Z6828 u64 64),Z1957,Z1957⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z371 68),Z3801,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1290,Z5866,Z1290,Z1290⟩,⟨Z2234,Z7284,Z2234,Z2234⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1435,Z6253,Z1435,Z1435⟩,⟨Z2439,(R Z7596 u64 64),Z2439,Z2439⟩,Z3096⟩,⟨⟨Z935,(R (R Z5347 u32 32) u96 96),Z935,Z935⟩,⟨(R u65 Z1698 65),(R Z6532 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2670,Z3317⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3641,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1157,(R (R Z5652 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6902,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z421 65),Z3841,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,Z6010,Z1325,Z1325⟩,⟨Z2274,(R Z7422 u64 64),Z2274,Z2274⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z692 78),(R (R Z5035 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,Z6338,Z1473,Z1473⟩,⟨Z2487,(R Z7678 u110 110),Z2487,Z2487⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z970,(R (R Z5440 u32 32) u96 96),Z970,Z970⟩,⟨Z1765,Z6570,Z1765,Z1765⟩,Z2703,Z3376⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3721,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5790,Z1182,Z1182⟩,⟨(R u42 Z2138 42),(R (R Z7033 u64 64) u110 110),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R Z2881 u64 64)⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z3880,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1349,Z6082,Z1349,Z1349⟩,⟨Z2320,Z7461,Z2320,Z2320⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z799 78),(R (R Z5119 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1518,Z6402,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7753 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3211⟩,⟨⟨(R u68 Z1010 68),(R (R Z5517 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z6674 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2725 53),Z3430⟩⟩,⟨⟨⟨Z310,Z3760,Z310,Z310⟩,⟨Z1235,Z5822,Z1235,Z1235⟩,⟨Z2198,Z7188,Z2198,Z2198⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z4953 u15 15) u32 32) u79 79) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1388,(R Z6154 u110 110),Z1388,Z1388⟩,⟨Z2362,Z7510,Z2362,Z2362⟩,(R u121 Z3041 121)⟩,⟨⟨Z891,(R (R Z5240 u32 32) u96 96),Z891,Z891⟩,⟨Z1568,(R Z6490 u64 64),Z1568,Z1568⟩,⟨Z2613,(R Z7813 u110 110),Z2613,Z2613⟩,Z3263⟩,⟨⟨(R u117 Z1065 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 (R u39 Z1885 39) 53),(R Z6730 u64 64),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,(R u117 Z2745 117),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3587,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,(R (R Z5639 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1969,(R Z6838 u64 64),Z1969,Z1969⟩,(R u117 Z2782 117)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3808,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1300,Z5954,Z1300,Z1300⟩,⟨Z2239,(R Z7342 u64 64),Z2239,Z2239⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z634 78),(R (R Z4996 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1443 u96 96),(R Z6292 u64 64),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7639 u110 110),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3100⟩,⟨⟨(R Z942 u3 3),(R (R Z5351 u32 32) u96 96),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,Z2678,Z3331⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3651,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1162,Z5681,Z1162,Z1162⟩,⟨(R u104 Z2082 104),Z6941,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u53 (R u39 Z2820 39) 53)⟩,⟨⟨(R u65 Z428 65),Z3860,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1330,(R Z6026 u64 64),Z1330,Z1330⟩,⟨Z2287,Z7432,Z2287,Z2287⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5044 u15 15) u79 79),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1479,Z6350,Z1479,Z1479⟩,⟨(R u104 Z2498 104),(R Z7683 u110 110),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z980 4),Z5478,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1789 u3 3),Z6610,(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2707,Z3386⟩⟩,⟨⟨⟨Z228,Z3729,Z228,Z228⟩,⟨(R Z1208 u32 32),Z5801,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2147 42),Z7048,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u104 Z2891 104)⟩,⟨⟨Z529,Z3884,Z529,Z529⟩,⟨Z1368,(R Z6098 u64 64),Z1368,Z1368⟩,⟨(R Z2344 u110 110),(R Z7470 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z840 65),(R (R Z5123 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1533,Z6430,Z1533,Z1533⟩,⟨Z2582,(R Z7763 u110 110),Z2582,Z2582⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z1016 68),Z5555,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6686 u64 64),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u53 Z2731 53),Z3446⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),Z3776,(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,⟨(R u57 Z1254 57),Z5827,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2216,Z7197,Z2216,Z2216⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4967 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,(R Z6168 u64 64),Z1392,Z1392⟩,⟨(R u39 Z2403 39),(R Z7527 u110 110),(R u39 Z2403 39),(R u39 Z2403 39)⟩,(R Z3073 u64 64)⟩,⟨⟨Z901,Z5281,Z901,Z901⟩,⟨Z1594,Z6494,Z1594,Z1594⟩,⟨Z2639,(R Z7828 u110 110),Z2639,Z2639⟩,Z3295⟩,⟨⟨Z1079,(R (R Z5621 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u117 Z1914 117),(R Z6760 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2750 117),Z3536⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3594,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1128,(R (R Z5643 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u104 Z2067 104),Z6860,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z392 1),Z3828,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1311,Z5974,Z1311,Z1311⟩,⟨(R u42 Z2243 42),(R Z7392 u110 110),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z679 78),(R (R Z5023 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1447,Z6306,Z1447,Z1447⟩,⟨Z2455,(R Z7651 u64 64),Z2455,Z2455⟩,Z3104⟩,⟨⟨Z956,Z5413,Z956,Z956⟩,⟨(R Z1735 u2 2),(R Z6553 u110 110),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2690,Z3352⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3683,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,Z5687,Z1169,Z1169⟩,⟨(R u57 Z2095 57),(R Z6945 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z2834 117)⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,⟨Z1336,Z6042,Z1336,Z1336⟩,⟨(R Z2292 u106 106),(R Z7440 u110 110),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 Z2976 121)⟩,⟨⟨Z758,(R (R Z5075 u32 32) u96 96),Z758,Z758⟩,⟨Z1496,Z6362,Z1496,Z1496⟩,⟨Z2507,(R Z7693 u110 110),Z2507,Z2507⟩,(R Z3184 u64 64)⟩,⟨⟨(R u4 Z987 4),Z5501,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6626 u64 64),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z2714,Z3415⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3735,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1218,Z5807,Z1218,Z1218⟩,⟨(R u42 Z2155 42),(R Z7078 u110 110),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u104 Z2897 104)⟩,⟨⟨(R Z543 u67 67),(R (R Z4913 u15 15) u79 79),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1373,Z6122,Z1373,Z1373⟩,⟨(R u42 Z2349 42),(R Z7482 u64 64),(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z851 65),Z5170,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1543 78),Z6450,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2600,(R Z7768 u64 64),Z2600,Z2600⟩,Z3244⟩,⟨⟨(R u53 Z1038 53),(R (R Z5590 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z6697 u64 64) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2737 117),Z3472⟩⟩,⟨⟨⟨(R u4 Z340 4),Z3784,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z5837,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R Z7234 u110 110),Z2222,Z2222⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),Z6202,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u39 Z2409 39),Z7558,(R u39 Z2409 39),(R u39 Z2409 39)⟩,Z3087⟩,⟨⟨(R Z911 u66 66),(R (R Z5314 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6514,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2649,Z7846,Z2649,Z2649⟩,Z3302⟩,⟨⟨Z1090,(R (R Z5625 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1933,(R Z6789 u110 110),Z1933,Z1933⟩,(R u53 Z2754 53),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z3620,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,(R (R Z5648 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u104 Z2072 104),(R Z6877 u64 64),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2806⟩,⟨⟨(R u1 Z401 1),Z3835,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1317,Z5990,Z1317,Z1317⟩,⟨(R u42 Z2254 42),Z7412,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z684 78),(R (R Z5029 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1469,Z6318,Z1469,Z1469⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7666 u64 64),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z966 u67 67),(R (R Z5435 u32 32) u96 96),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1761 u66 66),(R Z6565 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2696,Z3359⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3712,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,Z5698,Z1178,Z1178⟩,⟨(R u121 Z2126 121),(R Z6991 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u78 Z478 78),Z3876,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1340,Z6058,Z1340,Z1340⟩,⟨Z2299,(R Z7449 u110 110),Z2299,Z2299⟩,(R Z2998 u106 106)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z5083,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1500,(R Z6386 u110 110),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7729 u64 64) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3206⟩,⟨⟨(R u68 Z1002 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z6642,Z1818,Z1818⟩,Z2718,Z3424⟩⟩,⟨⟨⟨(R u78 Z268 78),Z3741,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1230 u96 96),Z5816,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u42 Z2161 42),(R Z7136 u64 64),(R u42 Z2161 42),(R u42 Z2161 42)⟩,Z2903⟩,⟨⟨(R u4 Z551 4),(R (R Z4935 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1378,Z6134,Z1378,Z1378⟩,⟨(R u42 Z2354 42),(R Z7487 u64 64),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u121 Z3037 121)⟩,⟨⟨Z882,(R (R Z5222 u32 32) u96 96),Z882,Z882⟩,⟨(R Z1548 u96 96),Z6474,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2607,Z7800,Z2607,Z2607⟩,Z3258⟩,⟨⟨(R u117 Z1058 117),(R (R Z5594 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R Z6710 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2741 117),Z3495⟩⟩,⟨⟨⟨(R u68 Z361 68),Z3794,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5855,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z7246,Z2228,Z2228⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z589 68),(R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1422,Z6222,Z1422,Z1422⟩,⟨(R u39 Z2418 39),(R Z7577 u64 64),(R u39 Z2418 39),(R u39 Z2418 39)⟩,Z3092⟩,⟨⟨(R Z916 u66 66),(R (R Z5343 u32 32) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u1 Z1663 1),Z6522,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R (R Z7850 u64 64) u110 110),Z2665,Z2665⟩,(R Z3313 u96 96)⟩,⟨⟨Z1100,(R (R Z5629 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z1948 u40 40),Z6810,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u53 Z2758 53),Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29151 ok29151)
