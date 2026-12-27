import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s30834 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473719) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 113257214492718) (lf 30239321546787) (lf 30239321546787)) (node (lf 97926681115943859833552900) (lf 1022424877082640398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1071984270166999238) (lf 8560145015501272629268) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10604372106) (lf 3391835) (lf 10604372106) (lf 10604372106)) (node (lf 62125695688721) (lf 119858981978166) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232238784583) (lf 124805575999524) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 7674728324857902694426) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 1035940071326973957) (lf 5973155865) (lf 5973155865)) (node (lf 105015642841239) (lf 917568) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573102740) (lf 1022431477776384068) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712007864) (lf 1044938474622779440) (lf 16712007864) (lf 16712007864))) (node (node (lf 52228882915343) (lf 7600896322462261133356) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091053) (lf 9372081013107238862932) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 7674539167076483022862) (lf 14832853205) (lf 14832853205)) (lf 3326221))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 7600896326860307644468) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 1022424877485293588) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 7010483406417541988374) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 112162668904506) (lf 12148170915) (lf 12148170915)) (node (lf 122609439695047) (lf 1022438072832983078) (lf 122609439695047) (lf 122609439695047)) (node (lf 974965) (lf 6936804522011184791584) (lf 974965) (lf 974965))) (node (node (lf 14698111115) (lf 86865713938462) (lf 14698111115) (lf 14698111115)) (node (lf 94298575369917379513745432) (lf 116561923440716) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311441649815) (lf 1130531063778312272) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852565098911132447113276) (lf 1044956066809086000) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606352326799) (lf 9371864818334892130348) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638576082975) (lf 126459138850916) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825364418639) (lf 990869989521489934) (lf 69825364418639) (lf 69825364418639)) (lf 3277079))) (node (node (node (lf 335897) (lf 3293511) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 113261777895476) (lf 12550758563) (lf 12550758563)) (node (lf 5167996939) (lf 936831192509579286) (lf 5167996939) (lf 5167996939)) (node (lf 1941707) (lf 7969822184643240591382) (lf 1941707) (lf 1941707))) (node (node (lf 10182836929063844724740) (lf 3375473) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 136351925076026) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 127558583386160) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 846766893926055972) (lf 1728691) (lf 1728691))) (node (node (lf 14832607387) (lf 1026907583170478110) (lf 14832607387) (lf 14832607387)) (node (lf 94905178124558541550600218) (lf 9150621000632472748108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384981) (lf 8560009903114404757516) (lf 14564384981) (lf 14564384981)) (node (lf 1148555359906676926) (lf 8117504245614475083838) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 35736342749201) (lf 138550008840236) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356260897) (lf 9371981942711529554020) (lf 35738356260897) (lf 35738356260897)) (node (lf 1144036915530088654) (lf 8191327224318187470862) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3359011))) (node (node (node (lf 9887652990688889487364) (lf 3375445) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062952877763674252) (lf 1026919678603984948) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132727140421) (lf 1022438072027676698) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 7674566195271317061658) (lf 7315693645) (lf 7315693645))) (node (node (lf 118209782145171) (lf 3391869) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930775) (lf 113257214492736) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133264076821) (lf 936852083230507068) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 8560118003799113007142) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282853150860) (lf 11543101484) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 68723570860085) (lf 9298185947122674466894) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733439131) (lf 8560226075896518934540) (lf 121510733439131) (lf 121510733439131)) (lf 3416479)) (node (node (lf 55528894275619) (lf 1135009369000722478) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362477601) (lf 1022421578413490188) (lf 4362477601) (lf 4362477601)) (node (lf 107598678076773038304280644) (lf 7674584206371291693076) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359023)))) (node (node (node (node (lf 155655) (lf 3277113) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 15301640238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369609413) (lf 1022435872199081998) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 8560280123490093989908) (lf 1908841) (lf 1908841))) (node (node (lf 113260302033034) (lf 3539291) (lf 113260302033034) (lf 113260302033034)) (node (lf 62126769446929) (lf 136351656640566) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028331806735) (lf 1022424878559035428) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523735087) (lf 8560289133987883630618) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707979) (lf 15301640197) (lf 50031738707979) (lf 50031738707979)) (node (lf 855785096552530070) (lf 1035953265466703936) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 52232775720983) (lf 1044959921273897028) (lf 52232775720983) (lf 52232775720983)) (node (lf 1024123) (lf 990896377800671280) (lf 1024123) (lf 1024123))) (node (node (lf 86441664369572614550798358) (lf 918828887084367916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738356244527) (lf 136353804124246) (lf 35738356244527) (lf 35738356244527)) (node (lf 139103053717709) (lf 6936696425724523053070) (lf 139103053717709) (lf 139103053717709)) (lf 3260687))) (node (node (node (lf 172037) (lf 3359043) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 9371783757939645825076) (lf 7046766629) (lf 7046766629)) (node (lf 1712327) (lf 1022438071625023508) (lf 1712327) (lf 1712327)) (node (lf 136355080093924) (lf 8560009908611962896406) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8043708259921224646714) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297806) (lf 124807186710576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1007735) (lf 8191201133424225517600) (lf 1007735) (lf 1007735))) (node (node (lf 120409073901723) (lf 6862999530218191224862) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297269) (lf 119860458373196) (lf 136901614297269) (lf 136901614297269)) (node (lf 999917878962176198) (lf 1044959922884509788) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139104999932092) (lf 8560136028093227171896) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 122606218076311) (lf 8486430109994477797420) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216672815) (lf 139653278580836) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913148743045081579550) (lf 8560117990604973473806) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244315))) (node (node (node (lf 1812045835) (lf 3457357) (lf 1812045835) (lf 1812045835)) (node (lf 24741897609229) (lf 8412670159695316156468) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 1022439171270885398) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 8191201127926667378710) (lf 1958059) (lf 1958059))) (node (node (lf 10182981059645284720644) (lf 3359091) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103915996995749) (lf 1144016568390123578) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430150867) (lf 1022431476971077688) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 8560118002699601379364) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684894349) (lf 8043735266125826129950) (lf 12684894349) (lf 12684894349)) (node (lf 105016045559963) (lf 116562057658446) (lf 105016045559963) (lf 105016045559963)) (node (lf 136354006221012) (lf 882782497342357516) (lf 136354006221012) (lf 136354006221012)) (node (lf 8523817073) (lf 7674737355146901635140) (lf 8523817073) (lf 8523817073))) (node (node (lf 1297071879269629968) (lf 1144008871808729132) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356162593) (lf 138001326563388) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144036915261587614) (lf 675621311187435540) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3227941))) (node (node (node (lf 9887797121270329483268) (lf 3408215) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 102266795671606) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 124805307564064) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 855768595756875802) (lf 7315497005) (lf 7315497005))) (node (node (lf 117659959222418) (lf 3506557) (lf 117659959222418) (lf 117659959222418)) (node (lf 65425170161703) (lf 116555749425216) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726246480931749908) (lf 990895278759051324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 8560289140584953397286) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636831121435) (lf 6862999537914772619308) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311917) (lf 117661971955796) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675162) (lf 5682272792713718054926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 119852807749678) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 1022435872064864268) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040484) (lf 846758097833033748) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3522863)))) (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 17046683694) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 1022405086275698708) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 6936669408524805292054) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957263) (lf 3318163) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 927843783054721082) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1044959919126413348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 846764694902800416) (lf 17114718415) (lf 17114718415))) (node (node (lf 10404369013426501148682) (lf 16643981317) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1515577) (lf 1117019159478976576) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 1044959921408114758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 1044942872669356080) (lf 2072827) (lf 2072827))) (node (node (lf 88521357615255) (lf 11543248940) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356211743) (lf 9150621006130030886998) (lf 35738356211743) (lf 35738356211743)) (node (lf 1135028616763703500) (lf 8560009904213916385294) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3195157))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 12080119860) (lf 1400875) (lf 1400875)) (node (lf 1777861) (lf 1022405086409916438) (lf 1777861) (lf 1777861)) (node (lf 892971) (lf 855766396733620246) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 3342697) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 116560715481146) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 124807723647024) (lf 44535523155985) (lf 44535523155985)) (node (lf 811091) (lf 7674728328156437577760) (lf 811091) (lf 811091))) (node (node (lf 10805797005) (lf 9371756724247253647390) (lf 10805797005) (lf 10805797005)) (node (lf 16644513974) (lf 13691125836) (lf 16644513974) (lf 16644513974)) (node (lf 999917328870719638) (lf 7674512144379207122956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523604031) (lf 8117504242315940200504) (lf 8523604031) (lf 8523604031))) (node (node (lf 105014031999119) (lf 9298113870836938735660) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866551) (lf 139653412798566) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245099679) (lf 8117423154432903200782) (lf 122610245099679) (lf 122610245099679)) (lf 3490079))) (node (node (node (lf 10403029131) (lf 3440975) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350157) (lf 963869283820683316) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698537163) (lf 124804904910874) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 8117504223624242528278) (lf 1663147) (lf 1663147))) (node (node (lf 14295670933) (lf 3506547) (lf 14295670933) (lf 14295670933)) (node (lf 101716973625493) (lf 1026932871938015296) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 1044959920468590648) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 7674728330355460833316) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832279693) (lf 125354929586206) (lf 14832279693) (lf 14832279693)) (node (lf 9224227824150619963546) (lf 119860592590926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 990868890009862156) (lf 52232909840411) (lf 52232909840411)) (node (lf 8389599297) (lf 8560226106682844512324) (lf 8389599297) (lf 8389599297))) (node (node (lf 2617548835) (lf 100059853537326) (lf 2617548835) (lf 2617548835)) (node (lf 35738222010401) (lf 1022401787203895308) (lf 35738222010401) (lf 35738222010401)) (node (lf 811043) (lf 8559964871516177481748) (lf 811043) (lf 811043)) (lf 3211559))) (node (node (node (lf 13758734477) (lf 3539287) (lf 13758734477) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 12214337590) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 1022424878290599968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 990876586591256602) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797335) (lf 3408255) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407757334) (lf 1026938369496236096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 1044959920737026108) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440295513) (lf 1044936275599491120) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 52229017165847) (lf 7822230229749414133804) (lf 52229017165847) (lf 52229017165847)) (node (lf 12685107381) (lf 125358553464916) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 7010438366023221690382) (lf 1810525) (lf 1810525)) (lf 3260681)) (node (node (lf 125906229436579) (lf 138546787123246) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1022398488803180558) (lf 14161633475) (lf 14161633475)) (node (lf 65427989127239) (lf 936830091722620948) (lf 65427989127239) (lf 65427989127239)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15436529831) (lf 1144052852273938478) (lf 15436529831) (lf 15436529831)) (node (lf 12027736550504384708614) (lf 1022418280415428628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 8559982887014198624278) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288604689) (lf 3424613) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 102262098100282) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945543) (lf 1022421580158320678) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584161841) (lf 972865486348222496) (lf 7584161841) (lf 7584161841))) (node (node (lf 14698143899) (lf 1144052852273938439) (lf 14698143899) (lf 14698143899)) (node (lf 66524816023607) (lf 139646433361984) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441748167) (lf 1022438075651555408) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 990906273405468720) (lf 2072701) (lf 2072701))) (node (node (lf 88521357582479) (lf 1144008871808335916) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956063) (lf 14630649946) (lf 69823350956063) (lf 69823350956063)) (node (lf 52232909938719) (lf 855761998687109134) (lf 52232909938719) (lf 52232909938719)) (lf 3326229))) (node (node (node (lf 204805) (lf 3162439) (lf 204805) (lf 204805)) (node (lf 3959808043) (lf 1135006070465888308) (lf 3959808043) (lf 3959808043)) (node (lf 1908953) (lf 846759199962005526) (lf 1908953) (lf 1908953)) (node (lf 614443) (lf 990874387568001046) (lf 614443) (lf 614443))) (node (node (lf 7748434236364146507923) (lf 3457387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 9298140900131284402234) (lf 33538930286613) (lf 33538930286613)) (node (lf 1513271052884082704) (lf 118753900298288) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 2056419) (lf 8117540257918819696672) (lf 2056419) (lf 2056419))) (node (node (lf 12684845205) (lf 102265185058846) (lf 12684845205) (lf 12684845205)) (node (lf 33539064422427) (lf 8486529206778466173004) (lf 33539064422427) (lf 33539064422427)) (node (lf 1549287205854937112) (lf 8559964867118130970636) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 140204511707358) (lf 7969876248729490063420) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 7010483411371519295630) (lf 125355869110316) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139650796044470) (lf 138555109113976) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699579599) (lf 8191237152325639897102) (lf 140202699579599) (lf 140202699579599)) (lf 3244321))) (node (node (node (lf 13624369291) (lf 3211601) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 12080513076) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1022424877887946778) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 720660605996105754) (lf 8389533805) (lf 8389533805))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846776247694688404) (lf 1144026463994478656) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698569875) (lf 882808887701962812) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 855775192826642470) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889287708812) (lf 138549069316126) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 35738222026805) (lf 13825343566) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584816600607743361050) (lf 8560145011103226118156) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162371)) (node (node (lf 12013838499) (lf 102258876825646) (lf 12013838499) (lf 12013838499)) (node (lf 4362575905) (lf 124803965386764) (lf 4362575905) (lf 4362575905)) (node (lf 1859747) (lf 720657307461222420) (lf 1859747) (lf 1859747)) (lf 3375405))) (node (node (node (lf 43433863667727) (lf 3277145) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688749) (lf 9298086854736732602422) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854107422429315212) (lf 1022438072430329888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 7674674281662374150170) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 3309953) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091751) (lf 1135026961187029056) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679573217476) (lf 972881979761164350) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8120901689) (lf 936852081955274800) (lf 8120901689) (lf 8120901689))) (node (node (lf 17044242358287) (lf 9297969755648862617644) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091067) (lf 138552693194836) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 8559964868217642598414) (lf 68725718556749) (lf 68725718556749)) (lf 3195149)) (node (node (lf 125356406513826) (lf 1144026463994478638) (lf 125356406513826) (lf 125356406513826)) (node (lf 55531042086981) (lf 124804099604494) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 8560117993903508357140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 14227767342) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295802051) (lf 1022425976594284558) (lf 14295802051) (lf 14295802051)) (node (lf 1071984270166999206) (lf 8560181044298291658772) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 113260302033034) (lf 3440987) (lf 113260302033034) (lf 113260302033034)) (node (lf 62125695672361) (lf 9298140897932261146678) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523106831) (lf 1022418281489170468) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 8117504225823265783834) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269787) (lf 1144026463994478597) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 16643981376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1022435875822960708) (lf 1761367) (lf 1761367)) (node (lf 16711876792) (lf 882809985133166640) (lf 16711876792) (lf 16711876792))) (node (node (lf 52231030431771) (lf 102266124582956) (lf 52231030431771) (lf 52231030431771)) (node (lf 1135011022429913260) (lf 119861129461846) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103053766861) (lf 8117261024846317568014) (lf 139103053766861) (lf 139103053766861)) (lf 3162383))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 102266661453876) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 1022425976996937748) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257893) (lf 7674566193072293806102) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 918836586081779770) (lf 12148170899) (lf 12148170899)) (node (lf 122609439662223) (lf 1044959919260631078) (lf 122609439662223) (lf 122609439662223)) (node (lf 958563) (lf 7674674284960909033504) (lf 958563) (lf 958563))) (node (node (lf 14698373275) (lf 10603577374) (lf 14698373275) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 9371900864724097204300) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122609976631447) (lf 1022438076188426328) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104127525053) (lf 1044957166320730160) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365609119) (lf 8043708252224643252268) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823216705583) (lf 15301738596) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232641437727) (lf 999877188910448654) (lf 52232641437727) (lf 52232641437727)) (lf 3293463))) (node (node (node (lf 9740061028098951397380) (lf 3342663) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 12550758539) (lf 9298086853637220974644) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 1022431474689376278) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 8560117995003019984918) (lf 1941675) (lf 1941675))) (node (node (lf 10182981044251920580612) (lf 3408241) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025196665124454420) (lf 138550948364346) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107603027) (lf 846777891659677752) (lf 6107603027) (lf 6107603027)) (node (lf 137454121795762) (lf 936838887815643172) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10805747853) (lf 1144001175226941470) (lf 10805747853) (lf 10805747853)) (node (lf 94905178115550791936065562) (lf 1144026463994773580) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043093) (lf 6936714439023520940044) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523849849) (lf 8560226103384309628990) (lf 8523849849) (lf 8523849849))) (node (node (lf 10625612834976808763408) (lf 139649520484396) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356228145) (lf 1144039658134306916) (lf 35738356228145) (lf 35738356228145)) (node (lf 1004422578034032798) (lf 8191345238716696985614) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424547))) (node (node (node (lf 9887797105876965343236) (lf 3424597) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 9371981916323250487348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1044959918455324698) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 8117288053041151606810) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 65425170178103) (lf 1135020364117164096) (lf 65425170178103) (lf 65425170178103)) (node (lf 48933972254741) (lf 1022431477239513148) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 8117423167627042734118) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 94565516558380) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 9298194954321929224270) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245066907) (lf 666610813397794830) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 55528357437477) (lf 1144016568389681198) (lf 55528357437477) (lf 55528357437477)) (node (lf 96716463925156082222497824) (lf 1022424876948422668) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 107598678076773038304280612) (lf 8560027921910960783380) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408175)))) (node (node (node (node (lf 548871) (lf 3309881) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 917550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369674949) (lf 1044959917650018318) (lf 15369674949) (lf 15369674949)) (node (lf 62129454243941) (lf 8560289130689348747284) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140973581) (lf 3244381) (lf 1140973581) (lf 1140973581)) (node (lf 91880723694654925561987088) (lf 138550679928886) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 43435743043599) (lf 1022431475628900388) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 747685502295261216) (lf 7449731119) (lf 7449731119))) (node (node (lf 10404224882845061103626) (lf 15435874309) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 828762948696850582) (lf 125351842578496) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48934106488855) (lf 1022431477910601798) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 1044939574134423600) (lf 1040507) (lf 1040507))) (node (node (lf 86441664369572614550798350) (lf 927836086473326636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35738356244511) (lf 138552827412566) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 7010483402019495477262) (lf 14832804045) (lf 14832804045)) (lf 3293455))) (node (node (node (lf 303109) (lf 3490115) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 918833285130879028) (lf 3825606697) (lf 3825606697)) (node (lf 1777863) (lf 1044959918052671508) (lf 1777863) (lf 1777863)) (node (lf 893027) (lf 7305658333195195957270) (lf 893027) (lf 893027))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 113262180548666) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092016033906830) (lf 138001326243888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974947) (lf 8560136014899087638560) (lf 974947) (lf 974947))) (node (node (lf 120409073868939) (lf 810734798640676894) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416630964) (lf 9371927886321861476428) (lf 12416630964) (lf 12416630964)) (node (lf 999917878962176150) (lf 1044959923018727518) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1139548160517701820) (lf 7674701319752812838968) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 105014032031887) (lf 9298086849239174463532) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672799) (lf 15435956326) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913288357382309134366) (lf 7674692289463813898254) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3277083))) (node (node (node (lf 2885787659) (lf 3490125) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898317) (lf 954862084565925940) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698520779) (lf 1044959918186889238) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 8560145016600784257046) (lf 1859787) (lf 1859787))) (node (node (lf 12147925139) (lf 3391859) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 954875276826345536) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 972878681226281016) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 7231970443788607258660) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832377997) (lf 116558836432926) (lf 14832377997) (lf 14832377997)) (node (lf 105015911276699) (lf 954876378217087054) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 891789696731316236) (lf 1794139) (lf 1794139)) (node (lf 8523817025) (lf 8191246189211708604484) (lf 8523817025) (lf 8523817025))) (node (node (lf 10625612834976808763408) (lf 12080021550) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592305) (lf 1022395190134030348) (lf 4362592305) (lf 4362592305)) (node (lf 827491) (lf 6789077440436839301140) (lf 827491) (lf 827491)) (lf 3260709))) (node (node (node (lf 11610988683) (lf 3424599) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994319) (lf 9297996782744185028662) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 1022418281220735008) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 882790193923751962) (lf 16980484325) (lf 16980484325))) (node (node (lf 117659959279767) (lf 3539325) (lf 117659959279767) (lf 117659959279767)) (node (lf 93694038668630720082395158) (lf 1135023662652096576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307530437) (lf 1022438074309378108) (lf 119311307530437) (lf 119311307530437)) (node (lf 113039213253971785714155574) (lf 846777889042399280) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 52229017165851) (lf 810742495222071340) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 963886876006727764) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029609626) (lf 5903633721598635327502) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178761)) (node (node (lf 88255274414891845003001860) (lf 524334) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 1022438071088152588) (lf 14161584323) (lf 14161584323)) (node (lf 1044961022799544484) (lf 855765297221992468) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 12215181474) (lf 125351842578478) (lf 12215181474) (lf 12215181474)) (node (lf 56630687948871) (lf 1022407285298987028) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 7010456384819777716246) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214731789) (lf 3342687) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 954865381221597242) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 124805710217254) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 855771894291759136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671579283) (lf 16643981319) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558581) (lf 1135033558256894016) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151126) (lf 972891875365814352) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 936857579513495600) (lf 2089211) (lf 2089211))) (node (node (lf 88521357615247) (lf 1026915279751872556) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 1117010363386036310) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 7674593210272011567118) (lf 1826911) (lf 1826911)) (lf 3227925))) (node (node (node (lf 319495) (lf 3260741) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 1026919677798383668) (lf 3154485291) (lf 3154485291)) (node (lf 1908933) (lf 1022408384944848918) (lf 1908933) (lf 1908933)) (node (lf 909387) (lf 882787994900496406) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 3359083) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579221) (lf 9298113878533520130106) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513254010252525584) (lf 124807857881136) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 811059) (lf 7674737335355692335136) (lf 811059) (lf 811059))) (node (node (lf 12684894363) (lf 6863008537417445982238) (lf 12684894363) (lf 12684894363)) (node (lf 16644513972) (lf 136353133035596) (lf 16644513972) (lf 16644513972)) (node (lf 1777753) (lf 8559955859918876213260) (lf 1777753) (lf 1777753)) (node (lf 69826975227999) (lf 8560226100085774745656) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122606218043535) (lf 117659287601196) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200551866527) (lf 16643981424) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612367) (lf 8191210130727875624974) (lf 140202699612367) (lf 140202699612367)) (lf 3522847))) (node (node (node (lf 10403045515) (lf 3457359) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 119858847760436) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 846761398985261082) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 8191291199919214952470) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 116560313360530) (lf 3539315) (lf 116560313360530) (lf 116560313360530)) (node (lf 846777897163571364) (lf 1035940071326974016) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134467) (lf 1130531062167699512) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 8560226089090658467876) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832607381) (lf 126454441230366) (lf 14832607381) (lf 14832607381)) (node (lf 9224218816401005428890) (lf 9298140911126400680014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961290) (lf 1044912086343614476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389533761) (lf 8560280156475442823248) (lf 8389533761) (lf 8389533761))) (node (node (lf 87650737709102135901454371) (lf 12214255662) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4362575929) (lf 1022405085738827788) (lf 4362575929) (lf 4362575929)) (node (lf 1876195) (lf 693635709696950292) (lf 1876195) (lf 1876195)) (lf 3227943))) (node (node (node (lf 112161729912970) (lf 3178841) (lf 112161729912970) (lf 112161729912970)) (node (lf 91277957943850287122137102) (lf 1135007169977516086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 1022425977802244128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484269) (lf 999883785980215322) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410071) (lf 3441023) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 117655261069376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510599237781) (lf 1022424880303865918) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528440295481) (lf 855787287454646320) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 34636831121423) (lf 8043591158634331406380) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 126458065109076) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398294605) (lf 7305586271203111387150) (lf 51133398294605) (lf 51133398294605)) (lf 3293449)) (node (node (lf 125906229502117) (lf 139646432968750) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1022399588314824718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127207) (lf 972858889278455828) (lf 65427989127207) (lf 65427989127207)) (lf 3375413)))) (node (node (node (node (lf 1204363) (lf 3244349) (lf 1204363) (lf 1204363)) (node (lf 126456052375714) (lf 8043600170231632674868) (lf 126456052375714) (lf 126456052375714)) (node (lf 12027736550504854511622) (lf 846758100450377748) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13282160193960349040680) (lf 720658406972850198) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5436088337) (lf 3457381) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 1116994970222854202) (lf 3959840803) (lf 3959840803)) (node (lf 114912858267791) (lf 1022424878693253158) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 990879885126139936) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550627475) (lf 774706001621647390) (lf 12550627475) (lf 12550627475)) (node (lf 35737953542185) (lf 113263388508236) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441748119) (lf 999913473130086480) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566557) (lf 999913472794427440) (lf 8389566557) (lf 8389566557))) (node (node (lf 105014166282391) (lf 112161729380396) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576148527) (lf 136354072559706) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451407) (lf 891790796242944014) (lf 69825364451407) (lf 69825364451407)) (lf 3162391))) (node (node (node (lf 335877) (lf 3211591) (lf 335877) (lf 335877)) (node (lf 11611234467) (lf 1144013269854847028) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 1022420479572934678) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 999881586956959766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1220629) (lf 3506539) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 125356808634426) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448525) (lf 124809065988144) (lf 14027448525) (lf 14027448525)) (node (lf 2056403) (lf 8560280130087163756576) (lf 2056403) (lf 2056403))) (node (node (lf 14832328853) (lf 9297996769550045495326) (lf 14832328853) (lf 14832328853)) (node (lf 34638576050203) (lf 1026932872743518284) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601495457816) (lf 693631311650439180) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 140204511707326) (lf 8117450201319434911804) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8191075032088930599054) (lf 126455380754476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1144019321196298398) (lf 139654620758136) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 122609976598687) (lf 8117504219226196017166) (lf 122609976598687) (lf 122609976598687)) (lf 3277089))) (node (node (node (lf 7453250302387237781643) (lf 3244369) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 136351522422836) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132458688581) (lf 1022425977399590938) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194637) (lf 6789122479731647971354) (lf 7584194637) (lf 7584194637))) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163456660) (lf 13825065024) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8043744303020015894674) (lf 1022424880169648188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 936839987327270950) (lf 8121147479) (lf 8121147479))) (node (node (lf 990895282853200020) (lf 139648580960286) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 35738222026797) (lf 136353267253326) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825607806998102042) (lf 7674728317161321299980) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195139)) (node (node (lf 12013854883) (lf 918836583665713198) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 1022418279878557708) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 6789122476433113088020) (lf 1876069) (lf 1876069)) (lf 3440941))) (node (node (node (lf 81604190059559036492267526) (lf 3293529) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622121) (lf 8043735279319965663286) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898083468) (lf 1022439171941974048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523751535) (lf 8560117997202043240474) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 139646432821255) (lf 5972893717) (lf 5972893717)) (node (lf 105015777091735) (lf 1144034160575987776) (lf 105015777091735) (lf 105015777091735)) (node (lf 990910679573217428) (lf 1022435875420307518) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 66527500640313) (lf 972880879511109680) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636696870935) (lf 7527091331768779194412) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058221) (lf 139652204838996) (lf 12685058221) (lf 12685058221)) (node (lf 1567320846287667276) (lf 5903651735997144842254) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3244301)) (node (node (lf 1026919682631049378) (lf 13825065006) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953868503918561476612) (lf 1022418280012775438) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108202919607636519910162470) (lf 7231970434992514236436) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 14630469678) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747289283) (lf 936826794463068174) (lf 117111747289283) (lf 117111747289283)) (node (lf 1044962122311188646) (lf 8560226080294565445652) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 13825597578) (lf 3473755) (lf 13825597578) (lf 13825597578)) (node (lf 62126769446957) (lf 125356540198966) (lf 62126769446957) (lf 62126769446957)) (node (lf 61029271347279) (lf 846766896543399972) (lf 61029271347279) (lf 61029271347279)) (node (lf 7449927727) (lf 8191291202118238208026) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738740763) (lf 1144026463994478599) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 16912449600) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 1022438074846249028) (lf 52232775721031) (lf 52232775721031)) (node (lf 136904768684216) (lf 936853181466918960) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 34636696838159) (lf 837764096207568940) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 125358687682646) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 720654008926339086) (lf 14832853197) (lf 14832853197)) (lf 3211535))) (node (node (node (lf 106663500726410) (lf 3522881) (lf 106663500726410) (lf 106663500726410)) (node (lf 3288670245) (lf 837768494254080052) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575865442498) (lf 1022431474555158548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712016103) (lf 7969714098252183502870) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 9298077849736501100602) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297862) (lf 124806918242352) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 8560118000500578123808) (lf 958547) (lf 958547))) (node (node (lf 102815008776339) (lf 1134993975837835294) (lf 102815008776339) (lf 102815008776339)) (node (lf 94300641436780481776779288) (lf 117661435084876) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 118211661586583) (lf 1022439175700070488) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105000063196) (lf 7231970454783723536440) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 87421577519247) (lf 113261241024556) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705567) (lf 136354743648356) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418591) (lf 1044913185855242254) (lf 69825364418591) (lf 69825364418591)) (lf 3326231))) (node (node (node (lf 1138699) (lf 3375437) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 8043735278220454035508) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 1022435872735952918) (lf 6107521035) (lf 6107521035)) (node (lf 1958115) (lf 7010609507207108591638) (lf 1958115) (lf 1958115))) (node (node (lf 83418980840614172431630340) (lf 3457393) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447603) (lf 139650460008506) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107619411) (lf 1022420481854636088) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 1044925280483147812) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684894357) (lf 112160789856286) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124557991190806554) (lf 9372062994310682837068) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885015) (lf 7674584201973245181964) (lf 16711885015) (lf 16711885015)) (node (lf 8523849841) (lf 8117540274411494113342) (lf 8523849841) (lf 8523849841))) (node (node (lf 1297054836638023696) (lf 9371981911925203976236) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 35738356228129) (lf 9372063007504822370404) (lf 35738356228129) (lf 35738356228129)) (node (lf 1144036915530088606) (lf 8560289127390813863950) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3178789))) (node (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763625100) (lf 1144013269855240244) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51132727140365) (lf 1022407286104293408) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 7674584209669826576410) (lf 8389501005) (lf 8389501005))) (node (node (lf 100066162565266) (lf 3441021) (lf 100066162565266) (lf 100066162565266)) (node (lf 31339772698647) (lf 981901273039798336) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995510293) (lf 972880880249536572) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 8191210143922015158310) (lf 7986798679) (lf 7986798679))) (node (node (lf 18144022454295) (lf 1135001672419229740) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738221977645) (lf 9298276019115222040654) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245001371) (lf 7674512145478718750734) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 55528894308389) (lf 112155286831150) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 1022425976460066828) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 7674593213570546450452) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440943)))) (node (node (node (node (lf 155659) (lf 3326265) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 16643981358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 1022399588717477908) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 5903651740395191353366) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731791) (lf 3162463) (lf 2214731791) (lf 2214731791)) (node (lf 91882494649641645491159056) (lf 139650191573046) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232104501263) (lf 1022435873675477028) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718439) (lf 8560036935707285307424) (lf 17114718439) (lf 17114718439))) (node (node (lf 10404368998033136959498) (lf 917509) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 855785096552431766) (lf 1117018059967332416) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65427317907527) (lf 1022435875957178438) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007707) (lf 936856480001851440) (lf 1007707) (lf 1007707))) (node (node (lf 86441664369572614550765582) (lf 954857684640202796) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 69823350956091) (lf 139652339056726) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353237) (lf 7674566188674247294990) (lf 16980353237) (lf 16980353237)) (lf 3326223))) (node (node (node (lf 565253) (lf 3178821) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 927840484519837748) (lf 7046832169) (lf 7046832169)) (node (lf 1908935) (lf 1130531059751780372) (lf 1908935) (lf 1908935)) (node (lf 1007725) (lf 828744798566744086) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8412643141396086767674) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 104460248924208) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7674701306558673305632) (lf 974931) (lf 974931))) (node (node (lf 8043618172539877081226) (lf 98966650126366) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136351858475188) (lf 125358016593996) (lf 136351858475188) (lf 136351858475188)) (node (lf 972895731106496662) (lf 666609713886167052) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139548160517701820) (lf 8560145035292481929272) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122606218076303) (lf 7896161321232462676012) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216607263) (lf 136354877866086) (lf 69823216607263) (lf 69823216607263)) (node (lf 122610245099727) (lf 8191201123528620867598) (lf 122610245099727) (lf 122610245099727)) (lf 3408159))) (node (node (node (lf 1812062219) (lf 3359055) (lf 1812062219) (lf 1812062219)) (node (lf 33538393350181) (lf 9371900851529957670964) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 1022405086678351898) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 7674728322658879438870) (lf 1859755) (lf 1859755))) (node (node (lf 14295408787) (lf 3424627) (lf 14295408787) (lf 14295408787)) (node (lf 103916265447589) (lf 981896874993221696) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916739) (lf 1022435875017654328) (lf 14295916739) (lf 14295916739)) (node (lf 8389566565) (lf 7674692301558441803812) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832607393) (lf 117658348077086) (lf 14832607393) (lf 14832607393)) (node (lf 9224227824150620029098) (lf 117661569302606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52233044189211) (lf 936825693676109836) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523751489) (lf 8117504248913009967172) (lf 8523751489) (lf 8523751489))) (node (node (lf 1297071879269580816) (lf 98963563118638) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362592289) (lf 1022398488668962828) (lf 4362592289) (lf 4362592289)) (node (lf 843875) (lf 7674521155976508391444) (lf 843875) (lf 843875)) (lf 3309861))) (node (node (node (lf 13758472331) (lf 3473751) (lf 13758472331) (lf 13758472331)) (node (lf 34637770711055) (lf 918834384642506806) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 846764697520144416) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 936833390257504282) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870386419851410) (lf 3359103) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93696104730989123407855654) (lf 1144030862041055296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 999902478013808700) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 936849882931986480) (lf 2039929) (lf 2039929))) (node (node (lf 18144022421519) (lf 7527082324569524437036) (lf 18144022421519) (lf 18144022421519)) (node (lf 11658900736126696718380) (lf 119860995244116) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 9224362949183415074970) (lf 675618012652552206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211529)) (node (node (lf 99517413499043) (lf 125351036977198) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 1022439170599796748) (lf 13624729795) (lf 13624729795)) (node (lf 1062975421309026468) (lf 882786895388868628) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3473723) (lf 548883) (lf 548883)) (node (lf 15436406946) (lf 138546787516462) (lf 15436406946) (lf 15436406946)) (node (lf 12027664488512300269574) (lf 1022408384810631188) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 7674539171474529533974) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 3514795) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 981886979388473402) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644899552838074382) (lf 1022418281623388198) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913457) (lf 891800691847594016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579275) (lf 16912449541) (lf 10671579275) (lf 10671579275)) (node (lf 31339772813353) (lf 1144040757645852736) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 1022435876628267088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056411) (lf 990900775847247920) (lf 2056411) (lf 2056411))) (node (node (lf 105014166282395) (lf 1035922479140831276) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356146207) (lf 125358956118106) (lf 35738356146207) (lf 35738356146207)) (node (lf 52232909938767) (lf 8117315068041846112270) (lf 52232909938767) (lf 52232909938767)) (lf 3277077))) (node (node (node (lf 581639) (lf 3293509) (lf 581639) (lf 581639)) (node (lf 3020251171) (lf 1035926877187342388) (lf 3020251171) (lf 3020251171)) (node (lf 1777873) (lf 82470016253974) (lf 1777873) (lf 1777873)) (node (lf 811083) (lf 936831191234248726) (lf 811083) (lf 811083))) (node (node (lf 12013756563) (lf 3391851) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 117660227125306) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396716465226540220432) (lf 124808529051696) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 679987) (lf 8117504229121800667168) (lf 679987) (lf 679987))) (node (node (lf 14832378011) (lf 9371765731446508404766) (lf 14832378011) (lf 14832378011)) (node (lf 1531963) (lf 138552156323916) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 675616913140924428) (lf 66526426882133) (lf 66526426882133)) (node (lf 115457101795695841518534718) (lf 8560280143281303289912) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122608365592727) (lf 119858310889516) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200551833759) (lf 16912449648) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245034143) (lf 7305793436785970806798) (lf 122610245034143) (lf 122610245034143)) (lf 3178785))) (node (node (node (lf 11476787339) (lf 3539279) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 125356405981236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 1022420479841370138) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 8560226081394077073430) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 846777897163571348) (lf 112157702848576) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430134419) (lf 855787289937690684) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 828753594659766310) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607373) (lf 10604118046) (lf 14832607373) (lf 14832607373)) (node (lf 9224227823600260169882) (lf 125358150811726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 8560117989505461846028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121098305) (lf 8560289163674697580624) (lf 8121098305) (lf 8121098305))) (node (node (lf 11208532131) (lf 1135007169977434158) (lf 11208532131) (lf 11208532131)) (node (lf 35738221944865) (lf 1022407284762116108) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892579) (lf 7674539170375017906196) (lf 1892579) (lf 1892579)) (lf 3309863))) (node (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 1144014369366474806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 1022431475360464928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 1044919782925008922) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 3473791) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091763) (lf 14630469696) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307415701) (lf 936853182742134846) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121032793) (lf 882808885621522480) (lf 8121032793) (lf 8121032793))) (node (node (lf 52229017165839) (lf 98967589650476) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685107373) (lf 14227996756) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605909) (lf 7674521152677973508110) (lf 68725718605909) (lf 68725718605909)) (lf 3326217)) (node (node (lf 98967590576290) (lf 13690830894) (lf 98967590576290) (lf 98967590576290)) (node (lf 1613893) (lf 1022401787338113038) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 999880487445331988) (lf 57731273252903) (lf 57731273252903)) (lf 3424565)))) (node (node (node (node (lf 1335435) (lf 3277117) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 100067638165556) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 1022420479438716948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004648) (lf 6789122477532624715798) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5436219409) (lf 3506533) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 1135009369000771642) (lf 12282405043) (lf 12282405043)) (node (lf 122609573945487) (lf 1022425978204897318) (lf 122609573945487) (lf 122609573945487)) (node (lf 7583965233) (lf 999887084515098656) (lf 7583965233) (lf 7583965233))) (node (node (lf 14698111123) (lf 94568603549726) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023605) (lf 927853680941187148) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610110881991) (lf 1022439175163199568) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566525) (lf 1044949469739221040) (lf 8389566525) (lf 8389566525))) (node (node (lf 122606352326807) (lf 8486421102795223040044) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638576148511) (lf 138553095848026) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909873183) (lf 936826793187737614) (lf 52232909873183) (lf 52232909873183)) (lf 3211543))) (node (node (node (lf 204817) (lf 3227975) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 112162266251316) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 1022424877619511318) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 1044917583901753366) (lf 1958125) (lf 1958125))) (node (node (lf 46732801122323) (lf 3539307) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661720085) (lf 126456320278586) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027440332) (lf 124809334456368) (lf 14027440332) (lf 14027440332)) (node (lf 1859795) (lf 8560289137286418513952) (lf 1859795) (lf 1859795))) (node (node (lf 12684845197) (lf 9371783745845017919518) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665770) (lf 9150611993433217990732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1549304248486510616) (lf 720652909414711308) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 140204511576254) (lf 8560226102284798001212) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1318945) (lf 11543642156) (lf 1318945) (lf 1318945)) (node (lf 139650796011678) (lf 139654889193596) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202699579551) (lf 8560226076996030562318) (lf 140202699579551) (lf 140202699579551)) (lf 3293473))) (node (node (node (lf 1155085) (lf 3260753) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674276) (lf 138550545711156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 1022431474957811738) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 6936696432321592819738) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 1026933971449659456) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 891816086956720188) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 990883183661023270) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282853200012) (lf 1144001175227334686) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 68723839311931) (lf 138552290541646) (lf 68723839311931) (lf 68723839311931)) (node (lf 122610379350227) (lf 8560172032700990390284) (lf 122610379350227) (lf 122610379350227)) (lf 3227907)) (node (node (lf 8338730055520019054755) (lf 12482723886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362543153) (lf 846753702403866636) (lf 4362543153) (lf 4362543153)) (node (lf 59930430971941) (lf 7674566191972782178324) (lf 59930430971941) (lf 59930430971941)) (lf 3457325))) (node (node (node (lf 81605370651179753903570950) (lf 3342681) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 35737416622097) (lf 116560447045686) (lf 35737416622097) (lf 35737416622097)) (node (lf 1695823) (lf 1044959918857977888) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 7010609509406131847194) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825475609) (lf 12482723845) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 15301640256) (lf 101717107859607) (lf 101717107859607)) (node (lf 972894631594852500) (lf 1044959920871243838) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136904835801273) (lf 990895278289027120) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52228882915351) (lf 100067101294636) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905971885) (lf 1144030862041284692) (lf 139100905971885) (lf 139100905971885)) (node (lf 121510733455565) (lf 693632411162066958) (lf 121510733455565) (lf 121510733455565)) (lf 3260685)) (node (node (lf 125356406571173) (lf 1026933971449659438) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953940561512599404548) (lf 846754801915494414) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563297027211302) (lf 7969840197942238478356) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408183))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 119854284357678) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 1022431474152505358) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 8560262109091584475156) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13825720463) (lf 3490139) (lf 13825720463) (lf 13825720463)) (node (lf 62125695672337) (lf 12214730806) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232238784527) (lf 1022420480512458788) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 8560226083593100328986) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738707987) (lf 14227767303) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552530086) (lf 17046683712) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65427317923927) (lf 1022439174357893188) (lf 65427317923927) (lf 65427317923927)) (node (lf 136904768684216) (lf 972881979022753840) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 52228882882575) (lf 9297996777246626889772) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738356244535) (lf 14362214486) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980353243) (lf 6789122473134578204686) (lf 16980353243) (lf 16980353243)) (lf 3244303))) (node (node (node (lf 106501) (lf 3547567) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 9297996781644673400884) (lf 3825541157) (lf 3825541157)) (node (lf 1630405) (lf 1022435872601735188) (lf 1630405) (lf 1630405)) (node (lf 16712016101) (lf 8117288050842128351254) (lf 16712016101) (lf 16712016101))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 9371864826031473524794) (lf 12282388643) (lf 12282388643)) (node (lf 8781587041621250719886) (lf 103360737280048) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958515) (lf 7010609512704666730528) (lf 958515) (lf 958515))) (node (node (lf 102815008776331) (lf 1144001175226794014) (lf 102815008776331) (lf 102815008776331)) (node (lf 94300641436780481642561560) (lf 963882477960216652) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 122609976533143) (lf 1044959922616074328) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105000063164) (lf 8191201146618365050936) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 105014032031895) (lf 8412643133699505373228) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638307647519) (lf 138553766936676) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825364353055) (lf 6936804512115580141582) (lf 69825364353055) (lf 69825364353055)) (lf 3162395))) (node (node (node (lf 1006739467) (lf 3440973) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 116560312827956) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 1022438071759241238) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 7674692293861860409366) (lf 1958091) (lf 1958091))) (node (node (lf 10182981059645083369476) (lf 3482023) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973740181) (lf 9298185936127558189114) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586579) (lf 1022424879901212728) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 6936804524210208047140) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832378005) (lf 113260301500446) (lf 14832378005) (lf 14832378005)) (node (lf 105016045559987) (lf 9372081008709192351820) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885013) (lf 846753699786522636) (lf 16711885013) (lf 16711885013)) (node (lf 8523849793) (lf 8191327250706466537534) (lf 8523849793) (lf 8523849793))) (node (node (lf 1297071879269629976) (lf 1135001672419770412) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592313) (lf 9372063008604333998182) (lf 4362592313) (lf 4362592313)) (node (lf 1144036915530023070) (lf 5903633724897170210836) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3195173))) (node (node (node (lf 9887797121270128132100) (lf 3490133) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 9372062981116543303732) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132458639373) (lf 1022408385615937568) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 846761396367917082) (lf 8389500973) (lf 8389500973))) (node (node (lf 117658348609682) (lf 3473789) (lf 117658348609682) (lf 117658348609682)) (node (lf 34638307581975) (lf 14227767360) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 1022435875286089788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 8117504232420335550502) (lf 7986798647) (lf 7986798647))) (node (node (lf 18144022454287) (lf 1144008871808188460) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 8043744303011894837332) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029675210) (lf 8559955861018387841038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 55528894341157) (lf 113254932676654) (lf 55528894341157) (lf 55528894341157)) (node (lf 97322144410151951708749891) (lf 1022431474018287628) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1062977070778040516) (lf 8560036929110215540756) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457327)))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 16912449582) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026937276964839618) (lf 1022401787740766228) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273498665) (lf 693636809208578070) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473615) (lf 3244383) (lf 3288473615) (lf 3288473615)) (node (lf 91882494649641645356941328) (lf 918836583665762362) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 100949364644900102929465414) (lf 1022438072698765348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 828750296124882976) (lf 16040911055) (lf 16040911055))) (node (node (lf 10404369013426501148690) (lf 917511) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 855784546461073558) (lf 1144039658134208576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232641372183) (lf 1022439174492110918) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007675) (lf 990899676335603760) (lf 1007675) (lf 1007675))) (node (node (lf 86441664369572064459407374) (lf 981879282807078956) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211759) (lf 9150611998930776129622) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980353229) (lf 8117288046444081840142) (lf 16980353229) (lf 16980353229)) (lf 3178773))) (node (node (node (lf 122887) (lf 3195205) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 954862082686713908) (lf 7046897705) (lf 7046897705)) (node (lf 1712325) (lf 1022401787874983958) (lf 1712325) (lf 1712325)) (node (lf 893003) (lf 846759197344661526) (lf 893003) (lf 893003))) (node (node (lf 10403111059) (lf 3309929) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 9298086856935755857978) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434573) (lf 124807320944688) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 8117423164328507850784) (lf 974899) (lf 974899))) (node (node (lf 10805797013) (lf 810734801861902366) (lf 10805797013) (lf 10805797013)) (node (lf 136351858475188) (lf 126457528238156) (lf 136351858475188) (lf 136351858475188)) (node (lf 999917878962077846) (lf 7231790286609372577804) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2089087) (lf 8560172056890246201400) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592731) (lf 116559775957036) (lf 122608365592731) (lf 122608365592731)) (node (lf 105015911309471) (lf 138553901154406) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699612375) (lf 7969849201842958352398) (lf 140202699612375) (lf 140202699612375)) (lf 3473695))) (node (node (node (lf 9597722763) (lf 3408207) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1022407285701640218) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 7674737329858134196246) (lf 2056395) (lf 2056395))) (node (node (lf 117110136283283) (lf 3473779) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 13690830912) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 972878682836893752) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 8560145024297365651492) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684796045) (lf 119857371365406) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029082) (lf 963883577471844430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398278171) (lf 972854491231944716) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389599345) (lf 8191291225207982391364) (lf 8389599345) (lf 8389599345))) (node (node (lf 1319070) (lf 837769590141796398) (lf 1319070) (lf 1319070)) (node (lf 35738222010417) (lf 1022399588180606988) (lf 35738222010417) (lf 35738222010417)) (node (lf 811075) (lf 7969669061156398088212) (lf 811075) (lf 811075)) (lf 3162407))) (node (node (node (lf 112711552835723) (lf 3490135) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 927841584031465526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 1022420480244023328) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 972862187813339162) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 3383707) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 14362001472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785989) (lf 1044938474623098940) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147497) (lf 990893079265738800) (lf 8121147497) (lf 8121147497))) (node (node (lf 34636831121431) (lf 7600869300864496861228) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399665325) (lf 9298140914424935563348) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956382669815962) (lf 6936651389728249266190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227913)) (node (node (lf 125905692565667) (lf 7516717102) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 1044959917515800588) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 891794094777827348) (lf 1892455) (lf 1892455)) (lf 3260721)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 126456052375714) (lf 139646433361966) (lf 126456052375714) (lf 126456052375714)) (node (lf 12027736546106338197510) (lf 124804502257684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227497) (lf 8117261029244364079126) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5435957261) (lf 3375461) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 12482773050) (lf 3557187619) (lf 3557187619)) (node (lf 114912858300559) (lf 846767996055027750) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584161873) (lf 936836688792387616) (lf 7584161873) (lf 7584161873))) (node (node (lf 12550660251) (lf 17046683655) (lf 12550660251) (lf 12550660251)) (node (lf 66524279136309) (lf 138546787516480) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110882003) (lf 990906273875329104) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056379) (lf 1044943972181000240) (lf 2056379) (lf 2056379))) (node (node (lf 122606352326811) (lf 1135001672419377196) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823350956079) (lf 126458467762266) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451415) (lf 846754799298150414) (lf 69825364451415) (lf 69825364451415)) (lf 3293461))) (node (node (node (lf 204807) (lf 3342661) (lf 204807) (lf 204807)) (node (lf 3959791659) (lf 98963563216948) (lf 3959791659) (lf 3959791659)) (node (lf 1908945) (lf 124804636475414) (lf 1908945) (lf 1908945)) (node (lf 811051) (lf 972859988790083606) (lf 811051) (lf 811051))) (node (node (lf 14161240211) (lf 3441003) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 119859250413626) (lf 33538930286629) (lf 33538930286629)) (node (lf 1513271052884099088) (lf 114357464334384) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 111830139851395718072385586) (lf 8560226086891635212320) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094669) (lf 837756396404949022) (lf 10403094669) (lf 10403094669)) (node (lf 34638710399003) (lf 139651667968076) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106603545) (lf 7674521151578461880332) (lf 48934106603545) (lf 48934106603545)) (node (lf 140203773386943) (lf 7674728343549600366652) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592719) (lf 981879284283686956) (lf 122608365592719) (lf 122608365592719)) (node (lf 105015844192414) (lf 17046683760) (lf 105015844192414) (lf 105015844192414)) (node (lf 140202699612319) (lf 7674728318260832927758) (lf 140202699612319) (lf 140202699612319)) (lf 3211553))) (node (node (node (lf 13624270987) (lf 3178833) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 126455917625396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 1022421579353014298) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 8560289131788860375062) (lf 7584194661) (lf 7584194661))) (node (node (lf 47832447049751) (lf 3309943) (lf 47832447049751) (lf 47832447049751)) (node (lf 828761849185206420) (lf 1135019264605519936) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569923) (lf 1022421581634715708) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 846767993437683750) (lf 7852433461) (lf 7852433461))) (node (node (lf 846764701211852940) (lf 136350046027806) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548349) (lf 126457662455886) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 7674692288364302270476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1729451534465302592)) (node (node (lf 11476967587) (lf 1144014369366392878) (lf 11476967587) (lf 11476967587)) (node (lf 4362575921) (lf 1022408384273760268) (lf 4362575921) (lf 4362575921)) (node (lf 1859779) (lf 8559982885914686996500) (lf 1859779) (lf 1859779)) (lf 3326247))) (node (node (node (lf 25840603766799) (lf 3227993) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622125) (lf 112162400469046) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132620) (lf 1022435873407041568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 6936804518712649908250) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 3539327) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957911) (lf 119854284357696) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 1022431477373730878) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121032761) (lf 891816085010481200) (lf 8121032761) (lf 8121032761))) (node (node (lf 52231030448159) (lf 810742498443296812) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021037) (lf 136353669906516) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605901) (lf 8117243010447808053262) (lf 68725718605901) (lf 68725718605901)) (lf 3178765)) (node (node (lf 125355869642914) (lf 112157702848558) (lf 125355869642914) (lf 125355869642914)) (node (lf 55531042021443) (lf 1022405085873045518) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 1044916484390125588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473717)))) (node (node (node (node (lf 1597579) (lf 3309885) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 837768491032854580) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1022421578950361108) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196226605860044840) (lf 6936696430122569564182) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 1144016568389730362) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967695) (lf 1022435873809694758) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225344864161882050265136) (lf 1044923081459892256) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550627467) (lf 837756396002197534) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 7896161338824648720460) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110881943) (lf 1044959922079203408) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389369917) (lf 999920069864292400) (lf 8389369917) (lf 8389369917))) (node (node (lf 105014166282383) (lf 918828889500385324) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451359) (lf 972855590743572494) (lf 69825364451359) (lf 69825364451359)) (lf 3227927))) (node (node (node (lf 335889) (lf 3260743) (lf 335889) (lf 335889)) (node (lf 11611234443) (lf 8043708256622689763380) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 1022425977131155478) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 7674674279463350894614) (lf 1941731) (lf 1941731))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 12483166266) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 124809468690480) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7674593222366639472676) (lf 1859763) (lf 1859763))) (node (node (lf 14832328845) (lf 10603724830) (lf 14832328845) (lf 14832328845)) (node (lf 94905178124558541550665754) (lf 1035940071998275660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1549304248486494232) (lf 7674566187574735667212) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 1148555359906676926) (lf 8117540273311982485564) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 35736342749209) (lf 136350985551916) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356260913) (lf 9150621013826612281444) (lf 35738356260913) (lf 35738356260913)) (node (lf 140202699514015) (lf 8117540248023215046670) (lf 140202699514015) (lf 140202699514015)) (lf 3326241))) (node (node (node (lf 42334217707533) (lf 3342673) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 139650057355316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132458688525) (lf 1022435873004388378) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501029) (lf 7010483408616565243930) (lf 8389501029) (lf 8389501029))) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930791) (lf 1035941170838618176) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133264076869) (lf 1022425979681292348) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 1044926379994775590) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282450497676) (lf 981879282806931500) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 33539064504365) (lf 139651802185806) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350171) (lf 8117504218126684389388) (lf 122610379350171) (lf 122610379350171)) (lf 3260675)) (node (node (lf 1351717) (lf 102262098051118) (lf 1351717) (lf 1351717)) (node (lf 4362543137) (lf 1022420478901846028) (lf 4362543137) (lf 4362543137)) (node (lf 57731139018789) (lf 8560009907512451268628) (lf 57731139018789) (lf 57731139018789)) (lf 3522861))) (node (node (node (lf 81605370723245044590043142) (lf 3359067) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 62126769446959) (lf 117659958689846) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523139599) (lf 1022408385884373028) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584210991) (lf 8560145018799807512602) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972959257) (lf 524295) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 15435874368) (lf 105015642841255) (lf 105015642841255)) (node (lf 990909030104334484) (lf 1022425980218163268) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712007896) (lf 999902477677985840) (lf 16712007896) (lf 16712007896))) (node (node (lf 34636696870927) (lf 837764092986343468) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091061) (lf 9372062998708729348180) (lf 16980091061) (lf 16980091061)) (node (lf 139103053766869) (lf 7010456380421731205134) (lf 139103053766869) (lf 139103053766869)) (lf 3293453)) (node (node (lf 1368103) (lf 1035941170838618158) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 1022421578547707918) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608413863) (lf 8117414150532183326740) (lf 128108608413863) (lf 128108608413863)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p30834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7c1f08eea95731c343878ab8a153198c0f382548bcf3ddc2f350a78a861c0a852c4c909f9428e215843107e5398e19587009c4f132c3614d8f9cc6389c0bc8d8ea143151c37f4fbd8b9a1a1437382070bf1203e07c8fbc8ed31da4407509f8a361c0a84ecfdd04dd426e2e588970fe6178c15f860906221c0284cc6cd0cbe172c38488970fe6237c2f282c309ca1c823ffc6e901ae23643ff82eea12f1fdc3eec8c70fb942562218f609edb0f846544e5b84723db26c3ce1d1b0e05e472d4853918e214a28cc5190d8542260f39088a1270a5415f50918e1e08e41cd833ca10b4094842508f899613fa846c2bf1137226c46387f6a11708dc1ad9020a1131b542e5866304ee08cc1b285e304aa421e44c88d90fb54216149831305d9420e3f388149f133e2435b5081853a42027efc6850dce081c7ef8272a1030ca416b507f83ce321a83ec21d194541a6834804290473e1441148a5914a2364428507b8a8614a283cc8c711351dbe46a876f008541de25b9039a072010a83ac921074624da839c89911b22392471c3a313d51e6e46d879a9197238c46586b692d741c44bf836112d541c61b1836b143d412e0e2904b0f3d41be04c81cca0db00b4271853f018641ae43a879191ba1e4243bc87711aa419a834d0450ed9419e3dc81cca0cb2db42bc8b28a0c715dc2ba8b20a0c3028406d505fa0be2d7c2ca8b8ca0bf165c2cd8b4ca0bb2e7c82dcb510b422e0a82ccaf50aea2b9a7dacb9d166a15cc5bc47799f6a1de282bc8d90ffd415636a88cd91b2233435b505391aa21da828c7b50f07236c3c1504f838a413643b904b91aa1ee2824c8a710293f5637285111faa17da823c859208b23743bc5043886a1bfa820cf6f0ff940fe29f877180861dc443c5039a0721dba81ec0ff0a7e12e481dc8772073235442d50378f0e1f2646a87c88e5b1c442c6872ca06b0d0440c855aa0671c542b586470e8140c680e856d0ca6136426b823f04760092817c1171ecf0dd47b3502d8e1a0a640828f750aaa206640c8827111140ae389868d0e75406e374901a9f931c547e450298e221634392486b91b221aa45ac67d095e18ec45a848ea04f209c40c50259002229e46388a69fa318ec7e888149f9b1c3c1cf8fcca0473e1446f50218e1e0e1c7e6501f87163d7a426c8ef10993f5e2e68fd6a03b192c35e856ca037035c1795019882617da80bc44708e13d6e38b8f5906a63d6c1559015855a3fa23d3c8db0f4d404e3dd90118ee2010a7acc7170ca209041218f58a01f1ee4403c8d5100d22d645a88e3109d202e448880aa01b131428947698ed21f6245cc8b90c753f9e38b86c105560ab47f3856ea0171c5c2b486c106a9238603c8dac8ec31d844705009881a11c2803c1171fed400e33a9002a00b08f41ba900380e2098243fc8ef10fd04ae38b824302560d4a800c58d0e513ffe1bc87170ce2163c3954f7d8e2e3df27fec0791b853fee05780ec9f9f1c5c1528fce9ff3163c23b4ff78e2e0a941d7834e9f87133426780248e7f1c5c39f47e19f861f8239fc3b30e7d3fd638b83b30e79113e229844f00493fce2118081095517f62e685fc9fe3175434784230c0d3fbe22388109fdb17542ec821491671da4459863a910f18ec13788b511c61f8a3b2c765110d3fae03882629103238c4404fe988ae3f9e22a80248893113422480249f073e0c4404fe58bae17640124849918e21227f1c125024e0092408c6751f511fa626185730aa51d8e2e9866b0bd1122e2e68811102a1d843b187e3114622e413a85fd091618ea3b3c7670fd13f861e782ec9fbf17e47eec7e51fb723644524fd9847209ba7b1cf630c753f5e20985fc9fab229c463886c9fa718ec4428fd1918e22e27e7c3af06993f3614c833c9f9708e414c83449f9315fc3924f238d3a1a5c7914fc7847209fc1374fc590fe3f0e47788de8fcf231c3f34fc1814e034a7dfc3c306413ef6192804310121dc645f87709f7707540fc4fb985f60caa7dbc7911f6b23743db411189a215a2087c111001a043a055c0ad01561b0a01dc03f007601240304fb3853e0d327d8c29d06113ebe28b86c29f5b02dc275856309b53eae0ea81f687db0fb4250c427085211c21f6c4a107d93ea638b823d0ca53e9e34784470ca53a3610f822d1d193e9611583cf06413e8e34c869d1d6d3e862ea8f9f8e261b0a7cec2cd06551f1e46e87c69f37075410b40018022001c0008043082a1dac41cc8db10713e6640888e30f593e5e3848f950aae0cfc43f86a70ed2237c3904f958e12203c40b87690eca237c44385550aae1a9431787209f270e8403c818a9f231c4433587269f1f1c2c37183ab0e693e367c5872111be1da440788c9067a18dc35b4f8b8c5618c435b833d1f13233446c88129f0f212c31d876511753e16477880e9f071d844784f579eae15ba7b4c5cb0daa198c7b44f81853e0b627bfc5d30bcd3df61a886430e593dee3cf88d50f0d3de638886710e5920963b388249eef10c437f4f75820a0d122d6c71509a216b422885669ee7174c20685ec9ee323c47b7c8e310213db614a833c9ed7172c7b4c1e70bc93d9e11e83509ecb041411c85550d6a0d127b1c8e311693d8638684c30aea154a7afc70d020a0d02476c8ef11d93d7606882d49eb715b436083529eb315b47abc4d709b200921f6c3ed0849) (ReplayFast.packedGroup 6 0x3f128a0c1f30bd1267e333899ea27f1d0c5d950258dce081c7de902505d944f61b58720a277173437388cca2730a7c1a751378e862eda7c5c68b1f1544d606884fc964f155c2aa843f098a2c9a58ec443087e2c720c5c3a7031544ce03c868b04e1404e80981c2a26319441304b6b898a130c5b5512f81ae1ba4806512d888601e43458490a2570a6419f418b888601e42ab818b0f662222894c2bf224f1fe435b5125888e170a891c63d0e75448606884faa23f18e42ad511d899213ea88dc40509f1446614f82d4a19f0dd4867511783e619bc2f65115889643fa889c67322230e04395510f86b608dc1a0510d889616142b6510b853e1b0a81cd03909693df61bc8f7ca21301540445107847a3eca882c2431f85440e21184a4a2031a3439c50ff8cea01c423b50fd87f2198444290790bc1144637f86010a66104428850fb8c121bfa87cc6210c02181431e90f2a1ef048c7ad50f583b207d2879c21303aa17a2878c4110c0d15f62be843920c143be1fc84e708d243b64248864a1d7189487286fea1d321bc45b50e78d8e131429a87f0a1cb1a3421584390c01438e26484f8a1c30fec41b8042a1bf19ac39245e78c4e179a86ac54509924284216843321a9102633684091efd43762c387288fe30fe43f850db80a6020286cc70121af10e438150d589fa14b4869c0a701c9434605780e4a19f08f41a950cd86e20d4a865cfc50aad43260f38f64a18f18347e5c6611f951fc62b987f10fd143160f982d2a18723c444087e89f8b3f1439050c18cce1c822bec4cb0afa103427c50bf86f20eda85ec0dd0f361d7a804c66d201142ee3388724a173014c04150b78c821c9285ac57d0996159a84dc5e120ef139c838c86711394186336840d1efd40f633885830e4940d64298884a06319c42c487249ef3163c7bc502d8ce2163c3925019898a15dc7f9c43f0aa53fae32387389fbf130c7eac4430aa51fc6273886311050a3e3b687f1051d3f2e1fc85e09f7f197c3904fad84720d127c6c6910e713e2e11988b09eeb3d8c45147e9887e1fa27b2c6d52135122e345848a9eaf1a3c7f94e5b806a41da713c715206123e63879034916b10f445a48ef87423d9246ec7091f19236e2e68fd491b30e7481648d78e2a3d5a316c62d1f15179e2e985e691ab17347ef48d3813640f2468c6e52031233e1158fbe91931c3c7ba48c786d241c2462c7151c4d22fe3878e5a917b00c483048b98cea3faa450c39b1f951fa638687e8912b145c7d645fb8b9a17ea1a0c70f068117862e585e0818300a406045f78b9a17da0f5c02b03d507a601581e8880300b420043fd805a0ff21fdc02d07f50ffe01683fe80cb009c0324067804e019a030c02700c1018e013806280d3009c03440dd8062037206dc03101b5036601880d8818b00a4062407b805e01ea03ec02f00f901fe017807e841700cc105420d80660832104c0330411032601480c8841f00cc10740c78052031a061c0290185105e01a8416883300d420c4415806a105220ec0350839106e01a841a8bf317342fc482991de20a23bac8ef0ee91dce477877290bb23bc45047fb91de1fea00cc8bf003120ce45f88328f9722fc3e5477d917e1df23f7c8bf0fdd1e2645f8788907f22fc42e483d917e20fa3aec8d50eb920c646a88308fa723543e9479f91aa1e7a3c9c8d50f25209e46a883c9007209c40147f9904e1fe23efc8270fbd1ece41387b287cf22541f3486f912a21ba433c89510cd212e44a884a8f6322543d848b1918e22e244cc8c71189074e46c81d28feb23643fa486391b2218a449c8d9113120864108892906f208441b4891904222c243ec82110f9217e410885e9087208442146eb91221baa457c891115d207e448881e8fe322443f847d591221f523e6c8910f9922ee44888f88eb723743ad482f91ba20ba3acc8db0eb1223646d888c8f9f236c3e746eb91ae1baa35bc8d30d6d22de46886b69057233c35b482991921ada31dc8bd0c751f0e45d863a8f8322dc31d43e790560f9a3bac82907cd074e3e181d28ee71f040e940438eea010a3b6c77300851dae3b680428ebf1dac02140198ebe00623aec75d00311d6e3ad8018a1670fe433086d308d6017413181df0bc9428e47b8734867b1c3c19e43458e1e0d1219fc70f067d0d0e38783428e431c2439047358e161cd22abc70d0aad156e386855a8aa71c342a945558e1a15522acc70d0ab1178e2e585e28bcb172c2f2502f8bae428a802c67520093d9e38b8f66a03b1c5c81750018e224002088c71502213ece38b8fb28e7b1c4c39e473b8e261cea39cc7130e711d0638987408ad71c542b545698e2a15a21aac71706a915be38a856e8acf1c542b3456d8e2a15b2394c7110e5107762ec81dc87e7175c1f946078baa181a2f4c5d30bd117ae2e985ea8c0b175430246038baa180a300c5d50c010d3638b834c869f1c5c1a743518e2e0d421a9c71706a517b62e985ec8e571c4439547278e221c9a392c7110e492ae63848ab8942b1c5480e47598eb2006202bc08100aa015c32949c7808603043c8876c92cb271c4b289f104f2265a4b2c27f050a25924e3cb17142a09dc4e350b18d8602e485650af8c9a090c12086c309a7134c26a8024a15b1934856506d81f641b2856c64b00b63f92855ced71dd60b947174ea1a1563a841ee8e90a157)) (q (ReplayFast.packedGroup 6 0x476614e8306a3af19cc39551d581f6028428580dca3a7229c41551d1809e02128e7c7930f0d473605a86c2a397028406151c983b207e28e3c0c1238b003403051c385ee1b0a3bfc7cd0efd470605180c2a37f1e748dec79101851f1610687cf0f8946de02391b6a37741143c247438e862c128dcc2e514e146de03e8785208a018a8dac04900c204343d38776a367013c04151b181a246be0fb82d8a35b0a4c18982be944f28e44cb835f153925e6513835b12f146ae0278072a3532dcc2ba8b96a34f3f0c27e51a59f1222fa8cac0a501b14636047808d1d2d462e1678332a303013403e5177813602446c2516585ba0cc264fcd0d193e17d4693514989c2030a7ccc7cd0ed92dfe17d80ea94cf0bec1984a4d949a299c36b8b7e949b1b243658a4c904320843d2496b847209c24b4c1d103d1231e4b588c706ba0d9c4b44273874208e47c98f990681062613981890b0e43065da90c1176d451e38b918ca1831d1c58042118d1e08443034f6781821e443ce4d8b875a2c9e344873484e709cc2c38188949705e46c5499f86e60a7c393864306a506fe1c881be84e706242c28581160216bc2d9855f176a453454385710e1209cc8158f6716960d3c4cf8a4b06ae1c844728b8716ea2eac52c84c10f5f0a4c89d427387221cdc5c380d716b22dd45988a0b0d9e199421e80790f5e063434583d907c21c8447387e710a609cc24a841122c91ebe34587af0f5a1f9c4298761092a1c8420883d7164d06260c48b98a03f1b3c8a34b6b89824512551c6cf2181277e15283b1232a465a1a7c3510c921cea0c5c2a507620d3a0c4c571031606242c6858f154606248a481891602277c0c581891602407c5b5510f8cc24352859c77d0f29407e444902703160624580838106fe2afc8878b1d12ed2dae4449027157e443c8bb8726963b0a541ac833e93bf0e541c589de94270fbc26d49cd887e11aa0c4c18903162c042c6858f139a2dd43f48b30939b221483c83790b1e16347c88bb70e962dd45988ba31766130c33086d307f2462c3f8496394b22e8c0f389bc837f035c37491a2831345340c58571031216342c781bf0b722dac2a9843f166106fe58e91810aa506260c58b010312040c2c6858f06f2220c4359057150e0e444b185b916d62e1c06b86e90a2614cc0df87030e4e0c4432182ef05220d4a4b1c3791f22220c3fa8885150e1c3458e87270c861954339835305220a7c4b18b59174626f42e58f8a83132c04543818b0ae216342c78379139a11f42dc8188837f2dd48a28bb283132dac44487b3110621ac442884920f20e447c88b8701ae1ba428a8189038206fc4868b7516622e8c21f86610da60fe423485e10bca08a472d49cd8316163c2c68571163a0de4442884920f21d943868f9116b2282c5ba8b3117461a2c2e586610f863e2c11889bd0ce642ca4b1ca1312c6273436a831306ca45821bbc67306ee1c9a477c0af01cd062e5da818b203e2c042b8870d157e282c082835d1f2a23ba0c5cb010316463e3a38bb683174534580854b02c61d1c0c5501f9602463c80f51a386260a4c17751a1872a467e1199132a33b0ca48bd519b847a0dd41a6518f8e8e2ed280fcbb71602463c80f519981ae0bba80fcbb51112409c55f8a0b06ba08e480f519787621cea8cac64906a9464e11c8f5ea3230edc39d518f8a96058c8a6818b1769463615286c2a31717848c4c53321f5461e1fa85ec95472dd426187e9154615528c2c1e70daa178a8c1c639068946062618b74a2ff1abc39a517d86c222fa8bdc29d05a945e61c2873aa2ef19cc4de51758ce61c9a8b9d1230e4d45c636c88cca2df0a9c10a516d874208e4464516b86521c0a8b4c6310e41459e14e832905a5458e082834295470414551516183ce0afa8a6c3b1054a453439d499f8cca267a8afc4c30aa943561fc85e4a01b07cc16c418b83162eda7d4c3711f652d2e1b8913885e30a7c8578fb283172a1c178818b16022d2c2c58fa90b861a445c38b3101ae1ba426290191106415c4358515201a1044299915f22c13ea686a91609697040c17885710b222d2c2e18b6b0d22111c7d489bd16ea2e1c33383690d9e035c374872111ce239446f87e710d621fc28a8553082218e43199165141609dc1374fa986ea08f433a8fa90d7e0d4a5a5c5b916ea2d643678fdf0eca23a480289bd0cce0da43904b27969609ca4f7c4430d161252178c3a7072227ba0c5c571150e062c2c591630b862c9c34888831112415c43587b316022e1c06b86e9098a14540c4841105e245965a58a0a85e31ba41ef82f0a2c716e42648b1d0aae221444488530f662c045ac8a0b00f21a2c24a818f08220354296854322c31d445d9418b8ae216440c585c316d61a442aa888320ae21ac5c380d70dd2145480684110a662dd48a28bb322bf282c5a582f106221c0a5a5c1ff040e181c5d5418b88b216e45808b4b110a1f9c429818b038206fc487890d16b2282c03c868b225a12e442d876f04f6080c1394b4b8aaa155c26184431695062e5ac818b1415457640186b6a2b701e421e827522b31d9c31d5157900e0c9a8aad0af06a5440e3479102a2a718d42a9513d8da2199c89e51518cca2cc28a7c3850e794536324835502820d328a5c04f004945260828abe94971b443678a4aa28f1994390514581ae14d428951438cca) (ReplayFast.packedGroup 6 0x3b5c1148f01004210cc9968ef4a3db010490084e323d94a3e2198ef480770aa46548cab251e00ec361532d87ca10642f78214807f128c041403b9e02088c76b82f91de60b749908e2f0082027c01080ad016e37a4733817b01b21e743c8803b1df610c401f932b83ea49740fc53278d2e12e201dc041264238bc04f80d90f3a1e4401d803f8562030201dc041264238bc04f80d90f361ed43ce9045007e00840fa8245264e138477e803b038a3a4201dc03b0296351a993d3211c5e027c8df528fa51e32a465580ab1bd20b7415884331dea4c9c994c4391df54c9e9908e2f008248043c7879b23aa4c962168ef6a51f00840fc8627066546f694781c28a7714ec8de8874a647084c76b5321995232ac905531f842e3b5a98ec1a1039d4c6e04b846300c54c660248062a62f16e4970504b81e2059482580daa62b132c2b652b3893a021a3d1c80b0f4546fe07791bf25654c4e23091f6a6230644477530f808e4c36045807ca617482c07353098a1e105217ac2f50d854c1e2658568a60b00d43b741d983b20aba979c1a925e5471e82291c6a607119c03153018062059480952ffa4164b5a97ec8cb114617f297dc03507ca438297ccb2d172a15dc5d352f781a60b1c36152f581ee4702979c51f11dd4bc601481cd0f6e1ee43c8876f0012030a977c48702ea01f2976c26d00f54bae241807ca5d305e4134807aa5cf05e48c051f1805247c2972c02901f647c224fc1ab21b50196023846300c9125e24b849f0ca54b8e417883aa5c31a443a052df86b20e2445f50658b723e32831c3eb081d3ed683190651f69418e8318fb4a5bb16440a08f90a5b706a4477477f8a16036a033c0670efe25a296cc0a305760302958c221256141360e2904d0a714b5e28f80e6a5ab00cc2fa876d0faa0832969c0f1014a059482580d8a0d7030c291d06b0a7102ce29180b301cd4b46264854309f9001641e9011000a1052967c1c51f6e030a966c02d20214b2e026807aa59319cc1c08726982b30542fa8c22a58f142c62552c387920f046544cc5a58632a41ed8cc4a58b2bf43058afea5870f441ea8ca4a583014c7f252bf8c9a098295ec32924fd4aee54b92a7873e0e345384c83871a0e944954c19a54e320c66282bd18314ae60468c06a56f20e420b52b581de4ace05080d8861f1afc0cf8199061d4ac616f8320a54b182c5a0507da54a41f464852af81fe03dc61352ad85fa085a955c04f01014aa60498b93809201825c8c09d011e301a5c7c5d30baa2e4c5c88b8ea54f4a9c60e82b718254a9e15c82bb190d4a96114822318fd4a86950876aa547024c04d8be6a38f1e448e352a18f22032294fc4f708de103a94ec2d124fd328e94e8cc1043e328a94ec22d0446324a94dc7a101b53036611850b18194a46049804925214a66051906ca52f22c440a8342a52b346434d8cbc9623182c5885293812601240b2929180c21de63bc81c4a51f1ed43cd80d8a51b118426f8b20a5170c6450e5289a5122e8430a8baaa51318343088ba2a50f3e143f952858bbe31c2941c0f101b5333601a8031187d1be637c86f50dee333237cccd10df2349a940c6390ab149fe2e985d903f1426e33083f9213549f663884e318ed49ee24e91b2a4f313142aa5277915e1db2842c6e7071e3ef41039084a4eb347c34e8cc0a4e7081c64c5043886e410a938c42b0dfd49be36a85df057d416e397905f20b549b69368c6b07ba31a2936c3df07c23292624cd0f1a4a142c624526b8e9a2afa934c0a924cf01447f252659112409c19f52638242047401252618d2216fc3a047718ee214e292fc3e509c6106429d883d10f13eee7dd925124bb19bc7bf525b8a4203a292cc83310f1495e29286c2a4ab1edc3c880c0a4a71ee40e5525183aa07d2927c2130c0d101e33684070bd93d6e09185851eb53f9e3608fe6a49b1944120824311ad492e1fc922ca493112c2b35247804207e2922c3730e4d490e26486c2a28740642bb9142a483079c89348d18b9a234291fc6c10aba158c7ac8354a47b1a5c247523b8042084a91cc5af0e813ab674b8ead07863a8a7f3c56f08ae3f9a91bc5631eb5419e3b790669f4f17547d35235850a0952849c31d21250d36152834c9ed70fe47b55233916220aa893d1ad0526449a918c6270dfd48be83c8884a45b1784234922b909622727bbc4331eed1a9621986fe8d431a9c35086a520ae21ac177851324530c442998702a44f104c46d52258e26488e14e86c2a44308dc19e51058d8247f48828352a43f099413081ed047e009290ec4cb0b0244827d8c3291f61486e20684fea28319bc8a042f18e2e0bc290cd20b01ce039428d921786021b0a90ac0e7076a03a2909c9af136a15d44e0521184da0822907c08d07a2059c0e1520d81d2482e05980b10d85482620a88430f19481e00e920583320202901c52101cd480627180a1018911ee31e864708e911ce23d864108e547fe15082a7065547f6155824106a547ee06091f98642202c3cb51f787ca030c8ed83fa841717d410551f5804e025c3af51f38126009c01880a123e346f43b54877808200fc43b8538a3df0b4406951ed83ca0ffa8f5c8430f4947a63468740a3cf0fec41b8780a3cb10dc21a91e38dfe0cc28f0d1db018542d622590b4a3bf18f43238476a3bb15348da51db906e1e625c8c60b1721))) (q (q (ReplayFast.packedGroup 6 0x4d361c08f90a6973e445b85349889616142b5534790320d0a9a2c1d504294d0e2de91e8a683232c3fe82eca6430d64990533f834a436a01fc505007d4cf60d98086a677084c01080e8a6733dfc0fb5333893a4cc60d690b8a293028c07d9148a65f119c8db532d82ce4b2a994c63d0c920972992c7cd0f791fbe3f787ba89e313c4361532385420092990c29525be4a1c16050418cca10fc2bb846885e70a6417990410679442e38b910aa63f163c3955309823e046c7f2528f887a11a293dc08d0f721e1c0e5839700fd148e97380a50a4509c633f82708d531aac354863aa477173433c88b2969b251c2de8b4ca40319ac39551f59f66190c39551ed89a216bc2b34ec183ce3b0246dc4130c1a236a8eac5b70e7946fe05091bea39706540d1856aa34f0f9424093089ee703bc8e54ed781661b0a72dc2fb01c932ae80888790a79271e8229318906749dc30e40ad808e02b23bcc66d1ee503760b181ce816b09b499040ad8116018a01fc481082900ee3bc8062801701349754007a65a00ec04f8de9234e02d477d80ad000e271c77c4007816a3bec6f4800709c63bd472d8de9013e006c06e80af1cce00fc05a8efb000e138c77a84e11dfa469c01d80ad005240443ca80c105621dac822875f0f0600840a584271a8e3bdc0248061048a07d476082bb1dd6002c13292051b2d09960bf92ea80173ee47794007807e02b48d38de90076027c8f880c3006a001c00587951dee1df441984271dea4c6c90083fa807f02b406e80af1cce099478080b51df6469c6f48e9123aa3be4655803f1de9396e01a8ed6995700a401d801b084e3bdc65586971cb547566f480ad016a3bec8d3803b013e271e2178ef509c647c401a84291ded02b605a8efb1bd2475427184e11dea3bf40568e910136271a056c42f029602b28eac2651e0202d477d91a71bd2027c061879910fa42ae37a853e8bdf06cc93d40ad815a351a06ec2651e0202d477d91a71bd200ec04f8e2f0062037477a84e323e217bc284850b1dfe3bdc2148ef90136025c0488e911a8e365c25181a1236517be37a853a81bb38bc05a8efb234e37a485585ef1d2242ac01880290076027c2178ef901361d7c80890670f361e5443c80dd018214f418982b10dda0ccc77550ab8a163b5a2f7c5ef1daf109c77b45ef9c5e00c405a8efb234e37a401d809f0bde47543ce879b0f22030c2708efd0296351c8fa89c7885e3be22f7cde904ca3c048d38e2f006200a401d802105ba17bc4e38d471dae365c2178ef90906024420d884300853b5e01082651e020b742f78e2f234e37a404f91ed1dae42ac1738ef30656067c15891b3018211f43c78839083547b616e923a938f008416e821305ba38bc01891a71bd200a401d809f215610bc1958ef90562025c4e345ef8bde17d498f51cda0223dee3dd81c4816b02d42158ef6816b02d421a8ef8816b00d48e68e91234e37a4014803b013e026c982875f20221ee43cd879501820ac48f68e2f251e469c6f4802900764734748809b260a1ee401a809f20221e5406082b123da38bc0b28e67016e02d47bd53218bea083a8f6d1cd1d22026c8d380af1cce07348f681c4a627058c0e2528f81b20b7401a803b234e37a401490110f2a4734748809f0182404c158831306563baa8f6c1691de63ee475051cda34e37a421a8ef9264238bc018842b1dee027c2188ef5251e025c6a391cd23d94a3e014803b013e4c148f8877b09ca3bf40a581351a8e399c92fc049263547b60a591f709ca3bf28d3cde901de469a8e6c46123d932ae23e848109063bfc6cb81b3010509966f4826501f64ca2132d3291bd24734132932f013e00ec21b8ef925ca026c748814b1dfa10b42198ef726263bd2132cde9195232ac92f80ef04c9497e6a3925f012e10dc77c525fa4be027c6f491cd007647c292fcde908724cbc77d4265a41638ba12dc25b0c860992900c4611a8e47b60a58efca39b00d4992403f813603dc01d809f0036138c8f892cf006a00bc0b1816b1dee365c01f8efea34f4c847174f7b995232ac36145ff816e473218fc01b0042469a056c0971df100ee01d8eeb04423b5c6548cab063e02b48f6431f80763bac1108ed700420c7c10a45239ef6036218fc03b1dd608bc78084331dea37a41108ed7264238bc02085ef0bfe3bdc9008efb0a46142c18f925ea40300ec77582271d8208bc780920100424a3c0fc86210a9200ec775802104423b5c00d8ca91956134c8f6528f80760a8c16a52018042006c7e1803b1dd6088476b8ca9195647b6010821305521b0a01dd3211c5e4ccc77b803b05624cc48f68de908663bd42919328a3db00ec1518ca9195602b436145238a16010490084e30a4500ee01d802126464ccc77b803b264238bc0108ca919564cdc77d850b23da176c94782171dae10cc77a83e5015637a427183ff105a20e43cd8419040a475292cd2590a714a3e01d90f9065947b69908e2f004232a465581f91d82087476b82170bde02ac6f491ed251d4cde37e832ea3db0f94285841910761e4441791eca66b106497183fea66700ec010842d26454cc601d802126473c041119322a4ab49540e2532d995232ac055403b80763b041148f01085a4cb2997c4e3251d4cb601d8ec104523c0421c8ef71df6027c9908e2f05ba010428580dd0f4220f401d8ec1043a) (ReplayFast.packedGroup 6 0x2472a15ca41134a4d7c5aa53d3a7a62c744e554298b5e1ce2a13c3b50e754e662db83b302524e62a12c6371195508e1c4838b1245370603c85a31b814fae4ee93eb155550862db941f82324d225a6cb4d128e16e44a64b4d82c616fc5a6541d888604141c5859d11f1505e1da9416a83704149cb5419850a09fc4b04f67814203bc7b3538ba716493a289c0d50a2512ae1c3935e80ab0154255528f8d1a18027c3cf87251d505e2de874093c308dc1ad838b13c150562c98552a823174ca08541387662d2aa08d10b053e193c2f6811f03e2134a6d3c18100ae369aa07c3b320394a2e18e928a8fe3130c3f8540d8712249aa05c44b08ed5026091837102b945c62e69170a80f1e4c42d5405822e0ef25a5c11716952cae2bc85751655135e26b94038c961b0a9f6c2990d9e4fb2a00c29f215e433226bc2a109ad4ffe1bd90c4a7fb1b3c38493fb89824eea31bc6370d660cf29fcc4510ad54fb626093eca7ef1d643bb4eefa7aa3bba9c1c57527054fd60b2803aa19b0a7c86653f387f24a3a8ccc6e923314f6e1fc93daa7e310f445853ef8d1622c29f6c6e911b94c9699281eaa7d709dc8cf53e9872a44ca9ead3d51e11411e82384b2a7cf4e5c0b587e88bf319e430886d90bf1414682881c480770124049803a9d5f0f0c1ed8eae9ecf3d9c06c5255814603dc92a53e59f6e07129f1c029005a13a29f0c5ab111a215a9efc10527414eee2e693baa7bb12bc9475071a0e217929edc4e9139a02ec02e8156a7b31c3c14c908b0dd23e229ebc3f90da6172c21f85730cb641e442488b11f961a4c23453d5878a3a6a9e9c38904720d02915d22b1399424e33483590d92079c1fc9093113617929e8c5cd0d0622c29e7c4d10d854f3634188b2939b15cc4e653cb855200929e4c559278f18e41a053b98d924ee29e2c3cf07b63aaa9e1c09b20954d1e9a39396a78346ac0ac53bf902615649dec63511994eee37288cc9fbb09bc7ee85f8a773173436c88b683bb0a840ee53b7898619fc11c870f0cb64e5c9d486ab0d664eca9dac68d0c054ece387888311122334813863706894e5e2b99396a763041447c53af8e1e04149d4c573087e4ea275ecebd1b22061c71441dd847607729d6c105088623e29bfd1b302b94d469bf812c93c3130c0828573087e4d447af45ed8bda10cc2f4493ba22e10cc8a0492593c224ec1c4892493c30e2c1ca89e0a75715cc9c953a99fa64e5a9d3ce9d1cb205f470d53a5a2664e84754c8810fc5392633488b09b13362470f81871d5136b60578e5a9adf36b472481751add36b60b8816d1b59441e1b79106a74713846ec53a189861674221855aa73f16743f4539d82ea35b29cdd24d1fce0d4a76cc2071db14e661aa86490e814d062e686e7040e4d029c9c6d307f24e4c9cbc4c3087e15629cac829112d4e4e91785e4a72318f4323847087d30fa4207538f8c42180a9c6c1651d354e1631090f90bd7109c2f54deb9e1237ac2708f0692cf4e144b389c8a71710840124ec186ca3b029c4c6470add4e1e7e98558a70b0a1413b8a16978318445e05383898615621f8c3f109b5402e80586510ad5259e13f8966a7034df421981f50bd14dfe00f84da916f1c3426188ca90df1ba42e6841325fa22dc173886f0a294df60fa85ec8bfb229c2fe43af854a0ebc1aa537b84720a649bcc20726ef0bb413793758fce20029b9c68504fe42729b8d0b9011201541a9536f814e039a9b6c68b04ee08cc98044d9889615aa26bc6c105463fa42b7445588aa498c2b4856b09b2115c012445589ae11542b3536b8cea11e29b4c44b10214d9e01183ef26b507760f681dca6cb045c9b1c29f219d4d869b086c10acd4d862b5856709ae0b4c0f69262a603110c8acd15922654276103909d26014a5e3879296a6bf0d640f39221250e424a9aec3590cae4d743b49220a32f0d9413b823321510d368cb864906994d760f382372469432e21f857721954c063058fbca1e3214c3f3867f00f244cc13a869d03fe43c42495221852a0d7c91046f78daa205440990790fea178c37b82bea2b71a2c8ad52fd8b9a4bf2978c0f725e1455607893008c9f1c5c8aa40598c9e016293dc17324f514ee07d853a80cf087403352d584464b52002c03500094b3e07b92ce89d713ac35251fb81f247ea8a2c6e9228942be38b90ae916b196c45a440786f6101a997c08b265d148e0bc8522a097029482540b5844602d2132c09104c94ba602692e8a3e703c48f9520f81fa483a91bc55d246d2dae3748b6a8fe31b4c3f8535b8d1a493a96cc0f925b1002e048800aa5d7024497552ef81224bba3bfc0f50efd01960488064a52703c4949535981ee030a8dbc08b236d082e111820a8313164c0c447438e961d0a8c7c753231d44fe3a2913e8eeb173c3ba41d38ba2074a3b9c5d10ee50f9e2e783e6a25b19b4896533d893a4cf298fc37f263d47d61b991f4863f033c18f4969843a25a2888c66b22214afe31f92bea6af0ca48ec48d18d0623428c6c091231945de04e9176917b03bc45e48a18e1e228244ac3eb11294d561da9260a6a7075410940598bfe0164096434d87620d32991c2a326454d4640b87650ab14d3e32a8b750cba26bc32d8b210cb244b45bc50938d96424a896c58f222141ae07d906a91731674896440783e622e4203823f0476009415180cb05b1)) (q (ReplayFast.packedGroup 6 0x2b3c25e810321720a543458079095e196c1a28c051fa101563878385031624fc38886c90986041458093df276e2b6c56786910b724c7c223867114620a548b6881322e22bfc2118f5700aa3e9a6d7c18b284636bc54b8379069936be0c589eb160224fc36486ed09ba0e84a2e854915de14d436d943515ea515c56d8079010e36baa1ac4c1074204142cc9435276e0a54567931f1461517698b8adb27be2bd42c392390c8e47b29efc3a1020a4f7c9db8889159e409c98f916d052a28c2a1ac70f19f24ecc466855b1026460aa11c18b28462c1289bc74f226d50ce345843d116550be1d88a96a7d34fbc44248eb820a15d47af8817204e1d9447593e8a7df110c9f7542d8e761cf4a15c6910b85508e3a793eb83162c029f4c7210c5e4e0a9e6c64904c149262c29248a797048422b856ea72717349e6528b8b2e25328c9c6151741458e22591eca2b3195c45850939f0a458a7f5c8a30bf13dae1d091929c832cd45ae84af176920864108a3c83174e4c0c594350ce60e04a2e4ccf854e4f2a438c11910e11cfe39f942902322daa1bec67306fa1c9a665d44728520d245b5c6471e49208652c84af148116a641085a88e7f0edca2345b588a216d22f0d4650c9647b20c5c18b272650cc2f0873f06f2161c1bf874b21be2b144e18b3714be424c5d445b58b6a15aa438c5b102211cfea2785e18bc2062c1bc94348bc3062c1ab93930d921bb426e873f0bc20cb494583830b0e3dac2a488711306288c55a8a69098214d436d8ccf1996449c0f390df157521c639f85e12726062c1c185870dda4a2c7b5887109ba15241968b6b02323fec8ac897d123a26cc06b85351c812dae9c98feb0ad521c694593930b2616dc9f4893914462ad4534839101ae2dac14986db05de200c43853e9a72616dc2c9818b06ae1b248ac897d123a26cc36e838705322dac260942510d1456637684dd0a92062c1c1928b065a50cc36490df22b2130429a8ccb28ce4f6450e90931509456653f8387285d3dae1c189258b0e39da3f2c2c90d851cfe0c593930d921cfc49283830b0e1f944c189b312ea1c3c26086db052a258496f8813119a172c86f89b88fcb4e4c0c589250706161ca1986c90eaa510ca2290df2846518c3f2889322b23daa3f2d4230fca204c9f5922127d209dc4e553eba8464fac49c53e990261f94a168237285648849f489ca9ed719a455d8f6b1445518e5508a3d26be2cb2819c1192065516621784a4a49b175c2ec9263142924960c5837f28d2062c1bf8357272650cc3a89443288a2cd45618a0f16ba24944ac86690e1e08dc13b843d0d1644cc3f186379ede18dc7b14da78ace05042b7473f83164e4c26885af0bc20e0c2c38da70acd1786a31818b831643749c9418ba89e1cfca2885e12726048c86686510462062ca098f250ea20f5c5458a0f12b22e2c92684c10b2616cc8a28b5d10da3c9e3f393e89e4b13442d7856e9cef47b46d3c64728511cfea2794690dda137439f85490ea2283c5c582770a6a3bea39fc5e12726048c8fe818b0e2a50cc37684dd09a216bc2b786410ca2191c32590cd0e7e0cb494593811e4e39dc1f48da728b23c920c5d39321ba062aa34c7511381062e2f09393289e048c0c545e18e961782a33ca77164a13049ec54658e2a134491145e18eaa2edc3aa943528ca2afc7c88755272650cc364870f137a2a1c5988ba30cd20a6484583f90bc213045c387270c7a50a2a32d4350eaa4e4ca219423157e4e4ca228f910eaa50cc8acc70f137a2cc45d1895514162d643348237087a172c13b9158a8bb161c39551598d164562a2bc5b325c151267c29220a847508ca2453938e964e4a9e9c5cb16593a4e211868f249d36667498e3102da36629c9c755176e1d549e99393286a50eca2e837728ad5176a1a837927a5515e261870d0d920d347c88a8714b22e8c4b189bd0dba172c1b29126a7271d54a3393d3286a0dcc4cf92451f22040c39486550ae204ec5cc8ba31f02077c9c951a184ee4682443c5cd0d0a081c44353d38e964f4aa1cc5a517054f4e9e994568ddf4b7c50845e18b9620544099079119a1bbc2f053d3a86e5174a1a86c90e1e51949e9943b0986519ca1c82950eaa2a1c1c089bd2116204c40b91710eca2eaca2087e8a8cf50cca3353d386ae50cca1d946727a650e41c0843f0e1e1d545058955137a0e2496f8277076a4d543348815195a3e2c5ac54678eaa2cc2a32d45d28c70dfca1a546181e200ea9e9c38b020a4e5c40c93d2a8bf205c3b287e8a8bb50d4a1b87270ce618f47c886c90e1e51743aa8a87137a2e645d186dd0532422c26185cb1f115176a19873b076a1d544de8b99166227844aa545b937a09dc5055459928a0fe44a8500786f2401aa12c70f1ede5092a29c68928a5515e3aa8bb69f073e0c7ea5455872e2772a29c68713f55146a288a5d06ca2702a28c36706d225d2a27c7430ea22ef2a26c1130171512e1c68389142151264ee83951271511e2d7873ca88b16cc7c65443876a4752a20c593220150fe2de873ca86750cc3a88755176a3ffc55f54378eaa2afaa19c751286e50cc338858f0e56437c1c08755137a29645058ba307124d7aa1ec75512a950ee3aa8b98a8731d5452c5437a86a4c7e338931ea86b1d44a19c755176950c61b88f5aa85f293c5c2935f136550b6496895126be) (ReplayFast.packedGroup 6 0x16cc2b35485895a3d82a41c4f9028e13f2a40c5430b8542ce8598f72a8ff16fc7c6547d876a1cf2a3dc4c90a8614aaa3cc5bd0e7151de4298494a8eb011c03d544fa89e2ee43a38bbaa5ab074496a547386f24002a38caed07f248aa920c36524813dd67ba8fbca8df081c58a517180321eac085515ba27a0dac0f3915b11c944661b880d12231298626285951fa9293683492a88d8f16548a14317a2e20c5c58345ed9f6e032218bd44f0ea217b45268755062e163436586c714c117b68b885ed16f6513c5c0c37f200129368b885ed0dda293418b8b80a5d302848f85239887e22c28c2c76324a2180a88ac58d2401435636990d484cb0134132510f811e4ba26d9c6e11b653f2e38a92389ec3161488a4bc38da6443a576c6d31f9512ae3319184862f17b48b8829915da1634a36900121be0d5c1bf8bc3062e3d842558615211a1d544cc4aed95da1d545be44aba2e22c6453284ab13914236331918503ce4232a36c58d22250bb614c82ed212151ae31e87389fa308e47e89090a8d344ec3e04bc3961e1d545e15467873a249a490c39b12410c5e18c83171475518e3a0863d0e4d3d865328755147518ae261857503921c84315862f119a220c7b051298b9644a2a2ec4d1249150ce1db873c8bd74d4c2f550eda1da11aa7c3c43d1f0d50a690580e49e8f0e747a3509185324242894c1e72251508e11c833c90e3161c43851839ede22048c153f18b024c1a9dfc25d04c207b40128fe900a215b28c1d1830ab54ee633293f0a6c3191c23c53438e1e08dc32e88b0a3a710c427f50c3a1861cd27c1d0b70b363e0a8cfc3f509fd28e651c837b132d45c63a4874b8e962c02530d0df14c143f686f8ba2a1bb108c29850b78d0e166c39a4ee5a16e15aa6d9c6870b421cd2689c5cd23a63ef2364c8a71f79113613c919e831701b4226847680ab062c02a85ed14e117e6225858526c117b62f6942306f2062c2fc85ed1a260ecc49f94231f222bf46d98af50d922b6c83290dc8d93062c6d98af528463e4457e85f90bda344c1d9893f0d9216747728acf0fe24e7c37a90fca1bb2bbc29a85990fe245c2772c5ed1ffe508a689c18b1a2536ce0c594231dca17b25b5cb6b285117b66d983572846062c54b82990bf20e14364838106fe264451883172442204c3fa82bf03be079c57e866b0bd936ce0c594231f222bf42e59343152e0a6438786dd0d923de456790dd15ea130c46688291106225c3f48db30b26440457f50dda1ba508a9a1c5f900aa0ee2940c239204548e62ea93ce9e8f0a64386810528ae4efc7a351e98f6a071a811c33d20461c828b4c23912c1456e3fa82bea2a710bc23c4feb874e17347f551378cd24ea23a1c743226e2ef2176c2071026415c1765145898613045c15049820a2d42534ca69075227720e4c8e511be233443f9152838f071c01e81c890df1a0c43745fd8bfa21b23b0cf6f0ec245a419e48a1914241247de50e9823216d2863c23928653fae103915a9e8f4a041a24ee58a960cd489645f98316344c2fc942306f245ca1a8c379022e0d422fcc18b0bf2344e6898b069c931c3c11b843d1c9136ce36490c699f3108c86885308bf3062c02a8a71152e0a6467c859323d22bfc2fc8aef288e27ac57a8b01040e4ee47f545f9831633e42c991e915fe173402a8a7105321c3c36e86c9098220ac45385f899f3062c02a8a711b663d1c57a8cf90b6e4d0c4f58aff0736081c10c8ee49e8f062c02a8a71053240ac57f93b9114617e658089eb040e17e26d9c18b00aa29c436e86c9127e0e747a38af519f24c5c91c85af15b627ac32380791e4a42e46d94cf98e1e062c37684dd0a9233e45774f47873a0a6438784c3020a515c2ad88c98c7218d47c488c899f3062c02a8a710a6a33e449f85b71e8e0e6c4f54cf9853214d426086dd0d920e748a28cf921d1515e1ce8299020a4eca7d9c3731f66190c9225435874222faa17cfab06154fe632b8279230a421c85453eb8e922c1a9f4d44515b54f7e0f39185277b226c1615287852a08dc0f38343250e0b0a9dbc3a5244147b601093809b17167c8618d8aa2e33ffc567512d95ea2a5c888c37921b9439e4c886f78cc61bda819c37f0e553e9e2c390de9b5f197432d899a8def0a541af922103ce1bda689c7491601015602a874927d532e638585cd0d0248ca21dcf85112d0156a11818b160e01541da843b15ea161c2db90328877062ca118055160210ec8038a9713d608e49aa8adb0cfa1c3c36486ed09ba130c22188db0a922bbc29a86db0b2a344c98f858f14620a5491985cb15fa44444c882791971344e5808adb159e12f425787e91a264fa246dc3b5287d10ee32e865b0cae2644567912d15f90156a11818b0d921bb426e893f1b5e0e14a1789eb0e1e08e402a854915de130436d843b15ea161c5808f5714620a5446d8103068a204c46685cb1b83437c57e48db91b616cc9fc48db831627ac33f86db0a6a13041c2893f0d922b6c2d18dc10e6e437c57e85cb11b620ac8788afe9b8337042b5845701113d5e2c38c0586fe1ca221dc6db0982062c364859908760a54518931f06fe2b3c87385e19f222bf221dc1050e1e45b49d98813277a156a088c37f0e4d01560c58daf13d650bc11c870f070a24fca11805515ea161c2d784d10bc247b42d69249022228c421d8adb1602)))) (q (q (q (ReplayFast.packedGroup 6 0x16045bb45b5865a2e6c1188ac116060d642da8bbb0b6e510c8a79101151228345d6831305db1b9c17645b5865a2e6c08c823115821cbc1c687191772161c43891130b6a2e244df8b5b0b1348847b88db2866318cc5dd432d91da522c5dc823115821c3c2c486550ce619ac33889bf174a2ecc59982370b9610fc1988b5b1c922e2477584c512ae4d541968ec715124d0c3e082990dd2205446692210da6296c5c08b769c93525c198d48b177216243388b33087e19ac5d285cb04622b0433989bf046e2ecc31e83310eca19f472488151fee2e24a3c8957020a16742ad86b5295a0d127fbc5890caa522c5dc866b174a172c3388b33087e08c4560870f0ce626fc11b8bb30cfa1f04449863d06621d9453085950ae215cc45a8b770822104c5d686010c1210cc21c84ab0a02034452d4fdb8b3a155a489c5cb22b118d611c913321063d7a2c4d48b177218d44df823115820cc43b2891308862d6ca3f8f8d12ae164c08285892225244e31a89bf29162ee41be8a5b06621d941188ac11fb62d6c7fb8b89122608c4560943f0b7a2c0c50683b5176644041ac82390d1609fc544826f17593fdea458bb906621d94530857122253f6e8328eeb28fe255a775cb89098a0cc43b28231158204149d9855a8c6b18d4581491392ae04142ce85890e4918d61188ac11226522c5dc8fdb0c6a10fc2218b3316b640c48328b771712130c9ec8a8926aa3bac4ab4fdb9fb63fdc4ab8231158208dc3878bb30cba42dc458881521162a241da935528fa40aca1f8b5b0b262eb44688b88a16f522c5dc83310eca172c2e686b1174a2eb486f91010ae250527fbc23115820d6c11b810507163d7c40a8ff726862eca7fbc231158217343588bad288223e27edcec717653bae1188ac1020a522c5dc83310eca419439293b30b11244ea45891317713b1e33f8a0c922704448148a5b0dae2dda46ec06d08f11c6638c944e8f871aa485b472d8d621a8c35586b311b90cc6581915f102e2c0c1188ac112262c0c198881704622b041be89bf046e0d6c7ed43318e5a2eec5d9833127b62ee2198cbb304622b04506867f04720a5452d86b30e1e0df44df865d0f860cc498f8b32866310fc21e83309227296c96f8a0c922315dc3904331a9262d6a196c38524c109be1cd9091040e420c13742498b5e5172120c2ab04820d52118c911141a244c9e789bf160609dc12494b304620ecc7794231849208c47fb8a8912264f3c4df8b0304ee0cc452d832d06263baa198cb030662513a489d3cf137e2c0c118836506d2296c4cf8bb892230de4a4648ed97761cb658186338e9a2eca124cb0322be09245448b0304624f3c4df837906623e448fe8a5b065a2e940fd83650626079c76343318462267a124c95716064f3c4df8231141a08cc489891113be2eeca27874d06f24444800899f1ef23e4452d8b9b16662ddc5d286d5049108c61188123173508c6581823106f2457a118c33102062c0ca5993cf137e2ecc142823114b60d947794231a79e26fc5818bb3050a197438694b31f52283411886430cfe3bcc656836917724c7c3968b3327522dda198c11f0236045c581863317761c34a5993cf137e0d241a583b1151228341198277176619740e788ed06ca0da452d8bb9263e2ccc21f8887175a1a347d09367004a3ce419882d291db26fc5818a0d04ee255c47690db01ca4dc6717816d1b2d23b64df8b03141a09dc74846338c66167c08b895691c308cc13b88868d5b4dc44704633a95e040c1bc872906f21c34a5993cf137e244c48885710b1e16242c68633166622145bb88450cd23e445d286d307f2522410893d70c3d18ce43f88ed0aae155431986ad0e6952cea598a0c9faf1a0c7eb54b396060e544ab839717760e3c544811713bd52c625f855aa92b52545dd54af977252563a28bb2a79f522c1bb8bb8a2bf52545dc45898ae2457c2ab8b77087e1624599523d8e2a4f3a7edc33d141a0e2458148d18d06104c2e687c11ec63f6c427923d11a152b61d08a0ca957045c8664fab819607dc7c04f3983e23eac303842d0c0517ae346928f0bd6180a6fecdfd09ca3ce2a54c5bd22013fd62de8ff49ffb16747fe4f938e1e3e4a9b6c39526d94e269c48740a2db1314082855a9f271674082844327de20544428881a2da1ad42ad47ad820a110c7c987ad11023dbc2ad86b51f59529e3648884a18f1c3c86354a588e2055423a54a380aa2deaa50c1932171527e16e9352a93b0ed4815549b84ae025412a549981fa0734807d00f0641440e33a8470a1bb167491542498b3e187a108c6390491038686e842322060844070844e9f0f0fe47c353ef84724fbaa4bd06516b54ece2cc8b88a45742542ba8fc4a2ff4ecc2ad44e989860fe42b984e891eb1c2c343843d1162205447a917f0679187e21f8573098619841fc870b0b9652243f487f1110a220c83c88491162218c576846b08d21a042748229012e03ec30f4fcd87f248ac5e145fd81aa07fc28ac5fd0a293e2638582991f123f327c1c6e31f0552563a98bb2a92751145cd54918c1623529cfc60b11a149de93b939ea08304149cb888520f22124820548f8af22bb48398720a91b2ee4a45cbb327b71d4c581524f89864f6a20fc41f249d41061fc8aed0d2e410293bd03511710926124846a8c3f49dc30f54898fd248bc5e1548788a2) (ReplayFast.packedGroup 6 0x1a7414640b5993632c43228385016a1cec09287311a0e325495ac4371a1132660cc81ce992b1f443c2883b08524cf467f8c010bea082c047800f002e325420c81630a0603aa05acc9b0c8a4ad417d8cf3016a32620e8c09b038902d617d8cf305ba1f440e880f701f631c4681842b033a4b5c67f801b016a484621c8d08816b02d40408c0083a30bec67982dd0fa200a42e985d9261a4dec68492ef24220744644927f03ee0b348838cdb27f230040478cb0a7f317542eb8f2718b20cdc55e85f519fe128c2938424a42348441068c010bea06cc04384a319fd4dee019937aa733099c658537b886e34043b59355813a32c2986c21f19614ad616e8c9b00661e740148c3d01de4ad4658821f02c6073c63880990ed54bbe01982230ed54b06019803119360bf461e51e3829a1c9a7f1c14919b53d9607b80c0994b011c977930d1a0212342148cfe993f04547f24c999a0e1d043988124992b17542ec92ed0436326a147c9930c160a3a640c08d01322fe25e0c60d0461249e640816502ce2fca1decc37014e305a092c3bd178204944938125077a0e147f14125a6aa0ef41c2864d0d7e0e6c1d3838f12862a7c092835499270e441c3893c877b0ef49aa4c81986205e45fb4c6b8bb2175c02980a900492ffe11b902297f73e147b24a63836202e203dc9c500f5275e96589c58f061ed40e143bd942217545e085d904360ef41dc8c99040e4b021decbc118d6271409283bd195e436c1348bfe938b17545e0939913ae193435f8355077a271465282e5186e066c93649c58d7e19341aa85d5040e275c1348277138a4d8c531831317f6067c9364c6b8baa17645e0821b19262c1c2ea85d91782086c4eb83dd19293056373868507364dea062cc9f0a7e21d43c880c5182a30aa4b3c96718d62c624ebcc811782275c21891e2a7b7174c2eb85810b0a103a9c4c5d50bb2085a640c5d90ba632049c481f6a4fb4a545835273a4fa3042640cb0724e6275c4b38c80a79f18fc9e3c727029a1c92640c5d3198232045d450afa15e31f2093c3d707b231a2092c125024e3f929ccd39913e543ce36990f29e4b3c9465d53b3982e4a6462850b78c9a1afc85b5399a8de29d29c4cb0724e74b2494a5085833e073a4ebd0850baa2f042ec821724e5249e4eb89f30722249a9baca9f073629d27f1cbc10c9a1afc2ec85d713ae27cc1c389e31fc60d52842cbc10c1242129aacbc115194b062ea8bb0a10b0ee41de8bc10c9a1754a559084a4e72c1c5d88a11151a0e3c9395295a31e2ef2842cb0714be2ec4508908515194a162ea85d30c5149863ef8256887712ac21d92209ff3192c31f8ff89917322c5ea84631911457e5f184651a014566634824d18dd453e5ef8cdb08c6338a879c65f291d435e5e98c69049e31925facc2f17ea05b462650d5989e31441278bd0a16f4c241a950b187ea13f27edc4431fb5320664085df196141fe1b5907ea15f4a14632508f828604bc856503d857647ea7fbc02b044e419a46ec64b0c7e23727f0c29510513c9660b84e31961331631f814902961caa5e2c6bd0d7e1ae40a3813521612f065e085d50ba62f1431492bd06522c1c5db8ba914be1d4c5de92c913860a140f38c80978b2c1c5e08bb70ba617545d48bb10c161d4c3aa8bbd04624b2419492bd1386297c0f38c909783174c2ea8f25176e18fc5e287270e021c945e08cd1160e0f7c0a68c7c978317545e04c6b93e609e44cc4bc7827203340a790ac97832f0430a860b178d2f062e985d517812f163808bba97832f045e243cf998a31bc63583cf18d13f6694a8d289faf066c0e74fd5852a1b5411b81e72152425c15f4f3f991e177c6824f3b8c961af42e9863f0bae10bc218847709f6103a526cc7117c6316404980f714993ce623e80868df31c1437c82309e4f02bc9604f25a1ae18a2783d4a304613bae11993f89dcb03dc0e14bbb8e862eea763c74304610ebe1218127075d27a602a8230931f27a413c898e9c932c043a28b049bff13248a34bb9854a42bc5d9c117075d2eb633786210bd12e961e68f069737150c37f4a9b95322a743a78a9a9713031400981ea96ef4dbc8ce4b5ba71e19bc31090f28bd718842f54b338ea208c2094c12927321b049c44b0388ca121c8db48a38d160a641c386e9040e135c45188a91ede1d9c40190911fc23f62560d01b26ea09d2544cf3b1bfe138c79f4a5ba5be1da48cb4a0da78e3e5a4dfc1ed1e71255e1c5859d0f5a110c11c8105283a156c1ea8f27110909be342826e8c6721fc3588fd48adf132c2c0948689af1b947eb43318e2a500c2b7432d8e2a13442d784d71e4908c61968b9b04622b0419889570c66522c5dc85872226437c4df8ba50cc628345448b3314b60a5436a922103ce205440990790fea43542f282c316ee0fd405d908e94b70cb45cd948b1772161c6028a5a9513522c5dc832d207a2e6a506c3570e5123b636f87348e33158c39c4633846252b456045b5999e1b0a198c32d173616d41988bb90da21b3c3668a5b16ee2e942c084cb01a2102c27f4331865a2e6c08c8719160616dc19845b5865a2e6c2da8a5b0c663d5c5dc46338c66525238cc5871dc918ce1968b9b023208c456085b7288651148808a8916b628345d682990d161b9c10386330e7e2e22319c32d173608c4560870f08264bf425f84c10ad2)) (q (ReplayFast.packedGroup 6 0x5940b68c5918d63002146c5d30baa4a22105c0a71fc902d631f87248027341c0098d05016a31642a6864b0d7a159c2e9863f0bb2082c9649033051d082e325863f0026082c23c8d050d7a159c1468fb4851f07ec6448b9514a6079c4da428d80261af427c8d05016a3164105864b0c7e11e4683854d0ace2ca421a915e8417341c0098d05016a31642a6864b0d7a159c0048c210c7e053c66d872b0e3e2e7205ac009184202d409b8be2816b00246108c6b1802192c35e80130ace3414683863f00ba11e409c812f19b61cac6388fb502ea32940688783257e51448f440139a0e002461080131a0604ec0a9814702a2316466d8c7117c605ac07f80b4802710d41058c7100260024610815319b60f54658420b8012051c610401380123084009814718e1004e6808d070012308404d801318b205ac10580fd198e4a74644815302a2071c66d8be30f6e094c12cd0451725082e683801318b205ac0048c2102a6054466d8be3016b4a44034c2511961005e29c80550a79004e004813b184100260048017198e08ac65840098012340400b8cc701f2004c61e80a1016a2f8c10580c126aa01a2105c017198e174c2ec82b105760ae46448cdb04b207ea05ac013187a02840048d01002e331c07c809700d20304158828c80d300c400b8cc701f200a48088794802700246808017198e03e401480690f2a0a3c2208c01005e1dac82287c70416322415d92d90182316404f801303d2499c5f180ad04a6457c05a8cda84170024680828f0052005c66380f908823004017876b208a01a43ca80bb0d7e17642eb927f05620b54060809f0146009462c805117c6082c056444180d21e5400b8cc701f211046448f2718b2028c06082b124fd11060348795002e331c96c8f2718b10a3e0488097013630045f18c71009e4812034c0091a024d5400b8cc701f200a4808803519fe10ac2168d031a121c1437d82308013005c6588cc707ba002462c80a3002e331c07c828f056203043cb880b01761afc16b80690baa47ec16e8f9b19364ac41728cf3187a4b5c0048c590146005c663828f056203e406087910f6e41bc658428f801231640518017198e03e414780c10f221edc2208c7119620f6c04c81c302d605940b38d07187a4cf46004441a4fe32240048c590146005c66380f9051e03043ca877d196211045f1824f07bd1106658927f1912002462c80a3002e331c07c828f01821e5c40587950f9611041268fe28883005c66380f912d2052464d8cdb1f4a0b749c443df80920254030428f802e331c146c5d30bb20aec0fc8c888013005c663800918e20a3415c813319b50a360048c71002e02ec32586bd0d7e18fc2ec85d7051a2f8c1ef8c8905ae0a3c66d92bf04a604d49318d0509fe11e44b989710ae625b21efc00918e20a3432685d30c7e17641ef81fb026609821efc0170d7e02ec16a828f80122932146c009026231c2004c00900ef02646584009802e331c1ef800880d308bc95a4009802e331c07c81cd002e331c07c80290f6e1ee43c88069191232c4115927f05620022034c7b90f6e1e4407c8029044e0aec004c0c100121dba00bccb1162e31c404c80f7051a01dc2568017208a02ec014864d0ba618fc1f089950ae204fc0a0828f17c60984977899300d201848e386d50882198491649958d7a18fc2ec85d71a0a13fc3928ae7160a498c2ba8af4851f32c4116809914c619342e9863f0baa04fc0a08be319b6098497783d5051e2652960c47d08292c5e658828d00ee005c82280bb0c961af431f8133026204d466d8be308f2341427f872b04a20254030804718024ccc2b38fb4949b04cc638428d802e411462c828d17c632c404a92ef17250a3662c80a314c601dc00b8791149a31c407b80c1056249fc644828d04524ad2531c03325824e2464d4a4d949a3f8c05180170f22030415882bd24fe3222526c07701f61fb621a8d02851b32c463880f718b200a404c876f0f0e0a34600932d04d209ac64d8cf307970be49c4428d805231c407b809918b201dc05d86bd0d7e17642eb804f004a02e42f78d0702d60f848094077817600a435e86bf0bb2175c6808fed193600cc03b8cb1043e2c5c63880f7079633cc146826918021fb4526804f004a298c0404a4d8fda2c5c7f68c9b1962087c019802917c64bbc52647ed99623fb464d8029006601dc10f8b1718e203dc68083cb19e60a341348c010d3a1dbc42d81ab217211f425b428d9a021a743b787ed07c20a321e5c21f00661dbc3f6826707952c5e658801700ee3404822930d17c633140a4814b19b634141eb869d0e3e2c5a986c05d25de2e4c0348c5922be04d468252ef8ba61764122824f03ee32227b2c0a31ec9082e8af80b58282341200bcfed0052326c01980b5187a03bc986876b002e01de9aa8d00802f005c64d80b5187a03bc986802900661dac050879d107610d421484371a0633fc684877f0a1617d40b1807708363ce46004017993602d461e80ef261a00a4019876b26aa340405a8c3d19361f4441d8435085210dc6818cff1a12142c10585f5002e106205accb1016a33cc97780950132023c5f18c711802013c0cd8080a5df326c10f80b519e600cc014876b01ee4b5e7eb8c70992b039400d8080816b326c9cc80b48fd7191439d40b599361fac658821f016a34041e5c09d0796) (ReplayFast.packedGroup 6 0x109c6394075801210bc03a40dd8226327a03ac009086601d423b877700ea191432586bd0c9a1afc2e985d5084e129c6888c2301ba052c2b38459026201c40a48cc50ada316c66f8353088206045b18abd06c626a2220cb61134e0d8c556418180520244017860b0c1e12d481c885701de03ec3c18c3f1a1a46040b181810882343a06ec075084e308c3258645094e1ddc048802f0ba6175c5f2804701ba159c2188d0d01f62f1409a814d215a316c85b809f081e13742c691c10bea1e54122877d00c103763bb864b0c8a01d4253809101b91dde2138d0a84cb01d400482650eee10bc3e584778286051c23b47cb886610bc32584110c8a01d425387cb19ee347c2e985d5196a09ac4fe89ff0c1628023e5cc250c96191403a84a70052347c0178075196a2e4411687cb0862345407d876f0ef61fb43c691f11886027c0cd8e5a8fdb174c2eb84dd09c2103c68c845908de02b45f347cb9a3e332434c83dd15c11e3607792e88f171f543c54777885e31d2250c2fd27110996004826500d310c4219806884cb099425080088e0b0d8c39044a18c9610443228075095a129c048802f0c9a1afc2e9863f0bb2175c2508477086204d40a6814700b60d4c06e840f0b1a10cc5e28025013e09842fac4dd0d7e174c2ea85d903ee46c42fa8777190e323438292e518324ab483e47778eee339c678822925c917d65e68c1d1826094c38289ab06c2260206ec6bf00ea11dc09a864d029a0d4c9ed81470862174c2ec84591ff210cc2fa81f701ba303c5e68c1d182646dc12989a3020a26022fac64d20050376014802f0ba617640fb80dd18aa2f7c6738cf1190e013403180fb045241a206ec6bf05b219341a98705057a2f5406e91b68943192c32686bf0ba61764098814b198a05240a1835319d630a42b390ff235e174c2ec81fb0eee323a132c64b082201d42568091005e002431f857104ca128423b81310286303c2b3818b21fe17d23bbc2bd0e0b2884521836312dd17d62e985d90bae10cc218802503ee318c62f809f189e03ec270822923e1159e35e85d30bae103c21884fa88ef192c2e9863f0bae11dc2078f3b019a423a250cc4d094202445e9804708ca411c03144a18ae2192c3228075095a129c31f813d0e562d7409e871f18dd110628f85c284cb15c435e864b020615b402684110c8a01d425684a70122174c2eb826508b2103c219843109f61104975878d10be12dc5a885770ba618fc2ea8bc7019a1cac8478b6116c6182c63e44418ae21af42eb85d308b2103c21884fb08822f1c066908f18dd11062b886bd0c96040c2b6864d0d7e18fc1ab83530e561104557810516a511062bb8aa901a20d8451f42658ae21af432581030ada10443228075095a129c048864d0d7e12cc42b878300160994220835706a6412455544418122013425988570f062164822806325ce216c3c984ad086211046378c3b1fae335a220c5710c961af42e9863f0bae11045e98477081e051427d4441829231dc8a4814f18210ebe09286bd084e14c482d42d598920b542828509187d0b56686850f18890ade057926680d331f40348c7680ef46ec03040698dfe004e37a82308013002461080770a06004c68182b70276054c0a3815118b2336c6388be301fe01a4954877b20a6005a15bc00918420adc05380130d7a341427c924d0be90ade03b80130c961af431f8c3d0a5a0adc16a8d0509f20ebc39584a11f690ebe00982b71a0a0024610807705aa1af427c83af18e2140c09c814f08823162009c0770a82004a220cbe30126412a009c0770026147c61e82b71a0a0b54325863f0ace01dc009851f088230f21d7c64b0c7e0eba2fac63f1fca034c46e90331f69159e7da843508e1110615b80b487a346a45d7428f851a08c203bc009184201dc9b78c3d056e34147f68c9b051e10ac67f84391a1217d416a8441019a0f42147c009184201dc9b78c3d056e493414744418c9618fc21a84710e4a3ed21e8c009184201dc9b78c3d056e3f9446e8d050c7e17543928b97165e15dc5d7428f8012308403b936f187a0adc682864b0d7a18fc27c828f18e20ebe0a1814508f21cac7da428f8d7a0024610807726de30f415b84f91a063414009863f0baa0a3c4a5894f129a15cc285894507da33fa15bc009184204ec15b42d5801230842ec85d7249a498c15bc14718b231c414783d080ef004c0048c210c961af432685d30c7e17542ec8077014e067496d80e9036a06cc7f28c7118b20b741d78cf31802016c0368151029e01ac682856d19b61cac19b83c11f6a2af406884f903f610ac6448cff05aa0bf466380fd241e089c15b900e85ab326c2fa921080ef30f416a807718b10b560048c210152327a03bc2d500260024610864b0c7e040c03b8147028605140d08d0508f21cac7da80cd215901de16a81630012308432586bd0c7e17642eb8c7101e20f446828441029e1cac03b85671a0211c47da81c5019a13e43da842b0f0633fc005914b1801159e2148cff2096142c3f6444198e22f8c22092ef196111069498be287a303c405280091842054c0a88cdb17c60124049806925521dec3bb90450f3e1f243d387b701b2042c0e182dd06b20f449c48cc719364a744b48c8885ab058c0048c210a96046462c8a15014a054c0a3815119b631c45f1809300d246d2147c0091842))) (q (q (ReplayFast.packedGroup 6 0x2f4c00083e508222f3c35e86bf18d62f44052807500d211f40418bed0a620cc40a3800107ea1af45f584350a9a2fa427c84df16cd020e35e81a1028e493421a852d0b8501d66358bd102c605f49598bec80d300f406d87a1107a1052004c09901361af435f8c81096a32d40278fe5001203540348cbd027e054405c40698132320425a809b196a0024041804f1fca027c01e800100d2139460b926918a201d423e849d093632fc659854d0a1e16a406d4075896a47446404069896a32042b8804f1fca00041fa86bd00d2033427f4069813212d4640809b196a0024041806900e9020e0b181712366127465f40758012013c7f2809f00ea32fc24e808480eb071c3da879b2506143c2148cb280d3026464084b5013632d400481c1129615c406a804f1fca192c35e86bf0c7e01a465781ab036e314405c856d197e15340a780cb0e5632a4522836716dd01a69618069029e305a034c0d50d7a1afc05d944c8013013c7f2800107ea1af435f83bd186e02ec15b85ef18a20cc465f816b00124bd43c787910f4e1edc0e3806909fe32f42a68949021e037c0d88a7b070e32ba034c1bd02aa049c6544009986e0adc35f86bd0bde0cc40278fe5077a000426e84e5197a11b48d592c90b21000600484310001016e0518167259d0006004843300023fb465140138f6a0712000c00903f210bc00985d30bae000468a8d270136016c27b929f081e2fa409d845918be4c6442b878080b700042208d0d0df211dc009800903f210bc68a809b0ba6175c9578c2700524c143b5877b0f22016c26e840f08b211bc1058be880b700046138013255e1be42208477001207e42178d150136216462f805b027e2fa202dc0010026002421792af184e345404d86f9088211dc42c8c5f00521dac3c88d0d260a1ee48f99359038a311404f81631e4e396c604817319f5000e4e3876a80031be400481f90882020c00985d30bae000422c840f00b6000c23b80ff09ba0c4425087ca800707e400484410002116402d85d30bae103c27b84dd0df211dc041801301fe175409f81550b1a42dc0348c0f183a01d4001891511fa24244858361066e183406283cb183d01d623b80ff207e1dc483386ed181a0f045338c1e80d303fc014885925e21e3481f8c55185e1bb41e08a6718ad016e2e985d70012103c27b842f0026159c03492a280030024217801312da07e400486f9010611040008477002603fc188805b00ea12843dd876b0086411442f9319085e4c9c3f74075802603fc00485d30baa175c94f846f00ea308c20787b909ba414c3b78539082624023ddc477002603fc18884a10086217c3dd407588fa002421780130ba6175c94f8c251846120c5f893132365016e0fc80090df2020c2208477002603fc2e985d700521dac02190450f22217c10587bb08de103c26e8771207e016c37684b90c2201d23ddc009085e4c9c5f3420b8df2018c00680c105621bfc199400188ee004c07f8311001210bc2e985d704161374207846f254612843b58043208a217c2598d0b17ce4c6462e8063015a0004603850b1e4e310a250c0290056009c3f68bcc88ef11dc2508ccc8417004c07f8009085e23744b7805b0966216c82990aa80b7140c00980ff001210bc325864d0ba6175c68580350a0a142c68e8c4325b6317442c8c25253e082c3dd805a92df0024217896d0025237607f88dd12db026c04c8cb491bb14e443c8743000a342a220c4270011020e0048427002600242178d1f013603fc2e985d71a2200d446e8bef004e1dac021876f208a217c3dc81c502c61104207845900c602b42598045181611f40414441802603fc00481f9085e23745f78d1f0136344401a80270ede1ee40e281630ed61e4426e84f70ee230ac281844126b2027c07348dd9a2200d4009800903f210bc68f809b01fe174c2eb929f08de30ac207802909ba1dc43b584410f220adc97a8c6290b3028c8f8485790be4c9a3f7cc25027631723f6cbd5253a2f6a3e5d01110f242aa3ddc5030a1614146218d1d03664dba3bbc6d527bd1d0e259903b0a7107e6004843303f10a2e0e687ef051507e6004842f03f112d604c809317b10a3607f80f1188907e6009828d0ace1be400481f9096a302c6938c91198200bc07f802b044a404483387bb10f20f240e2801719fa058c0b6850316fe312a146c6f90012004c213828c88ef00d40198c9c851b191435e863f0dfe1c9411889e9051a1d0c39c873b036e183c27d80cd18d6396c23b460f96ea1d3c5bc41f98c961af42e985d90bae07dc0fc90ff2242103a2fac16720a24cb22b3c09b257112965b9860d16e111de6318d1f18964f0c220cd27258e344203ac5d30baa2cfc5a08615167101a6027808123a2175c2ec80250c8a192c35e86bf0ace109c09f84a5036602e2009c0750012004c03442d58d2e49d2009c0090862002421980090882004c98e86450dfe0b543258739024a109c252913f279e1d0c5b243af83324dba16ac42f086210cc00986450dfe11f421386bd08ee3ce406e81a1033217d42948739075e0b5469286f5171d17d69ed8a1488ef11f468f8d11090234ac0d080868027302c37f8013181101d603a8009085e109c2198477086212d637f828e88ef347c2418d10888310bc004426588fa416a0c0cbe5091a2fb2089c1a30e7501d6004826500ea) (ReplayFast.packedGroup 6 0xb4a070c42301c210d4294423d86de4d8c11e829f201a19bc0f9813704c52d863869238957b0dc455e4aad804e00b42b9843f0cb643b45564b418156034a58fc3110e0d2c7614a83ac962f4ef47b44aad89864f8a467c2c3212e095a3d1c17b01e60b8455687a3119d28861358a208f4f066c3d3445f962e117c78c84631e1d117e233845e962f35446a684611a910936128824d1a892b8635e919f00012af685b910a955f1b347df42158d1a0852556c0f301b11d0e07a850b09061d0a315c7090c55037605280dc88b71c2422d45ef852a17ba307c0550c1d18d61d086348f5b0e843d64aa98cc24fca53fc6cf21b90846318821094f700847d54a678e1a4fba531c6d122b51dde367922a875b198c3bb410f875a043a526c35f1fa90b5625682d48e0b199c38243938726324a274c6d309d1292e3309470948b19847e64a438b3244ba176c39b05d9268e1af89a2947f19849d544eb89d6418a4b6c0ef12d92886046932c82530ecc0944a018e1a4c020e4c70d039127f636f8cb891d71b3c47549c78e1a4ea24d6c70d26d926ae33c909c93531c249dc49a78daa42324d1c6d5250d265632e923493271c349eb49819d5e4f524b9c38f26e50166325805892e300b497d496f8cb64f724b6c0a10181143e231882280fb061c07780a10a1e01f494d4969a6c60dbc068811f1f0207b47e1406f881a133c7e1844900de11e24a4c99f06e6467409d8728922b0de4395490b82ce35da3a4c74904612426264854309f5240631e8641094d23f63f4922f15d9237628f80ea916f413c00b483d93d2252a3c4c0ff038902ce05991c32851125614e9242892701e433f8495092618e434e91328e6b09441ef434589861b8c33d839f116e1adc91988f1204e1cd42a883448007009c00145f582ca036a02dc08d00b5105604685f480fb1e2441e807d002210523b6c027012e1db2452c2d1248e47ba42dc1750389215e264907a8bef14a429680e30b8d123e36d867d082618442fb830d914a123a184c30d22de0c22033c25300cd208e04993188fdf09ac1348ee28fdb36846ca82671b611f2e32e823304f209523ddc969206e443a3d3c2fb28511e360d38dac8e833edc0e646f981ea036a364c4af15551a8636785751f8a4e0a31dc8b9206a4e8230fcda51e1609b476f45ef8da217ba306c36122fa09bc40a86990d9117be1b092808b53123478945678e9e08c22a6c173030a386a298d22103ce2fea137c23904dd14ae3aa823089ef3a941f08ef089af1b548b044b58b0e1c92254c20709ad01a60348db71b7212046da445f88ca3c3222dc36b0cca172c0f3845f1ed2116c89e88e70fba12a4458445b88b6119c930863a88bf0dac3328897113e224c45987df11ca095c22f913c8953117412b44a18aea1b3c3328fc50fd1126e1fc8579093511be371846e893744f48398f6888df08dc7c4446d8da6187a220c0310f19109601890bc882349bc7b4440f8b9641521e5c66521950f0636084fc877b397c5258e20866f0414187d2650aa90ade350888284cb199c5ff4077808e022c03b947484171b4c84d41f987f23da20e3c3e310462c720e0c0ad0906411a0dec17f2595064e08789f30716278a087c3a50732276206ec16501e246f2062cfc109da1b0a041c6e71a2501d6330924a80d301a47a784831e9501a624684871e91017e00486bd0d7e017c0348c31028604c405c808317e6023c61b406980be01a409b80090286053c35e864b02a215b4634808f17ee020c06680cb24fe18fc3958c790c9a09746329159242501a602f8009007a00040348131027e304463c80a109ca030c3c7883918d2023c04e8bf718ea10a499980dd18e631ec8d983e50a1e4b02034c05f00121af435f80b9010601a45fb808f18d101a635e86bf017201a402f800107ea052c66284ff018a024421a8074818b020c5fc8435172101d635e864b0ada00041fa863f08e23ed468c4069801201a46348c77182202740508c75085231cc285807480d3017c35e86bf026202e40418069021e302428580c4821f02440478cb5197610a42858cb2818b2fe46018429172101a6034808f17e2028403a8c08810717642eb914a80eb0004271906a80d300041fa8cbb182e3c94050906a80bf002401e800107ea1af4326863f00d2025404180c5021e10a46598c69186e32ec285948300ea051c0a68c171e4a098405091f700be26b203ac00107ea192c31f847900ea32f20c0c87d002d043e35e84290a5903160348095012e32d2041c069012a025c21a8cb480eb119c26f8b1e80d301a45f2800917a601d404181a1179602442148be6810701d40348be5179e00245e986bd01062fb4322864b0baa175c2148425095210ac0cf8fed17d22f845eb830f0a120b9c53f4083885614aa03ac009039e2f4a034cbcf00021af420883e500ea2f3405080830b26143c29880c5021e436c5e58187091a01a2087c0c50a1e2f440be894c818b143c2c9800107ca10440048bd30c8a1af435f816300d206045e5819f03261d0419882650249020e0418be7013a2f62041cbed00122f4c0418bcb03424aca03acbcf00ea143c2858bed17d203145e58091086a2f9a03ac00107ca2f3c03a8be701222f2c6358bd1014a043c5f6848102fa01a2087c09117960316004931d17a501d603a8bcb0107023c5ec40758012)) (q (ReplayFast.packedGroup 6 0x39ec79a80950146012406387950efa4c6498184651e5e10bc79940d581a23d7414e80d482ff034415884dd033e05fc16e829d1eba05241ee80f3006208ac63d83211a662f14404417f87ba0ac4115819f01e613740689119001e0c1c1bf8149026605340ff817f1ee61e5c405832706fe326a0bfcd331bae3824052817f012a0edc0b181a323ba382a0ffc1ff1ee61e543be83171ee61e5c40587950efa03cc1158c7b05c2356416d824f1d9e0b9c7cd4307860e003a1dfc69d1ac10c5e14283c305b50b9e63d832720560b9a179c0d102962f3a0ffce011bae02943d1419f8456003c06882b109ba067c16e829d05ae3d740ea837b029204cc0a681f703fe03e40648c7b19021e54142877d05b60c1417942db9ab20f7c73f41ff81a22b846168dd11a66382424a930b02c606740cc8e0b1ace102c5818501086a38120cfc22b001e07fc88c819f060e0f7416d42f39a720f7c70c42db86fe0d5c26e80d105b603e415880c90f2e202c1c28c7b064e1bb436e8a9b0e9e0bcc11b8a38860f034406a42db985630b46e8819b2851067e115800f033e0f7426e80f9056203243cb880b2232034463d832705b60dfc173902b1f360b5c150821a85cf1bb418b8a9a85b7034416d8f9b20564faa0cfc0d11ba2380464c8d6704d603540a481331a66375c5cb817f849e4d4c6f140d5a6a60b6a007c17f01aa05fc1838ee109ba03446fc8f730f1e1e0c1588221001e3cb40cf9119076d067e0ca819f1cf6443c6d4400f85ce003c7b38f2902f604cc73d430787ba13740bf83071ee61e5c40580f304420ac4649430787ba0c1c0688de7237205fa183c17f01ab035414e830a801f3dcc3c787cf05ce099c7b3820902f6003c73d81311aaa094404a8c5885131d245dd417f81a205fc6fc8dd1060e0f74144430781a205fc6e88c2d18560a74644830685471a74702428981a2379c6168c2b1932359c13482891c02066c07582a301c90a2616f89d082ff0ac426e817f077e0a2464643bf87ba05fe1df91190562137464e8e431dc232341338c991b52023c4ec839d02fe064473d80a32596473c0634c9fa57627ca64ec2210562137407c80c90f2e202c649cc93064d326e3a78b0499271d3c5c08b0485470a8c92143bf84420ac426e83bf191a0f7463d4c8d99a2334c7968e43033650a4644c19b092a4c2a1dfc221056213741c28c811dc2099c14491d913a10a2614283bf05123ca40a481331aaa39ec5c980a30ef61e4c0634c81878631ee07c91f9019131c66ef84411c5131ae31f864b08e90b2e16586c298c7066c3d387170e260eea110c22118c608b410f8ee098c7088476a82231de10886110822f04563b7a62fc2fb01d1317607e8ff6972310fc9d849219c26397c0b68d7e82ff0e1c4904015802a05fc0b4817b1ad500561de816702ca35c2006d06d09c6003400a8b9098b74c54a404c59a1660182627c63d1897044c0e7407d839e044c31e93c680d33c347a480691c9a36dc7a7808f00f91eee6f28df11bc234c46b28dd51b9a093c3dd411382261ce24cac3f326451da611b835b21161da44ca4801840e168c209880098931a0c9134ac1820a21fc7c2911f1ebd20462248810900301e4345901b1582200431c9476988b03d4285853c83af075c0fa4b898c96191425340df8036037c04042bb81f20aec5c4478181fe4132032c3e50906019420b88430f0114ee28580a10a75310e5c789b8987f35f472c816d1c1d2f962e582950e1e1b949ca8be4987b079c8549087178530de2cb87e89833007460c4c2f83b6085a612c92d1272247421d8950984703546c7816502da360a2bfc57f1f92190498a4c21984234c404a8df09843025c04e8d2c981b30344ad8b8d0b322e7a60cc01b055d305e3478b1e81070a4c0414c13884e5162607c7390b262e3a1a2c299068929a614a853186be14c2126c24d14d127fe33f867d0cf227fa606cc0d2872253a606c59f251510461af841093f7282c25789fa981712bc4d2489b89ae226c7b44c09957e1b263648aa0980f301c34e86991d0d301e73686971ce929a6766824f1aad278e34c8f1a939f4a9c53443ab93c6247c1d589ce873f0e7ca3346018432189493886009807182c21d4c018cc6432258fc62123091c1e3048b1e88230a5421d92210c122054409870720f21fd4188841097ff417c82e4bfb89a23e7a5fcc3290e012fde257927697e70de48fe45118c1214425f8c29506b20cf25f6c6c309f22fa61fa800087230e44149870d098a035c46587fd23452f9630584aa8807100c2a384fc97c70fe483b8bc297c31c349c34bdb829a04d48824bd597aa163493e4bd597aa16343a38e4897ab16345ea4bd786e24412207c295081d2f565da8bd18e9a39225e7d1d309f52b961bc9200959b150c1184acb959a2b942bb8aca959b15d42bc8acc979b06d48694bcb812603725e3c0a320792f160138095202112e634e809d097122d62e6841311692e5e0bf807697234c6c23191e693ef27dc142827913c927de56a827713ed2e3e47e91890fe10b4e14e82d296df147c5b3c19d26dd142605285090be901fe243807e964f0e8c5934b658c421c025b1c62521412d5e35a833e91db0de42c846818d0223b24a9c5cb057a0ad49ca85e48cdf51042c98f8d16ae51f42ce89528a530344484436f853a0ca41bf830b268a) (q (ReplayFast.packedGroup 6 0x386c74583df025a080c8df4b97969a37ca064c1bd0b1a04544af86a4815b37646c28e97015a03225a6c327169904b6220812d005e35aa5a6d04f0a7d2a6e11482231d7d04b601492a080a7014c0d5812c8bdb36740a5813f103e3a5c73681670bd928e60b68e348acf159c4ac481d903a08c230cc0f901ee03bc70e4617a61e058c1db46138c32185c3098bbe93f7202c02d89e692430054490817302de35a20eec4cd099e102c0ee49ed9a5a353c69a853b1a951e5634b8e3c8f073dcc06480fb1c6d02b63c787950f061df498784af0159279e6ce86971b4927666a986971a99275e37f811493a32744049809b1a99274669e80971d2d26fe77683c51e09263e49f875312b1262e0b681711b4525ce77883c51e15259607e80f11b9506f60de895f9702151c08a481fa31a45dc6ce481d8c22464a2f6c0f70bda070a40dce970d2e3a7a0ffc0f703fd202e6fb86971be106f60de86ff049d061e6c28e1b030e3a723a1cdf31be230846e48d630e8637ba401cdc91c36016c6b642879d3e37dc6d2805b1ce906f6068824f050e1bf40de47a7846e22d2143c439050d1d263a48ac313822c145d38a8b141e2ebc11b89728e931d4c1b68991046e2a5a1b6c7090ea62b3c57f8aef116a2b6a143c703049f2e0408ac5670a562c1206ac16d05c1003e007836d01aa1bf408a82df06f6093c0a58287099a133c5ea8c4f243d0b6e4c7828504fe257a0f6cacf0aee2bd208ac36d001e035437e921d0652034416d86c10e920b7c1bd82d903da1e9c0ab896909921e8c7e181150b8650ca3d3c36d01aa0ca416d86c101a20b7c1bd82d926a6077218bc80311110356007843905b61e9c00783170c5213bc88b8b8101aa08c218bc2db06da003c18b8bd520561a3436080d105b226fc216860705f24d6a3d3c24f001d0b6e007843905b51e8e348947f23211e5e605899a86db003c21c836c8f1b0edc39d942b28650f5e1eb8ea08e932e0439acbd124f91aee582836313210db616d86c1062e3d7216dc00f050f10cc89a428381ee0f7a13cc4af15b509464fd89f4811f023c6c6424f81a206f6219850080f701ec4c484af131501ee13c89f7095e279a007c0d109ba003c03d8251180e06f434c82b1077e0a8c04a80a3018e1e543be8b930e6a093c35d82cd0d3a3cf20dec69905b605240a5807b04a2301c06882b109ba0a8c05180c70f2a1e5c40f81bd0d3a00a47a98f3d1caa1c7c1eb80ef06da0a1c14141bd8d3a0ac426e80d100f60a8c1288c070146031c3cb881f05b605240a58f531e7a1c7c1eb836d050e06f2179d13517d21b0a141c031050640420dec07b05b60ac426e80d11c0a094474380a3018e1e3c3c18d211a3e003c13c87a705e63d0c26784c9037a039c0cc8dbc84a30b6c03d80d1026a04cc0988699056213741df82a30d3a025479e8f530e3e0f5c128836d103620743c9877d238a031a3a0cd3704a2391a16dc07b01a2137434c8fa305620b6c15146dd9b0205b470a46bb8d3a3b4a27fc31f17d2482a27bc099013a3ada24cc4c5172112560178d7280f701ec18bc37b05bf506416f42e181ee4f9406442db87c20b6a03dc2e10b1612f403d82e797aa1a44625428993720a1413c89ec80f710d4170858b097a01ec0cfcf8d17a901ee068807b02ae0b842c584bd08fa16042c6800f0562137424e849909ee067c14486991c523aac6c88d41011e1252144c6991bbd067e26e8099033e0a2407b80c90f221a643db830703990a2634c8dd11c0e359c701816d0a162d320cfc4dd033e1a6418382da833f067c0d785c517360a220cfc699060e0c5c6b3819f05cd13de06881570b1612f42c6878d25b62e6c98b8ec6892b09440238c5882eb05d40b68e5688174c8c01281d505b10b9e04c8e071ace380407f82e687bf03ec0778e24864f03c407f8dce862f359c0238d32833f05b40b98e4a80f70b842c584bd001e034415884dd027e067c21a86bb0d821af45ea869128fe3e3439d8ed7093a1a6418391e505f2077403d804500e501ee18b82db0132375c7038de71ace059c07f807a83bb07740358fc2862f3a346c8808f18e10b8621a82e0860f0f5c1f08eaa85c30344217850085bf264413c89ea85b703dc0648fb720dd05fe05780e8801f1a64007407b84d201ea007c00f02fe3a9404c84f709ba03446fc80f7056207fa0bfc3dd02fe03cc11582db06f60dfc00780d1056213741708ddf05be3dca173c26b00f50b86079822b20de1ee406a915682ff0f7411582db06fe0ac426e817f01f2032416fc7971016326c19342c9899244820bfc00f05b608ac88c80d1056237446ef809901fa0b241708de705be375c1738e01060e03440bf42e781fa0c5c958417f82fe0eda16fc0990456034415883071bce02646168c2b04560ac41738e0105be5262173d24305cd0b26068837b0d820b246f1840b02aa0f7a205c0d109fe10bc15143df9a66093c4c842e181a2003c17082d6862f201c0b49252860f0b74a4c42e181a20ac4170417f8132058c0d8817f1acd0b9e0d38ffa85c308ac6ef8099293e526216dc00f01a20ac426e82db1d4a37e4794809901ee0f540ff42db801e4f147ae86c101a20ac426e819f1f46026407e82a303ff1d04064419f885e10d427e417f84d2275a06ac74f12c9003e06882b109ba003c0bf8df901aa0524099814d1aaa) (ReplayFast.packedGroup 6 0x3c6434c8f5280cb192431e84bd048a097c10a806500ed2bc656e8adf0d3a1b7256fc16702ca1a746ba4add8d3a242a569cc3f158f2b1c0b381651ad92b1e6c281791c3529be22f87531669275e71c938d1ce1242e7118d8d02f239823f7c1651ca90cde26283368b53263c2d48c231216363a30fc6970c3d1fb63f787ed13ae3c2216ad27505aa1a6465a481b9f46206a536ce8302ca39424bdc97b1cfe0594725479f886211ca0bac1750f3e35e251ac1a711dd28ce0288072945b10c423849f7a49a15944ca49bf88e2054463549339d5a24cc4df49ed8c0e4d6c0ed8fa088e318fc325847093cb18fc325847893af09b476e40b98d7e1af405c49d1814e03a24cbcacf160a15e45734269928a12bc4a340779dce3c6403b82691b7526560908563132a1b0a032c95f04a21fb43f7861f1aa23c54787860b00c9057e0af855f0b6e073c0ab415f82c2057c4c3c197039d125601884948f3f05c46e2424f805a009c12745a99846385a29dc5a90a760b82179c79f05e508560ea821485c30b840b881651ce501a62728068930310d423a40779abe01dc6dd479f93021e7c79842f385e63ad23f2c63d0c9219143f2825e92f705a40b78e188fdf1fbc3f6497388562e224b2c44726d5098e31f864d04c5257e5aa84af16592566389930a926b190489846198c7a4f3230ac6150c222ce2141c2830c310f7e1ef897292670f6c1e48f2a924308dc94b4393872624cc1c6893490ef231ca288b048c27231c3098ac7130e3b0454e444f889e129a309c8c706b20d7c4cb445b8c262a14545845b14ed13f6128827f09f921667668f3d0bbe3cda1a8c3b306a10c261da8308903f3c3478c8f131b3a3c6c6a68803891a4cba3cfceef0d360f7a3c6c303185d1e0e7728fb725e91d2607b88588e8719ac9be460d805200b40138d2e83bb4cac8e481dc812b183404a4495806a125230cc6191b8e03cc6ed46c1891e3acc7588eb51a7e3a8c71183e508ce08ac07990e08c5318a40b481651c6118a6734816f1c1d184e605897a891f00d40188e4e87bf0f241ed8f2c837b06f41ef8e8722aa39520decadd15a22c345788b09087a123a0cfc629037a184c0cf8ef08c2f185c201419f837a067a30bc0f101fa38b434d8e42849f093c6a4460d8132274204ac9d1013a025469f452b85be14aa03dc27f00f517b64fb89888a5711cc22f852b159d0bfe0ed82ff055d16a62d4816502d6395a2d4ce1902e23a2229dc69b05cd13fe85790d7137113f627e84af14de2b7c5718a2d0c1a2a4227ec9e515ae29b45478a2b0c1a2b4a243c945090e253a24ed2ab0b7e474200ac9210029121e2bb8958880703c407e8e3e817302e47f243df8c2a2c421dec17b1cb90c9e04d803101e24b347bd431f923a0a1449f428b87b60a2a173c2e702ca05ac72942f39d361a6c75d42e79d0a05c470a404f8062013a0c2c099103d00561de80151af60614706408f811e207a170ce0f02d638ea145c09905150a0e07b896484c3028c967408f813a023a0dec22d044a08ac0de8ec8849f357434d8d5a844337742798eb4802300b43b7877b08ce4c0c00890e0840707b4582419f837a067a0eec5d90d8506f67dd8220833f089c1178ec4815b28cc3058a34809f00d40198e2a801f06f42c6873512be02b4007804f049d03562c68114809f1c4c8b584ff01ca03a40d8943e801f06f42c68735015a06f402780d5001d036e2628f4681ab073c84281a10e79013e2c584bd093a067a007c1bd0b1a1cd40de858d022a257c8b586ed001e013c4e884dd0562034406d81dd1be634b46ec8de9064e372406a802707b223fc53880d710ee419a0eec7830f3221f42f681dc81b7003c4e8895f037a034415884dd0282036c06a87830f3221f417081dd9d320f7c29f404f815a257c0de858d022a1c4c02740db83ba1e0c3cc887d0506036a0eecdd91ba605946e4412d9d2e39b40b28e3481b7036c29f8e9902ca38da06dc53f1cdd03566f98b4d1bb1013e2c580d102aa013c8d581dd01a20bcc2019322815b06f42c6873501aa06f405681350296257c2c681150e2645ac38184ff215a03940748c63287d035605681bd0b16035417384bc81ab06f42c68735037a163405680d5022a257c37f816322d61604068843309fa4b445ed878c81ab06f40568135029605344af858b0b1a003c06882b109ba04544c786ed22d61bfca09947f022610b4219863d0c921a344f692d10c4e09843a485930e7a03543c380db0c2e121c2d440db9ac6367c6b6853b1b3503563c9879f0f0637cc6e98dc91bde37d407a80a50a0a036a064ce3308c638d2056c1bd015a257c2c6843713ad02b60de895f01a2032427e8bd509920c7c007881f0b16163415884dd022a1bb48b586ff01d2080c2168b6313da04b406a8219015903566f88d9d01aa38d2056c1150dda207c05681410bda37b423187428bdb1e0c07b81ff0f320f6443e853f1df504b66ec8e1b1d3214ec74a40ad822a1bb440f80ad0bda263ca3f812c8bdb30fc0b28802815b39646ec8d851c360f7c0bc80ac8407257c06880c909fa06f42c6811522d61b040aa82d926a6137415880d1001e06f44af80c909fa080c2c6813f17ae04548b5831f099203a43768bd5103e162c2c087a30f1a058c096420382aa3be46f88e9707b217b2096c251025a0b845cb412d9bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeda008c435003e073c008936f087200744c74011800606f400f80650b6610d40e7815f23660c7c0084065886a073c2c88fb502b64dbc032401f837a000c2c987130a6651fc2db84bd02ce0efc00f84310856439421c881b180e01cc0a88591012a093c1a38f9121b21c9c8ba8b41015647bc31e8bf901d21cec10c81b7042a01ec1f085ed05120b6c12687f1131901ee03d83d91df1085634b869d1e223c5c1b68da480e71ca410a401f837a16dca3f84bd077e059c0b180030b261c4c299815b02ae164424e8f910e4e45d431e864300e6509c1a8801f0036136c36184391832206c60382b1030a100c1ef869907c217b414482db0fe20aba201c69d07bf495440543bf80fa0bfe21c82f38b2208520dec54703790abe603881b1c0a13dc3c142878e020bd473141ed80ee007424341bd8006067e800811480cb01944c7412d87b20f4c747404f92b22dfc3f5401d9036301c0b2801d0d3a1e5200ec81b025a1a643cb40118dba263a001c01d086a0a1c21c8c070a9213cc03b81ed0e4a19cc215857f037a170c48091ab068e4dbc86f90e502ce13b426e84310e26073c8c5881b012a185c40e80d1019a0de40cf82af0d860bfc02780030022117c7a842af90360abc1ef893e837b07b4143801d0a9213cc39286730c7a437c87284350b26058c2df942705e606840db91ab087215242798c0710360d1c218824f012a27448c5861701a2067c1df893303790efe22f803a85e70a1c00e854909e607b4392863d284e274486f84350872439421882f2868f276434c83be85e710ac24a8163231603440a2814f033e206c04a824f0c2e4732143c287003a15242c681ec850f00742a481ed0e4a18f439d8c4b0ce615fc26e843508720a1c2e1842b27822402143c163036e0a1a157c2af10350a1e603881b050e1a644fd428790360614603828707c21e0c15142e590161a6415142af8c521a644bd41ed822a007600e8153086a07b2110cacb15d62b5c2b98af883db07b400e87130872088416787008443059c5a041ed803a1fb49b782f303da16cc2bf931508ae05144c7812d011216a20f6c2f3003a13b427a87ed26de02ec389942d070a03440668145029e025406e81ed2052437ca3683790caa1834110812d0d320f8457e8a31132210ec54b42218f1a0f8430f40dd80ee088468c8f191ca23a0c37e83e10d860374798834705ba0b9415781db1dcd07b600e8145029e02543f685c305e613d426e936f0dda1cbc243812d0b521a6425186c107c21e5c37e8403039a1ef445d81ed0ead0bce00e84f50fda4dbc1799445285a0e140688145029e117c48587ef21be51b41bc8a3d159e2cb44cd935d1541242e03289448fdf007427a82f3029e51143f7445f8d3a117a3f7c2030d3a29ba179c01d0fda4dbc2e18c5b04d2115c0a2808905e51fb600e871328fe16dc25e854702ce10e40a987ed042b3ed403bc21500ed1fb61bf8b408f1b117c7368d4d28c238d2360c09510363a5c69f86fd004e1b02391c4bd04fe29ba36ecaf115a516a656e8adf0db90db623181c080cb275c34e8a6d1d6900762a38435003a0194a22847d02ce16a42c8814d0e460e040aa831f012a1fb43c6836d05ba183416f85239b3a37c47368e3501ee148a1b6c11106d91fb6348871300ad1e362a3801d00ca5114a1684350b521644476814d0e46044418f82f307020e142f38697184916a621a80650d2216a403e87250702056432091ab0856129a306c2df1d2d16a62a38065288a3ed421a8167003a50b40e7815925561c4c90c85a8842b1a7410a4065803a01940a685c3097a161c30680870f191e5e3f78c068f1b059c38992ff09fb13f4578898e8c1b00741348065029a12f40b38959010e0bca247c6c30e020b1473143cd84fe09c218fc95902cf10e416a407b9e3a38d454d915480cb00742e181cf142a12f403d872521be256431e86550ce61cec1c2842b02ce123c0ac837f06f246cc0fe83cd0c121bf418f81850c1a0f8430f80651cf23174732461f9256250448d8a69126d18360968c24863f3a5c485831e879b1c94339881b180e398c0c282dd05be4b4c71a41678e4a19cc32a90df12be0dfc1bc88210d9229a43cb407b8a8e00742e181cf142a12f403d86fd12b205648d983cd02ce13f41f089970b5113f6096898e879b09a4179c69d15a5059e74b8eb51d460f744cb407b803a073c25e881b180e05648d9807b0346059c4c741a39b3a1a646de407ba366170c50a84bd04d22564032cadf158d0076032854728fe12f42db8713034612740db81b3010a1cec00f801d003618f432284db02b21644476837f07024e0436190d918320c4421c82dd1036301c03d82df13b23c1471a83cd179501ee12886c91042257c03d8a4d0f2d068e032854728fe16dc2c981a3076a0ecc179859106fe0db621c8e6285e70e1421c90e505e60dfc73142f3897a3ed403b8251042a13f41bd807a834751fc25e873b205606e431e8649085610e421885e7103606140d1859102aa0dfc86c83810c1a07f473182dd05fa0b7c25e880b01ee0bcc7898ec31db64b5478e42f38c3e09420d1c1b9097a1c947da807704a21fb43c6933b06aa0bf436482f304720db458240658a8e044c31e85e70b6e01f47da8591087210ac0d181a1086251fc25e81630292019403b825100f6085634b8f2080ef) (ReplayFast.packedGroup 6 0x1a439c863d01aa05240aa8727131d052639c863d0e4a263a086c1cf01ab10d4034810d00063e348e881bb027e000c39c82a301a9043603480d5086a0a0a06ac06902ea0354086814881ab01a406a8175a8fe474206ac00300d2035408681bb14660464889843505fd0436034814b0006035439e8739032a10d4323835081ab151c06a810c8293000c034813f037504360018069021a3e348e8412d87ae04b2086c547000604340dd8069146604f48eb8114821b151c0348149033d02b60c3869902ea3af2034c0690a92000c39c863d205202b2060cc07012a206c13082e4815b0454034c0ad00061ce4322871300d2467403280c12866192414f83530bfe3e0488586fd0c7a151c21883df2672008c09184da8183000c39c825100063e3425e80650dfa02b400182b10182206c0b1809505ca495460387390c7a151c064c1190429030600187390c8a151c05680650862058c37e80690e7a0d241588435032a0d1c1728c070182152c1df40c18146012408687a90f561e4c3be896d018200f48da931901921a743a043df80061ce430c806980061ce4128806887a325f44b0826f13750d26389834880d3151c05683d106fe000c1b882b11f1a1cf403286fd06520edc0b183df028201a21efc4bd012a206c603925505c90f4600187390c8e10d4099814d06a315ac1df4349a4164852102c1ab2171061e1028186815b000c056873904a3191c31e8431130108164c5939d1c7504b60968ea0815b10e41a480030e7218f410283490a8e094400187390e2619143238591024215840564251869201a6001873d146a151c7c6842b097a10c424f8077132e094439182e500d2280a179c4bd05e50d260018f8d097a0d24215873d00ca1bf4195881b1f720ed429d808704d202540ab84fd070242fc30682df05ba3c6c7898523091a36721a4c0030e7a10e4380832b076a073a170d08312d5014e3a98ace802309a434e82e1274d000e0018053026e0044001805302760c7e218843508e506b69b88e908023000c0298011027604e439481148023000c00881ad21b5004602980030152151c389831f0d2216cc21a842b087225cc25383f100210c7e02980030152151c069813b0e2610c421589f700060c7c0d785c2863f151c39d842b0c7a191c3228053000602a40698713086212f44ca8439042909e64638a2683ff0b1c19541d783ae194a029c0530a92000c0ff813d033d07fe13c8053086a000c2a484dd063e51b42c6898721be025421c881b050e0e1417282310eaa2bf40ff90e7152d0c7e0298114850f448c392427980a6152406a800300a6261c0b083790229093634b869d1e01014e21a805283b308e45c841a38ac64d42029c43900a5059e324863d04be1f940ec415fa6ce136a039ca3d165a10ec5504059874e2002029c00300a604fc1268059009e000c02980510e2628b40398563015b17fc13c902f004901ce1268059009e014c2e186910856127425340598006014c1268713086204fc02c8073249a158c143842b13ed01ce02990a1000604f409f807280b310c40018a3324ba04f409f8713285a1cec2b18565023a18f4324842b07e64ca49df81dc80a70934056800325e61c4c02c81670e6e057c0b0855f0b86014c7bc93091fde436c40d831f0346263c16f8a38863f206c4c7869d13ce1a5c0b68e3c82bf05042398a2d112a0d2202cc05902be0164850831f0e6e093405680030b8605842c887270c8210ac86d84a680b30c7c00180590ac6157c1a842518e4609421a8c713249a0d2638082f5091d016618f800306921cdc12687130b86014e02c842b094e014c16a85fe863f09340018713285a1cec2b185650c8a10ac21883f324c609e638091ff0d8509361268003035e1cec13c813f054710c49c84279849a000c0d78350849b000c0d7873b0c7a16dc850821585e6081639381410e4906e64ff82510d92257c4108239149a116c605899d073626aa0b3d42d0e76157c8ef40ad930e000e21a8002809f112c8924003815a073c00184570872013c00e902d131d02b613c8549042a12742db81630006059c141808f00e240b422b8439180e206c20490e5086202b439b81b5076a18040dc814f114a054403b83d105be0814126807a840b1a5c71e8edf1e220c9c10292d283730cac158881b180e01c404782df07bd02b640d8c07205a01c404781630e261cec0dc863d0c8e4e4490694a502a2277c5fc81fd05be0a8c77c8f1d07b2184c05642a388061a5c3098f00850710c4089814b272108560018279063e152422c80950f3e0a0c1a88737036a06dc1da8457087218047318c07068e206c21584090562009c41184310ef61e4c7b282a302a6229416f821500f50a8e0ab880b1f3a0a8c34d87ba88af09e4032854886db1b3c315428380061e7c18f816306a206d41da836d02ae0a0c1bd832a86db19d42188153126a11d2141c459050610e460383470076206a1a8c73b086211ea18fc43108f6044a183d0310acd0abe4938bf484f3000c2a390310229093e54b8aff15fa26446018a30830b18f49b0408f830a023a0dec69b060d000e0de80030a910936016802b1da1019621c8700803f09e456740118e0202ac97b4003837a007c00180110e52161c2e184390e4e190c3948587285a45d421a8167039e1c4c21589012356055c5a090cd17f2)) (q (ReplayFast.packedGroup 6 0x2de05b81a28acf1afc35e8bec8727043c1c992bb1285148e2918f448acb19648a8454d8a9a2a22145c22b051515864cd8c0b137915366fe84df09c237ea29dc3a31f5914c6338940a8a5726141b58a248a4736fc0b98eb88a3b1b3c36686d11491100e2018fb48a132bf457383f9159d13f6108899289ef1b4c9ec44a78b961c3c14a93951ed1127614a83592849103e387840e892b2ddc247c29d065250bc8b341bb83762eda245c9b106b62aca243d16b1461035626580d50ad111ee39a90c088b7516c580445788b6115c54b845f86c228c222dcac314ba0d64582445786ba0d9c5114309a82e038c346830888a328ac5478989163a2b4221dc00108ce11845f3440380020fd403889e487e72ed41f8c75116010f7e55f8b01071a2eda1a4cae916160fe456a40898692022405a83490b1e022400085d30a8600745ba83bb97460fe45984349811200741ef8bb516020d241dd43df87be022400085d30a8600745ba8ba307f22cc42c2924c87bf150c044801d06ae2dd45da8abf17322c041ef83bb8e8e0492044c3bb01120de41a4c01d0a86332c5ba8bb51fea0d5c832837506910efe56983dd07c2361a1ddc0890a86007455f8b0116ea0eec8328b59077e24945cc43bf89860efc4aa895714150efe2618357077e1b5c1bf8a58877700742a18b7516022afc0448357176a0f7c1dd8b9887bf130c367906516b20efc4aa8a7f0c6250721dfd06516b21c3c2de947d287e52a45058a87070a2eac11c9091040e0a64373862d09150eee1df8088872f0464196431f871a0e5c48f42f395522ea20edcb1b07f22d52090c38928450246557865f14ce239a044c01d01120de4860408987e200741ab90c10e220e041ef84d110e2161c2d6923d0e4a18f4320843105e615b42c9851f0a3a040c099811d02420fcc01285b503b60eec5438607175602242018091063d100e4ae896703710f7e2a1801d16ea00741bf8381176e0f7c5808b9907020dfc2618abf166229644de838d087e0a5436b8669046e14c44fe8ba3182e2eaa1efc01d16022e6400e835707be2afc5988b5914b226f41c6835087e340b400e90c087bf2edc2cd8b5887af0a6414a8a1a877f39dc0a08b6a869326f45ac895506922e621d5cf71164d0e7e3318a6886a31a1c3348237244223d481386ab21450d263338a7e868f0d1c55f83a314150d1e564895d0742285a18fc68111e23dbc8958abe860f51ac39242ff9262320c49442f389a2369a048c09107520eaa173c23100aa2c820d5d2bb26ea327a06ec3e5083103060d5893e803b10e421a80dd05ce13cc00e814d02aa058c26e81410181007606e82e70a8a05040a6858d00390b9e2a280dd05ce05540a9816302820534118805501810b9e06e814d01ba1514173401d803a159a173c83d02820072141c0a50505093e13f826e830f183c11840dd8a8a04542a2843921be0dfc1c08379029240a431e81870e761ce411883850a3a1d54947824e803b206c603801d02d6147c06e42e5811a216a070c0e119f10a8e6b78d8881230e6c1cf407f812201fa144c0ff0a110a0e07885f484d316743d6426186e229ea094c5b702510946330924e849b0dc4a0842158d1628020e0c0970381071e1ac81c6840b1c3489b41ed871e23820dec37b0bf106ee5af84af166d06e66cc854d1ada05bc6c241ab8e9a256a0c9d1472851043e0c9810f07420e5454f419f960e2b6c2cd8af4832b51e431e8724830f03245664185a0b22c120bacb350e8a2cda0b3c10d1405052611889e90eaa2b9a086ca050aea283a06ecf2313c63d5206ac5c50b92114498a40c98eaa4faa056c397071a276a034c61500d102561b5835f154901ee7f49314802300a4407400380063e340084069a54a2cf2008c0110a9202b403484f300f6053c3948003026e4c1c04a80c926de10e421a81ec815b00440018439012a01ec06491b300d24dbc0568186819301ec034800328fa47444e880c9012b01ec0a1806880f701a427984f5002201ec88984350a5501ee008811480ef0d8c137401180d200440a88069002201dc0a191d10129004603b801100d2000c279813b08721ce432287130c922d048668bf92865004603b80030e7a01ec0088205012b01a49b78003029210e40564011863e000c39c80110c8e15ac31e872508720bca008c0030e72191c2b5807b0c7a1c94034807726de191439e842b01761c4c26e84f509da061405584bd012a03440ae80d500220b9c36040d5897a121c13480dc80f7073c03bc06900061ce403b80d5087201ea06ac15104a101ee03480770276000ca3e89d10e72191438984f3028e054c0a886190c7a440425e8095068e206c60380270e0202ac218821923de3dfc06a82df003e01ea06acc071036025406a8289037a0f5442c40d5868e009c1ec824d00f501de034800328fa274403b91d10286032609b81ba80ef000c39c80770862061203bc4bd00ee000c39c873d076651f4880842b00d21c4c218843923be18f439281630c8a3dfc06a81ab0272186406484ed0e021b0c16f8311058e06e440f40d5a3be1914323856b05e6057406884ed019a0e0c0b386c280ef10d421c80030e72477c39e8647239618f439280770a8e3ed2034c06900061c4c39e8739242a19149054069800601a4086817501aa10e495580ac830f0c1c2a441758006) (ReplayFast.packedGroup 6 0x194033805f0ada003437e803b00e202e201dc03b00020fd435f89bf05b1019e01d806d079e193431f872724fe0974033406d80da003437e82d5160101b6326863f007649fc12e872700be15b435f813f06a621dc40d40678ba628c45828afd20fe264202fc00d086a00342a3805f05aa019a01dc00d086a01b402f803b00020fd423882d500ce2b840a7843b166101b602f803b1fb200ec694800107ea174c38081571e7e2e8a033c06716e900ee0a9803b00be1c02033c0010ba60eea02fc439001900ee0a0800d086a003437e815700020fd4325863f08560554a528477001a1bf431f800107ea19342e9808104be0b5427f864d0c7e097c00083f50ba626f45988ba321aa322c1fc85df03c61d24615400d801a1c0a00dc6bb152d003600684370dfd0036006929d00020fd435c863f0baa17642eb801b027202a402f82b10652085c01d856708e21cac09b924d004a3ed40228d19191e2fac6758ca108c6019a01dc00d0276006e006800107ea192c35c863f024e11d400d8567142a05741678fc1051a01b40008c791a3231845f58c4708c64fd200dc00107ea192c31f812708ea003494e81dd04c6006c63a8c6517a631bc23182531335006e09381dd0c9a1afc1a9863f0e4e003494e82630dfe182400083f50c9611d405d86ed0ba6006c26e80d110ee339c8a78ce308a22cd43a988d28037049c0ee86bf0c7e1c9c006929d00020fd432584750d7a17542ec859100360cc419480cb042e42b401d81b321a507760a9800c824f00041fa86b9024e31dc63a81dd0ace11c49468c7883bb05440064127801a00041fa86b90ba618fc0a8856708e228543928fb5029e049c675415780020fd435e86b90ba60b340ee41258b860ecc2e0400da086166c00083f5001a11c40928157103e10ec59084df09ca309a0abc59b00024934376863f027a499c395809f1f6a122c6914125801a285400083f508e2166c37687e500db02d47da400d80da166c00083f50c96174c31f8125027e11d41dc800d024f0f642844125828201b206cc52701d502e600083f50c7e176499c4081801231d404e8c6880db174c2cd86ed0c8a193435f863f0bb201b4040835310461c9c22b83d5065207dc09290030e76164439f8739036a2dfa036c59b0dda00042e980b90102208c0ab812700da1422040c59b0dda00041fa864b0ba618fc0aa94a5077214241f0880e80bf02a435c80d30276159a01dc28d00be202c01d8081043a0f64287408180be1bfc3768001005a404406c8879085a0f6463b8c31188a31ca00dd29d1f82034c146801b013e020419540d9800200b43b59067208a31d4626925f17a500ee6378c551876059401d40818c9a1afc1a9826301020be443b83bd0075020616e805f0c9a1afc1a982630102087430983d904f100ee00083f518de453c5ef803b18a9020640580d902c6020415740d9800200b402f90110f42473406c8c30843b319410e8c668a1f000401681cd20ce1edc400904517b232d42878c508c2731549698c3a801b1bb40008ce719c62f7c0068c1c891741b461443d58d7e0b6432685d30c7e0974463827912f2122c30983d51039049695e8124904700046738c1d2532315240dcf6d18dd203e9d98cba851b0a3440743b98dda000463b8c7510463042092c1250772273c40d4823801a2f4a40fc6ed0002348c68c8c29001a2faa40ec00107ea49ca40dc6ed000233ec60f929918ad044e089847a901f31dc07a8c30901700cc0188c329003089410f8c7e894b08c402a84a4815b02b44fc8389154d1ef611881490f791fc60438014877b1fc440083bd1c3d20060b781691c211fc67538e4502ca39f23f7c01d000512e642f84b88fdb1fb439343f3822a0fca3f6c0890e051fae246918089f314b421384f88fcb00046148c612532348a3dec05516e91eee13b89b68f5b29c45838af51f062b6a3d4c6211efd1e7e00f8b008f2f4b44213885683af07f433681d68f2b079c33182568e971b9c342874a8f2708dc38793928f1b0b6c57b44098c4e10223c1cd3b1cd6118c736476d85b6281a3a5c207071e0a4c18993768e8309dc11982548e47199c7c546c98cf61b22289d16b1f6214cc289449d8dc20e346d9849d11e11b362e58f868d931b842cb90c2879b08e41c483cc87d30fa46094537a0a614f2136c26d13dd11ae14a93ba84531c3c14a86d7234907a636786650e42239443188e7109241e4260843d07f243cc5548bc309ce11ac11481e90a6e1f343b641f383e62eb2360c6cf0da228ba037c67500dd02462e580908bfb1b949ab85fd1f611a6e262843f17c11a5e23f869e8ce72d5c9e44641849e2dca315cbb103be4e145d4462988863f4c53043cb8da20f2a266c4cd2235187e3698074893b130424e46158c2a2b9a30bc74d146118563a68b748c1f49ac54b460da4d62b12303c0c90461180686f8ba88b531c1c9a042ed85da0f7413743f387e608c222dc45b0b510326064874b176d127636b849c8bf30c4c149838f268116d637482991199116e2da944b28a90eae16f845a87470e8c1d588be8a772c9c7b8853a8beb16545ac44d98b0613622f6c5650bdd16fe6a184631d9516d654b88e3160d16b65808b8716b22afc5438a0b11462eaa2d4ca11160e0e24562459b8d7a42c4000456d80020fd4635456b81a20caa0d1d23f0ad9))) (q (q (ReplayFast.packedGroup 6 0x131e28b8002894f1bb43de44a596ea0d6452382c116f21ef4194916b0e72000c31e87ec88ef1a2c2454475a68a4202136c6e504d90d665ba8ae70c2a2dec1ac83ad8ea62de21accae708ee252c1c58359052a0eb440b876508ea2d247c69065288a164c5b48b6d098a04142ad830f087e15c485d8b2088eb252c23a8b7488ef2b9c1ac82950e1e4d3c0a4947f205a280c5a48b2102421a2c11c843d102a4f444588b730b961a345b88b75284e0b220a4c14916e911d61d688150fce280c03c83cc875b0e2c91092c9135d0d467c2810507162d5c56042c9940629f42f5864085832b9c0eec75316e906ee2dd81bb08ea16c42de859303ba0d441608b0115fa11ec1188711205a2b3c5c78ae7001e51b42c6900117360944518899112120d5c304829107590b063a68b5917460e3411882c116ea132456682c917aa4482160c38d0e8e2ed41608a59263e0f7e5c78b3086a316c41a881ba83bb07741a8caf505e71d345cc41dd83ba11ec335811083bb0cd40ee8b5916020f7c164ca5908f60b061ac92c9137a0d448168b3083bb07749a6847a83bb185ca29874d15b62644221823706be197419a89eb08b60e8c45f90270d5106ee23a85bb0b6216f42c98b9f160e06ec54681dd05820b245bd84c9159a163487184270bed0b2652f902d166e1fa444490270ddd0b062de927c83bb16f42c985b10b7611d40dd8a8d160e08c494a829d06521c440ee870283772c1c5cf8b5f046212945de82c116f606ec1648573263e2cda164cb5f1fbe2224813908b08ed06ee5bd84c305320b745af84430e1e297c36b8359059215c42c78fdf166e221444188490fea44ec8d68bb103be4e140dd82f285932dec36b8299070e0b743879113176e270c33e82370ed219749ae83e50c550b065cf844304622b342c682c914be0d6414c8a5f062651b42c689c31212422c05d8bb7102a204c33e93430fea1a8c16044a5960e1d4c5db449786ba42543bb88890c62409c810448b8e1e3f4223bc37d138511d62de80c888e31a0c2e684430e1e199c11b89210f2648cc46f854f0e0911467c8917513710eb605d83ac84eb09d4567442586f23e4213ac74d166109a660685c51dfd063e2ce84430d1601e47b582390742041431a8269102a205c47c80990fce1ec42638275031e087c078842484db104c2e6870f098a110c46592fd2466213c136862c887713142cc8ac08807046498343fb8cfa22ca19dc38706750fb613b8233187901a62e586d500d106fe8ae81be87cb1734a3443d986be0d421eac6ab16c109c603c87e710a622e434e827081070a4c2d48082879f0414367829506c21c8435088df0c72424a1dec0b30e050eee2698abc85b71e3416d87bb0ed90ee62e586611f0d0e4632d866913910c5e18b81be869341e40fc433b86ba4fb2146c703058a0a32198c5cd04723dd20ebc1051f2d000600081d685eb000428c42e78002485a165c00105950b66000922285ab000440842cd80022fea059c00101650aee0008f9e818b000406242af80025192147c0011bfd0a36000923c851700049b44279800213c2132c001092d098e00085fe84bf000417a425d80024bda129c00124ad09460009242843b000491242178002482a0fbc001228d015e000805683c7000446240ab800202aa0eec0011f5d072600086528347000436141938002132438b819328f5061e0e4872082af10f44b784af108a2134248414da7c212da0a2c0012615019635a8064802b4dbc00a412795461f848d04113847243c2065c1a3201502e636a84a6803b19fc00e40b58b0614c204ac6d304a10226044923080db1b544a9406b81fe22da034c6e90721019e36a8be480cb1b9428a403b81fa0a2a012c227057500761c48fc6801b1b4c5f14009844e2f1a000c01d001202d40004009886a0032000c01d249a01b4065800900020fd42e985d908e23ed457080d1028a050c95f90b70876266c0fd8a3d012a019a006c6b9003a159c00680b5030d002600e800107ea02e40328009086a02e2004c0cb0012009421d8068804b17642eb801d019600240898ae1019a0094068924d0c12053c03590b70bb2174c0fd801d0c7e1cac43b803b25f1044e00685d30baa1292004c0cb0172007400085d90bae049c26e8ae100da31f400480cd01a20094022811317de119c031877b106200041fd83e508563442089c5d90bae009400e863f029e01ac395811319e1049e06580b90872049c21a8d1e824f0034000846105cd044e85b8876819701b400e8d29001a0a3a05cc01d001a175435c85670ba6129403686b9003a159c000802d0ba618fc2ea8d2918fa349c00484df01fe2dc4483924d16da02e45bc8fb5080615dc90980cb239a1dc44b885990a0634441f68d2a8197174c2ec81e303ee324205cc01d016901a600685d50ba601a459d8bc1167d020619d8c3c803b00740a980b8803b18fc06591e3019618fc39380cb0102003400085d30b1e16341bf8549066600749368348819700341f940b9801a18fc39383f2810300342cd87bc80db0034942405b89c6016a033c56d001a00041fa85d30baa453c01d8cf100d22cea02fc36304c90036006805f0c7e1c9c033405f801a18fc02f872500cf191408981ce80bf0534006403b8002321c2ef8cf0801b003402f800107ea00ec032c43508e100ee0068435001a) (ReplayFast.packedGroup 6 0x2bfa150c1a30a2a0a8420f4517822e3df2269c75114e10006223800f09a6000228ad323034508ee33a823b0391143e038896489ff182c30f400180021de227cc42321f113ce36b93fa880716042db840282b719f421e84af0921005600a815a89e3097c38144d380e2162c2068964896713cc253c32b0e0509b611c826c894b130c4ab448986ae45d422b447f820609ca187c4c3087e43ba06dc105098a0a641ce80db0e3a0c3a183c42721c505562c683068167163423f81550e22114405990a70c0d11fe0aa85430c0d0c060e7815a82ab05541438541223a11441808bcc88a3132427c441586f21ca2205c237074a0d7c5c843ed8a86000a177c5af00050b364aa814985de0fb40a489390816256c044858d28da003c16690df123a24b41cf895088171d3449f42cd927e0524166893887db24fca1e823086631a14198414992aa263ca39814887af0de488a4149803a0f5c0a482ee87af03044aa4359814e0d6407443d1a6de434c7e083ad8a360b621c0d20923010df693d85aa86ef03c48ca43598a360972061c4650966501c061434fa1a64dbc17b851b0345046e156811b219d0cfe2bc901e837f1ba40df432d8cca147439042e18dce0b8217aca71076a2c1a177c98f12a90b8634282071fb90b26068854881b71ba406d4217842e0392137d06504dd0aee082859d08862202146c8c30d3d09be001870281c320f4118805501c106de3848722835f109c2a2852e82ab132415d4089803a05240448081803a01541188081028319ac2f3408f87120b84090408184de16dc2de8593003a0154118902d1eee023c0968381010104b68ba8140811f40b42c985b7051a05542de947f00fa09141ad80810e4e12f41d5863d0caa001c096873b18be06dc0d7808e851b015411881db95422adc5c78aba811f0d6c047415580aa08c457a8acf171e2bf20a0c055046226d42288b8f1335023e0478ca71d223bd477c8e2f1b2e399c0ed80f108fe122420a848b25a50206816947f06ae0dfc14682c9076a509c815863d097a0eac392815502820bd4177805504622e3c1fc878314a626d40408f0285eb1c3c4dc8b55165a2e145d187a717410b261648a85172a2824596945f21210b2616482ef947a2b3c4cd8a5b13e90b262e5805504622e3c3308a5307ae26d45a88a05218e3002146c9dd152e2a84511898307da2aea137c01d00aa08c4816947f0e721cf4a3e9101097a18f41c281110e4e0d5c1c083ab051a3ddc1378abb18122a841fc8f0c84df0f4413782c9073e2bf2137ca57143a09bc4e542c9846e0e7c5428ba10e962822146c7390c7a179a044c01d029201541188939127e0a341bf8381125a2474166839f059225442c990df01123e342c3894d128e16544a742cd8712248a164c23700aa08c48168945127e2fc41cf881712a21d9486f87e90b0e253a146c055046240b44a287290e4e3e442c3863d12a2303c4a7414980aa08c40ee8379222240b43938f91129e251431e8c0f12a1007600e8ab10c2a2dec0a480e1129607761d9811706f20d3a070c01d156205241bc8f790c2a2dec00e8ab1051a0ec453e814922222db4386837915ce280c0ee89af269e2c8421f81ed16e603848fe935b084e0b244cf8a46859326bc0a48ae714060ac4149831305821d0c5b842c186ca0b02070c61516f60074558828d076229f40a48ae7140607744d780e115ca2dc46028a4706ca0a4c18982c1a32e425c26b40e1803a2ac408d811f0c2a2dec14683b114fa05245738a03269e44445b6870d03ba26bc0f68b730d1a0de42b8813b05824e2c01180e1110a0b243f38a472342102c7f88b4881c3040c0b18fdb0aae15645a48593097e0382164c14915ce280c44287dd232e4d2a160c01d1562046c146834b0c2a2dec1d881492222057c7d0428d8c2a2dec00e8ab1029244445b6837915ce280c0ee89af04ee08cc1ca934f16ea19fc6568ef3135a0d945a48a47262e4c7c8fa913916d22c842b881030d3507760a4801d06ee2ac20a4c2c116f100762538149094a29f400e894b073a0a645ba8359148e2b9c0ee8b6900061ba406b870306220bbc3fe8f6f21160b320eec4a514fa00744a5839d05320cb4164833f102e1d9417a871306b2291c19a906528660774381828d1692164c1628b6d0346110ca58432d95ce0d64523835d06b62de41be89ae85eb2dd43f781dc859300744a58359148e040c082832d16d9077657384a514fa00744a5839d05322dd419a906528662d242d78b6d020a0cfc40b87651fb615c439483ac803b2b9c3de84a514fa2dd4387934f003a18240ee89af046e422c1ad8285102a1f9c44c947f14060b245a4867f079a2dc434b891283bb0d64523837d03ba2de200ecb7506b2291c00e82cd935e0df41d6401d86b2291c00e82a1094a29f45ba835b0426280c9da8640803b0b3400e86ff0291007600e8625029100763048b7314062dd42528a7d040e3ef44548767003a2b9a166c71316ea000c16682bb0a2e0bd45b68a0309a644043048b750cfe000c1668b6d0576145c2528a7d0e1e4d3c5b9833108863e345a444d396ea280c33f84a514fa1c3c9a7928f16e6086410384d311420cc42a88ee889a712945ba8359148e1844305823116e2450457389af06b60b22252c4a5094f18545bd44a596ea0d64523821d094a131c253916b0461)) (q (ReplayFast.packedGroup 6 0x37e057819917fa0674676816305fa330c07c8c1b028e050c6748bdd160602fe21a8ce0815f0b7401c8037008217442e785cd01be2ff405f809f015e029c6298c1b009a03e43ad8cc30fa20bf41068c96817f0b740208bc90ba2173c2e680e72406140c28d8cdd05b2106442087d5041a02fa06fc0411792173c2e680df01ce480c281851b19ba0b6420c88410faa02f405fcc9705fa0c0c66180c501f2306a05ec5d10b9a083416e8c94815b0bf4903821280eb52a41768baa80db1d344de406580b2035c2d1841300c901867cc81ea80bb0e84221859d020a3e4c35886a30d561acc8bf400588f640b4002404b8e1a110c1fd402ba59211ea006c575079d00165bd8f0700ea00340158a5f098615cc36a83f9000a012c8c484e680970dd41fc866110ca41e44248bc3139a077c02e825a801b0034562402b80ea01b45a1400d80ea001452f86d50a9600342ee80ad11be00ac59192c9168e2cac1b08720805702b446f8861108a001400685df14be07942ee802b052a01d412286d50bb610fc05e8b7b0ae62734274858f08d2025c15e80bf0ed641145c9806100964d1a05fd2c9123102b65bd8a5f000a01d40068b37087e21fc2ef81e10bba00ac14a82450daa176c2e5870d098615cc3f493971052041c08480ad017e14342838775061e139c4328863109223944e680bd012e2e4c48c93f6817f02b452f800500ea003459b887f272e042408382950daa172c38684c310521fa42b9843f0bbe07842ee802b048a176c05f830f09ce2194431884911ca273405e8097172624643bd88270eba1dd424085f1083502fe52f8005052a00342ee85df166e21fc3f486d50b961c342618829015a506c2b9843f0bb61bc405f84691092239c08540bf94be00340f2802b0daa176c05f858f10c62394085c0bd177902fe29e8873111a16ac2588200815b4b2403a400d801a08e44fc80ad001a18e43188a5f052a01d412280050daa2dec2e5870d09860fe42b98a3f17862914a44882908a6227428386f11096219c234858f012e096429e400d801a130c00e400d94be0a5436a85cb0e1a02b40068828815b01d452f8897015a2f0c5bd40bd8aee0d8419640ad964602b49648b46815b0a541b09098801b297c14a80751f0a00349648b4706c202b419e400d90fe00142e5870d087e19844598b7b07f215cc5e18a452912506c006889d0a0e212c23480970d2612140a640ad866a02b456c4075800a297c36a85cb0e1a01d45bd84c30216241448189a1154e198c0f3829506be08dc0be90a92936095c11680bd02ea018c05f877b0586268c3e987f70fe6041c83c8f851052179491083f70eba1dcc1748267041105f61af829503ce130c30486d50fb61fd420782bf06221bcc3808b44817b08dc1af829503ce198c26186d50ede1d7c3bd87cf02fa02f40fd82570fb61f6444987f5081e3e1415f834324421bcc08482e30022296c10485e503a60fdc3ac42098be6083a0fdc17500c505f611b835f052a079c33186d51346233c084806282eb0d7c02484450ab1042e03a8b7b14be270c562835f0b062c1a03ac075166d02560f3857303f228fc44e81031096219c04a4075803a2c1c4e1857307f2198421f8a5f0daa176c24d81e703f20d9451f8a45113a227c081805d10961f7c3fc8469232e46b450c837923fa07ec2df8a8d20c607da036d2c902e900160028b36803316648b640058032297c36a85cb0e1a10fc5bd84c3155a0fe42b98a4b11fa2bb41058897113a21fc433939709d2012405e80050b32141428383e710520a5414b891722e1001652f801916f6015438684c3149623f42b9820b0daa10fc03a809715da225c43f9397113a219c274858f07f2042c05e8049113e1f7c2578aad0b9614f443d887310ea21f445d8839111a41142d5806127ce060c0be81e700da1f2c0028829052e0acc104841b07ce23ec3ac420995da227c41288970cae48ec12383e30ead00160f38aed113e1f7c3e5853d10f622ec3ea8879112e217432b86af134e092c3758679247608d43ab831b000a08242fd424b862a080648b8caa80db20e43fd8657049601b415a82b924761bac20d82eb07ce00cc3ac82010085042e1fc865709361d3c8798b9300da1dec283853680332dec59b84c314be1b542e5870d087e0fe42b98661149623f4576820b00ea225c44e887f10ce4e5c274858f009202f448b801910f21eac00b85990a0e3f840854019812e009c41f877d096e0184242848111660f9c11a80188b1f130c2b983f909d203ec2734583846e0a541fc81f9187a226c44b83c3289115662618237052a268c1a18815102e41e43b28f6909ca1562267c4cf055a068a2b6c3ed0e05159e1bc900100390dce1b98729248a0624a3545178b1a145a2adc59f0599145626893cb0a2913ee2b584eb89f613ac28045578ae60072259c0d109650b9e26482e728f5154619a810f281a151218fc10f063e151220fc68f083d114e369907109cd08fe13a8b36839308fc22981c88a9f00745d48a3f166d151e0e7815c84b3096443a4545821e41d44a145418b0e43a2298c3790c9d14be1b890f6874710f403c868b04721c3c13b86692342023c3f186b31ec5015e324864300ad034e1af83a2815702ac069451d9f961472187c661061d075e2bb81d68a3b171c7f885c48a33048c9f8407780ee) (ReplayFast.packedGroup 6 0x27c67681b317fa00bc046804d0025027e636806302c603c401b85cf0b9a10d467081d109024adc3da409d80c6058c636803f19b21734281851f0a4233b466e80dd104e1e1c447807f18a602745fe81b119aa027c39885aa813f337424080be813b02343f5407f807e33642e680dd104e223c031816318da00dc0d281a717fa3354246837c80c731b4004806319ca434446e8c5319da05ac16640638012434c60d803f19b200dc27180af105e20dc43a87990a724bd42818ffb18a500fe01f800901ca02c40758bc909aa068a01fcca7085e338404e8009006e058c01f803d034a069c0d48c6d17fa3354676826b0792271403f403f82c6329c2178ce1013a00dc629803f19da06740d981b518da2ff466a83c9138a288201fc03f00a3109c66e403f885e33842188ce5006e173c01f8505107221cc00b4041809a1d62019c037002d004e2e885cf01d203ac04f81630eb2004a012c1631f8213743c04009804a325c03182dd0ba217340128c97041a172c3eb8891006633640048ce5086633bc37a861c8067009464b80411836018c0194041801233940128c9705ba17442e680af106a1f54031820c80670b742e885cd004a325c10687d1105e1f3c019800919ca00dc2e785cb005a1d7c1ff84df19d2051c0a88c6d01262f72012c00919ca2f242e785cd0b960bf41818cc300821374012827919b20ffc41a882d105e22bc41c87b7017a33bc0d184c9028a10b40b18cdd083214146768b67036631b45fe808d0f11009602082fd19860c0c0048ce500a222b40128cd9017a031e2198cee817b17342e586fb045e1872012c00905fa0c0c020917b00a220ec60d802909ba330c6728bc90ba2173c2e685cb07ea0ffc41a882d106e1f343cc8025190a07547dd81a3214a132c7e1842d008a337401a8419082e1d64282847d014633b462981a90b85014660d84dd19862f242e785cb0f221f1c4178025190a07540d18fc3018e132460d8ce509de33a48a48c53262201440b04041860a335417e8cc30012339416e80370b9a172c0208cef0df608bc30e8891101a0c941e18ca6815f173c2e584e307fd010605e8ca7015e0bf4661843719c20274020843319b102f62168cdc80830024672803505ba00dc2e785cd0b9600b496680431012210c41b841907fe14d4271832318360ac47e040098012010464b80af85fa02bc66140418012088c0564009817a0b742e885cd0012325c10687cf006601046368c1b005200dc21a8ce101361d7a05ec2dd0ba217340048c97041a1f5c42185cf017a140c28f80e30a4233b466e841d08fa123406fc08717f902f616e85d10b9a002464b820d0fa200cc0208c1b0052173c9888c5301461d6c022804d240a2ff2004c04118360b7417e8305198645ec66a80bd18da037c1e384312622314c0048c8503aa10e499540df8606146c5e481a2817b0bf4661830519aa0f140208c1b005202f407780df006a03c62158cdc81df058c0b488ef18a5037e06280372025031604c8ca6817b010460d8029006e147c071852119da33740bb80352026024c0468bdd25562ff2057c22b194d018e10f8ca680ab173c2e583fe80830b745e485d10b9e17342e580af00aa31b40a38ce900823f04031814309ba13d464b8bdd19b2083423387d1105e1002020c0af0082330c16e8037179217442e785cd0b960ac405e8c97041a1f443e7882f100a0c8c37680c509ba13d4063c3ff19b103161e880e30a9102f602082d3015e01546368b6f19da029c0a38ce9179204bc629830503aa335416c8455030603440a1851b09b62f741d783ef07d62ff466e880319b102be0208cc3045e02b621c8cee80ab0b745e485d10b9e17342e580551f82137427a8cd900c6325c10687d1105e0ffa031c303018901560208cc305ba00dc5e485d10b9a0ac402a87cf041a325c1828cd5078a034419083d1100e058c3dc81c3013602fa02ac0410562330c16e8037100a0c841ed8ca680832f241a782fb05ee0bf407180c526ae0b2201bcbc90ba21734020803718da03dc07f80fd01e2306c6728cc31872015416e82f705fa031464b87c501bd015601b8c6d01e230e407b8c1b014e03f466180ff19ca2f242e785cd0b9627441ac925b0a06137427a8cdd266a336201bc0af006e00f461c80ef025e306a01ec19121a100de057803d0b9e314c01b8cc3020203e40798ce5183630e45b790d313a233b40b181990a0614845fe8cdd007312341c0403798a6018c60d80ef187203ec67280a3015e00e401b8041179217442e785cd0b9602b4158821703322ff421c804d19de1d6c3ac88ad0f1e187402a80c6815b314c0318c1b01de30e407d8ce5014600e401b80410ba2173c07a88ab0f9e1d640268bfd033202b405e8c9681eb02bc99b8cef008217342e5861d0dda0cba031c0af065600f402080df0f921dec03140df8ba2172c06f40af807a01042e885cd05ba02bc67280fb01ea040460d8c39198604bc17e8c53192e08343e8904500c5037e15882d101bd018e0a3814319d22f7402480632606119466c842f19c102be0578c3901de306c01c80370ba2173c0978143086210d46298bdd19b23384052804927ee4c6a084c049020f050c5ee40e7825e314a06fc1eb190902be16e803d008217442e680af02c606440cd819918a633545fe804d01be325c106878b25d9)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c9ae40998b1a065204bc5990dd21c2406d871b0119024e0498815110a0aea049c23904e1023614c839d098a232400c84c528ad00de2108036802b4dfc00a408b858a068a042c0a904b901fe3ee90790b9608dc1af8f69095642a43ca869508ba4d0a035c5cb07f210fc330823709861c3c0fc81e70172225ca448733116501061ae804080c72bf4567948915e9011614f812b0e2e0d4c8fe8651008a068a030c23305c1016e264911d03ee434a02bc10f0aa224f202acd970d3a36aa015c02b0c321ce2028d061086e4022026c8c10d3d0126209830d0951011e32c805c808b157446b40438e221c4c23d403b846e00ea020c665087e075a01fc70f0b6900f61ad83a280731c5428a40378d1a27b201ac67d02ad00ce397831e8063008c20f402f8e2e133a016c11b04c100a62bc81e8804f1c341a240258e1a18a200bc3a7073a2772009c05704c9002e336840d20c2162c21b90168013002c66c842f00163364004843119c900260048c39005a31b400980a1014a039c60d4013805a31b400b8027001230e401885d10b9e00940148c5300262ff401988730eb2011c01a401399c200b46368017004a00a46298013183600dc09894a117ba11f4017813519d100be04b84e1018500a60048c3902f605e466a908517f9004e013800b19b200dc0098873005e14f2013c029004e041c60d403582622f7200bc02d18da005c60d8009187200d405280e6806b00b463680171836009401a812f0212314a01ac009187200c42e885cf0df21e743ad8027020d005e0058cd90012005c61c402f8dea031a016cce1013600b401a8c1a802f005c0048c39117a00bc3d24035805200d4012802e806b00dc3df8035038900be01b8180805b33840048c39005a0594629813b19d2329c09b8bdd004e119425c8034805b338404d806b004b002c66c80091872005e28580508017173c2e5800b004a339405783fd183600e40128ce50b96173c00583ff09be33a40578c1b001230e42e6813b18a602940a38c6d002e00b43bf91eb005d00b62148cdc804b009405f40178012005c61c4025804a306c00585cf0b960ffc1fe84e508c633a45ee802d1986052c636803d001230e40b2813f18a500f604d85cf0b96002c1fe846317ba0ffc2728ce9001230e409f8c5324aa4b4c18a8326805b173c2e5800b07fa118c5ee802518360ffc2728ce9005a052c636402d815a026c2e785cb00160ff42318bdd004a306c1ff84e519d200b40048c39006200dc2e6803d0dda20cc1168ca6807b002461c813f18a600f43c88f6505620cca01ec1650f3a45941bb4025805a10e4677802518da002461c8031006e17342e58ca7045a026402188910d32186a012c5cb0b9e002c1fe814317ba119c012403999c2118c2308bdd02a233a200bc16502da05c46298bfd266633b2005c02d106e005c6728009187200c401b80390016031463640398086329c11680ac806b002461c8031006e05bc66a8ca70132010c115821f044a330c64b8c8503aa0be41094017801631b441b8799001230e400b8c1b0142138c9ac402f8a16037200bc02d105a002c636802f18a6002c6368831111620bc43a87b7006e005c09d813719d22f742338093039a15ec3a8853e805f1e6c0048c39006217442e78283014a0a24285875919da3374022804d17fa128c0424017905a00b40048c39006217442e784df19d204ec62980a50eb201240a88bdc801720b401680170016339427180131835002e21a8ce1105a20e401680091872173c2e6842b19ba469c20b8ced08fa120c00580de802f20dc3cc80091872005c7b98c1a802f20b40168013801230e401885d10b9e050c0978bdd18a6012405287588017002461c80310ba2173c0cb81a118a62ff40528040801300dc2e785cb001200fc66c800b1836029c4e88503002e337492d8ce5002649641ff40138016306c0538009002e337492d8ce5002600fc66c84df004b051c6744017802600240058c1b21a606645fe89d10a06058c00b8ced007a314c2e780390116041a005c009002600f4629803f19b200b42e885cf014600940b1819917fa00bc02687590eb620b43c280af19ca10d42158ce100163372012c009002600f462980a3007e336401b85cd01d6140c012883b01ba33742908ce509c6478405740258012004c01e8c53014600fc66c802d0ba2173c41780af19ca148402a8cdd09ca00d4674875b0092052c5ee4017802600fc66c80090b9a067406c90d301d6237466e8c1b0a06339406e92e3015d004e0318009002e314c0d381a919aa33b40098c1b13a20094281807f19b9004e031801718a606a467681a517fa00fc66c801319ca31b401b80af105e1edc1724017807e33640098ce518da005c60d84e3015e476c97a4017807e33640098ce500c6002401b85cd13a2140c02d8bfd0362335400b802598da031400489d10a4a140c0098ce500c6058c6368037179217442e5802505620b2c1298c85058e330c1e28227264a072a02dc00913a2140c02d8ced007e33640098ce500c6058c636802d006e2f242e885cf0b9600bc0468025056200e466e852504a60b2c1638c851986089c030405b807e33640098ce500c631b400480370b9a06cc5fe805b183627442818527002f005c66e887310720372009c06318da00fc66c802d001200dc04e817f18a6) (ReplayFast.packedGroup 6 0x220c1c2886b1f66144c0d540c7815e0dfc580800f003a4c7c567803315ea02242cc8b8f0bc1030e001916a81371b5492040138026021a040c011146d00ce01981190afe161c602803310e2030c00e8081013602bc063874d16b1031e05792c9018e25d424e89b2818f0e343a68a590b122e1a061d1110c1e020601991110186100c04040c3a2222b1458392c90b0e270c7ab8a5f0c02296c5084073858a1c0a019c03300223d5c5184033a05a3d5c0398033018329643a68a5e806701cc2c3911125920b34019809b21be03043a680c3158903064de8b31176e2afc5ac85a707b101ce7ab8073018208c40528a58818301cc05040a98462029451140738152026c2c3911125923d5c019872906ae1c9473b90df0caa030400186ff0c120314039899b134a50648b480c680e708dc14280d3018e01ca069ca41073e2d52063c70f0cfa10f431b828c818b288c55d898321122772060cabf21be26f452c80b1873e2e8a054c58722224b247ab80330136208460485610152029414a922104623e1486f8c0112be2e8a054cc0906b61582019c2cd222202c401980a900220e2c1cc8ac481630e142c38286806700cc04d85c9055e0e4a057c011146102a605482fe8067444401980af070a518a057c3850e7a0de401940a9815202bc0088a3a8137161c058809b180a28c205fc4c10da600fa058d445013602c405ac74d180a297a058c09b180a2962056d2c906fe125204dc0b10b0e026ca229111157e004486f92c900af2edc4de80ad174500ce01980568137511405f85870a824b2400880b50182437c4e1809b1751030e4e1935d175102fe88880b5288a2b1205ac74d002102be1d28a1e815302a4498838b145101fe2b590a680d75214248405b8b02078c15482a700f501360818e26802300442c6804c802302c4008902d25920ac40448991159e0074334804d0b0e2bd402d8afd00ce3e445808aff06f2173433c8a97046e4eba02dc04d0b0e2bd4008902d159e4b244c8807d03ce025451f8379020a2a5a026d2c9132202c4008872921be0a1c58083790fde2bf41c28411152d004602d804d059a2c1c03580c70022152c057912d16022b3c03f8afc815f161c3388f7909b2112c09e91530169004681680c700d62c1c02682cd16022bd42cf8acf15fa079ca44801d002251cc54b4011818e01ac583804d059a00449db406ba5922644816806b017d019e335806680d719ac814804d059a2c1c2cf8acf003a130c20580d880cf030c21387a8809b2c1c02680af00b60a5438792c913222bd411b8587283e21c42a081190f3e12f45678aef15b6514c9f885690cd21b842d0843d003a12fc68d86d724650136057805b01622c1c035858d009a2bfc0338aef10ae150c1834067a59226442c68b01098a019c6e0404da59226440268aef0dc2165c069404da59226440588b010cba0d7c42b80c508464a9c0268ada80d7007406d8b07015e4b244c88b010cba01ac8168ace80d74b244c8823709861b5c14a80b1056201ac21f8afd13fa305c57f40dba592264458380af066a0d7c56d8b010cba116c02640af81624b2415880db13322a7c8889007017a3ffc57d8a750ace51cc4f98ad916321c3414986d7098602bc119867f072210fc3a183e5084e43e458a40db81b6036457e40dba25a176c964854b01b6165c0cf8991152e2bbc80380bd14e23a4c4f583ab16022bfc962823307520b8206dc5db018e079c06d8a96818b038ca3d405b80b62c1c06285932592264457e81e701b62a5c0dd8aef0dc2034e06989ea81b744447ff80630acd031606280d9884a2a5a062c66b160e02c496482b1052a02fc2a580c50b82031c11b8c1716022bbc57f865d098a40b413a843f13fa1b5c064d0290039031e9648990818b06ec02d40c38c4218149288762817f3e9c57a405b960e02fc2c980b12592030c88885c500b600744c88fff22222bf40f3806280b716342a1805b08a1030e58080bf059a2a5c2c980c3002319ec96480a5204e23dc7c788ff1322004457e40c3a5924edc4c840bf856202c416685932592109405f8b070186031457f868111e23dbc0638fa701661712063ca93276e2632062cb1f0c421a3c3b180c70b91030e33580c305624b240628b070e1602fc2128593018e2bfc2e686df0d0223cc0648295152d032636b92c905621c4446684bf21ea068a063d25121ea1472062c7630c4e02c2061c4b50b8902fe212854481630294118401183ce198c36a823706be0a5440a88130fba1fd4854949b09ae0b0c1158010814b029406480b1017e1bb406180a11531030e1d985170f7902fe05880c9014a0774a1b40b18dda028458080c9014a1bb43de858d032a1bb43de858d21be029437687bd0192100c18e80bf06be0a5438780b101421b2c5c38ba30db6131489440bf8dda4b2405089bc817b045c5f940a58dda03842c684150dda03842c680a516024b244de82cd157e0e2c9af90fc81731fbc80040b195ea50ec118408d8e1a0232052c6ed0141013634380a4809719f4025804c815f001458740ad871a0e7a03fd3b700fe2052054c38d073224a2053c00f02bd029611b84430e16488431b902711e21f0a051c3a10125028608a82310eaa181c3de90010b1a40a45c092c906f2437c31e8a3113222a5c57e91790ded027e119823912fd027603c808e8137)) (q (ReplayFast.packedGroup 6 0x140138011076245cc47682868023009c4f4800500c60a9405a80ad00222e345db8379018e14c45088a5f020608cc33f836500120812008c011129228ea031c9e9004e001403380ad00662bbc0578379200e459c05e855b03be018a033c4dd004e001405a86690aae10fc2619007059a156c2a988850e9a282c1198d8b0d120f52013c067000a137405687bd00fa025401380ae812b02d40028067015a01f430684dd0f7a4b244f082cd01c602541bf848f06de06ec33581af0f51025626e87bd028213743de92c901a61d3402b8a5880fb02545774067800a02d426e80ad0112019c57789e11569019e26e87bd0aae419401380af13c22aac4ee859d1fbe3aa48d04027a5921c4416c832902220dfc84f866b091d001605a866909ba155c21f84c30e1a4b243de8027015e01f405c83650dae00140698a8d0cd6019c1498bb71762173433c87af0dce0f94893884703be461c1084005816a009c03e84dd0f7a00140578669087e1c3496480d917462a1c505806703da2eaa06cc02701831d3405740b9818202ba002c0af09ba001406e86d306ca07e40f3889f0fbe1fe48cb91ad13a502560708b8c80fb009c05784dd016a02b4044807d13c202e455a8a4f06f23e4404a8b84817302bc4f0816309ba01f433492c90066419405c80d90cd647b486f8f9125ba0de407283b70fe103660578a5515762d541b28379001226b450440b982c613743de807d171e164c2ce943314820de404a402789ba02d42ab80ad06fe02e45778b01004e02248328f9115b62bf42ce80da804f29c426e87bd06fe2c043348557098600cc583867b0dc6036454b81ab046e1eb406f80270da6178206fc5cb0b9a2bf427c8afe81b350041788117070a156c86140b986fe02d405680b901b2037c0709401280a0bc2070c74d170d037e2618f910e9a2e8c55f8a870b961b4c1ad846e81b313743de837f0cd210fc3868bb7171a2a340638ac506b608dc8458009102a22c44c9867d0cf22ea45af84f91761031e26e8bb70aae50040819397110a212405e8ba90a9e264c1fc8210817b19ac12640b989ba1ef41bf80b5015a02248b9816302223e441db863d06e61ce42c98b8f170a28248328bf716a902d626184dd015a2c9405c8aa1159e0d6c11b80b481732b3c1bc84dd16621d3459b80b91f224f4a05cd2c9166236bc0568b250112419458d89ad13e902d6598874d166e4194044941d1635026e2e5809a815b031c05a801d015a02e405e80d301b203763a68a5881b300cc816823f05e64b2461b874d110a26f41a48ba281a700cc5cf8005175102f605a81410f7902e605a87bd028202d43de8089017a40b400e92c901a602e4621899a8173034c05a87bd011202f4281803302c650b41c2902d015a007406380b906b6278406c8a3c81a702d43de8089017a140c0198163285a0e1405692c9136a294c5ca839f017102f601985930b32168c7c68b508173140c01980b50f7a02240b1942d205a02b400e80c701720ec40ed40b9a59207f4281803302c650b481683b706f20eac05e80b914ee28f40348b2c817b00cc5298ec1172902e65c787e914aa0c5c54240ad816a00743de80c70a0600cc1bf931f01720224394816302223e442b880ad0c7a1ce42c9812d017a034c1b98abe81a700741bf931f0f7a02e47c887290ae2140c0b180ad022218f439c8593006604b405e8f770e22051414280d301ba2a1406d8a7681bb00743de837f1f22140c3888163028a02b498f8f7701a6000c37f86090066044431e87390b2604b432a80d701ba2e3c55d899f1412040c61a82330cfe271a06ec01d06fe00cc98f81110c7a1ce42c9812d22e60e147c88aa1005a2af44fa815f04660b8459740d3a63e00cc5948b9515020fe406b8e32817b140c019914506b6002405e8b9509ee2a0205ec23713c2236453b40b986fe4c7c00e8503259200cc11f80b91b5e034c5cf89c30aae0a140888f910c7a2ea41fc80db0b262ffc05e83e9158a0d6c77a40db8fd2221442483f909fa522205ed31f047e00cc5cf843f0e1a4b244e187bd0e222ffc60694ab017a401c508864904862a3410981ed17620a849c78031005a136a069c74d01734c7c11f87bd06fe1bb400e92c9006626f4487890d17322edc2cb8557186e22144248f9117460fe42368211291102d65c080d3018e4b2405c80b500da270a05ac0db016a51cc55f40b5818e034c05a80db01720a143a683650b1a140c0198b9f158a1c34262837907ae24540048ba90c860374546809b8dd2026a06ec0331f9e09a206dc0c701a602e419a845b018e034c05c80b50b1a437c96480570e9a4b244e1839f175102e605a858d0e5240b481490df050e0d5c31e8655070a1ce42c980c501b60b34a3f83b501ba2e8c05c84fb0ad9037696480330b960e7c4d28961136a26f44be84430cfa122a06dc287070a1ca41ab90df01b503162c6872906f2437c9648abf018a02e487d40dba59200cc06c899b12c226d411c849881b300cc11b839f172a126459640b58b1a4b240198a5912ea294c26280b501721ca42b6902d2052437c14384eb06ae0de451e863d070a15ac5118739284e08dc2c98b91059902d62c680b514b1034e0508231014a2e0452c40c7815e031c3de800f1601031e0198af5015e4c7c56784c51602003c00e80c7160e1b8461b86c90b2e) (ReplayFast.packedGroup 6 0x55c8ea8b99098a043c2fe8a5882af045c376902b0e7a011c0318159160200ac19a815717561cec34885ad141619dc2c98713059a057403c8a59052a1b448be808f1026205c13d83e107ba09f49fe87b1031a110499041598e1e164c00186590ea627ac57f8239082623442218af50b6e0b341d0806514e204348be88150fce214c249411780c61c3c19a80470e761a44323873d0b2640ac0448239015203140608095016a000c45a88a302b2026405d916b017203d414a88bf102a204c45384f3273e007406c80ef8b160142041c0a9012a019405a406380c640ac06280ad018202d4044827f01ba086407780ba80c7020c0b480630ea61cf42db82cd008e1cec348902b15b627ac57f8aef00ca037453840638e7a16dc166818900c5020e023873b0d22192439e8593205650b40b48117169640745d9824106aa0eac10d82910106282c5d58a8701de2c02041c70900061d4c5188af515b629c44f58aff15de1b44262886f0105011e0b3804702d3042455f40478e7a16f41668047288e140c39d869120562e645058093960203145d58b59121a00ac176818e808f059ca23873d0b7a1cec3488047001e0074049816593d604be3a980888127024c16640478e7a16f416694470e761a4409780b9139629040238a52825f1cf42de82cd0b261cec3489447025e05a40b2801d02ce024a0b5c0b5204a02ea049c3a10125059609783ed099205920b4c089140a19641b0800d020a0f2c00e89f507da162c228412f8e7a16f4389851f0779024e084812f13d62b6c0498af4825f1d4c097809482cf1cec32490d91f52037419541658dfe10b4296415d9f6245ac1d6814482b3055c04483890159055e3a98a0b07122afa0aac38525c20d1a0a8c5cb21521f7c35b414d97562d6406289bd1732296436c86c5052a11c20a5c60f1589051e004848a828318545be413f87563bf209dc9910056019a07dc02b01f602b209cc6210dfd04d6374882a80c7048c0314119859a2e8c5058b591732046455f412f815a02f4252808881ab160406a412d8246011629783710089047e3a989bc80572ccc015918e80af047c1dd402b825a04bc1b3836906ae1c7c3a98b9914b226f45059107047a4d9455e936317460b344b4801d0056015c39c90050b260f7a02bc2cd0d221cdc02b8ffd16b100ae0c4813f005504be096836706ae048c87b87530e8e01141ab90f702464e6c0708a650312503c497412d8ea60d7455f412b80fe242205fc5cb017d046632f805c822b077c3a0410f86c21b4414a826c81e313149d640ef871e3b6206ec3b1054a466c087834d229a277c39e81151fea04e4099812325e60a3c99f82cd01de148c00280dd01e209dc5d28e9881df0eac00e80ef27463a6a077c4dd023237ac002839501dd046678481731b41043e1d8873d07620a948cd811517724c5c087834d13be04cc1d581b9059904561d889df0e76045c091942a8223134c05d410fa21242e41aa410d890e08c2085c44908f10196103868500c9042654b87530159041e1668b990b3a2d6201ec03d015904065cc85f5170d03fe04b8b8680b32d645d58a0b00b22e1a045cba3137a298c06240338e2a502401982cf0116158c0ac40fd8d0a1b9c9bc40fb86ba00f2002c0050309006e002801a81f300141f940f7800a390207ac00508ad03ce002820281e300140b340ef800a0432074c0050441039e002899681cb001439a40e3800a3922070c00528a1037e0028fb481bb001490940db800a2ae206cc005174d034e0028a728197001453540c9800a2a0a063c00513e103160028bb48183001458240bd800a2e7205dc005151502e60028a5c816f001458940b5800a2eba059c005177902c600289d4815f001453c40ad800a2b0a054c005171502960028a9c8133001459a4095800a2d72044c005141d02160028ae2810300145a9407d800a0e0a036c0050b21019e00289c080c73d6412080cb202a0d5202bd1b30c3100f600289c106b62c12012c4c50d16165401286a30d66061a019c15d02c202dc0424027888644f447388df0c6606da008c47b000b004400292c9137900460088027006600f431e94790e7202cc00e403d819200ce81684dd004e004400292c9006626d4044899b20ca26945fb8960804f02b400292c9136500460088005259201b44c84011800a4b244e14005800a00445c0801c802302b40028011007a015c00e8063171a181c2c6854321c60fd438882510522242405d835b14be009c30040638ace2b1202bc057170200f402b8063000a03142b380a880c7015c01e80ad00ce018c03e80a104620294528407d801e2e1a033c057013202cc0aa805680c716343928b810c7a1ce403194790165018e143838521be018c142856d0622293c5268b8480c702c45284057800a007201ec005015a015c01e801d001e02ba02bc0a1160100f6574858d010214a4579402783ce1b5458b40118022001400e8b81015e00740138567157d009e2c68a590e5e4b24052823121be015a008c005003a003c0604005a05a004400284dd015a00cc57a8b8316522adc5cc874d173e02248328b51007a2812008c005015a4b24019801105b62e0c5cc8a0506f24194119867f0e523e445a884bd0ae22e545948669095e32dc3664011800a00cc57a8005002200cc179401180662e7a002c4dd0066))) (q (q (ReplayFast.packedGroup 6 0x13242a184f1076d010600880c5005e010407f8a86808300a407c804d1f1a164c00881630e2605140238385005e0314505823900b62c045c3802b008201641a88f6b166215c438d87d91026013c028807b010e0eac08f825503be258c0689080810f1a4438986750a1e08ec0e4815680f700bc26280290e1a045c5d5846b14b10136008816301f200a43898145066a011c1c2802f0a96170c02691012866045c5058239012603d40788b5880b3041402c40418716010203ac70f066101ae0c4801080b33e541a086311419006e07d801a809b004401785990b3a2d3a01cc58b0cea43fc0c5804f199e094201bc2990269004601b82cd002603e402180110b7a236c00e90a704a207fc3cb4037859a0044062802f006e2cc42bb8b87098a152ca3f81011fe6222481380390136450a01cc0c50d4e1b4438e8a5928262c0455f8121141500de009801d00a22e8c0088037157e0ecc0ac4037805e51fc5ac84430b96004c00e805b018a03e4580804700560ed45438477141500be017823107e20312017c0391732013401b8011005e078c02c834b008d0166155807b03123f9a026c2cd006e2e640948010806f013401b805905ba017e1db8046806f052c5db803700b2017c5c382cd0b4a0134371829917320354081853b14150166009801d00b22e6202fcb99009a00e400885af0a3203e416e80110b5e00e4a3d85af288e50cc0d38b6a809b01345cc8a8700721c5401485af288e0b9c07c4029960200a45db404d97322e1c01c804d00b3100c008404d80722a1c0088b01059a013455f856f018a00ac265821d00b229645ac829507c2282c345809c80b7031432f856500a22e8a02cca0b0ade03140158b5900b6168c23f404d854a078a01cc013003900de0098140801b04140068361052a18c4317834310324e0a014c7470189004e02684dd0f7a03143678059157e00445058075006e004c0359443059a0e84580802b005226f41d586671546017c78f8eff11ce0a4403e81530fba0ca408a82d68053004403a808b048a031426e87bd0022004c0268059157e282c03a806b0d9e510c16683a1010e2e1c580802b006e08e4487868b00f200e4148829b052a2964194837b037a4314014406b802600dc03a8059157e282c11c8011009a243c26e87bd018a1b3c2db85af0b660b345c38b5907421a2c03c8b01005600e4148829b052a296410e83290aba158c06789bd27fe01ac014cba300522cc2067c02b024d01ae1bd80710a8d00e6062805f137a1d84811884f0c5e01ac2b24013806e01d40088059157e013406286cf150e004c2d780dd170d004e55f8a0b150e0e6c062829900be26f411c871300720b34a228b5900f2033c2c28f610cea004c6e140cf847203143848b310aca3fac8808baa807300e4062403780ea016455f8a0b0472004402680c50d9e033c5438299073600dc1668039a8421594580802b204500de55f8a0b150e0e6c2c98239018a1c24a228b590b462e1c2689249166215942f78feb14b22eac01b8038819f016455f8011141601d42c99443059a01341d08087170e168c045d44516b1021e06282af09a2296492485ec80eb004402c80870b2601d4a3e80c500b2021c2c98b99157e282c11c82cd020e055406740758b26282c55f8a8700ea3e340834075818a51fc0808b01005601d2043c059157e01340628087170e022c54380dd86762c02045cb9900b22afc50582390022031404582cd0742033e475809b80562c02045c4dd0f7a0ed402340879732282c0088059157e013426e87bd018a1b3c0239065070a2d647ef88890eca409c474917d0e0a29644de8087150e0ed4194829d27fe0462043c059157e031424b8b0080b3004426e87bd018a1b3c38480dd008e2a1c1d98b01059a021c091812d16d6511452c8b87052613040df80590b9617ac5d14087818a13743de8047160200ac1d9804d1732021c52c8371053e026c2c9808b09422cc204dc2cd14163e3408386ad16b1022e0628b0100560ecc1668189200a04fa043c4c3018a13743de8b010056282c06e8a87009a1b3c3848293062617e45d591010bd6164c04584a1200a2cc2026c0cf070a03142ba8b990af22cc4225857109ba1ef438f8011284251148b182cd16b22e1c2d18b010136037455f8a0b0d1601e40a68bab0d1a03bc5d1808714b20a5452d808f137a0f8433a804d04e5021e38a8329043a05140e78719010e0efa0a6c4c109ba1ef42e686e5045229648b58bf90a66182462440ef8d1a2d9417c938e813703142ba8b990af22cc42b8801122c62e1c260944516b2033c26e9421150e2c0416687bd018a1c2450583b700ca3d6ca188bab06ea29642f589bd01362e8a067c4dd0f7a011c008406f8ef207bc037921a80a34184028840d0b16033a028c00b01de1de4830805103ea10242be8231081a031421b86230b1611cc09b814f23fa05740a68abe81df03343bc81ef01dd0576295836106c625da028c58b20c2103402880cf88721402028c77903e2033c224805081df11240774159808e03e20abc4051f86333c7d04117853a08748b58329061613b423a410f86e248da031d1d10c3100c601884db1579011e08b8047021e018c5c3875315dd043e08b873b0d222d643a98ada80c7045c0318335008e1cec34886770e7a164c81586ed02b2282c5d585ad0826) (ReplayFast.packedGroup 6 0x51439b805900fa00cc8d986dc80b3112c33a8e2680ab16dc0e74015802a0b32028c011009e12b47b08051288a1614886813108e6109ca50813308b2001c00d84ad0d3a01546a381c11ded014600880a1009e004400184ad00a23d84003871500fa01cc0d14051809e443408e84ad1ec200d42db8011288a001c00d80a1008e485434e82cd266206b201ac04f095a42d43de8011000601442c294211ec24d24a2280070e2a1bfc02b8131026e006c0a2803480af10cc23940518b0a4d2409e91df0e71013ea22801101ee1d4c00f404180820444118404d81f2010600887530022001c084804d0022010416680bb011200c41e687e31ede4b7c05c82af018501360088041059a025405e8007015a028c044404594fe0072020c01100820134023826f070a0114a2280070e260b3418882fb04be41947c684bf0b2601441ab807d0ea602a405c80ad017a013c14a8447086e43fc2b8833680a31d4c04480b9015a02f433f827f052a04140e380f51c5e05b4047404f8912022405680bd03b20262026cf8d0b72000c37f4045a0ca030a020c0110ea602ea01ec4c528fe0b340828f8d0b26011c1c2829923061ff443491992452290a015c02b08bd00d6166816123660a8a018c08900f20252017c58b00e219d40378779081a03340f7810a805b51fc0724027870a011a012c0e5059a001c1da80270ea6009434682df02ca04244c8807714e100963a98659000e51fc39c94790b6e2bbc0b2810915b62644538800f15ea1ba404f8363000a0092013c0a1076a001ca3f802728f2000c05480890212019c06080950176003c37f88a32116007405a8813017e188406c4027876a001c34680c1021200f405a8089049e02ea011c0470141008633289108027019c08f8990800f001c009812f0021004e4f5800781f2011c1d883b3000e3e348808013059a008456d8aff14e20194577402181f2011c1d98013059a001c39c86490c7a44047c683b1070a004456d8aff14e201e4103802111aa0eac1ba900500c6086425e801f1b25008630492c50bd2398c0f880572199004e00387390c7a440407c8f8d008e0ec41d98385002209fc01782cd012a02ec01480b500f2020ca48824d01b1002e42788b8800f004c07c80470e6e164c1d883b3070a0044166800704fe0a041d580c111fe29c49b1865914621b44149800b16d616cc1458aef15b62b3c06b807900ca056c57f869910a221545ad889320ae1ecc57e85e3233231740c6400b808e0ec4538936314620a4c1d982cd15ea433c15582ad05aa2b3c079802d20ca2b6c03c8bf7006a00741fa83ed00fe0f02003c0f9008e0ecc166801307620e140088023018229c432c8007001628c455e9363098e1bfc4c886090466018457f862115fa172c0228af5042a2b6c2dc80a6801703e402383b1004629c41c28011052600844c8823300160bbc01890eb15fd002e060899106d608cc02383b114e20a4c36882b10e12164c57a802715de049437484c522860db40a88acf003a002c57e4027a0ca009c2b8812b0009008607c80470762008c5388293000e0ecc16680130b2600448679005159e008457a80f3005a419456d84bd003e01e45fb80351e3200741fa84b307da0f02016c0c1008e0e140018aef0e06406418887ff1105008602383b114e20ecc166801116d616cc0768aef097a007c06b8e34800f046c01180f9008e1cdc1d880111322001c0168a30800f08cc0108a710182011c1c2829306d6001c3f7803115fe010430486211dd62bf2020c2130c0500c6170870701f900b602383b114e20e1455e802d098e1bfc2f5860900c22bfa011c0f9008e0ec41c28011005e02ec011811b00ce00c400380e1157a00b426386ff0bd6182403080b48063011c1d880bb070a1fbc1b880b900520a4c18982c102720362017c7530021008e07c8023008e0e141d890eb005302ec05c8313052605ac3048e62804703e402383b10176004c1c28011157a4d8c26380670dfe08cc30482e1016a500455e800f021e057a009c0f90022004c014800f004500a607c8047076600440178753059a09fc0144023808e004455e84c70dfe158c38b82630e6e049426d8a13004610dc24f844e805f03e40098011157a131c37f86090ac6011c1d8871704c6040c2c9802f024a003c018800514e22bbc57a8aff294e49e2017c0f9008e0ecc166801300222af42b184bf0696040c2c983850e2e4194128800515ea2b6c00e85550c7622143cf87e7200a11344c8401381f2011c1d9801102920ec41c2812300261d4c13f80bb017a02e418982930052000c054806901b21bfc304862102d500a609180bd01f2011c1a58103070a1c5c8328251012a007431d93a501ee08cc80280668027048c07c8047076600440a4834b0206164c38b801320ca09440028af515b60074013863b200a1e7a013caf5018228c456d80271321004e07c80470762004400184a68023004c00e802901f2011c02083b1009a01ac095859300222a1c1c280c5005e2c045c3802b01ae013c5989019056e450a027c02f002203140268163005203e4023804107622a1c580871300d604ac5c380d700560514028900517460eac0348e2f06e22962026c01102c600a407c804700820ec45438a0b1f1a064c8808b8716b201945d54041957e00a407c80470e2600440b183350082)) (q (ReplayFast.packedGroup 5 0x2bd401882cd0092007426180c10d9e005c074806d003e12f468b804f087e006400386590e122a5c3de8adb0cfa00de397804705ea27ac14c8a67047200dc1f28aef29522bfa018c049003a013c21f8019000e030432c803b020a410400686a115fa00c451840498032419405086ed003251fc16680070182000c0848aef003a025c006810d008100ee00c8007002e013c4ee8a93152a2fdc548401981c62c1a00bc0e527d2005c073804f0182007407280a1008e001c1c2810900760cfc396801911cd00ee027801701ce11f425e80e5000e042405080c1003a12bc21e867d0e1200ec7bb8afd0a120ee427f8f4d06722bfc740855f220100ee072800701ea00c649d801a8033013c07280070212030433e89a9047227aa00bc0e3160e0056265800f0e2a0284023856d04be0caa005c00b002a0b7402680c0802b002c1da80228017002c00b80ad015202ec00a947f0b6e025404480c11146440405a4015815a02ec14c870f001602a400b8015009e196c166839d01ae006425e8095087a19f42d180eb188200c40ad8851109e21543d990571ec638d40c69199047200ea00cd445002f02f40058017015216642ca82cd28fe025200bc00b015202ec0b2804f0016005c16680ad28fe03dc37484c5087e036c001865b0cfe08e405080950182012413f80b50d1a04e406c85cb1226012c4368510802f10fc056839d0dd2035c04680a1056e0062005c00b002e236c16e804d018d005e056800b20ca12f407b80c105ba013413f8389076a3c12005d065097a03dc027865b0e7e036c02c8051059a0edc02b8017015a33d4044867f04723d8c04a800b0179014604480ad00a609fc02880bb182a52a405a405380a6034a02cc43d087e020202bc0c900ae02ba028c0510181015e065805d0161014e0ac947f009e196c0528085087a51e406382390e1e0e1434680b7110e1a6403a40518622014402683090175014602782dd06320c4c05c80ad0462014416680530e7e02f2029c3130172003c00e8387020a506c444902707a644aa028c00f003a0e1c387804f0cb6058ca3f8397011203dc25e809501be01b411c827f0cfe10f41dc8f41110e036401281f30169013e04c8053002101060208a70806b00940234033800e039200ac04f049212b40279445006a16dc02885630aba00cc02b80590029015e256804f006a01442ae84cb0022000c3de86ff00ae00cc00e844b000e050c02d91030036153202dc0510996004400186a50f79016601984cb0f7a15742b185b70022000c00384cb0e2a0c040558055a2d60eda019c4cb0f7a15742b185b7059a00440019445000e1c5402a80470e06) (q (ReplayFast.packedGroup 4 0x1c2436780a127d2011c57785a3070a13040048a31000a0a5440a881327762bfc346811313d50026a108054800b508416680f5146250d44f540018062000456d8013001a006419a867d08860014122807d00124d0c40a80a11462009c9104005800a110c33e800d00321cbc00b80c10cb2007c1668991005e2bf42e589eb09160bd4011401f8182196402e89ea800b0064060854b00261b040068659000a0074390877711ce237c7c289eb14ce42442e6866f14e1004e060800100320034007801315b6028401a86590089004e00080c1001e003400b84070a962b6c0028afd012227aa006c0010026003456d401381820d8c09d400d888619f4060871d003200ac00780a1002e19643848407003a2bf426185cb006e0b3402e8164800300b40608001001e1d1458387bd066a419406187a280030b34060802b14620a540068017003a162c07280a10086419434883ed1f1a011c5778001099a00f41c2843b15fa010460084bb0072004a00bc0c1009e006400f800f002e00c4015803b28fe28c416681050aee1b441e580210b26237c43f8f850ce60e14970403b8032007c00780c1006200ac00b804f00760b345188adb0da2008436388df15de3e1446d89eb212229c201dc10515b616741e58a30806300640038a96802f005c57a401f802e) (ReplayFast.packedGroup 3 0x8803301ca000c000804d05ba017c050400381ca001c0848003000e002ca1080db28fe001400080a1008e025405e83b5011219f42618443017609fc11c8009001a0f4c2448c15080e02d406c94a90b96195c36980a9007e1f02006c08904720bb484880b5102a17ac48980d88013000c0b180670036009432e807d028d00160b28009000a000c00080a101ca011c1c283b50051002600480a101ca0074002832b0ad900260018001293a1d340594005801e0072001c753000300cc072800115ea000c00a801c8007005ca1082cd0b0a458c00181090182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30834 : (runProg 6 (evenMask 217) (s30834,get4 s30834 0) p30834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h96 h100 h112 h120 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u88 := (R (R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96) u120 120)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30834 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,(R (R Z5264 u87 87) u120 120),Z919,Z919⟩,⟨Z1737,Z6070,Z1737,Z1737⟩,⟨(R Z2660 u123 123),Z7143,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R (R (R Z328 u67 67) u72 72) u87 87),Z3735,(R (R (R Z328 u67 67) u72 72) u87 87),(R (R (R Z328 u67 67) u72 72) u87 87)⟩,⟨Z1192,(R (R Z5481 u48 48) u112 112),Z1192,Z1192⟩,⟨Z1982,(R Z6354 u88 88),Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z7371,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4493,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1379,(R (R (R (R Z5634 u48 48) u96 96) u112 112) u120 120),Z1379,Z1379⟩,⟨(R Z2188 u122 122),Z6606,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z7650 u88 88),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z720,Z5104,Z720,Z720⟩,⟨(R u78 Z1546 78),Z5788,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u78 Z2381 78),Z6926,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z5329,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z6138,Z1805,Z1805⟩,⟨Z2694,Z7193,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z389 1),Z3784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z5525 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2014,Z6434,Z2014,Z2014⟩,⟨(R u57 Z2914 57),Z7434,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4924 u87 87) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1415,(R (R Z5665 u48 48) u112 112),Z1415,Z1415⟩,⟨Z2224,Z6668,Z2224,Z2224⟩,⟨Z3183,(R Z7683 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z740,Z5137,Z740,Z740⟩,⟨Z1567,(R (R Z5838 u48 48) u112 112),Z1567,Z1567⟩,⟨Z2418,(R Z6978 u88 88),Z2418,Z2418⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3649,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R (R Z5366 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1881 53),Z6209,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2740 117),Z7243,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3826,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1311,(R (R Z5569 u48 48) u112 112),Z1311,Z1311⟩,⟨(R u57 Z2086 57),(R Z6486 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z7502 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4985 u96 96),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1471,Z5699,Z1471,Z1471⟩,⟨(R u100 Z2270 100),Z6791,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3263 u123 123),Z7783,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z766,(R (R Z5176 u48 48) u112 112),Z766,Z766⟩,⟨Z1609,Z5856,Z1609,Z1609⟩,⟨(R Z2448 u112 112),Z7028,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3477⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3707,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1126 u88 88),(R Z5404 u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1935,Z6278,Z1935,Z1935⟩,⟨(R u53 Z2759 53),Z7301,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z535,Z3874,Z535,Z535⟩,⟨Z1347,(R (R Z5604 u96 96) u120 120),Z1347,Z1347⟩,⟨Z2149,Z6545,Z2149,Z2149⟩,⟨(R u57 Z3011 57),Z7586,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1507,Z5741,Z1507,Z1507⟩,⟨Z2328,Z6872,Z2328,Z2328⟩,Z3331⟩,⟨⟨Z873,(R Z5233 u87 87),Z873,Z873⟩,⟨(R u64 Z1626 64),Z5994,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2581,Z7089,Z2581,Z2581⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,(R (R (R Z5292 u48 48) u87 87) u112 112),Z938,Z938⟩,⟨(R u100 Z1750 100),Z6082,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2666,Z7168,Z2666,Z2666⟩⟩,⟨⟨(R (R Z333 u67 67) u87 87),Z3741,(R (R Z333 u67 67) u87 87),(R (R Z333 u67 67) u87 87)⟩,⟨Z1202,(R (R Z5491 u48 48) u112 112),Z1202,Z1202⟩,⟨Z1987,Z6370,Z1987,Z1987⟩,⟨(R u53 Z2821 53),Z7395,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z619,(R (R Z4649 u48 48) u112 112),Z619,Z619⟩,⟨(R Z1390 u123 123),(R Z5638 u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2196,Z6622,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7656 u88 88),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z728,(R Z5115 u96 96),Z728,Z728⟩,⟨Z1555,(R (R Z5799 u48 48) u112 112),Z1555,Z1555⟩,⟨Z2391,Z6936,Z2391,Z2391⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3621,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z5339,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6154,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7200,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3792,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5534,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2027,(R Z6454 u88 88),Z2027,Z2027⟩,⟨(R u57 Z2919 57),Z7450,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z641,Z4938,Z641,Z641⟩,⟨Z1424,(R (R Z5680 u48 48) u112 112),Z1424,Z1424⟩,⟨(R Z2236 u123 123),Z6694,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3207 u122 122) u128 128),Z7695,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z744,Z5143,Z744,Z744⟩,⟨Z1571,(R (R Z5842 u48 48) u112 112),Z1571,Z1571⟩,⟨(R Z2423 u48 48),Z6990,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3675,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1082,Z5376,Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z6222,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z7254,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3833,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1319,(R Z5583 u120 120),Z1319,Z1319⟩,⟨(R u121 Z2112 121),Z6510,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2949 57),Z7520,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z692 78),Z5013,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1476,(R (R Z5710 u48 48) u112 112),Z1476,Z1476⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6821 u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u64 Z3269 64),Z7797,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5189 u120 120),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1614,Z5914,Z1614,Z1614⟩,⟨(R Z2452 u112 112),(R Z7041 u88 88),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3491⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3718,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1135,(R (R Z5424 u48 48) u112 112),Z1135,Z1135⟩,⟨Z1945,(R Z6302 u88 88),Z1945,Z1945⟩,⟨(R u53 Z2763 53),(R Z7334 u88 88),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z3878,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1359,(R (R Z5613 u96 96) u120 120),Z1359,Z1359⟩,⟨Z2161,Z6553,Z2161,Z2161⟩,⟨(R u57 Z3015 57),Z7630,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z708,Z5074,Z708,Z708⟩,⟨Z1515,(R (R Z5754 u48 48) u112 112),Z1515,Z1515⟩,⟨Z2344,Z6901,Z2344,Z2344⟩,Z3341⟩,⟨⟨Z885,(R (R Z5239 u87 87) u96 96),Z885,Z885⟩,⟨(R u65 Z1692 65),Z6010,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u122 122),(R Z7108 u88 88),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R (R (R Z5297 u48 48) u87 87) u112 112),Z958,Z958⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨Z2671,Z7178,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z341 4),Z3756,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R Z5510 u96 96),Z1235,Z1235⟩,⟨Z2001,Z6394,Z2001,Z2001⟩,⟨(R u117 Z2846 117),(R Z7424 u88 88),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4661 u48 48) u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1394,(R Z5644 u96 96),Z1394,Z1394⟩,⟨Z2210,Z6646,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7665 u88 88),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z732,(R (R (R Z5120 u48 48) u96 96) u112 112),Z732,Z732⟩,⟨Z1559,Z5808,Z1559,Z1559⟩,⟨(R Z2395 u112 112),Z6944,(R Z2395 u112 112),(R Z2395 u112 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3635,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1023,Z1023⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6174,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u53 Z2725 53),(R Z7229 u88 88),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3800,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5544 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2034,(R Z6462 u88 88),Z2034,Z2034⟩,⟨(R u57 Z2926 57),Z7462,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4951,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5689 u48 48) u112 112) u120 120),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2241 u123 123),Z6742,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u64 Z3221 64),Z7719,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z748,Z5155,Z748,Z748⟩,⟨Z1592,(R (R Z5846 u48 48) u112 112),Z1592,Z1592⟩,⟨Z2440,Z7005,Z2440,Z2440⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3683,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1090,(R Z5386 u120 120),Z1090,Z1090⟩,⟨(R u117 Z1911 117),(R Z6246 u88 88),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),Z7279,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z485 78),Z3840,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1328,(R Z5592 u96 96),Z1328,Z1328⟩,⟨(R u121 Z2121 121),Z6526,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2953 57),Z7540,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5036 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1497,(R (R Z5725 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2310,(R Z6825 u88 88),Z2310,Z2310⟩,⟨(R u64 Z3277 64),Z7806,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5209 u87 87) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1618,Z5966,Z1618,Z1618⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7051,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3724,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1153,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1153,Z1153⟩,⟨Z1971,Z6318,Z1971,Z1971⟩,⟨(R u117 Z2787 117),(R Z7339 u88 88),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3882,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1366,(R Z5619 u96 96),Z1366,Z1366⟩,⟨Z2171,Z6562,Z2171,Z2171⟩,⟨Z3060,(R Z7641 u88 88),Z3060,Z3060⟩⟩,⟨⟨Z712,Z5078,Z712,Z712⟩,⟨(R u78 Z1532 78),(R (R Z5768 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2348,Z6908,Z2348,Z2348⟩,Z3355⟩,⟨⟨Z899,(R (R Z5245 u87 87) u96 96),Z899,Z899⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2621,(R Z7112 u88 88),Z2621,Z2621⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5312 u87 87),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1789 u36 36),Z6126,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2684,Z7186,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z351 4),Z3778,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R Z5517 u96 96) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2008,Z6414,Z2008,Z2008⟩,⟨(R u64 Z2877 64),(R Z7429 u88 88),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4731,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1401,(R (R Z5649 u96 96) u120 120),Z1401,Z1401⟩,⟨Z2217,Z6658,Z2217,Z2217⟩,⟨Z3158,(R Z7674 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z736,(R Z5126 u96 96),Z736,Z736⟩,⟨Z1563,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1563,Z1563⟩,⟨Z2414,(R Z6973 u88 88),Z2414,Z2414⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3642,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),(R Z5350 u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6193,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u53 Z2735 53),(R Z7234 u88 88),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z436,Z3806,Z436,Z436⟩,⟨Z1300,Z5564,Z1300,Z1300⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6473 u88 88),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u121 Z2939 121),Z7479,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4972 u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1455,Z5693,Z1455,Z1455⟩,⟨(R (R Z2264 u36 36) u48 48),Z6762,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7743,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z752,(R (R Z5172 u48 48) u112 112),Z752,Z752⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5850 u48 48) u112 112),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2444,Z7013,Z2444,Z2444⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3690,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1119,Z1119⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R Z7295 u88 88),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z514,Z3861,Z514,Z514⟩,⟨(R Z1339 u122 122),(R Z5597 u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2128 121),Z6537,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3001 57),(R Z7569 u88 88),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5040 u48 48) u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1501,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1501,Z1501⟩,⟨Z2320,Z6854,Z2320,Z2320⟩,Z3317⟩,⟨⟨(R u65 Z845 65),(R (R Z5222 u87 87) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1622 64),(R Z5982 u88 88),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7070 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3527⟩⟩,⟨⟨⟨Z301,Z3729,Z301,Z301⟩,⟨Z1186,Z5462,Z1186,Z1186⟩,⟨Z1975,Z6334,Z1975,Z1975⟩,⟨(R u53 Z2807 53),Z7347,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3891,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1372,(R Z5630 u96 96),Z1372,Z1372⟩,⟨(R Z2183 u122 122),Z6581,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u64 Z3071 64),(R Z7646 u88 88),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z716,Z5086,Z716,Z716⟩,⟨(R u78 Z1536 78),(R (R Z5772 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2365,Z6915,Z2365,Z2365⟩,Z3373⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R Z5257 u87 87),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1729,(R Z6054 u88 88),Z1729,Z1729⟩,⟨Z2635,Z7126,Z2635,Z2635⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R (R Z5270 u48 48) u87 87) u112 112),Z922,Z922⟩,⟨(R u100 Z1740 100),Z6074,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2661 u123 123),Z7156,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R (R Z329 u67 67) u72 72),Z3737,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨Z1195,Z5486,Z1195,Z1195⟩,⟨Z1984,Z6358,Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z7384,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z599,Z4509,Z599,Z599⟩,⟨Z1381,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1381,Z1381⟩,⟨Z2189,Z6610,Z2189,Z2189⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7652 u88 88),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z721,(R (R Z5108 u48 48) u112 112),Z721,Z721⟩,⟨(R Z1548 u96 96),(R (R Z5789 u48 48) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2382,Z6928,Z2382,Z2382⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z5333 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z6142,Z1808,Z1808⟩,⟨(R u100 Z2695 100),Z7196,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u1 Z392 1),Z3786,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5528 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2021,Z6442,Z2021,Z2021⟩,⟨(R u57 Z2916 57),Z7438,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4930 u48 48) u87 87) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1418,Z5671,Z1418,Z1418⟩,⟨Z2228,Z6674,Z2228,Z2228⟩,⟨Z3204,(R Z7685 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z741,Z5140,Z741,Z741⟩,⟨Z1568,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1568,Z1568⟩,⟨Z2419,(R Z6979 u88 88),Z2419,Z2419⟩,Z3428⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3651,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨(R u117 Z1069 117),Z5371,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),Z6210,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z7246,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3827,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1313,(R (R Z5570 u48 48) u112 112),Z1313,Z1313⟩,⟨(R u57 Z2089 57),Z6493,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7506 u88 88),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4990 u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1472,(R Z5704 u120 120),Z1472,Z1472⟩,⟨Z2271,Z6796,Z2271,Z2271⟩,⟨(R u64 Z3265 64),Z7785,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5177 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1611,(R Z5859 u120 120),Z1611,Z1611⟩,⟨(R Z2449 u112 112),Z7031,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3481⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3710,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1127,Z5411,Z1127,Z1127⟩,⟨Z1937,Z6286,Z1937,Z1937⟩,⟨(R u53 Z2760 53),Z7303,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z538,Z3875,Z538,Z538⟩,⟨Z1348,(R Z5606 u96 96),Z1348,Z1348⟩,⟨Z2151,Z6546,Z2151,Z2151⟩,⟨(R u57 Z3012 57),Z7601,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z705,(R (R Z5069 u87 87) u120 120),Z705,Z705⟩,⟨Z1509,Z5745,Z1509,Z1509⟩,⟨Z2334,(R Z6889 u88 88),Z2334,Z2334⟩,Z3335⟩,⟨⟨Z877,(R Z5234 u87 87),Z877,Z877⟩,⟨Z1627,Z5998,Z1627,Z1627⟩,⟨Z2582,Z7093,Z2582,Z2582⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3586,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z940,Z940⟩,⟨(R u100 Z1752 100),Z6094,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2667,Z7170,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z335 4),Z3745,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1203,(R (R Z5492 u48 48) u112 112),Z1203,Z1203⟩,⟨Z1990,Z6378,Z1990,Z1990⟩,⟨(R u53 Z2822 53),(R Z7411 u88 88),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4653 u48 48) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1391 u123 123),(R (R Z5639 u96 96) u120 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2198,Z6630,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7658 u88 88),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z729,(R Z5116 u96 96),Z729,Z729⟩,⟨Z1556,(R (R Z5800 u48 48) u112 112),Z1556,Z1556⟩,⟨(R u78 Z2392 78),Z6937,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3629,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z5340 u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6162,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u53 Z2722 53),Z7220,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3793,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5535 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2029,(R Z6456 u88 88),Z2029,Z2029⟩,⟨(R u57 Z2920 57),Z7451,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z645,(R Z4939 u96 96),Z645,Z645⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5686,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2238 u123 123),Z6702,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3208 u128 128),Z7699,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z745,Z5146,Z745,Z745⟩,⟨Z1572,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1572,Z1572⟩,⟨(R Z2426 u48 48),Z6995,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3677,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1084,(R Z5378 u120 120),Z1084,Z1084⟩,⟨(R u117 Z1905 117),Z6226,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),Z7263,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3835,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R Z5588 u96 96),Z1322,Z1322⟩,⟨(R u121 Z2115 121),Z6513,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2950 57),Z7523,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5014 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1485,(R Z5713 u120 120),Z1485,Z1485⟩,⟨Z2295,(R Z6822 u88 88),Z2295,Z2295⟩,⟨(R u64 Z3271 64),Z7800,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z783 u48 48),(R (R (R Z5201 u48 48) u87 87) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u64 Z1615 64),Z5954,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7042,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3719,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1137,Z5429,Z1137,Z1137⟩,⟨Z1949,Z6306,Z1949,Z1949⟩,⟨(R u117 Z2784 117),(R Z7335 u88 88),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z3879,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1362,(R Z5615 u96 96),Z1362,Z1362⟩,⟨Z2164,Z6554,Z2164,Z2164⟩,⟨Z3024,(R Z7633 u88 88),Z3024,Z3024⟩⟩,⟨⟨Z709,(R Z5075 u96 96),Z709,Z709⟩,⟨Z1518,(R Z5757 u120 120),Z1518,Z1518⟩,⟨Z2345,Z6902,Z2345,Z2345⟩,Z3351⟩,⟨⟨Z888,(R (R (R (R Z5240 u48 48) u87 87) u96 96) u112 112),Z888,Z888⟩,⟨(R u65 Z1694 65),Z6014,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u122 122),(R Z7109 u88 88),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5299 u87 87) u120 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1782,Z6114,Z1782,Z1782⟩,⟨Z2673,Z7179,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z345 4),Z3757,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5511 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2002,(R Z6402 u88 88),Z2002,Z2002⟩,⟨Z2865,(R Z7425 u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4663 u48 48) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1395,(R Z5645 u96 96),Z1395,Z1395⟩,⟨Z2212,Z6653,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7667 u88 88),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z733,(R Z5121 u96 96),Z733,Z733⟩,⟨Z1560,(R Z5811 u120 120),Z1560,Z1560⟩,⟨Z2401,Z6965,Z2401,Z2401⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3637,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5346 u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6182,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u53 Z2728 53),(R Z7230 u88 88),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3801,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1291,Z5549,Z1291,Z1291⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6466 u88 88),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u57 Z2927 57),Z7468,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4952,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5690 u48 48) u112 112),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2242,Z6746,Z2242,Z2242⟩,⟨Z3228,Z7721,Z3228,Z3228⟩⟩,⟨⟨Z749,(R (R Z5158 u48 48) u112 112),Z749,Z749⟩,⟨Z1595,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1595,Z1595⟩,⟨Z2441,Z7006,Z2441,Z2441⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3684,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1093,(R (R Z5390 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u117 Z1913 117),Z6253,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),Z7280,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z3841,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R Z1336 u122 122),(R Z5593 u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2123 121),Z6528,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),Z7555,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z5037 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1498,Z5730,Z1498,Z1498⟩,⟨Z2316,(R Z6827 u88 88),Z2316,Z2316⟩,⟨(R u64 Z3279 64),Z7838,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z833,(R (R (R Z5215 u48 48) u87 87) u112 112),Z833,Z833⟩,⟨(R u64 Z1619 64),Z5970,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7056 u88 88),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3725,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1154,(R Z5441 u96 96),Z1154,Z1154⟩,⟨Z1972,Z6322,Z1972,Z1972⟩,⟨(R u117 Z2788 117),(R Z7340 u88 88),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3883,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1367,(R (R Z5621 u96 96) u120 120),Z1367,Z1367⟩,⟨Z2175,Z6570,Z2175,Z2175⟩,⟨Z3061,(R Z7643 u88 88),Z3061,Z3061⟩⟩,⟨⟨Z713,Z5080,Z713,Z713⟩,⟨Z1533,(R (R Z5769 u48 48) u112 112),Z1533,Z1533⟩,⟨Z2353,Z6910,Z2353,Z2353⟩,Z3357⟩,⟨⟨Z908,(R (R Z5246 u87 87) u96 96),Z908,Z908⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,⟨Z2622,(R Z7113 u88 88),Z2622,Z2622⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3601,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5319,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1790 u36 36),Z6129,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2689 u36 36),(R Z7190 u88 88),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u4 Z352 4),Z3780,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R Z5518 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2010,Z6418,Z2010,Z2010⟩,⟨Z2878,(R Z7430 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z631 78),(R Z4908 u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1405,(R (R Z5656 u48 48) u112 112),Z1405,Z1405⟩,⟨Z2219,Z6661,Z2219,Z2219⟩,⟨(R u64 Z3170 64),(R Z7675 u88 88),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z737,(R (R Z5131 u48 48) u112 112),Z737,Z737⟩,⟨Z1564,(R (R Z5820 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2415,(R Z6975 u88 88),Z2415,Z2415⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3644,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1056 117),(R Z5351 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,Z6194,Z1871,Z1871⟩,⟨(R u53 Z2736 53),(R Z7235 u88 88),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z440,Z3808,Z440,Z440⟩,⟨Z1302,(R (R Z5566 u48 48) u112 112),Z1302,Z1302⟩,⟨(R u100 Z2057 100),(R Z6474 u88 88),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2940 121),Z7484,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4977,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1461,(R Z5694 u120 120),Z1461,Z1461⟩,⟨(R Z2266 u36 36),(R Z6767 u88 88),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7744,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z753,(R (R Z5173 u48 48) u112 112),Z753,Z753⟩,⟨(R Z1602 u96 96),(R (R Z5851 u48 48) u112 112),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2445,Z7023,Z2445,Z2445⟩,Z3472⟩⟩,⟨⟨⟨Z225,Z3691,Z225,Z225⟩,⟨(R Z1123 u88 88),(R (R Z5400 u48 48) u112 112),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1929,Z6266,Z1929,Z1929⟩,⟨(R u53 Z2756 53),Z7296,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z515,Z3866,Z515,Z515⟩,⟨(R Z1340 u122 122),(R (R (R Z5601 u48 48) u96 96) u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2131,Z6538,Z2131,Z2131⟩,⟨(R u57 Z3002 57),(R Z7572 u88 88),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z5041 u48 48) u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1502,(R (R Z5735 u48 48) u112 112),Z1502,Z1502⟩,⟨Z2321,Z6857,Z2321,Z2321⟩,Z3319⟩,⟨⟨(R u65 Z851 65),(R Z5223 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,Z5986,Z1623,Z1623⟩,⟨Z2560,Z7071,Z2560,Z2560⟩,Z3530⟩⟩,⟨⟨⟨Z302,Z3730,Z302,Z302⟩,⟨Z1187,Z5465,Z1187,Z1187⟩,⟨Z1976,Z6338,Z1976,Z1976⟩,⟨(R u53 Z2808 53),Z7351,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4251 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1373,(R Z5631 u96 96),Z1373,Z1373⟩,⟨(R Z2185 u122 122),Z6582,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3072,(R Z7647 u88 88),Z3072,Z3072⟩⟩,⟨⟨Z717,Z5090,Z717,Z717⟩,⟨(R u78 Z1543 78),(R (R Z5773 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6917,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3375⟩,⟨⟨(R Z915 u66 66),(R (R (R Z5261 u48 48) u87 87) u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1734 u36 36),Z6058,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2636,Z7129,Z2636,Z2636⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,(R (R (R Z5285 u48 48) u87 87) u112 112),Z926,Z926⟩,⟨Z1743,Z6077,Z1743,Z1743⟩,⟨(R Z2663 u123 123),Z7161,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R (R (R Z330 u67 67) u72 72) u87 87),Z3738,(R (R (R Z330 u67 67) u72 72) u87 87),(R (R (R Z330 u67 67) u72 72) u87 87)⟩,⟨Z1197,(R (R Z5488 u48 48) u112 112),Z1197,Z1197⟩,⟨Z1985,Z6361,Z1985,Z1985⟩,⟨(R u53 Z2819 53),Z7385,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z615,Z4511,Z615,Z615⟩,⟨Z1384,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1384,Z1384⟩,⟨Z2194,Z6614,Z2194,Z2194⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z7654 u88 88),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z722,(R Z5111 u120 120),Z722,Z722⟩,⟨Z1553,(R (R Z5796 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u78 Z2383 78),(R Z6934 u88 88),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3384⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3619,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u4 Z982 4),(R Z5336 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1817 u67 67),Z6146,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u100 Z2700 100),Z7197,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u1 Z398 1),Z3787,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5530,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2024,(R Z6450 u88 88),Z2024,Z2024⟩,⟨(R u57 Z2917 57),Z7442,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z637,(R Z4935 u87 87),Z637,Z637⟩,⟨Z1419,(R (R Z5673 u48 48) u112 112),Z1419,Z1419⟩,⟨Z2230,Z6678,Z2230,Z2230⟩,⟨(R (R Z3205 u122 122) u128 128),Z7689,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z742,(R (R Z5141 u48 48) u112 112),Z742,Z742⟩,⟨Z1569,(R (R Z5840 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2420,(R Z6980 u88 88),Z2420,Z2420⟩,Z3430⟩⟩,⟨⟨⟨Z175,Z3671,Z175,Z175⟩,⟨Z1076,Z5374,Z1076,Z1076⟩,⟨(R u53 Z1891 53),Z6214,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2742 117),Z7248,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z464,Z3829,Z464,Z464⟩,⟨Z1315,(R (R Z5571 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u57 Z2095 57),Z6494,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7510 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4995 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1473,Z5706,Z1473,Z1473⟩,⟨(R u100 Z2276 100),Z6800,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u64 Z3266 64),Z7787,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5186,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1612,Z5861,Z1612,Z1612⟩,⟨(R Z2450 u112 112),Z7034,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3488⟩⟩,⟨⟨⟨Z251,Z3712,Z251,Z251⟩,⟨(R Z1128 u88 88),(R Z5414 u120 120),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z1939,Z6294,Z1939,Z1939⟩,⟨(R u53 Z2761 53),Z7314,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z3876,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1349,(R Z5609 u96 96),Z1349,Z1349⟩,⟨Z2154,Z6549,Z2154,Z2154⟩,⟨(R u57 Z3013 57),Z7602,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z706,(R Z5071 u87 87),Z706,Z706⟩,⟨Z1511,Z5750,Z1511,Z1511⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3337⟩,⟨⟨Z879,(R (R Z5235 u87 87) u96 96),Z879,Z879⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z7101,Z2585,Z2585⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3587,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R (R (R Z5295 u48 48) u87 87) u112 112),Z941,Z941⟩,⟨Z1755,Z6102,Z1755,Z1755⟩,⟨Z2668,Z7173,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z339 4),Z3750,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1207,(R (R Z5493 u48 48) u112 112),Z1207,Z1207⟩,⟨Z1995,Z6382,Z1995,Z1995⟩,⟨(R u117 Z2843 117),Z7421,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4657 u48 48) u112 112) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1392 u123 123),(R Z5640 u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2206,Z6634,Z2206,Z2206⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7661 u88 88),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z730,(R Z5117 u96 96),Z730,Z730⟩,⟨Z1557,(R (R Z5801 u48 48) u112 112),Z1557,Z1557⟩,⟨(R u78 Z2393 78),Z6940,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3632,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z5341 u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6164,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u53 Z2723 53),(R Z7227 u88 88),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3794,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5536,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,(R Z6457 u88 88),Z2030,Z2030⟩,⟨(R u57 Z2921 57),Z7455,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z651,(R (R Z4945 u48 48) u112 112),Z651,Z651⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5687 u48 48) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2239 u123 123),(R Z6736 u88 88),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3209 u122 122),Z7703,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z746,Z5148,Z746,Z746⟩,⟨Z1573,(R (R Z5844 u48 48) u112 112),Z1573,Z1573⟩,⟨Z2438,Z6998,Z2438,Z2438⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3680,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1087,Z5381,Z1087,Z1087⟩,⟨(R u117 Z1907 117),Z6234,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z7266,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3837,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1325,(R Z5590 u96 96),Z1325,Z1325⟩,⟨(R u121 Z2117 121),Z6514,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2951 57),Z7525,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z5022 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1495,(R (R Z5718 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2299,(R Z6823 u88 88),Z2299,Z2299⟩,⟨(R u64 Z3273 64),Z7804,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5204 u87 87) u120 120),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u64 Z1616 64),Z5958,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7047,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3721,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1146,(R Z5431 u96 96),Z1146,Z1146⟩,⟨Z1965,Z6309,Z1965,Z1965⟩,⟨(R u117 Z2785 117),(R Z7337 u88 88),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z545 u67 67),Z3880,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1363,(R Z5616 u96 96),Z1363,Z1363⟩,⟨Z2166,Z6557,Z2166,Z2166⟩,⟨Z3052,(R Z7637 u88 88),Z3052,Z3052⟩⟩,⟨⟨Z710,Z5076,Z710,Z710⟩,⟨(R Z1526 u14 14),(R (R Z5761 u48 48) u112 112),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2346,(R Z6905 u88 88),Z2346,Z2346⟩,Z3352⟩,⟨⟨Z895,(R (R Z5241 u87 87) u96 96),Z895,Z895⟩,⟨(R u65 Z1698 65),Z6018,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u122 122),(R Z7110 u88 88),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5308 u87 87) u120 120),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z1787 u36 36),Z6118,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,Z7182,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z346 4),Z3763,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z5513 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2003,Z6406,Z2003,Z2003⟩,⟨Z2866,(R Z7427 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4665 u48 48) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1396,(R Z5646 u96 96),Z1396,Z1396⟩,⟨Z2215,Z6654,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7669 u88 88),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z734,(R Z5122 u96 96),Z734,Z734⟩,⟨Z1561,(R (R Z5817 u48 48) u112 112),Z1561,Z1561⟩,⟨Z2412,Z6967,Z2412,Z2412⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3639,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5347 u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z6185 u88 88),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u53 Z2731 53),(R Z7232 u88 88),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3803,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1294,(R (R Z5552 u48 48) u112 112),Z1294,Z1294⟩,⟨(R Z2053 u36 36),(R Z6470 u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2928 57),Z7475,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4965,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1447,(R (R Z5691 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2245,(R Z6752 u88 88),Z2245,Z2245⟩,⟨Z3237,Z7728,Z3237,Z3237⟩⟩,⟨⟨Z750,(R (R Z5165 u48 48) u112 112),Z750,Z750⟩,⟨Z1598,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1598,Z1598⟩,⟨Z2442,Z7009,Z2442,Z2442⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3688,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,(R (R Z5397 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z6254,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,Z7281,Z2753,Z2753⟩⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,⟨(R Z1337 u122 122),(R (R Z5594 u96 96) u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2125 121),Z6533,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),(R Z7567 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1499,(R (R Z5732 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2318,Z6837,Z2318,Z2318⟩,⟨(R u64 Z3282 64),Z7840,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5220 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1620,Z5974,Z1620,Z1620⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7062,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3505⟩⟩,⟨⟨⟨Z281,Z3726,Z281,Z281⟩,⟨Z1155,(R Z5442 u96 96),Z1155,Z1155⟩,⟨Z1973,Z6326,Z1973,Z1973⟩,⟨(R u117 Z2789 117),(R Z7341 u88 88),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3884,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1368,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1368,Z1368⟩,⟨Z2177,Z6577,Z2177,Z2177⟩,⟨(R u64 Z3069 64),(R Z7644 u88 88),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z714,(R (R Z5081 u48 48) u112 112),Z714,Z714⟩,⟨(R u78 Z1534 78),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2354,Z6911,Z2354,Z2354⟩,Z3359⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R (R Z5251 u48 48) u87 87) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨Z2623,(R Z7115 u88 88),Z2623,Z2623⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3602,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z5320 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1791,Z6130,Z1791,Z1791⟩,⟨(R Z2690 u36 36),Z7191,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u4 Z353 4),Z3782,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),(R Z5519 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2012,Z6422,Z2012,Z2012⟩,⟨(R u64 Z2879 64),(R Z7431 u88 88),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4914 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1407,(R Z5659 u120 120),Z1407,Z1407⟩,⟨Z2220,Z6662,Z2220,Z2220⟩,⟨(R u64 Z3171 64),(R Z7676 u88 88),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z738,Z5133,Z738,Z738⟩,⟨Z1565,(R (R Z5821 u48 48) u112 112),Z1565,Z1565⟩,⟨Z2416,(R Z6976 u88 88),Z2416,Z2416⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R (R Z5356 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),Z6202,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),(R Z7236 u88 88),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z450,Z3809,Z450,Z450⟩,⟨Z1305,(R (R Z5567 u48 48) u112 112),Z1305,Z1305⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),(R Z6478 u88 88),(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨(R u121 Z2942 121),Z7486,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4978,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1469,Z5695,Z1469,Z1469⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z6781 u88 88),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R (R Z3260 u123 123) u128 128),Z7757,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z758,(R (R (R Z5174 u48 48) u112 112) u120 120),Z758,Z758⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5852 u48 48) u112 112),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2446,Z7025,Z2446,Z2446⟩,Z3473⟩⟩,⟨⟨⟨Z228,Z3692,Z228,Z228⟩,⟨(R Z1124 u88 88),(R (R Z5401 u48 48) u112 112),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨(R u53 Z2757 53),Z7297,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z517,Z3868,Z517,Z517⟩,⟨Z1341,(R Z5602 u96 96),Z1341,Z1341⟩,⟨Z2136,Z6541,Z2136,Z2136⟩,⟨(R u57 Z3003 57),(R Z7574 u88 88),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z702 78),(R Z5053 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1504,(R (R Z5736 u48 48) u112 112),Z1504,Z1504⟩,⟨Z2322,Z6861,Z2322,Z2322⟩,Z3321⟩,⟨⟨Z859,(R (R (R Z5228 u48 48) u87 87) u112 112),Z859,Z859⟩,⟨(R u64 Z1624 64),Z5989,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2573,Z7076,Z2573,Z2573⟩,Z3531⟩⟩,⟨⟨⟨Z303,Z3732,Z303,Z303⟩,⟨Z1190,(R (R Z5466 u48 48) u112 112),Z1190,Z1190⟩,⟨Z1977,Z6342,Z1977,Z1977⟩,⟨(R u53 Z2809 53),Z7353,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4393 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1375,Z1375⟩,⟨(R Z2186 u122 122),Z6594,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3098,(R Z7648 u88 88),Z3098,Z3098⟩⟩,⟨⟨Z718,(R (R Z5095 u48 48) u112 112),Z718,Z718⟩,⟨Z1544,(R Z5785 u120 120),Z1544,Z1544⟩,⟨Z2379,(R Z6920 u88 88),Z2379,Z2379⟩,Z3376⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R Z5262 u87 87),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R Z1735 u36 36),Z6061,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2639,Z7132,Z2639,Z2639⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,(R (R Z5288 u87 87) u120 120),Z935,Z935⟩,⟨Z1744,Z6078,Z1744,Z1744⟩,⟨(R Z2665 u123 123),Z7165,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R (R Z332 u67 67) u72 72) u87 87),Z3739,(R (R (R Z332 u67 67) u72 72) u87 87),(R (R (R Z332 u67 67) u72 72) u87 87)⟩,⟨Z1198,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1198,Z1198⟩,⟨Z1986,Z6362,Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z7386,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z618,(R (R Z4563 u48 48) u112 112),Z618,Z618⟩,⟨(R Z1389 u123 123),(R (R (R Z5637 u48 48) u96 96) u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2195,Z6618,Z2195,Z2195⟩,⟨(R (R Z3104 u122 122) u128 128),(R Z7655 u88 88),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z723,Z5113,Z723,Z723⟩,⟨Z1554,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1554,Z1554⟩,⟨(R u78 Z2384 78),Z6935,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3620,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z5338,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6150,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u100 Z2706 100),Z7198,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z415 65),Z3789,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5531,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2026,(R Z6453 u88 88),Z2026,Z2026⟩,⟨(R u57 Z2918 57),Z7444,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z639,(R Z4936 u87 87),Z639,Z639⟩,⟨Z1420,(R Z5676 u120 120),Z1420,Z1420⟩,⟨Z2233,Z6682,Z2233,Z2233⟩,⟨(R (R Z3206 u122 122) u128 128),Z7694,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z743,Z5142,Z743,Z743⟩,⟨Z1570,(R (R Z5841 u48 48) u112 112),Z1570,Z1570⟩,⟨Z2421,Z6982,Z2421,Z2421⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3674,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1079,(R (R Z5375 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u117 Z1900 117),Z6218,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z7251,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z465 u14 14),Z3830,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1317,Z5575,Z1317,Z1317⟩,⟨(R u57 Z2102 57),Z6502,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2948 57),Z7512,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5005 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1474,Z5707,Z1474,Z1474⟩,⟨(R u100 Z2282 100),(R Z6819 u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u64 Z3268 64),Z7788,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R Z5188 u120 120),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u64 Z1613 64),Z5867,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2451 u112 112),Z7038,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3489⟩⟩,⟨⟨⟨(R Z253 u14 14),Z3713,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1134,Z5416,Z1134,Z1134⟩,⟨Z1942,Z6298,Z1942,Z1942⟩,⟨(R u53 Z2762 53),(R Z7333 u88 88),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z3877,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1358,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1358,Z1358⟩,⟨Z2157,Z6550,Z2157,Z2157⟩,⟨(R u57 Z3014 57),Z7619,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z707,(R Z5072 u87 87),Z707,Z707⟩,⟨Z1513,Z5753,Z1513,Z1513⟩,⟨Z2342,Z6899,Z2342,Z2342⟩,Z3339⟩,⟨⟨Z882,(R (R Z5236 u87 87) u96 96),Z882,Z882⟩,⟨Z1680,Z6006,Z1680,Z1680⟩,⟨(R Z2607 u122 122),Z7105,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R (R (R Z5296 u48 48) u87 87) u112 112),Z942,Z942⟩,⟨(R Z1763 u66 66),Z6106,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2670,(R Z7176 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z340 4),Z3753,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1208,(R Z5509 u96 96),Z1208,Z1208⟩,⟨Z1998,Z6386,Z1998,Z1998⟩,⟨(R u117 Z2844 117),(R Z7423 u88 88),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z622 u14 14),(R (R (R Z4659 u48 48) u112 112) u120 120),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R Z1393 u123 123),(R Z5642 u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2207,Z6642,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7663 u88 88),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z731,(R Z5119 u96 96),Z731,Z731⟩,⟨Z1558,Z5804,Z1558,Z1558⟩,⟨(R u78 Z2394 78),Z6942,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3633,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z5342 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6170,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u53 Z2724 53),(R Z7228 u88 88),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3799,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,Z5540,Z1282,Z1282⟩,⟨Z2033,(R Z6458 u88 88),Z2033,Z2033⟩,⟨(R u57 Z2922 57),Z7457,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4948 u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5688 u48 48) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2240 u123 123),Z6740,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3211,Z7710,Z3211,Z3211⟩⟩,⟨⟨Z747,(R (R Z5150 u48 48) u112 112),Z747,Z747⟩,⟨Z1591,(R (R Z5845 u48 48) u112 112),Z1591,Z1591⟩,⟨Z2439,Z7004,Z2439,Z2439⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3682,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,(R (R Z5383 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z6238,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),Z7272,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z476,Z3839,Z476,Z476⟩,⟨Z1326,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1326,Z1326⟩,⟨(R u121 Z2119 121),Z6515,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2952 57),Z7537,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5029 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1496,(R Z5721 u120 120),Z1496,Z1496⟩,⟨Z2302,(R Z6824 u88 88),Z2302,Z2302⟩,⟨(R u64 Z3275 64),Z7805,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R Z5208 u87 87),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1617,Z5962,Z1617,Z1617⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7048,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨Z264,Z3722,Z264,Z264⟩,⟨Z1151,(R Z5432 u96 96),Z1151,Z1151⟩,⟨Z1968,Z6310,Z1968,Z1968⟩,⟨(R u117 Z2786 117),(R Z7338 u88 88),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3881,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R (R (R Z5618 u48 48) u96 96) u112 112),Z1364,Z1364⟩,⟨Z2167,Z6561,Z2167,Z2167⟩,⟨(R u64 Z3057 64),(R Z7639 u88 88),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z711,Z5077,Z711,Z711⟩,⟨Z1531,Z5766,Z1531,Z1531⟩,⟨Z2347,Z6907,Z2347,Z2347⟩,Z3353⟩,⟨⟨Z897,(R (R (R Z5243 u87 87) u96 96) u120 120),Z897,Z897⟩,⟨(R u65 Z1700 65),Z6022,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z7111 u88 88),Z2613,Z2613⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5309 u87 87) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1788 u36 36),(R Z6122 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2679,Z7184,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z347 4),Z3775,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2007,Z6409,Z2007,Z2007⟩,⟨(R u64 Z2876 64),(R Z7428 u88 88),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4671 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1398,(R (R Z5648 u96 96) u120 120),Z1398,Z1398⟩,⟨Z2216,Z6657,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7671 u88 88),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z735,(R Z5125 u96 96),Z735,Z735⟩,⟨Z1562,(R (R Z5818 u48 48) u112 112),Z1562,Z1562⟩,⟨Z2413,(R Z6972 u88 88),Z2413,Z2413⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3641,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R (R Z5348 u96 96) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z6186 u88 88),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u53 Z2732 53),(R Z7233 u88 88),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3805,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,(R (R Z5559 u48 48) u112 112),Z1299,Z1299⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6471 u88 88),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u57 Z2929 57),Z7477,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4966 u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1450,(R (R Z5692 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2246,Z6758,Z2246,Z2246⟩,⟨Z3257,Z7742,Z3257,Z3257⟩⟩,⟨⟨Z751,(R Z5168 u120 120),Z751,Z751⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R (R Z5849 u48 48) u112 112) u120 120),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2443,Z7010,Z2443,Z2443⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3689,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1101,(R (R Z5398 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u117 Z1917 117),Z6258,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z7290,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z512,Z3856,Z512,Z512⟩,⟨(R Z1338 u122 122),(R Z5596 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2126 121),Z6534,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),(R Z7568 u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z5039 u48 48) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1500,(R (R Z5733 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2319,Z6842,Z2319,Z2319⟩,(R u64 (R Z3287 u48 48) 64)⟩,⟨⟨(R u65 Z843 65),(R Z5221 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1621 64),Z5978,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7066,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3506⟩⟩,⟨⟨⟨Z289,Z3727,Z289,Z289⟩,⟨Z1184,(R (R Z5447 u48 48) u112 112),Z1184,Z1184⟩,⟨Z1974,Z6330,Z1974,Z1974⟩,⟨Z2806,Z7343,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z557 4),Z3886,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1370,(R (R Z5628 u96 96) u120 120),Z1370,Z1370⟩,⟨Z2180,Z6578,Z2180,Z2180⟩,⟨(R u64 Z3070 64),(R Z7645 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z715,(R Z5084 u120 120),Z715,Z715⟩,⟨Z1535,(R (R Z5771 u48 48) u112 112),Z1535,Z1535⟩,⟨Z2356,Z6913,Z2356,Z2356⟩,Z3372⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5254 u87 87) u120 120),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1720,Z6042,Z1720,Z1720⟩,⟨Z2634,(R Z7116 u88 88),Z2634,Z2634⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3603,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z5327 u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z6134,Z1803,Z1803⟩,⟨(R Z2691 u36 36),Z7192,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z387,Z3783,Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z5520 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2013,Z6430,Z2013,Z2013⟩,⟨Z2882,(R Z7432 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z633 78),(R Z4923 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1409,Z5663,Z1409,Z1409⟩,⟨Z2222,Z6666,Z2222,Z2222⟩,⟨(R u64 Z3174 64),(R Z7682 u88 88),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z739,(R Z5134 u120 120),Z739,Z739⟩,⟨Z1566,(R (R Z5822 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2417,(R Z6977 u88 88),Z2417,Z2417⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z5365,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),Z6206,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),Z7242,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z456,Z3823,Z456,Z456⟩,⟨Z1310,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1310,Z1310⟩,⟨Z2083,(R Z6482 u88 88),Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z7495,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1470,(R Z5698 u120 120),Z1470,Z1470⟩,⟨(R (R Z2268 u36 36) u48 48),Z6787,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨(R Z3261 u128 128),Z7759,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z764,(R (R Z5175 u48 48) u112 112),Z764,Z764⟩,⟨Z1608,Z5854,Z1608,Z1608⟩,⟨Z2447,Z7027,Z2447,Z2447⟩,Z3475⟩⟩,⟨⟨⟨Z244,Z3696,Z244,Z244⟩,⟨(R Z1125 u88 88),(R (R Z5402 u48 48) u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z1933,Z6274,Z1933,Z1933⟩,⟨(R u53 Z2758 53),Z7298,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z531,Z3873,Z531,Z531⟩,⟨Z1346,(R Z5603 u96 96),Z1346,Z1346⟩,⟨Z2147,Z6542,Z2147,Z2147⟩,⟨(R u57 Z3010 57),(R Z7576 u88 88),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z5065 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1505,(R (R Z5737 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2325,Z6870,Z2325,Z2325⟩,Z3323⟩,⟨⟨Z864,(R (R Z5231 u87 87) u120 120),Z864,Z864⟩,⟨(R u64 Z1625 64),Z5990,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2576,Z7080,Z2576,Z2576⟩,Z3534⟩⟩,⟨⟨⟨Z306,Z3733,Z306,Z306⟩,⟨Z1191,(R (R Z5474 u48 48) u112 112),Z1191,Z1191⟩,⟨Z1981,Z6350,Z1981,Z1981⟩,⟨(R u53 Z2810 53),Z7368,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1378,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1378,Z1378⟩,⟨(R Z2187 u122 122),Z6602,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7649 u88 88),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z719,(R Z5102 u96 96),Z719,Z719⟩,⟨(R u78 Z1545 78),Z5787,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2380,Z6923,Z2380,Z2380⟩,Z3378⟩,⟨⟨Z917,(R Z5263 u87 87),Z917,Z917⟩,⟨(R Z1736 u36 36),Z6066,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2649,Z7133,Z2649,Z2649⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30834 ok30834)
