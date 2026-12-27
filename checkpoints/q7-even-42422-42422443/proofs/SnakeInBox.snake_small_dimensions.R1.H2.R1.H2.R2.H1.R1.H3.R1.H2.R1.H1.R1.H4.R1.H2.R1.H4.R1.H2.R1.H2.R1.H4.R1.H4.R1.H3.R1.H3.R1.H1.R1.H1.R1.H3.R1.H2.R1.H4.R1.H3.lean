import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s30523 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473719) (lf 7305604289999667413014) (lf 90117)) (node (lf 1318945) (lf 1035944469373550597) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 1144009971319881774) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777095) (lf 1022418280818081818) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1384601) (lf 3359083) (lf 7010555469509138186272) (lf 1384601)) (node (lf 15637749925) (lf 837764092583575580) (lf 15637749925) (lf 15637749925)) (node (lf 97926681115941660810297348) (lf 1144016568389681206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523735119) (lf 855787289937690684) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283283) (lf 6040027143) (lf 1153025970023153712) (lf 117110136283283)) (node (lf 131403384938639) (lf 138546787237916) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771141) (lf 1035944469373550668) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147495) (lf 6936696424625011425292) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 954862085975212084) (lf 18143888236565) (lf 18143888236565)) (node (lf 93696104730988573316399126) (lf 963857187716382750) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1567302153985949724) (lf 1035953265466703962) (lf 1567302153985949724) (lf 1567302153985949724)) (node (lf 3383707) (lf 7010555459613533536270) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138823) (lf 3195205) (lf 6789194535126662774806) (lf 1138823)) (node (lf 55528894308389) (lf 1026938371845161046) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228243487) (lf 963865985822670894) (lf 4228243487) (lf 4228243487)) (node (lf 13282128667113555558440) (lf 1022421579755667488) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 3473785) (lf 1153024869437767712) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 95663551791132) (lf 12550758563) (lf 12550758563)) (node (lf 126457193447558) (lf 1135023662652096566) (lf 126457193447558) (lf 126457193447558)) (node (lf 17248886961) (lf 1022425980218163268) (lf 17248886961) (lf 17248886961))) (node (node (lf 118208171532435) (lf 837756401035460638) (lf 1153025970560024632) (lf 118208171532435)) (node (lf 11879686313) (lf 138546787336220) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151174) (lf 963886874261880910) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164312) (lf 7010591487311040937996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1946329101) (lf 117656670355510) (lf 1946329101) (lf 1946329101)) (node (lf 101716906541208) (lf 9297942734051098345516) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114587351) (lf 138001326563388) (lf 17114587351) (lf 17114587351)) (node (lf 3326223) (lf 1153049057485979662) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155205) (lf 3473751) (lf 8191246163922941165590) (lf 1155205)) (node (lf 8412526040113757855876) (lf 1135032459349426276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139650796044462) (lf 1144013269854765108) (lf 139650796044462) (lf 139650796044462)) (node (lf 811051) (lf 846767996055027750) (lf 811051) (lf 811051))) (node (node (lf 86871016292486) (lf 3539327) (lf 8560136017098110894116) (lf 86871016292486)) (node (lf 103915460010125) (lf 102258474139676) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167947789) (lf 139646433427510) (lf 5167947789) (lf 5167947789)) (node (lf 2007251) (lf 6493893502061884063756) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 963864887183458348) (lf 7969876249829001691198) (lf 5973155865)) (node (lf 31339638464533) (lf 7895990176750040891422) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 139646433181774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606975724) (lf 6789068429939049660430) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 52228882915351) (lf 1026922978548154426) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399648923) (lf 94564040409132) (lf 103916399648923) (lf 103916399648923)) (node (lf 827491) (lf 1022424877082640398) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 7010483405318030360596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 139269) (lf 3318163) (lf 8560117997202043240474) (lf 139269)) (node (lf 2751782949) (lf 1144052852743716988) (lf 2751782949) (lf 2751782949)) (node (lf 1441185969646010400) (lf 9371900851529957670964) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8389501029) (lf 140749300326448) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 9060139036) (lf 1153025969352065062) (lf 10134659219)) (node (lf 61026184060943) (lf 1035930175722176540) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134467) (lf 1135009369000984634) (lf 14430134467) (lf 14430134467)) (node (lf 8121131093) (lf 5682272791614206427148) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437539397643) (lf 954858787440328750) (lf 32437539397643) (lf 32437539397643)) (node (lf 134702322458773) (lf 9371783745845017919518) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 9371972926716181774420) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099734106334) (lf 7010456380421731205134) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 105014166282383) (lf 8926462028) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504349) (lf 9298185928430976794668) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307766132901) (lf 1022413882503069718) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457325) (lf 7969840197942238478356) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 6493974572352735019030) (lf 155655)) (node (lf 2214830097) (lf 116557293224020) (lf 2214830097) (lf 2214830097)) (node (lf 1135011022429913260) (lf 9371783754641110941742) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407143297191) (lf 1130507970409906202) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812045835) (lf 3506539) (lf 1153018272367902752) (lf 1812045835)) (node (lf 1400875) (lf 94564040146972) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 8053686326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2089199) (lf 891816086956720188) (lf 2089199) (lf 2089199))) (node (node (lf 7822230218758660702340) (lf 126450682527749) (lf 1153043562209460272) (lf 7822230218758660702340)) (node (lf 8781505959783715651726) (lf 1026937269984591900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098997070630109380) (lf 117653784674380) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523800663) (lf 1153009474932572172) (lf 8523800663) (lf 8523800663))) (node (node (lf 15944730714125) (lf 1026919677798285319) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279136309) (lf 9371909846634584522782) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451415) (lf 1135033558256894042) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 7010591488410552565774) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3342661) (lf 1153018271696814102) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 126450683035653) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148511) (lf 1144009971320176686) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608659625) (lf 1044959918857977888) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 1153029267484344352) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1135002771930857500) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 117655797940278) (lf 4899528773) (lf 4899528773)) (node (lf 974965) (lf 140752723673156) (lf 974965) (lf 974965))) (node (node (lf 963857191877664902) (lf 1026907585385365534) (lf 1153040264211398712) (lf 963857191877664902)) (node (lf 3959857203) (lf 1144039658134208540) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 116556286296142) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543862660726840) (lf 7010609501709550452748) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18144022454295) (lf 8053506055) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416516248) (lf 810742496966901804) (lf 12416516248) (lf 12416516248)) (node (lf 139652943757470) (lf 846753702403866636) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293461) (lf 6936651393026784149524) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3277145) (lf 6936696432321592819738) (lf 1105927)) (node (lf 56628540203047) (lf 1144039658738401380) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228358201) (lf 954862082686812212) (lf 4228358201) (lf 4228358201)) (node (lf 1958125) (lf 1022435873809694758) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 8926461959) (lf 8191210142822503530532) (lf 2214731791)) (node (lf 8707709976289488486564) (lf 117653515976732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322848423038629232654) (lf 102260621803578) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 1035922481221517356) (lf 8560289153779092930622) (lf 14563877015)) (node (lf 93091568025198314593222676) (lf 9371756724247253647390) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 139646433427534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703804) (lf 5903633721598635327502) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 34636696838159) (lf 1135009369739460666) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911211163) (lf 954857685043019820) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 140747018821646) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 6789140490831622602772) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204817) (lf 3424613) (lf 1153024869035114522) (lf 204817)) (node (lf 3288670245) (lf 86865042718748) (lf 3288670245) (lf 3288670245)) (node (lf 4765294659) (lf 98964100300852) (lf 4765294659) (lf 4765294659)) (node (lf 8389500973) (lf 846777891659677752) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 9060319260) (lf 6936804530807277813808) (lf 10403111059)) (node (lf 91277957943849737030778894) (lf 116553870311452) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973385299) (lf 9298194943326812946490) (lf 5973385299) (lf 5973385299)) (node (lf 8389566517) (lf 7969669056758351577100) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590831888008332066826) (lf 1035923578652311559) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 1035914782559535134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909840411) (lf 9372081013107238862932) (lf 52232909840411) (lf 52232909840411)) (node (lf 9408965512754617893054) (lf 1153006176531857422) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606218076311) (lf 117656670355534) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860061) (lf 1144008871808794668) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497435301) (lf 1022421579084578838) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522863) (lf 7969849205141493235732) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 7231844335302459260950) (lf 548875)) (node (lf 2617548835) (lf 1144030862041055237) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 954858784151945262) (lf 1564735) (lf 1564735)) (node (lf 8781695141208057757862) (lf 1022407286104293408) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403029131) (lf 3391859) (lf 8191183119025716002848) (lf 10403029131)) (node (lf 3959775267) (lf 1135001672419213340) (lf 3959775267) (lf 3959775267)) (node (lf 56630151028807) (lf 117653516173366) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718383) (lf 1044959920737026108) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650327059) (lf 138546786828293) (lf 7969840217733447778360) (lf 30238650327059)) (node (lf 3288719401) (lf 1144030862041055260) (lf 3288719401) (lf 3288719401)) (node (lf 1098995421161226388) (lf 1135024762163740748) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 7010501415318493364236) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093878299) (lf 1135006070465789957) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136297) (lf 9371972897029367824414) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364451359) (lf 1144052852273938522) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195149) (lf 8191201123528620867598) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3260743) (lf 8191183113528157863958) (lf 1597587)) (node (lf 99517413531813) (lf 138547391594586) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672815) (lf 1135002771931463726) (lf 69823216672815) (lf 69823216672815)) (node (lf 909421) (lf 846766896543399972) (lf 909421) (lf 909421))) (node (node (lf 11543879812) (lf 3473789) (lf 6936768495413189017636) (lf 11543879812)) (node (lf 90673421238059478307651596) (lf 98961147199516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 8053801014) (lf 7047028805) (lf 7047028805)) (node (lf 974931) (lf 1044959922616074328) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 783720902088310828) (lf 7969876248729490063420) (lf 2214797335)) (node (lf 3959840787) (lf 138546787581980) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415255) (lf 1026938369496236110) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 7969849200743446724620) (lf 1007707) (lf 1007707))) (node (node (lf 18144022421519) (lf 139646903238710) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665770) (lf 94564040228908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2105567) (lf 1130488178395004942) (lf 2105567) (lf 2105567)) (node (lf 3227927) (lf 6789095454835348815892) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3391835) (lf 8191075029336124031002) (lf 581639)) (node (lf 127005338443943) (lf 1135033558861054054) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228325409) (lf 954862082686828596) (lf 4228325409) (lf 4228325409)) (node (lf 1958115) (lf 140752723427366) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 94567060045852) (lf 8560081975002093977638) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 8053506076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 954865381624414266) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 6789068428839538032652) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 1135001673158066220) (lf 1153043563685855302) (lf 12416458905)) (node (lf 103915996995733) (lf 963857187447685150) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882073) (lf 9371909876321398472788) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902398014) (lf 7010438366023221690382) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86441664369572614550798358) (lf 117656804573260) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224218816401005428890) (lf 963864884297777196) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 846758100450377748) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 7231916391796985692180) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3457383) (lf 1153040262198132762) (lf 598041)) (node (lf 7046832169) (lf 954849988058529820) (lf 7046832169) (lf 7046832169)) (node (lf 14161584323) (lf 9371972909123995729972) (lf 14161584323) (lf 14161584323)) (node (lf 1941677) (lf 1022424879901212728) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 116553869918215) (lf 8191183127821809025072) (lf 14161240211)) (node (lf 97318524477583) (lf 8053686300) (lf 97318524477583) (lf 97318524477583)) (node (lf 46734814781461) (lf 116553870327884) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 5903651734897633214476) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008776339) (lf 1135002771930857479) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 86867459031070) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107602973) (lf 1135024762163773526) (lf 6107602973) (lf 6107602973)) (node (lf 2105597) (lf 7010483402019495477262) (lf 2105597) (lf 2105597))) (node (node (lf 105014031999119) (lf 8053702663) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 9371756733043346669614) (lf 4094009373) (lf 4094009373)) (node (lf 8707908163813707907236) (lf 1130525562327777302) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309873) (lf 1153029266679037972) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1153009475603660822) (lf 1138821)) (node (lf 11476983971) (lf 117656670388310) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 954858784554647598) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 1022418281220735008) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476787339) (lf 3375481) (lf 7305757417884556427296) (lf 11476787339)) (node (lf 12550774955) (lf 837765192095219740) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 963886874261880886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2105581) (lf 1022424880303865918) (lf 2105581) (lf 2105581))) (node (node (lf 84023517546404981246148614) (lf 139646432673797) (lf 7305766438277950718008) (lf 84023517546404981246148614)) (node (lf 11215841098488869093392) (lf 1144031961552699420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 138546787336268) (lf 52232775721031) (lf 52232775721031)) (node (lf 139654554501334) (lf 7231916387398939181068) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 33537319477261) (lf 102263507337270) (lf 33537319477261) (lf 33537319477261)) (node (lf 66524279119913) (lf 1144001175227400222) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825364353055) (lf 1144040757646000230) (lf 69825364353055) (lf 69825364353055)) (node (lf 3211535) (lf 1153029266276384782) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3490127) (lf 1153024868766679062) (lf 106501)) (node (lf 6641602578041397330052) (lf 1035953267681312868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866543) (lf 954862082686631988) (lf 140200551866543) (lf 140200551866543)) (node (lf 909411) (lf 1044959919126413348) (lf 909411) (lf 909411))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 1153018272636338212) (lf 81605370651179753903570950)) (node (lf 103915728511141) (lf 1026919677798285340) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 1144039658134208566) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395718072385586) (lf 140752723886174) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 94566926090284) (lf 1153040264479834172) (lf 3825410069)) (node (lf 12550824099) (lf 9371720695450234617886) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 1144031961552699470) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 1153043559793541132) (lf 2056379) (lf 2056379))) (node (node (lf 52229017165839) (lf 102259816349703) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124557991190806554) (lf 9297996777246626889772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777825) (lf 846754801915494414) (lf 1777825) (lf 1777825)) (node (lf 3162395) (lf 1153006176934510612) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3342685) (lf 6936804518712649908250) (lf 1630343)) (node (lf 1035920284480454790) (lf 138547391594616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4094042145) (lf 954862083089530932) (lf 4094042145) (lf 4094042145)) (node (lf 1859755) (lf 1022420481317765168) (lf 1859755) (lf 1859755))) (node (node (lf 1812127763) (lf 98965106622492) (lf 8191183122324250886182) (lf 1812127763)) (node (lf 34637904994343) (lf 102259816349724) (lf 34637904994343) (lf 34637904994343)) (node (lf 102157552558725185994768402) (lf 9298122885732774887482) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056518695862450) (lf 7969660049559096819724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 95666437537838) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 1144001175226859550) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048106303450790821912) (lf 1135023662652145748) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304358953151) (lf 1153003977508569102) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 122606352326811) (lf 9060433996) (lf 122606352326811) (lf 122606352326811)) (node (lf 4094124077) (lf 1026915279752085548) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076773038304280644) (lf 140752723279892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 7969822183543728963604) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3228009) (lf 7010501426313609642016) (lf 1253511)) (node (lf 12416524455) (lf 1144001175226662940) (lf 12416524455) (lf 12416524455)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 1044959920468590648) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 117653515763719) (lf 8191201142220318539824) (lf 83417800140907063963435012)) (node (lf 105015105904807) (lf 117653516173340) (lf 105015105904807) (lf 105015105904807)) (node (lf 5704818709) (lf 139646433083468) (lf 5704818709) (lf 5704818709)) (node (lf 16443547829) (lf 8191048000041778364428) (lf 16443547829) (lf 16443547829))) (node (node (lf 102265185853586) (lf 98964972421172) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638307581975) (lf 954849988461625374) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389304397) (lf 9371981935014948159574) (lf 8389304397) (lf 8389304397)) (node (lf 3293443) (lf 1153009475066789902) (lf 3293443) (lf 3293443))) (node (node (lf 8191075032088930599054) (lf 116557158760532) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810925) (lf 95663551856686) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 1130491477735243802) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 6789095455934860443670) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 7969687076654419230742) (lf 155653)) (node (lf 2214846493) (lf 1035944471588290644) (lf 2214846493) (lf 2214846493)) (node (lf 139100906021037) (lf 837765194242801710) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777063) (lf 846761398985261082) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 92369178378372) (lf 3391851) (lf 7969786161343779700768) (lf 92369178378372)) (node (lf 12416589993) (lf 94563100622876) (lf 12416589993) (lf 12416589993)) (node (lf 125908377182403) (lf 116553870311478) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523735087) (lf 1022421581634715708) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136316053) (lf 9060433948) (lf 1153029268558086192) (lf 117110136316053)) (node (lf 131404458745999) (lf 139646433083420) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311307415701) (lf 116556286296140) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 7010483400919983849484) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 954862082686615559) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515577) (lf 8486466131094915432478) (lf 1515577) (lf 1515577)) (node (lf 1567320846086340636) (lf 1135032458745249882) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 3178761) (lf 8191147080333092323342) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3227973) (lf 6936768487716607623190) (lf 1204359)) (node (lf 55528894341157) (lf 117655797940229) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 9298122879135705120814) (lf 8523341871) (lf 8523341871)) (node (lf 108807751456828358694338600) (lf 1130507970812559392) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3539321) (lf 7969849211738563002400) (lf 1155085)) (node (lf 12550758539) (lf 1026916379263352860) (lf 12550758539) (lf 12550758539)) (node (lf 1035945575395639430) (lf 1144030862041055286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908913) (lf 1022435875822960708) (lf 1908913) (lf 1908913))) (node (node (lf 711652314142883974) (lf 954849991347306526) (lf 7969876246530466807864) (lf 711652314142883974)) (node (lf 97318457409704) (lf 139646433181724) (lf 97318457409704) (lf 97318457409704)) (node (lf 103367511432038939215151126) (lf 116554273030222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466164280) (lf 7231952416195958210572) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4093878293) (lf 8926216246) (lf 4093878293) (lf 4093878293)) (node (lf 12416614568) (lf 9371729710346070769708) (lf 12416614568) (lf 12416614568)) (node (lf 14967038111) (lf 1022405085738827788) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 5682272796012252938260) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1220741) (lf 3178841) (lf 8560289131788860375062) (lf 1220741)) (node (lf 1368103) (lf 1135032459483644004) (lf 1368103) (lf 1368103)) (node (lf 139650796044446) (lf 837768492777685044) (lf 139650796044446) (lf 139650796044446)) (node (lf 1007659) (lf 1022420480646676518) (lf 1007659) (lf 1007659))) (node (node (lf 95667109314694) (lf 9059926021) (lf 1153024869706203172) (lf 95667109314694)) (node (lf 130303739076749) (lf 5100716060) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315496973) (lf 1144052852273938486) (lf 7315496973) (lf 7315496973)) (node (lf 2007219) (lf 6789041407241773760524) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 94566926204972) (lf 8191237178713918963774) (lf 10268893333)) (node (lf 33538661720085) (lf 783713202621235230) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 1135033558256894030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131196) (lf 8191020979543525720078) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 34636696870927) (lf 102263507845178) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399583387) (lf 954857684640317484) (lf 103916399583387) (lf 103916399583387)) (node (lf 843875) (lf 1044959917650018318) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 7969714097152671875092) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204805) (lf 3342687) (lf 1153022670011826202) (lf 204805)) (node (lf 3288670247) (lf 1144052852877934716) (lf 3288670247) (lf 3288670247)) (node (lf 1441185969645944864) (lf 963869282344288308) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7315693645) (lf 140752723509296) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 102263507337244) (lf 8191246172719034187814) (lf 10403094675)) (node (lf 34637770711055) (lf 102262634922012) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1144016568389943354) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 5903633720499123699724) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738724379) (lf 963865986695086126) (lf 50031738724379) (lf 50031738724379)) (node (lf 6936804533563976614036) (lf 954849988058906654) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564368537) (lf 9371981933915436531796) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106302) (lf 7231817309306648477710) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365609119) (lf 9060679756) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 9371972904725949218860) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644037) (lf 1022418280549646358) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408175) (lf 8191201126827155750932) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548871) (lf 3440955) (lf 6789122477532624715798) (lf 548871)) (node (lf 10625473221738958618640) (lf 1135023662652096517) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 138551150198964) (lf 954858784151928878) (lf 138551150198964) (lf 138551150198964)) (node (lf 135805189808295) (lf 1022424877887946778) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812062219) (lf 3285391) (lf 6936804522011184791584) (lf 1812062219)) (node (lf 3154485291) (lf 1026915279751708700) (lf 3154485291) (lf 3154485291)) (node (lf 125358554259588) (lf 138546787221558) (lf 125358554259588) (lf 125358554259588)) (node (lf 1958063) (lf 972880880249536572) (lf 1958063) (lf 1958063))) (node (node (lf 954862087049461892) (lf 126452897726492) (lf 1153049059767681072) (lf 954862087049461892)) (node (lf 8781505959233624260750) (lf 1035944469373550620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972894631594852500) (lf 1026938369496236108) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 6493992581253686394892) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537051025429) (lf 1035926879268028468) (lf 33537051025429) (lf 33537051025429)) (node (lf 3825655849) (lf 1035914782559649822) (lf 3825655849) (lf 3825655849)) (node (lf 52232909938719) (lf 1144040757645852762) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293449) (lf 7969822180245194080270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3162439) (lf 6936804516513626652694) (lf 1335435)) (node (lf 99517413499043) (lf 8926462042) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705591) (lf 9371972905825460846638) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257833) (lf 140752723378208) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 1153043561135718432) (lf 81000833945388945089052676)) (node (lf 33538393350157) (lf 1144009971319816220) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 1135024762163740726) (lf 5973286983) (lf 5973286983)) (node (lf 958547) (lf 1022435875957178438) (lf 958547) (lf 958547))) (node (node (lf 963857191810515078) (lf 86870345056286) (lf 1153043562746331192) (lf 963857191810515078)) (node (lf 3959873587) (lf 126451891093532) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 1135023662652096590) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496542763149099064) (lf 8191201122429109239820) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18144022454287) (lf 138547391594550) (lf 18144022454287) (lf 18144022454287)) (node (lf 101716906541208) (lf 9297969755648862617644) (lf 101716906541208) (lf 101716906541208)) (node (lf 1827033) (lf 1022424876948422668) (lf 1827033) (lf 1827033)) (node (lf 3326229) (lf 7969669061156398088212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122887) (lf 3293529) (lf 7010483408616565243930) (lf 122887)) (node (lf 88858040197222780681601030) (lf 126452763656294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358193) (lf 963869282075770932) (lf 4228358193) (lf 4228358193)) (node (lf 1941731) (lf 1022439172344627238) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 139646903238663) (lf 1153025969217847332) (lf 3288473615)) (node (lf 8707655931444491223180) (lf 6040240156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879339945998) (lf 1135009369000869946) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023603) (lf 5903624713299868942348) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 94566926450732) (lf 1153043563148984382) (lf 10805780629)) (node (lf 101716973740197) (lf 837756396002263070) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1144052852273938510) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 6493929531958414721038) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 1144016568860000314) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150620029098) (lf 8412670155297269645356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 140754333843470) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 1153011674492731412) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3457381) (lf 8191210137324945391642) (lf 335889)) (node (lf 3825541157) (lf 837756396002066460) (lf 3825541157) (lf 3825541157)) (node (lf 5033730115) (lf 1135006070466101300) (lf 5033730115) (lf 5033730115)) (node (lf 7315497005) (lf 1022420481854636088) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 9060335644) (lf 7010591507102250238000) (lf 12013723795)) (node (lf 105015240155307) (lf 117653516156956) (lf 105015240155307) (lf 105015240155307)) (node (lf 48933972369477) (lf 1135009369001230394) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564565) (lf 8191029985643268849676) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590957989897477251090) (lf 95666438078510) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 9002857884217955877012) (lf 1134993975838081054) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825607806998102042) (lf 1026938369496268886) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067261) (lf 6493974567954688507918) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014032031887) (lf 117656804573262) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094074925) (lf 9372080991117006307372) (lf 4094074925) (lf 4094074925)) (node (lf 134705543946405) (lf 1130507970141470742) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211569) (lf 1153025968144105492) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 7305631311597431685142) (lf 286739)) (node (lf 11208532131) (lf 1144030862511161428) (lf 11208532131) (lf 11208532131)) (node (lf 4228341815) (lf 95663552053294) (lf 4228341815) (lf 4228341815)) (node (lf 9076843046387410583718) (lf 1022408385615937568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476770955) (lf 3424627) (lf 8560118000500578123808) (lf 11476770955)) (node (lf 3959775243) (lf 1144008871808172060) (lf 3959775243) (lf 3959775243)) (node (lf 47834057990211) (lf 6040436790) (lf 47834057990211) (lf 47834057990211)) (node (lf 2105583) (lf 140750105632828) (lf 2105583) (lf 2105583))) (node (node (lf 47832447049751) (lf 138547391594524) (lf 8191201146618365050936) (lf 47832447049751)) (node (lf 3288719377) (lf 117653784674332) (lf 3288719377) (lf 3288719377)) (node (lf 1098997070629994644) (lf 1144031961552699468) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17114783975) (lf 8191093036038052151308) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888187405) (lf 1135006071070359604) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279136281) (lf 1035914783767707678) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364418639) (lf 9371981942711529554020) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 1153024868229808142) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3293511) (lf 1153022669743390742) (lf 1597603)) (node (lf 125905692598437) (lf 138546787336199) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672799) (lf 1144009971320422446) (lf 69823216672799) (lf 69823216672799)) (node (lf 893027) (lf 1022420480512458788) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3539325) (lf 7010555471708161441828) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 98961281417244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 138546787336246) (lf 7047159881) (lf 7047159881)) (node (lf 974899) (lf 140751984681048) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 810742499852582956) (lf 8191237177614407335996) (lf 3825410071)) (node (lf 12550840499) (lf 139646433427484) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 1035945568885194830) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007675) (lf 8191210129628363997196) (lf 1007675) (lf 1007675))) (node (node (lf 34636831121431) (lf 139646432886791) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550665754) (lf 1135001672419295276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826977) (lf 1022405085873045518) (lf 1826977) (lf 1826977)) (node (lf 3277079) (lf 6936669407425293664276) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3440987) (lf 1153009475872096282) (lf 1171591)) (node (lf 127005338427555) (lf 1135033558995271782) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228259873) (lf 98962086936628) (lf 4228259873) (lf 4228259873)) (node (lf 1958091) (lf 140748629434406) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 95666437472284) (lf 1153018272770555942) (lf 1204243)) (node (lf 1433647) (lf 138546787041308) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8486457139288823463994) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 6936642381429482881036) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 1144008872278605868) (lf 1153043564893814872) (lf 14563942553)) (node (lf 99517816152213) (lf 86867458834462) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 1026937269984641108) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544365527102) (lf 7231799294908138962958) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357615255) (lf 6040420357) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227823600260169882) (lf 8486466138791496826924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 64328477483045) (lf 1022421578950361108) (lf 64328477483045) (lf 64328477483045)) (node (lf 3309861) (lf 1153018271562596372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3506535) (lf 1153043560733065242) (lf 598057)) (node (lf 7046897705) (lf 86867458637852) (lf 7046897705) (lf 7046897705)) (node (lf 13624729795) (lf 9371981916323250487348) (lf 13624729795) (lf 13624729795)) (node (lf 16980484325) (lf 1022425979412856888) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 116557292929052) (lf 8560118009296671146032) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 138546787221532) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973385285) (lf 117653516173388) (lf 5973385285) (lf 5973385285)) (node (lf 16980549845) (lf 6789095450437302304780) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008776331) (lf 1135002772669693998) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772698647) (lf 86869472296990) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389353549) (lf 1144031961552732246) (lf 8389353549) (lf 8389353549)) (node (lf 3162371) (lf 7231844330904412749838) (lf 3162371) (lf 3162371))) (node (node (lf 122606218043535) (lf 138547525812302) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389107757) (lf 837765192095285294) (lf 8389107757) (lf 8389107757)) (node (lf 9003056068993060733092) (lf 1044959918186889238) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375413) (lf 1153040261795479572) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8191093041535610290198) (lf 1204357)) (node (lf 12013854883) (lf 117653784674311) (lf 12013854883) (lf 12013854883)) (node (lf 4228309039) (lf 9298113871936450363438) (lf 4228309039) (lf 4228309039)) (node (lf 66527500755017) (lf 828750300621242400) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624270987) (lf 3408249) (lf 7969840204539308245024) (lf 13624270987)) (node (lf 11611234443) (lf 95662612267036) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768159698950) (lf 116554273030198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248919729) (lf 1130525565012131902) (lf 17248919729) (lf 17248919729))) (node (node (lf 84023517546408279848181766) (lf 139646903238684) (lf 7969849224932702535736) (lf 84023517546408279848181766)) (node (lf 97318524526761) (lf 125351037190172) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775720983) (lf 139646433181772) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440295513) (lf 8191147079233580695564) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214830093) (lf 8926101558) (lf 2214830093) (lf 2214830093)) (node (lf 8120639529) (lf 9372080983420424912926) (lf 8120639529) (lf 8120639529)) (node (lf 12913148743045081579550) (lf 9372081023002843512934) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244303) (lf 1153030365788028942) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3162451) (lf 8191210135125922136086) (lf 172037)) (node (lf 8412490009117514285188) (lf 125353252028516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866527) (lf 963869282075590708) (lf 140200551866527) (lf 140200551866527)) (node (lf 909387) (lf 140752723410980) (lf 909387) (lf 909387))) (node (node (lf 81605370723245044590043142) (lf 3441023) (lf 7231952429390097743908) (lf 81605370723245044590043142)) (node (lf 97318390243469) (lf 98964099989532) (lf 97318390243469) (lf 97318390243469)) (node (lf 13624688778) (lf 126451891093558) (lf 13624688778) (lf 13624688778)) (node (lf 2023669) (lf 140753059471464) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 954857684640038917) (lf 8560289152679581302844) (lf 5972893717)) (node (lf 12550824083) (lf 783713200205316126) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 125351037190222) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 5534689832924518449166) (lf 2072701) (lf 2072701))) (node (node (lf 52231030448159) (lf 954865384510095418) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559979) (lf 9371783753541599313964) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248755873) (lf 1022420479036063758) (lf 17248755873) (lf 17248755873)) (node (lf 3195163) (lf 6493974571253223391252) (lf 3195163) (lf 3195163)))) (node (node (node (lf 204807) (lf 3162463) (lf 7010591495007622332442) (lf 204807)) (node (lf 1035923583082487942) (lf 138547525812344) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 3825606689) (lf 8412670159695316156468) (lf 3825606689) (lf 3825606689)) (node (lf 2056363) (lf 1022421580829409328) (lf 2056363) (lf 2056363))) (node (node (lf 3422740499) (lf 3624108037) (lf 8560118003799113007142) (lf 3422740499)) (node (lf 26941189316623) (lf 954865381221548060) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 1026922976333479994) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 8191020978444014092300) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 837765197128482862) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702591025317) (lf 837756397344473118) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900403601495359512) (lf 1144030862041104468) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358756543) (lf 5903651735997144842254) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357582479) (lf 125353251864652) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094124061) (lf 94566053789740) (lf 4094124061) (lf 4094124061)) (node (lf 107598678076773038304280612) (lf 1022401787874983958) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 8191183112428646236180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3260777) (lf 7010510433512864399392) (lf 1384583)) (node (lf 15637749927) (lf 783720896249823260) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 102260621656118) (lf 1613893) (lf 1613893)) (node (lf 8523735143) (lf 140749837197368) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980732527781374738436) (lf 117656804573212) (lf 8560136023695180660784) (lf 83418980732527781374738436)) (node (lf 96218744414351) (lf 6040436764) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530437) (lf 963886874261880908) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443416757) (lf 1153006176397639692) (lf 16443416757) (lf 16443416757))) (node (node (lf 102265185853578) (lf 837768495663366196) (lf 102265185853578) (lf 102265185853578)) (node (lf 93696104730989123407855654) (lf 8486457123895660675102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704884253) (lf 1135024762164019286) (lf 5704884253) (lf 5704884253)) (node (lf 3416479) (lf 1153011674090078222) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843104918) (lf 1026937272199315540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 1035923578652377134) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563847118798918) (lf 1022407285701640218) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 6936669408524805292054) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 8191048005539336503318) (lf 548869)) (node (lf 2214846481) (lf 116557159006292) (lf 2214846481) (lf 2214846481)) (node (lf 139100905971885) (lf 837765196256067630) (lf 139100905971885) (lf 139100905971885)) (node (lf 135805324288167) (lf 1022420479841370138) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1138699) (lf 3441003) (lf 8191147090228696973344) (lf 1138699)) (node (lf 15637815465) (lf 954857684640038940) (lf 15637815465) (lf 15637815465)) (node (lf 116561454579844) (lf 117653516156982) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449731119) (lf 882808887701962812) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 125353251864604) (lf 1153030368069730352) (lf 810731505810817156)) (node (lf 8781505959783715651750) (lf 963886874261880860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771093) (lf 1135023662652096588) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 8191075021639542636556) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477275) (lf 98964972716084) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825655861) (lf 963857189729648670) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1144039658134208602) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1153018271159943182) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3260741) (lf 7010555464011580047382) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 117656670634070) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 95665565417518) (lf 8523341855) (lf 8523341855)) (node (lf 13282196222757233557544) (lf 1022424878290599968) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 24740957921293) (lf 3187075) (lf 8191210140623480274976) (lf 24740957921293)) (node (lf 1417261) (lf 1035923578652311580) (lf 1417261) (lf 1417261)) (node (lf 126458200121478) (lf 117653784674358) (lf 126458200121478) (lf 126458200121478)) (node (lf 2105521) (lf 1022439174357893188) (lf 2105521) (lf 2105521))) (node (node (lf 7895918115861830975622) (lf 963857187447488517) (lf 1153029269094957112) (lf 7895918115861830975622)) (node (lf 1466419) (lf 125352379449372) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 1026937269984591950) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466033208) (lf 8191183108030599725068) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4093878285) (lf 125353251864630) (lf 4093878285) (lf 4093878285)) (node (lf 12416614552) (lf 6862999537914772619308) (lf 12416614552) (lf 12416614552)) (node (lf 17114587295) (lf 828739303894351884) (lf 17114587295) (lf 17114587295)) (node (lf 3195157) (lf 5903633724897170210836) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3211609) (lf 1153043560464629782) (lf 1351813)) (node (lf 30239724216359) (lf 1144039658604183652) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019321196232862) (lf 9297996781644673400884) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 614443) (lf 1022421580158320678) (lf 614443) (lf 614443))) (node (node (lf 95668115988614) (lf 102263507337223) (lf 7231979450987862016036) (lf 95668115988614)) (node (lf 130304812884109) (lf 5234933788) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104501263) (lf 954865381221695546) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056439) (lf 1152999579327774732) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 1026915281966759980) (lf 1153029269497610302) (lf 10805780631)) (node (lf 93091568025198314593337380) (lf 9297942726354516951070) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1144040757645852750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975676) (lf 1153002877996924942) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 52228882915343) (lf 102262634921991) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911276715) (lf 963864884029276204) (lf 105015911276715) (lf 105015911276715)) (node (lf 811075) (lf 140747018625038) (lf 811075) (lf 811075)) (node (lf 3211553) (lf 8191075026037589147668) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335877) (lf 3514795) (lf 7010609509406131847194) (lf 335877)) (node (lf 3825541159) (lf 783713199668314140) (lf 3825541159) (lf 3825541159)) (node (lf 1441185969377509408) (lf 963869284357554228) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 7315693613) (lf 140749300523056) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 102263641554972) (lf 1153030367398641702) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 1135009369000722460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 963886882651390098) (lf 9298185936127558189114) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8389566565) (lf 6789077436038792790028) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738740763) (lf 95666437832750) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424759972) (lf 963857187447865374) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374647448) (lf 1135023662652391508) (lf 119311374647448) (lf 119311374647448)) (node (lf 9445881521099733975230) (lf 7305604285601620901902) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421577519247) (lf 138547391594572) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064438813) (lf 9371981911925203976236) (lf 33539064438813) (lf 33539064438813)) (node (lf 134705812644005) (lf 846759199962005526) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440943) (lf 1153024868632461332) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 6936696430122569564182) (lf 155659)) (node (lf 10805829785) (lf 1135023663256404052) (lf 10805829785) (lf 10805829785)) (node (lf 138551150198956) (lf 963865983540887598) (lf 138551150198956) (lf 138551150198956)) (node (lf 9076870068535266394310) (lf 1130525562596212762) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5033385995) (lf 3482023) (lf 7010591498306157215776) (lf 5033385995)) (node (lf 3959791659) (lf 1035922479140667420) (lf 3959791659) (lf 3959791659)) (node (lf 1630279) (lf 139646433067062) (lf 1630279) (lf 1630279)) (node (lf 17114718439) (lf 999902478013808700) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087250813060) (lf 8926461980) (lf 7010609525898806263864) (lf 954862087250813060)) (node (lf 1450033) (lf 116556286296092) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 1035945568885194828) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986798679) (lf 6789140486433576091660) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946378261) (lf 98964972961844) (lf 1946378261) (lf 1946378261)) (node (lf 3825655833) (lf 1134993975838195742) (lf 3825655833) (lf 3825655833)) (node (lf 69825364451407) (lf 138546787582042) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 8191183109130111352846) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3211591) (lf 7010591492808599076886) (lf 1597579)) (node (lf 125905692565667) (lf 8053800967) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705583) (lf 9298194936729743179822) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241449) (lf 1022408385884373028) (lf 15638241449) (lf 15638241449))) (node (node (lf 94567463469188) (lf 3416479) (lf 6789149506826970382372) (lf 94567463469188)) (node (lf 33538124849165) (lf 98959670804508) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 125351037190198) (lf 7047028807) (lf 7047028807)) (node (lf 958515) (lf 1044959921408114758) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 1134993976576671774) (lf 1153049060304551992) (lf 1253401)) (node (lf 3691405347) (lf 1135033558256893980) (lf 3691405347) (lf 3691405347)) (node (lf 135804250415303) (lf 1144030862041055310) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 8560136003903971360780) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121435) (lf 138547525812278) (lf 34636831121435) (lf 34636831121435)) (node (lf 1531963) (lf 9371756731943835041836) (lf 1531963) (lf 1531963)) (node (lf 17248805081) (lf 1044959917515800588) (lf 17248805081) (lf 17248805081)) (node (lf 3162391) (lf 8191029990041315360788) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3342681) (lf 7231844337501482516506) (lf 188423)) (node (lf 88859811084653856798556166) (lf 126451891093511) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228358177) (lf 98962086920244) (lf 4228358177) (lf 4228358177)) (node (lf 1941707) (lf 1044959919260631078) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 86870478536732) (lf 1153043561404153892) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 125351036895260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 102260621819962) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056419) (lf 6051198665889813790732) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 1135001672419213317) (lf 1153049060707205182) (lf 12416393365)) (node (lf 101716973740181) (lf 86866519310366) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 963886874530332756) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902529118) (lf 6789077437138304417806) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52231030431767) (lf 116557158711372) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224227824150620029082) (lf 9298113870836938735660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 1022401787740766228) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 6789194534027151147028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3408231) (lf 1153025968546758682) (lf 598033)) (node (lf 7046766629) (lf 86866519113756) (lf 7046766629) (lf 7046766629)) (node (lf 13356277955) (lf 1144013269855060020) (lf 13356277955) (lf 13356277955)) (node (lf 1941733) (lf 855785090914435128) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 116553869918213) (lf 7231952435987167510576) (lf 14161207443)) (node (lf 97318524510351) (lf 6040420380) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972369429) (lf 1144016568390189114) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564533) (lf 8559964867118130970636) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590957989897477251082) (lf 1135002771930857477) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424645268) (lf 954849988058923038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107603021) (lf 1035945568885227606) (lf 6107603021) (lf 6107603021)) (node (lf 17249067261) (lf 6789122473134578204686) (lf 17249067261) (lf 17249067261))) (node (node (lf 122606218076303) (lf 8926216270) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094074909) (lf 7822230230848925761582) (lf 4094074909) (lf 4094074909)) (node (lf 9003074085041039229124) (lf 1022424877619511318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244337) (lf 7969876226739257507860) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 7969714098252183502870) (lf 548883)) (node (lf 11476967587) (lf 1144030862041055239) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 1135002771931119662) (lf 4228341807) (lf 4228341807)) (node (lf 9076870067985174806694) (lf 1022413883174158368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3539315) (lf 1153022670414479392) (lf 13624254603)) (node (lf 11745468587) (lf 810743593928343580) (lf 11745468587) (lf 11745468587)) (node (lf 56630687948871) (lf 8053702710) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958065) (lf 140750105829436) (lf 1958065) (lf 1958065))) (node (node (lf 84022336846697872777953286) (lf 138546786828295) (lf 8560136028093227171896) (lf 84022336846697872777953286)) (node (lf 3288703017) (lf 117655797940252) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 125351037190220) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 6789194529629104635916) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537319477269) (lf 1135006071204577332) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825639465) (lf 9298194927933650157598) (lf 3825639465) (lf 3825639465)) (node (lf 52232641437727) (lf 1144039658134372452) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260685) (lf 8191210130727875624974) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7010609507207108591638) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 138547525812314) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216607263) (lf 9372080992216517935150) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007725) (lf 1022421580024102948) (lf 1007725) (lf 1007725))) (node (node (lf 43433863667727) (lf 3359103) (lf 8191147092427720228900) (lf 43433863667727)) (node (lf 97318390292645) (lf 954862082686615580) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 139646433181750) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 140752723837016) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 94566925910060) (lf 1153029269363392572) (lf 5972893719)) (node (lf 12148170915) (lf 1144052852273938460) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 117655797940302) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 1153025967607234572) (lf 2072827) (lf 2072827))) (node (node (lf 52229017165847) (lf 139647037456438) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550600218) (lf 1144008871808253996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248805025) (lf 1022408384407977998) (lf 17248805025) (lf 17248805025)) (node (lf 3293463) (lf 7010456383720266088468) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3490139) (lf 6494001596149522546714) (lf 1237127)) (node (lf 783718705347707014) (lf 1144040758115811430) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4094107697) (lf 98964100202548) (lf 4094107697) (lf 4094107697)) (node (lf 1958059) (lf 1022418282294476848) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 95666571690012) (lf 7010591501604692099110) (lf 1543675923)) (node (lf 26941189349415) (lf 139646432886812) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704933443) (lf 9298113878533520130106) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 1144008872412823596) (lf 14564139161) (lf 14564139161)) (node (lf 103916265447589) (lf 1035914782559354910) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865689) (lf 1035944469373599828) (lf 66526426865689) (lf 66526426865689)) (node (lf 115457101795695841518534718) (lf 7305586271203111387150) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357615247) (lf 8926216268) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 963864886311043116) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1022424877485293588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326245) (lf 6936804515414115024916) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 6493992592248802672672) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 86869471903772) (lf 11342766245) (lf 11342766245)) (node (lf 14161600707) (lf 1135006070466347060) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 999900278990553144) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 117653515763717) (lf 1153022671488221232) (lf 1220629)) (node (lf 105015240155279) (lf 139646433067036) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973385237) (lf 6040436812) (lf 5973385237) (lf 5973385237)) (node (lf 16980549813) (lf 6936669403027247153164) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402512576650) (lf 1144009971790233646) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307680295) (lf 1144001175227056158) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107537437) (lf 1035945570093285462) (lf 6107537437) (lf 6107537437)) (node (lf 3195139) (lf 7305631307199385174030) (lf 3195139) (lf 3195139))) (node (node (lf 122608365592727) (lf 963886877416013908) (lf 122608365592727) (lf 122608365592727)) (node (lf 8389107741) (lf 954858784151748654) (lf 8389107741) (lf 8389107741)) (node (lf 9003074083391570215076) (lf 140752723296278) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 1153043560330412052) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 8191102048734865047574) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1026938371710943318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228309023) (lf 9371900848231422787630) (lf 4228309023) (lf 4228309023)) (node (lf 66527500754985) (lf 846764697520144416) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476885643) (lf 3424633) (lf 8191201133424225517600) (lf 11476885643)) (node (lf 12550791339) (lf 954858784151683100) (lf 12550791339) (lf 12550791339)) (node (lf 127008023044291) (lf 1026937269984591926) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941681) (lf 1044959920871243838) (lf 1941681) (lf 1941681))) (node (node (lf 118207768879251) (lf 139646432673799) (lf 8191210153817619808312) (lf 118207768879251)) (node (lf 11879702701) (lf 126450683035676) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 138546787582028) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 1153018271025725452) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 4093911069) (lf 5234933767) (lf 4093911069) (lf 4093911069)) (node (lf 8120639513) (lf 7895990184446622285868) (lf 8120639513) (lf 8120639513)) (node (lf 12913288357382577635358) (lf 1144052852273938552) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3260687) (lf 1153040261392826382) (lf 3260687) (lf 3260687)))) (node (node (node (lf 303109) (lf 3359063) (lf 1153025968278323222) (lf 303109)) (node (lf 8412526037914533249156) (lf 125352379449351) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551768223) (lf 98962086740020) (lf 140200551768223) (lf 140200551768223)) (node (lf 909355) (lf 1022413883576811558) (lf 909355) (lf 909355))) (node (node (lf 96217938911371) (lf 3473791) (lf 1153022670682914852) (lf 96217938911371)) (node (lf 130304007577765) (lf 1135006070465789980) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 1144040757645852726) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 5460875833932270125068) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 954857687928700972) (lf 1153043563014766652) (lf 3825475609)) (node (lf 837768498751226002) (lf 6862972508620426952734) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 8053801038) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 5682263785514463297550) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 17044242358287) (lf 963872583764852794) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559963) (lf 954857684640301100) (lf 105016045559963) (lf 105016045559963)) (node (lf 2105505) (lf 1022421578547707918) (lf 2105505) (lf 2105505)) (node (lf 3244315) (lf 6789122476433113088020) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335879) (lf 3211615) (lf 7969822186842263846938) (lf 335879)) (node (lf 1035923583015338118) (lf 139646903238776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806195463340117327904) (lf 8486457135990288580660) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1663147) (lf 1022424879364341808) (lf 1663147) (lf 1663147))) (node (node (lf 5570224147) (lf 8925921308) (lf 1153022670817132582) (lf 5570224147)) (node (lf 61026184060967) (lf 963872580610506780) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916739) (lf 1035930175722438714) (lf 14295916739) (lf 14295916739)) (node (lf 8389599349) (lf 8559955859918876213260) (lf 8389599349) (lf 8389599349))) (node (node (lf 50029859676187) (lf 95666437718062) (lf 50029859676187) (lf 50029859676187)) (node (lf 134702591025301) (lf 7896044219945569435678) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900403601361141784) (lf 1026937271326900308) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 140204310388927) (lf 6789095451536813932558) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014166282391) (lf 125353386082380) (lf 105014166282391) (lf 105014166282391)) (node (lf 8389107771) (lf 1135001672419590188) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076771388835266596) (lf 1130488178931875862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 1153022669609173012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3309929) (lf 6789194540624220913696) (lf 1253509)) (node (lf 11879653541) (lf 810742494416699420) (lf 11879653541) (lf 11879653541)) (node (lf 55531042086981) (lf 102262634922038) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927759) (lf 140752723574840) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 6040027141) (lf 1153024870511509552) (lf 83418980840614172431630340)) (node (lf 105015105904783) (lf 126450682937372) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311307530389) (lf 116554273030220) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 6493974566855176880140) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 98964972601396) (lf 102264984453258) (lf 102264984453258)) (node (lf 93696104730989123407855638) (lf 9298113863140357341214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389304349) (lf 1144031961552978006) (lf 8389304349) (lf 8389304349)) (node (lf 3514795) (lf 7305658328797149446158) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104910) (lf 1026937269984591879) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570745373) (lf 95665565122606) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798886) (lf 1022408385213284378) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 7010456384819777716246) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 1153006177068728342) (lf 90119)) (node (lf 2214830105) (lf 116556286296071) (lf 2214830105) (lf 2214830105)) (node (lf 103916332548268) (lf 9297996778346138517550) (lf 103916332548268) (lf 103916332548268)) (node (lf 128108608413863) (lf 1022421579353014298) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1006739467) (lf 3457387) (lf 8560081971703559094304) (lf 1006739467)) (node (lf 15637881001) (lf 963864884028997660) (lf 15637881001) (lf 15637881001)) (node (lf 125357547602052) (lf 6040420406) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958119) (lf 1022424880169648188) (lf 1958119) (lf 1958119))) (node (node (lf 954846693886673028) (lf 125353386082332) (lf 1153040263674527792) (lf 954846693886673028)) (node (lf 8781442908838841073806) (lf 116554273030172) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470204565) (lf 1144030862041055308) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 8560009903114404757516) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214830107) (lf 1026919680013271092) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813353) (lf 9298122870339612098590) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909938767) (lf 126451891093594) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 6936804512115580141582) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3293509) (lf 8191147084731138834454) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1135024762768031830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148527) (lf 1135002771931217966) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257893) (lf 1130525562998865952) (lf 15638257893) (lf 15638257893))) (node (node (lf 42334217805837) (lf 3219847) (lf 1153025968949411872) (lf 42334217805837)) (node (lf 33538393350181) (lf 95665565057052) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575395639430) (lf 1035945568885194806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153052362330144944) (lf 1044959921273897028) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 963853893275631750) (lf 963857190602063902) (lf 1153030368606601272) (lf 963853893275631750)) (node (lf 3691421747) (lf 1135032458745249820) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 1035944469373550670) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643491687329514818043960) (lf 1153022669072302092) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1302559) (lf 8926462006) (lf 1302559) (lf 1302559)) (node (lf 101716906541208) (lf 7822230229749414133804) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699579551) (lf 1022418279878557708) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277077) (lf 6789077440436839301140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3227993) (lf 6789122479731647971354) (lf 1613957)) (node (lf 56628540153895) (lf 1144039658134208519) (lf 56628540153895) (lf 56628540153895)) (node (lf 139650795946142) (lf 9371783757939645825076) (lf 139650795946142) (lf 139650795946142)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 8926117895) (lf 7969849213937586257956) (lf 1140973581)) (node (lf 6936768500368374268044) (lf 116553870131228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879339946054) (lf 963872580610654266) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 1026915279751708679) (lf 1153030369009254462) (lf 12416393367)) (node (lf 93091568025198314593337364) (lf 9371729702649489375262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 138546787582030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606910140) (lf 5682272792713718054926) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 52231030431771) (lf 1135009369605242938) (lf 52231030431771) (lf 52231030431771)) (node (lf 105015911276699) (lf 94564040425516) (lf 105015911276699) (lf 105015911276699)) (node (lf 811043) (lf 140752723230734) (lf 811043) (lf 811043)) (node (lf 3244321) (lf 1153009475469443092) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598021) (lf 3375461) (lf 8191201130125690634266) (lf 598021)) (node (lf 7046766631) (lf 810734797835190300) (lf 7046766631) (lf 7046766631)) (node (lf 1597507) (lf 9298122882434240004148) (lf 1597507) (lf 1597507)) (node (lf 8389501005) (lf 140754334122032) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161191059) (lf 8926101532) (lf 1153043561538371622) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 1144016568389681180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 9371972912422530613306) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 6936651388628737638412) (lf 8389566549) (lf 8389566549))) (node (node (lf 85231410240267290920763402) (lf 1026916381478387758) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759956) (lf 86867459014686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376087579) (lf 1144030862041350228) (lf 6376087579) (lf 6376087579)) (node (lf 9445881521099197104318) (lf 8191048001141289992206) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031895) (lf 139646903238732) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570860077) (lf 1135001672419835948) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 1022420479572934678) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 7231979442191768993812) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 7010483406417541988374) (lf 286731)) (node (lf 10805821592) (lf 1135023662652096519) (lf 10805821592) (lf 10805821592)) (node (lf 138551150149804) (lf 95663552036910) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076870068535266394278) (lf 1044959918455324698) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9597722763) (lf 3359091) (lf 7969822190140798730272) (lf 9597722763)) (node (lf 3959808043) (lf 94566053412892) (lf 3959808043) (lf 3959808043)) (node (lf 47834058006599) (lf 116553870327862) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911023) (lf 1044938474623098940) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 9060679708) (lf 7231970454783723536440) (lf 1237015)) (node (lf 3288719405) (lf 1135023662652096540) (lf 3288719405) (lf 3288719405)) (node (lf 9002984002601856041108) (lf 117655797940300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 6936714439023520940044) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378253) (lf 98964099989511) (lf 1946378253) (lf 1946378253)) (node (lf 8120639543) (lf 1144001175227154462) (lf 8120639543) (lf 8120639543)) (node (lf 52232909873183) (lf 139646433427546) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178765) (lf 1153022669206519822) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3227975) (lf 7969822184643240591382) (lf 1335443)) (node (lf 125906229436579) (lf 138546787336197) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705567) (lf 9371981913024715604014) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108541542568) (lf 1022418281489170468) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9463480452) (lf 3441021) (lf 6789194542823244169252) (lf 9463480452)) (node (lf 90673421238059478307651620) (lf 837768490630152220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 126450683035702) (lf 5973286981) (lf 5973286981)) (node (lf 974947) (lf 140752723689542) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 1144001175697211422) (lf 1153025970828460092) (lf 1677910037)) (node (lf 3959840803) (lf 1144040757645852700) (lf 3959840803) (lf 3959840803)) (node (lf 119311441649815) (lf 117653784674382) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 1153024868095590412) (lf 1040507) (lf 1040507))) (node (node (lf 52229017165851) (lf 139646432886789) (lf 52229017165851) (lf 52229017165851)) (node (lf 32439015923739) (lf 963864884029079596) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967054497) (lf 140752723214348) (lf 14967054497) (lf 14967054497)) (node (lf 3211543) (lf 5903651739295679725588) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3359067) (lf 7305631313796454940698) (lf 319495)) (node (lf 88859811120682653817520134) (lf 1135033558256893957) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228325425) (lf 98964100186164) (lf 4228325425) (lf 4228325425)) (node (lf 1941675) (lf 140748629237798) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 94566925828124) (lf 6789194543922755797030) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 126450682740764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1135009369000886330) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 6493920523659648335884) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 1135001673023848492) (lf 1153043563551637572) (lf 14563877013)) (node (lf 103915996995749) (lf 86866653528094) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882121) (lf 963886876543598676) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902529086) (lf 6936651389728249266190) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 52231030431759) (lf 117656670355532) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227824150619963546) (lf 9371900847131911159852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 1022418280415428628) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 6936768486617095995412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3424615) (lf 1153029267081691162) (lf 335897)) (node (lf 3825606697) (lf 86866653331484) (lf 3825606697) (lf 3825606697)) (node (lf 13624713411) (lf 1026919679140855860) (lf 13624713411) (lf 13624713411)) (node (lf 2072813) (lf 1022421581366280248) (lf 2072813) (lf 2072813))) (node (node (lf 12013756563) (lf 116557158711324) (lf 7969822198936891752496) (lf 12013756563)) (node (lf 105015240155303) (lf 125351037075484) (lf 105015240155303) (lf 105015240155303)) (node (lf 5704933397) (lf 9372080998813587701818) (lf 5704933397) (lf 5704933397)) (node (lf 7852433461) (lf 1153003977374351372) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957989897410068490) (lf 1135002772535476270) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638441930791) (lf 963857187447881758) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389353557) (lf 117655797973078) (lf 8389353557) (lf 8389353557)) (node (lf 2105599) (lf 6936696425724523053070) (lf 2105599) (lf 2105599))) (node (node (lf 122608365592731) (lf 125353251864654) (lf 122608365592731) (lf 122608365592731)) (node (lf 8389107765) (lf 810743596478529582) (lf 8389107765) (lf 8389107765)) (node (lf 9003074085041039229092) (lf 1022439171270885398) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260721) (lf 8191237155624174780436) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 8191075027137100775446) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 117653784674309) (lf 12013838499) (lf 12013838499)) (node (lf 4228341791) (lf 7896161322331974303790) (lf 4228341791) (lf 4228341791)) (node (lf 1908841) (lf 828750299010629664) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3252619) (lf 7010609512704666730528) (lf 10403045515)) (node (lf 11611234467) (lf 95661135872028) (lf 11611234467) (lf 11611234467)) (node (lf 98530627489893313900199942) (lf 138546787237942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941737) (lf 140754334220348) (lf 1941737) (lf 1941737))) (node (node (lf 84023517438318590189256710) (lf 138547525812252) (lf 1153024871048380472) (lf 84023517438318590189256710)) (node (lf 3288702993) (lf 1135024762163740700) (lf 3288702993) (lf 3288702993)) (node (lf 48934106587159) (lf 8053801036) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 6936768482219049484300) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830101) (lf 1144013270325116980) (lf 2214830101) (lf 2214830101)) (node (lf 8120639541) (lf 9371981904228622581790) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 9372081021903331885156) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162383) (lf 1153025967741452302) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3457359) (lf 8191201127926667378710) (lf 1089541)) (node (lf 125906229502117) (lf 139646903238746) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911243935) (lf 98961281433652) (lf 105015911243935) (lf 105015911243935)) (node (lf 892971) (lf 1022424878559035428) (lf 892971) (lf 892971))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 8560081973902582349860) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 98962086723612) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 1135032458745249846) (lf 5302231115) (lf 5302231115)) (node (lf 679987) (lf 1044959923018727518) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 837764097616855084) (lf 1153030368875036732) (lf 2214797333)) (node (lf 12148170899) (lf 7895981169550786134046) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1135024762163740750) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 1153040261258608652) (lf 2089211) (lf 2089211))) (node (node (lf 34636831121423) (lf 102263507484730) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178115550791936065562) (lf 837764094731173932) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2105561) (lf 1022418280012775438) (lf 2105561) (lf 2105561)) (node (lf 3326231) (lf 8191048004439824875540) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3539291) (lf 1153018271965249562) (lf 1368199)) (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094107681) (lf 1135006070466002996) (lf 4094107681) (lf 4094107681)) (node (lf 1859787) (lf 846773493613166640) (lf 1859787) (lf 1859787))) (node (node (lf 1812111379) (lf 98964972404764) (lf 7231952430489609371686) (lf 1812111379)) (node (lf 26941189349391) (lf 102259682131996) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 9371900854828492554298) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 7969822190145161576596) (lf 810743599364210734) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 1134993975837900830) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691760790363645214744) (lf 116556286345300) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358953183) (lf 8191029986742780477454) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 105014166282395) (lf 6040420359) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094124085) (lf 9298122878036193493036) (lf 4094124085) (lf 4094124085)) (node (lf 59930162274341) (lf 1044959918052671508) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162407) (lf 7231952420594004721684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1106053) (lf 3211625) (lf 6936714450018637217824) (lf 1106053)) (node (lf 11879653543) (lf 1134993975837704220) (lf 11879653543) (lf 11879653543)) (node (lf 14161633475) (lf 1144013269855305780) (lf 14161633475) (lf 14161633475)) (node (lf 16980484269) (lf 1022439173552586808) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801187861) (lf 117656670355484) (lf 7969840213335401267248) (lf 46732801187861)) (node (lf 131404458762415) (lf 116553870327836) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972254741) (lf 138546787237964) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 7010456379322219577356) (lf 16443547861) (lf 16443547861))) (node (node (lf 86871821664394) (lf 1144009971924451374) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638307680279) (lf 7896161313535881281566) (lf 34638307680279) (lf 34638307680279)) (node (lf 8389353501) (lf 9298194958719975735382) (lf 8389353501) (lf 8389353501)) (node (lf 3260675) (lf 8191075022739054264334) (lf 3260675) (lf 3260675))) (node (node (lf 122608365592719) (lf 963886877550231636) (lf 122608365592719) (lf 122608365592719)) (node (lf 33538661785629) (lf 963865983540707374) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 1022405086678351898) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 5903651740395191353366) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1153012774138593302) (lf 1597573)) (node (lf 1351717) (lf 1026938369496236039) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 963865983809404974) (lf 8523341879) (lf 8523341879)) (node (lf 66527500738633) (lf 1022420480244023328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624369291) (lf 3449251) (lf 8560136014899087638560) (lf 13624369291)) (node (lf 11745452171) (lf 963865983540641820) (lf 11745452171) (lf 11745452171)) (node (lf 117661100425350) (lf 116556286296118) (lf 117661100425350) (lf 117661100425350)) (node (lf 2105577) (lf 140752723623998) (lf 2105577) (lf 2105577))) (node (node (lf 118208171548823) (lf 139647037456412) (lf 8560145035292481929272) (lf 118208171548823)) (node (lf 11879702697) (lf 8053800988) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 1144052852273938508) (lf 52232641372183) (lf 52232641372183)) (node (lf 66527500640313) (lf 6936804511016068513804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537050976269) (lf 116557158711350) (lf 33537050976269) (lf 33537050976269)) (node (lf 94300641405253634983526424) (lf 783720899202629676) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12913288357382309134366) (lf 124805710831654) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293455) (lf 1153043559927758862) (lf 3293455) (lf 3293455)))) (node (node (node (lf 565253) (lf 3424599) (lf 8191237156723686408214) (lf 565253)) (node (lf 8412526040113556504708) (lf 1135032458745249797) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015844126878) (lf 1135006070465806388) (lf 105015844126878) (lf 105015844126878)) (node (lf 811083) (lf 1022418281623388198) (lf 811083) (lf 811083))) (node (node (lf 783713206178758790) (lf 3506559) (lf 8191201135623248773156) (lf 783713206178758790)) (node (lf 103915728511117) (lf 1144013269854748700) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996941) (lf 138546787582006) (lf 5167996941) (lf 5167996941)) (node (lf 2007267) (lf 5903597691702104670220) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 954857684640038919) (lf 1153049060572987452) (lf 5972959257)) (node (lf 1482805) (lf 783713201681711134) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 138546787336270) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719037) (lf 5903624714399380570126) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 34636696870935) (lf 102263507599418) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648939) (lf 963864884029259820) (lf 103916399648939) (lf 103916399648939)) (node (lf 140752388292768) (lf 1130507969604599822) (lf 140752388292768) (lf 140752388292768)) (node (lf 3277083) (lf 6936696429023057936404) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598023) (lf 3244383) (lf 8191183115727181119514) (lf 598023)) (node (lf 1384489) (lf 139646433427463) (lf 1384489) (lf 1384489)) (node (lf 1441185969646010416) (lf 954862085102796852) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9224444023323630321834) (lf 1044959919931719728) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5570256915) (lf 3624108039) (lf 1153024869840420902) (lf 5570256915)) (node (lf 34637904994319) (lf 102260621656092) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916691) (lf 102262635184186) (lf 14295916691) (lf 14295916691)) (node (lf 8121131109) (lf 1153002877862707212) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437539397651) (lf 95666437734446) (lf 32437539397651) (lf 32437539397651)) (node (lf 103915996881045) (lf 837756398149779486) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384981) (lf 9298185950421209350228) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 6936669404126758780942) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606352326807) (lf 126452897726540) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504365) (lf 1144008871808548908) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 1022405086409916438) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391789) (lf 7231970434992514236436) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384581) (lf 3342697) (lf 6936768493214165762080) (lf 1384581)) (node (lf 12416524453) (lf 94561624227868) (lf 12416524453) (lf 12416524453)) (node (lf 97926090784102505085681668) (lf 1135009369000722486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927727) (lf 140749837393976) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371656237060) (lf 8926216220) (lf 7969849220534656024624) (lf 83418980840616371656237060)) (node (lf 105015105872015) (lf 8053702684) (lf 105015105872015) (lf 105015105872015)) (node (lf 117112149942421) (lf 1026937269984591948) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 6789122472035066576908) (lf 8523817079) (lf 8523817079))) (node (node (lf 837756402512576650) (lf 954862082686615557) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730989123407757334) (lf 9371900839435329765406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389238813) (lf 9372081014206750490710) (lf 8389238813) (lf 8389238813)) (node (lf 3547567) (lf 1153012773601722382) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843072142) (lf 1026937272333533268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 1135002771930923054) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563297027211302) (lf 1022413882771505178) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424567) (lf 7231817313704694988822) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p30523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1642a05295a256116c85552939f2e0b6c870528fa51e2bcc68285711a3141360cb819b1db5404678181a11f813dce7b99011037a4132948c021004605da947d28f0af615d46ac528f961e15b4590528d8086011c2be851114254a1e2e1867f0e1e4a1a945c28f116b10b445a52898c2e1a9a943c2490bf922d634188078e5a22d23c0c781100d4a1637286610e7b1cb439e528385320b2a940c617061a1a9a93fc7f90fc322343f0527da1863f941a09116a4f71ffc4575279883e108c4ac515da2ba1182856c41b064e0e142e0867f0e1e0924856837b0c2e200c2fe881d10e949de147921aa2d70a3c8b551b98d0e1a9a45ac73d237222d241bc88d106d49d6211841912b549ce2c4874ca4e322cc40d845ea3d71cb48f5873c8a4f149c36c486b844621aa937c329068949b6910926690d719942e086ed07d60c9c1c285db068a21ac44687f8a4d70a341ec921aa4d30104022831d052a0b2a92bc30f24ad499e193838506f549963f3880ca2fb45f435c5263844638ca930c2ed05ea0f4a92fc0f71225435e34487629dbb010402286a70caa0b2a76bc0430082011c76e85d51dad42b60228047215a436c2ea90d6a4bb1a1c307512da25a42f42ea9124a4b7169c9045259a2f2205292bc28b05c94956446886aa4a719ec2fd4787912e1e1c03a486990d2227c457525185de095a927c8430f5b22943d64891915a224435c5241841649043d847a5914e1e92926c4af0ab91e7e3f888610f3d27ae28f84c513d5492e06a8116a3231cdc8c847918292048a0b5c16b0f2149261be924791761ffe44f87fe97570fb41f88baa9127227c44986b88feb22b43fa4847912e211a922c7c30f2f22943cb5243908e490644b87c6a46b490491a8d70a48316242c98d3ea47f1c1c33d85450a861614246875523ae17ea420c70d0a4221042fd523d914e1e42698c5890b1a34c291dc55d0f1301d43c48848a473014c18547cf912e1f3a524ca451492020a91bd15d08bd05ee0aa808282f305ec0148178a46b163469b5233863a48c63458308a45f0ed4915856a8a2709a4112450b8a161b04289522d88ea11b428451e58e6e1a448f2522b9022207442b52298e6e1c4c3468762a44f1ccc21591f4a3771cd48dd483f913e20fa912c8651071488e40e8810a4432004438c88d10e146fe399842b237d487e18782e6916b22d4403874f8e5e1d3c35983b0a43b45e4454521b8e66104c8df52198e721d0c36183caa387170c8e14fb5830e065c7da521787e648561878462a427082c0b392118f861ee645287b8a41f1e2403a480590c22012291c4d70a4548062af9200a41b1ce421c8766a417181c31747818f021f72443c8870c8d48263448760a40f1a2c18252058e2a1d82455c72d0e121d423bdc77b1155480e14e865ea403136c2a151ff8d861b5c28651fd8e720a7421c869107961b2c3b4484f916e213a3a9c72f0ea547ee3408752a3f31a243b351f7915622b440b51f58e161d428f9c0e902ed47c6074812aa3df137426f8034989f1ce421d87689577080c8074547989e2aec63445418a8e1b242a051ed8d061cbc38584310e9d47ae3f491e98e5e1c1c33d874e8bff170c2ff51e78ed61d8a8f2c4390ec5478e13d82750bdd22063c088810c8d215632388a9116e22023bec77d10a92aee2ba8abaa3c322b442851df806205da8eec09f08ee03c401a51db880619dc16451d98de6157c28651d790de22ea8eac5cd0b9e00d28e9c7090b261d328e8c17102e600d28e7c72f0e9d47362e486f10ce617ba8e5c29d06111fa68dc88b48eff1dfc3f451c18e5e0a2c8e051c988aa0dea8e3c7e510df227c43751c5851e0b928e1c4950bfd2106438888d10814706211830f0eaa46dc17251bf86560ec28dec2d709951d36397874ca3771bcc3a051b9916e22a23f3c88d0fcd46de3f3888d117946d602080e502091e264458788a36711b425042f380ae180c179825686db011413a821304790d8e1b186c306d946c602b827705de0952056c041057e02b20b6c7a502d7229c3e240e782da00340b540e581ce039436c51af86660f2a8d6d1ad20fa09cc84351ad84de09c484951ab8086053404151a98c0e465a304c5cb0c12197a8d3c213047546962e485cd090d468e13b827505914686239849ea33f1ce414c865ea32f015c8cb519d80ae09e4041519b81c604128ccc0e3029a04128cbc2590066128a8cac151041d464e02c8082a3231ce422142c1858246328c7c0e306b204128c6c0410159220e32385fd110622b443647cd914e1f328c4c0572311462e13a8057042609628c4c259003a020a8c3c05704ee096a415c8a51055461639a86730de21d0a8c1c72f0e1610cc3aa518191521e04403888f0762190435c517f8c6618dc35c83b122fb224c44f880aa2f703840855179916e201a8b4c5c10dda19948b45177870a11828bac33306d545ce0fd82f503f117b62e485ec90371dfc40d517182ca0ee20e8c11303a145be374866907f21cf28b3c3b30d5a459a8b6c8b9101322b4404516b86520ec23a4c7350e9145a611185dca2cf0ed431b873c874b1cbc341828b0e9e191c45c88ad11050e8e1d280810745459636e86670e79458e37183970e49458639881650769457e18786830846117c3a7915d902a456e45b88b4a2b31bcc3a451578efa22fa8aac473094d) (ReplayFast.packedGroup 6 0x4d2e089871126894d2633b84030e854d1e0748124a68b0e149a1c32706f90b9e210828b05cd227e0b2841707ba227a9a0c28f11594cfe10f8348a67b1bec36c533b886621ea99cc32711254cde32283b8a66b0f8c44653338d061d4a998c6f50e854cbe14a82cca65b088c1a2532b8d2210e43b4517787de45da994c7050dba4c9e1c78724a64b200c35c52518df24942991c65707a14bf63b287670d964bf2990c5cb0e2e1b6298fc6f90bd9460e3409182a63b050c091531b86660f4298cc2370bdd4c5e12482e4a62b1c5c30753138e1e4c461249287244348841bd530f86660f32986c2a3079d4c2e431872485cf02d434282e6a6131974166530782261c44291530586560eca981c14902514c063fd86b8a5ff09e412d52fd8caa0f2a97dc50d0a164be637b8486a5ef19142b552f5861e117a979c55f25e3136c28652ef82a20ea2976c15b07654bae1998366a5d30ef40bc52e7828a048a972c2370cea17d2971c3d925c30a341da52df90c6202a96ec3330db14b6e14e8446a5b3026405f52d7853246ba96ac2a125a70a8c8f752d181264632963c6ff258d4b3e11582c8a59b11c424252cb8e261a343b052c98cd20fcc39e52c7884a1d42962d1270a3a40ca961c0b51f2d4b063f4873ca57f11b424f52bd8e7a48741d952bb816a3e3a95cc4db0a114ade2438508a56b09ec12a52b389ee3fd2958c47f105201d2957c38306c948fe339923ea55b1dec44d52ab84fe0ea2954c0e9254f051c09152a38dbe18643915295853a0f2a930c097017d496e0728104a4a74a548845251846e0d92925c7ad0eed48fe37885eca45f025c06051f58d2248128f3c6910ecd470633991baa36b1bc43398740a31f3de40d98f58a2ff03a40915171851e0ee2290c83f0a4145ae23684a6a2cf1dcc3bb515f8e5e48fa45bc1ef02ed22b6399922e914f014c95148418b862102452c14b236918d631a917e913f1cb48b3489d8e5e457a44bc683238122563999170911f1ce4930488d8e6645aa445c04d249522262e19252910f1cdc92d488580ae4942289c03d0a2521fe39b91e690f71cbc8fa4879829a463a1dac733076917662e085d881f300ec07c45fb8b8617ea113c03d044d08a601e8228844b00f4112447f807e11fa240c03f090102a601c80a8815700e40554119809a046208bc04d022d046e026811a822b013408a40fd807603f205bc04b016d02e602580b88177012c05d424d809e0932127c04f049d092e027824a81ff00ec07f40fb807603ea24cc0510931125e02884968937014424d47518e5e1d422fec5c30bf91f7e45687de8f1b22dc3c6483d916e20f200bc88b002d209644588248fa3222c3e8479591161e52432c88b10f51fbe44587ee8f3b222c3ce4831911620c2417c89710f1208e44b88228fb3225c3ec47b1912e1ec240ec897105d200e40e88028ff720743fd47c190ca1f0243ec88d110d218e44f889c8fef227c3fb48139026218a42cc81310b120a6409882890c3204c43f484d9026213241ac8131069216e430887c8fe321843f847db90c21f6a3e9c8610fa51dd645387749043229c41047bb914e1eea26cc8a509b11dce45287729077229442d47d7914a1f5a35cc8950d711e3644786b88c8f2224323478b910a191a26cc83b09b101d63c680748f0b1e2c03a47838f0a01d23bbc78300e9005e3bb80168ef31de400b47758eea005a408c811103a23043aa52a59172214645688510ad547ee39791fa87631ccc1d843b98e660ee21d9c73307650ede39983b6a2cb1cb48b247558e5e1d522b5c7310ad5176e2e085da8bbb17042ee529f80b24a7a3c8c0550f21435e39b90d6a4bb172c92e5233852a48ca8fcc73723f1482639b9208a41b1a4490652058e6e4812179c27705e5456639a9158a3c717248f151b380b246ca8edc29923b547c602a91f0a3a71a048e951af8e7246ba8d0c0592341469e13a91a6a333010c8cc51a984f646a28cdc04323350b0604882c084ab015c12a425780ae095a12cc05704b1097602b825c894f016425344a180b2128224fc059093d129602c84a4a2ab01648aa47658e6e1d923b1c7370ec51d9e39b87668ec31cdc3b047698e6e1da212dc05704b508ee022823a87a71ce41e947458e6a1d12057c041015d08762e7821c88f3173423c410b8086042a083c043020d041602181048187014c06146158b9618528bdc04322f5049602a8124824f0154093412b80aa04aa094c0550251031602980c4817f014c05f40c180a60302058c04101610426021810882470154091410d808604322f7c5c90bdd17ce2e485f28c27172c30946118b961842307c5cb0c1d18362e5860c8473011411c4241808a090211ec045047908fe022823e890f011c2434485808e1212244c0470911122e023848a87971ce41e543cd8e720f321e7c739079d0f4639c83d0a2df1cb48b745f18b9217c22fac5c90be91d1e39a87468e871cd43a147418e6a1d0294ec05325394a663969298a4d319c493451a5808e46923b9c773002d4a8e05f80992543026c32f44a38946173423a86d88caf196415182a10db2138627084e30069028632c8657014247528abd0a1222e116c87e4839806200a425d44cb8e5e1a04265875522ae20e294fc47309414a7604d80c0a537014c02b8306855f199411182aea5331cc43978d90a52f)) (q (ReplayFast.packedGroup 6 0x3e3aa2bc4f70a2a002402d805f067e03f4905c7ab109a155a1b0c0511f3627f42978f9d1192013c7bf917b06c20d7437c8f7b1f1e51547cc8a3d1f4209ec9054a3d8e3e175451e545588da12229a7c00b00b6017c503c55709022096412884893fb4d3c7ce80511f36013c7bf91a91f4227f40938143028e3d147c7871f09ea281a4fec8c9006203847a285eb0df212247cc84f7140e27f438f85d51f1e0d6c7bd45eb9192013c7bf93fd1f1e1c7c503898f09ee0d047cc8f7b0bd612229a7c1490ac926261a085d5131123260278f7f00a23e6c6e58dc7119205242978a1f824e00c4076860b094d03ae0a281dd0252048c07594529193287c7bc81451f3a013c7bf80511f3601546e58dc728aa181c3058fa101da048c0ee8f97269e4bbc7c7871f1192020aa2ac0511f36372c6e39455006203aca2984a6a8ab05140278f7f00a23e6c6e58dc7024e048ca2981dd04363e5c12c934f84ee09e47c2844f1f1d287e0278f7f00a23e6c6e58dc7271a514c50f860b01da4d3c36c54538a6a14f436c538d809e3dfca29821b28aa4e347c7545588b611447c291b11f2d514e13b82791f0a116c7c7516b8f8a1e9407c4a1f9f3a013c7bf80511f3645ac7cc918b23523dec2f98fa10baa27f450f854d1479465e0409196a8a309e412c544f81c2050c093544d8286051c7a283411f1d512e1098238a89308f41b682810c1d511e19c82a10795511630a92b50c19510e0a7919aa8833cac85f82a921f150fe34e86950cbd50f60ac943b89ae15aa985d30b117550e60a883aaa81b503444c54378cde4f7e20093dea67b172c38b933ca86b19bca19c40126614cf626d933ca60322643924aa9a5821d32550c22326012a6e39f8aa9154215cc54d5431805e0952a0ec1470251506e9568724a4e71c2493952b38ef61cf2553c091079d2a8e8a792b322a52a7e0b29006953b488c46091ce95331dac3a14a95883e473a53dc27d06451fae13880cf01520c6491e87ea94cb1fd444d473f8ee21cfc3fcc66f0e8d1cfea168aa70e7e2a7c1ea86f115461bd454a86f3153a1aec1cb8a651532100c5518a7b04461994a0d941d068a1fe43fd925511461774279872494cb2a7c1949431101622ec5328aab083250968e7863d0761299690490d70b4a1044550942514c950c61948733072e2a7c2e0941b285f1fdc4318893068e13b4392526f872e49baa16c77128550ebe32083af112150ae3378740954b1a249024a9f8e022a9438186ff153e2aac2d092caa8534dfc8e75301a75a0c9c9805427864e1e32a0ec327152d506ea13941b155219cc3b891bb283a2a72a13caa30dbe2a9aa12c16526a5210624a8840a8471dac3a05421871e104c9359259a4b2117aa0fc28d076150763708aa6a8371b745535419883e2a5a969c6d728064b4c1e841d188660742957c8bd1176495443185db0e46087c95754178d960d92a0ac33322ea0d940a68106a8271b2c1e85411846e19d4164540fa2b6473aa06d15b0e990f8e37483e30e794c6633a931897eb10ac5fa411d805e00a408e9388a8170d0411240ed81da03ac36c5409811e02ba3d0c497106a1e82a03c4f7280b035407e540386720a841e854018296041a9ffc6750bdd001e00380aaa7fb051c13c83a6a7f700bc015817ca7f3035c0c080faa7ef1be42fa53f5906a1eda820c051009a41029f9c68d0ed11fc63c287f106314fc62118415083632029eed3dd0f954fbe28d8b84a7db1aec364850ca7d71a4421e87668f1f159c3c753e990521eaa9f3d17927cb205423053e381d21e429f0c67727bf1bd43a445018276035428e811889f713ec28086d88bbf177c24353dd8fae09329edc5e7091103be07786d8a7b3035407d53d781f64d9c44553d5842e08f29e9c35302094f462f2823ca79f09d412a53cd8a06041a9e5c0f9001a02a29e4c52f024d4f1e0718106a78b14e424f53c3812202ba9e0c09d02ed1ea63e987a8a77f0dcc108824ea77b03e49b38116a77703640b481170f621ef23c7c089015205a43dc878ea773023c060474fa2b645e43a753b7902e2054404915b0e9d203639986af10fa203445e874e8d5f1abc35a93b5a39e4ece8b683b0a76309f411e53af84fe08ea9d6c327070a0d129d5c04701054ea62f3848aa74f1bac37686df18bd4e9626b84d11ab14e8e1ed8abea74318c48e7539f8f1a2262434c8690bb11ace35983b0a73b036408a539b86ae0eaa9ccc08b01714e5e341828f100d3aae0a6836a9c933aac72485f91d614e5627a80faa7271f4c3c253918f0a216c312538f89ae13446ad45fb8e021b7439188a1113621c43bd85fb0c621cf29c6c14707514e2e9c58c770dde359a9c5c6e10dc631829c4c4e10a854e1e38391e923ae22229c2c6cb0dae150a9c1c0f300694e0638391e925464dfe43188baa6fb0844112537b857608ea9bccdd7068638e29bbc3d707d60fb4540537587e60f741f78ba4a6e70fb4230537186664dae1e892db07994d2614c936b26914dbe0a7810ca6db0a641e7536b8d860f429b4c14502514d9e3d287aea6cb02440bb5363812e05da9b0c6830ea94d7e0de8f70a6bb03dc1a3534b883a4d2a9adc3d3067604aa136c26d241d4d6621c829d23ca1b2c1e95357879a0f3c36586550ec54d563ca87a6a6a70ca41eb83b2a6a30a741e9534f88ea13929a6c6ff0ea1) (ReplayFast.packedGroup 6 0x12262e685c90911074699d81d10f8222faa85c0912319542636e8aa8aa0f456c8e9550582d21ee43d153d9825e4f62a81d20f0ab721242ad55018cda17baa7fc567162503be07880ee8157021c06380aa856f0adc32f54fd8102083aa7dc0c929c105ae0b580aaa9f3061c10554f783e64ee2a7ac71f0ab953b6a7680f8a9e71ebc3d29394906b20d403a54f1a41e1f2410542d182aa1e22163c2c70c9e0b42a77c5150ac9180e301868b04ad53b619f83a2a9d7179c31754e98cda17b2412c8250aad52f624c94bd0901539e3038258a2d745ac10554e582aa1592a71c46d0909538609881a92482045aa6fc28701054d1e0e99346a9bb03a409354dba77210dca3554d98502464a19ed23d104213040cd847f002202aa10bc21706790d6e072810686970d6c1a586d8a99f07a4a6753cba47a4f2aa6bc4c101555356237848686bb0034055410982120d341ae86d8a7f304dc9fc54d381e205f2a68c3572331025604980950cbd533e29594c0a99b179c24354cb85c602daa25c275289553260de82db016d531e8c6802d0909520e01d9482a98b07ac93053cd81c64f32a61c6f30e8953060a4934694df29bc539858d14f152fe0208082a97b208441654bb87ae105444654b98dba1cf2a5ac70b083e0e1491b91cea7c310149f0528fa51e52d4a5c857d0af22bb2a5cd4b5296f2c1c2bf8cfca96b15dca59c56f0ae62ba2a58c1e9268d52be28e8116a95b02548c654ab832e13d4921c20b2486155a2f2c5e506d952a610887db0fa60894187824aa94f00f409a804d096609b2a52c13101b206a49208114a947035c0c694a1827613d4905d20b01f5527e01680c2a93b09841088228a9370a1c13f85eea7af04bc06a81c1031a4f5a176c09905da030aa4cc19702db082c0b680faa92f00ac0615495807e12bc9075493811602daa48c6f50de208f2a47c0af059d523628e8df2a91710dc0bb5489812e4752a43c659059e4ec41665485825e035408a5483a41e1e9c07d54819cd606646d3547f808a0104167547d811202a272cce591cd6116472a4e5988ae116c72c53b18b92173c9d8547b8286038408354799c32387c22a8e14a8ef172c2e482870c5d3aae1d18eab075151d69bf91e8a7971e949e55473829a0ea2a38c021015d51be1ac89f0a8db0a0c1d4546b811e030aa34ce250302382aa26c0cd01125132a33c6bf0e8151962de8740a8c7052c08654619a06340430c8cfea8bf04d428d924f822e493c2ab545d81c6042aa2dc7710e814ff63b893fca8b3031c90754578306515a2f5c1430bd5515e066808903525136054816b82d6082a4f8c5c90b9e27c29fec6bf0cee1d029e4d1790fe537ee01480ae9b9b38046fd83411b994e360988116a69f1b4c35f8508a63302bc0148104a4db1b1c36985cb0b9a12842a252478b96173c12c51978b92173c140823c9d6b3aa427b8eb49f3b1c3c20d9287049249b27bdc8d711b2020a7a2c8d311aa020a715c321050e1a9a6e5c3731bbd297e6348385196115660218558949b05340864a3d917220241d94a2d9cf2116c72f4a1f9c5e175473845e3830e178a4fec7d70eed27c613f823c931f38ac73e845b1cc5262618e86a68f130a1c1d045e39c1e065c0cd8dd71b5a1566071809123a913ee3b5920886c31bc43a4421b8df24c6202ec04d00ba3d62075c7890aad017e418884880bb371c6e5804f1efe01447cd821b0c160d84076805d138a3e7202ec4fb0ba203ac0278f7f27fa3e3c6e38dcb00a23e6c10d860b06c203b43038fa10bee017c02e871f0c46219442485590bc6049a27dc0eb009e3dfc9fe8f8f1b8e372c0288f9b0436182c1b080ed0c0e3e841b68f7b09f63e7438f898f289a0d040828f4489f7013c7bf8dc71b9601447cd821b0c160d8407689c486c301447cd804f1efe086c3038fa10c1603ac1b08dcb1b8e1b0c37b93fd06da3e3c7bd89f11f3a13ec2828f9913123d12464c6750bd9086e0278f7f00a23e6c6e58dc711920964017821b13fa514c8cb812693fb01447cd804f1efe232412c802f138a3e748c58f7b01d60d8437b93fd1f1e27c43178fa093e31bdc51e871f1f32263c28383411e8927160a493c89193013c7bf918b1ef601447cd808111923e7429784a70062049a464c04f1efe09e47c7827b1f420204075871f131e0d047a285eb81c20412075c361009e3dfc0288f9b021e372c6e386fb0bd614e429794531f3a0c9410d833301d6096412e827b04f247d47d08f8f0e3e26a44e28a5f149a1c2c2158381248e47a2075c0511f3617ac0278f7f0a5e3e7429c8f9f0c0e4b2c7d080eb04f23e3c38f89f114be163451640eb80a23e6c0278f7f0c0e3e842f58539259623246e38dcb06c21beca29852f1f3a4e341d48f791f1e03ac38f8f971352107c52f48c99b8e372c0288f9b06c21bec2f59453028a4e347bc45eb809e3dfc0288f9b119217ac0a38149232e3e3c7ce86070e3e3e82464c361067e139c004805b0bd6040c2f18f45108a1e9407e45eb86c21bec0278f7f00a23e6c6e58dc7143d178e1b084e700b6017c0a4855d1f3915661b084e700a23e6c02d805f0a2a14bc2ac8f9c86c323240288f9b13fa14bc7ce83611e8a4d3c7cc846d28aa1be42f185eb1f414d3e1b08f4500a23e6c4fe852f1f3a14540278f7f09ee515c4c1934f0ba20db47bd834127fa))) (q (q (ReplayFast.packedGroup 6 0xf6c370838f0e0a0cac209845f1032205c3ff886310120df4392958324364c142aa82910526056c0af83af022e135400b87b2abc70f5c1cb84132b46117aaf0c2090fe1055e2b08156abbf19141da55838dc2560aae7c6e12b9d5776048817cabb7115422d909eabb303bc0be55d78fc20ac292cc3d924b20f7aaeac63f11254e8e1eb93a2971f058c5c755d38c2e54faae8d45d28f607ea8e3c4d319c517f617291c70bf9573e2e187012aed57363e98778852f0cd414b55cb8d1a1c4c30755c98e66214c42b8893244619041dc55a38e0a0f5c19483970e66206440b942f1012190490d542f8dc250baad0c3db1641555ead095a2852f0a5caab55bb8c9a1974167558b852a172433a92e52b1656eaae3c4b91159571610193e72609570e0228041058d57060ad8165164156fe24293f6ab7b0f6c1ec8a90ab77121497255b981de05faadbc5c115414ce63829338ab6b06e484655b38e2e4972ad8c4210406118aad7c0a70cd60ac2ad6c081064556ae335887cab530a0c191557f8ede1dc4abf55a79ede40340e5909cab4b11bc25d55a189ea13e48914f919f2240dc0dc8f4e9f2306d40d88f90aa835504ad055a39fae13cc7ec55a1a122402c0e58f6caa83550481881b91e99567e82390910382402aacecfa51f8a072c79f559b9e0a3afc0e58ee2ab3305349e3559785320ccc1ff83d0a5af0ffc96b55959b1a0e3c6595593897215aaac8c1b91e9555d6aba8c75070a32faabac38f2ae93fa61f88bdc972b13e47f44b57972a2d5c1248b44a6a310e49a8558f812a02baac6d10d21d61164846548fa91e0244167558b88de197a3e0c7c107a15616ac283f107da2eb2117c22f0069477e01691deab1311bc2425587886e55a2ac2cabf07d62a4a808c3971b1d3b56808819703363b52ac1c7030a9a1c92ac0cabf0ae231b26b9c5711ae535f66be8c77070a3302abfd57f1669127602c849d006955fe2b88d90aaf755ec2278451210555f62bd85711a3555ee8778453211d35f61cb838f188135e602a805303fd139623b84e49a93363c6a485871af935166c58d790b0e3512abcc339266a0f4aabbc73109a62242abac397187d55ce1d48368aae31bfc3848d4e915710942cb88aaaadf0a7421b83d2aadb0cccab680e322ea4ebc1b3556d8666505411d808104fe041c1b3556b851e0cac124880186f60b943f38800a82f1aeca0b52cf852e4b3aab4c29d235d04960708124aacf5074094814306cd55962d091f4aac71c2c8ad9179239e18f490d55618cc21b942ed555f8cca0c3c158818308c55576460881b11761ffc1c6846102620df29d0c6ff0dba205c40a877b22b64e8439e553f8e0a54faaadc04500fe010c03e83a906c555667558364aaaf08ac10e4a038b96280c8ea55558ce2554e14c82c8a7934cd4a01526f87ae088c1ef93c924dd55461f5830f05160abaaa7c3ed07d62a12aa6c3dd051e4a1490e921aaa971864943554987ba1cf4454917908321c2c90d863d2581507e14a86710cbd4cd6015802f02ed2a9e05383f71e1d024e8c68093154d486633b829924314b0696091ce87c70f8c90e9334a5db0ca41f092ec87bf0ca41ef941eaa8f0e243828722aa670f6ca9953238e724c8a8afc5c322bd549e09b9526aa7b136c97d4825895e2092a89c1b72a2552a613594a882db04dc0b654ab827e52aa084c14d0211526609b94988caf1ce432b44a380b2128a54ec70b153954261eb953ca9f70364a7d54e181b25382a64c6ff2a110cf6066833ca89b022ca64531d8306513208ec07d0239190e070931c875f190c1d746af8c721abaaa1c32b2a8511fe259847eaa5304e4a9452dd80aa4b72301c27b0c0552be09a94aea8af04c4a2b4e2b8ce238aaa03c135280d502e135940aa5471c04951552f829254baa75c28129d54f4614093d0a79b053c9e654e784f6539a9bec26126f9521e3259486a693100c9a4537b84fa4dea8c1c5992305222e097888a91131c1c44448878e2a221a442c277110921fe344887e90f3010c43c550f8ee2543a047c08f231955160a593c680bb012c02e53f38e264fca972c6f925c9469e02291a6953b10ac54e91beaa870a3421583b0aa8306c40da8f8caa2f0cdca8b553f871e1c8a937c6e324dd482e09d920aaa7b105492c94baa65f0c74997553b84061182a9cc405266154dea71860caa6b065c23055338832058c54e83b4886b18c431b93b485d302d434284350b321d5445e87e7106e0ba432284cc82f70a0c0bd468f8d1e1842a98c487005a4632a97c531024d54b644887fd06f517ce37b85f2a8430f5ca10405f80be155a309c7170c254c7e02681350f0d08e611c931f047554ae14f8301254153d60f6922ea72b035c09d818d272911fe0a094f4801700fc4118787001611faa94c34101fd549e27c9498aa4b116c81555238356524aa90c6490caa0b22a8fc2850105027604f809d0cbd547637b9500aa37027c25d55198c0212828f1d1e304b1545e19a80348bd317a424353cf84264f3aa10c32929764f241a352dd828a020a412c82508fd34e639c92dc96eb0f64a1045958b2a2e245ba8587171d16562ca8d390b1e35ca2cac5950b163502a8ac14b041d544e064879b084602eaa88c50b0a121bec8cd550f8cde46eaa86c7970f5a02e4006811486c319cc1b047c18c9e1d220e8c59703a1) (ReplayFast.packedGroup 6 0x4c144bf8405150a058c5e4497f88561c142ee842f0dc619e449f8681239e230440d86df07aa0cacb1f87ff276a1cd41d1898312fe2fb44c88c5b071e117c230955d0ee24ff4a0f831d06f60344b2e929f04c61fc462e8491224d24fe5e1840518a119e61ea85dd085e1b7c5ba830d051a2a74340867b0cf2543c49f8d270c4e349249fc66f09b31dc435340058aae03ac421800509b110bea87842e92774e3406895fc90971f6c3e9824d2546089a217c42f0cde212c37a945a90970f5442582a50bba2642425c3d508560cac382963f10c61ffc9da85dd10961014542893b127e0e3cab193272a7e0df41bd88150966099c09a845f2bc21182425c66f0bba0f541d18ba70ee24a22217c3d50e0a10ac19586b92c7e218c3ff87f7276a17741c49547068e0d14392837d06f6099c06a812f0966145c10885572416212c42187db0f5a093408b867b085d26466289697174d17761ea842b0e0a0cac1d686e12d320e3cab186b92c7e59d4433881511321ffc230845f264e54fc1be813101a2154c2758617081a10d61958705085658fc3ff837d009a0dec1318435276a5a4415287f1007a26442ee821b147d5a66b4c840507aa19bc370842b0e0a0cac3b8838f2ac61ae49da88151132134c22f953f061a185c35386790d162a741468b9ead330e8c33786e107aa1dc4b4c928988561d2c1d6838f2ac6448444c84412a7e1a2c18e9288ad330eb42035697851a1a0454e569588564c14aa1816317b95a4e340858d0ea959965599665156d5a463829646ad1f1a042c98754ad0f1a0cb435647865610acb23568d9fca3f1c0c281991f724f0c76f568b852a0c1ab44c64d0ca61a9a15ec5650b7d0ad615a82bd0cbd5a1e3408c148c231a1c308541185120c34a0855378e2e54dab42c42b2ce60f7c55e534387124d0a37cc299064508be33686f9045d448e2a69122ad0719c4353565d8d0e5972214c58b08515a063298306acff1fdc1a2567d893a1852b3dc1ed26c559e614191aaacef0ccc1b580e3282959d61c4842b06561bfc399963f0d5e57bab39c3e52a8559c61468a9caa4309fca908e2aacdf092440587ff06f55996215832b0b1a5992197c66f0de20cbab36c0ed025559aea0482caa603509c9805669828e049ab2ec66d2cb9596e147965aaccf39eca135433880246bc3279432ab571ccc14684b72b55599626986810eaa22e4b11966387aa1d1a44ac27b04b510a6214832b0e66134c0b296630ad6191431f917d1129598e214832b02ca5722b30c09d02f94ed62168683051e4ed2b2fc09d02e910be0ad842f147a473aaead5d50ad5597631386a6acb71a1425b88808a43148445d56598ce20b2aa12d15b22f25092b2bc671059922d61f3828d0cd222d2b2ac6bf0b92469c1b25653a27244fc38f9116a84719bca11564d8cd61064b2656518d0258dab21c3970dfe590ab26c28d2c99593eabd911a845f56fc117434f869e1b6298bc28b061e4c5ab26c681096e2032b25c6692a914bd68fb92f4824b050c092553786fa043c2a15025884659127c0d081204a06c47c042e7861e0b9a197c687065d17b638b932286631bd43a2432f8c4e54dc2f6422586620cbc3b987cb044959263378748aa5b0a0c977525d89a60e3c37f872f0dc255dca96889b04864974a9f46b98e5e1ae2b23c4352a9158be268962eab8b0f6c209815b2b8958beb1796238e662024b1156458d06473a9b9c39726e5590e1f5889cac83106437f872f072e0ca41eb86af285e58fe405963e8d731abc35c8893244658fe45d94248d5f1904357563d83fe07ecb1dc0970185480e3459202ac7344e489a84f71fc958de33483f32581507e345941eac6b09dc19156338a9a3f62b18c7370d22480aadcc09d2b7158be44d95828b4f169c3b2562da85e22ba92ec61724b958ae37a8740ac530e5ca105627a27a3e4c0e59038ac1b58341e956258786197ab11c6b51121313e38a85a7189d4bd61f992f4ac4312e40b284170b1e22b2b0fc15b20914b7e451881b08c1492e9258116875f4b7c1d755d9813a576296fd2df264d587699394271131586e21c9294a84f1c14a1356198e660cac382939f264d585e346860cab7f011c02285f4845f08bcadf47698d2210f43b453278e0a4c9ab0ac71f213d45ae0c0916aabaf19a4964830f0516575c458557f8ede5804abf52f588364bd2b09c68b088d58461f783f5157d56be145830f2b5d15562a9855529e14606068827129e118d61ee872d08260cac388863523021cf2b07c4b32a05583614c840e8d6b190435a83b0ac1705940ad8b22ac13106c4d8560787a60f3c199840eac0b03dc4cb5603866655bab00c56f0afa2c8aaffd21d259157f618c87ef0f650a4e2be83dd0dce57f41498637297157f62be83dd0dce0e3c382832b24360a4c40594b910c618d42748724abf70e141a355f980ae016430a55f78cba0b2a149c8b3103622a48bc88af10c61ffc1c7870506560ebc90d958308c21c941be82930aaa06a49dd55f5883a57b2af9c7150b424caaaf7c7052bdd57c606887f0abdf0c9ca1755ed87ea54ea4fec21304ad0cb61be837f065a013c4fe824cabd74914105416b811203340c1816aa2d7035c09b916aabcb058c1ed95e4abd3039408555e78fb61de2af2c3af1985206620a828f0769135693592df2a7d0ebe2099304802f)) (q (ReplayFast.packedGroup 6 0xe8c2308e7b2bde202c5918187260924ee33c83b3000a55fc5ba95e30c7119e600286af07b619e2368c28f076102ce2d085a501662c4a1d9c0052afe134c2b88413071e1b84382832b0e660584b1187fd102e226c1be846108be4c9c10080d10a965384ae483b3101616fc44985850c7e15aa33cd57f07ae0f6433c46af87b60f7459a46799526119c55f463997be119c63641618dc258ba06fcc1f16264fac059d5c5170100160b080df08561c1400291cf0d0202cc33787710e861bd41d1838f2c82445c1ed8ab285370c74183416181be02cc0b0838f0cde1dc43a186f507461abc88b4161aa1e037e14d80df08561c1400291cf0d0218e48f49227065634fc91a8d430e2e49720afc4b301d5037e14d800508561c148e786811a560a6c002842b0e0a0cac51f928907b61ffcb1f4005816610ac382832b117622e43ff88631012001406f838f24d60dec121816102be0d8433c415f91761ffc215832b0e0a0e3c1bd886302c21b84a9f82672b060df445c880924d6230440d95c507b64ed4982845f08c2057c49d46798dc254fc30b838f2b061c145458a870b821864ad995771639058600280b32c9222e4404926b01be001436d86f30dea19e40b08ba68cf322ec3ff842b06561c141c7837b06fa22e4404926b01be00141c088c11036218c3fb86db0de61bd4a9f9327174e12cc13381350cf1120e33787710e8d037e00280b30cee037c36d874881bf00149f08705071e037cb2080050cee02cc1d18771222e0f6cb3240df800a19dc06f87712a71037e45d8863264e54fc259832b0e0a10ac3ff838f06fa120c460881b11722024357930508c21ae406f81a90a2e3172357c3db07ae2ad20b0c8bb10c61ffc215870506560e240b0467987ae4d4c22f84610d720d1c06f80d129050d161eb83448907001433b80b322b110d633b9158800b001414dc3dd130500161958705085622ec3ff83811182206c45c880910c60e3c935837b05360014ade894d179a4ed422f955d08c21b8413180d12a7e4c9c25987f0800b0a6c24180050dbe1b846af40059176218c3ff842b06561c141c7837b04860a6c24186791182206c1ed846108be0344131837d1172202498280d92aba1abc300897f067e0e0445e92550e6654fc99388930c2e12cc28b800509d610d233cc38f164e2c3c36f92a32b0654fc5968b170c2e56ca241c29b071e25fc45d88630166086ca08861707b654fc3708b0e853722e4404926b053656f4b4a8a90853722ec3ff842b06561c141c7837b048622e440495430536180459386df090518061ed86788907218ca9f8617071e1c141958733164e170495188931a4e135c58b429b86561c1421588bb0ffe0e3c1be810f12fe218c059821b2822185c1ed87290a960a6c58b851d270e189c596429b922e4b94023821b0c2e120c33a82370b921bec26d953d24a2505c368951722be151414d8b2d0c020254167553da93646aca9e5543aa861b7c6c1838f12fe02ccad094119182206c45c8809085646fca08845eaa8722ec3ff842b06561c141c7837b048625fc273837d10c61ccca9f93270c2e12cc10d8d830b824a8c44980dd0a2e551caa18b16aa8f0e3c28a8d272a87571462e497f9182206c45c880911761ffc215870506565a141c7837d06f654dc9da930508be557423081a901a225faa9bc3db07ae2af20b0d54706fa0dec1338160a8b711b42434a0b9012478450548c98dee23229eec617131319c43458988a71b1a2c3535337874644aa927c1bd2775349ead98b2c98bb04d49274381809e01341c041619176218c39288b910121fdc1f092ed276a0d1435c834702c2145c3da888a94174cdc2b5484b8b82198c3998683051e21f23f7c6e32a8d19160d2819d1e051776431963e8bb75734113449380aa047c041448f8cc6176a233c6772a7110be14a82c885230e3c89041618422212a059c3d508560cac382963f0ffe260c2ee842f18ba4a2445c8809260a02ccae083d50856230440d832b0e0a58fc3ff93b5071e55741bd845f08c203443f740b387aa10bc2ee898308560cac382963f0ffe4a2445c8809237e0a44322863d05124c140ac88c1103622f441b8d27276a0eb4206816102c6056c0af8c27171a0e3caae837d06f6117c2308243061a098c104829708ce168c24780b31415119e100810f171a28bc5198a35146207e405980bd091e14544c8938d02021ebc01a84670ee9123e69f8a2f146648d46b884cd0926123c8b3528988561c1419591cf244e47a43408585246a0e3c6a184db0abe54da693c42f075a102a62ec3d508560cac382963f0ffe260c2ee842f051a550c54e92230cf61a044608d43244e161491a84db0abe1c5c2a1810f17db0e3c1be47ef8fde082a5e1c2950d160c74182463ba4462304407877d09ae16243aa863b0ad528fe58096931641283e38b91b294171a2c183499189b6157c2a085430d761c5c8d9850e9113157c2df45dd885e17741ea870506564ed44c18a0b141e10acb1f886f0ffe0e3cab1837d06f6205422f846104c604c4068899106321fc43f687d91a561a0454e8291049a124430d888893230f5421785dd13060a3454e86811a55260e38286dd2c8d25fea7c87ef84c61f243f78318927f08449ee82288cf3058c982442faa1e19e421786e30bba0f542158705127e1a048e788b91012) (ReplayFast.packedGroup 6 0xf7c8b68b74abff22ec81255df8832162438484d707b6058c2b5863b2bbd21562e0866110aa4a12afec5cb0b9218baaa4c6e52a914ece20c8807900e57f435693b2abfb473c3548806a5db105c97652658b82198c25b86468d671df445f88572446106435942e5884e49dc124926505c957d637a93cf04aa09e41b2540f850208ea056c0950159485e34192172b5e2054354940eabdf0d94af1c2791d55578637a836b06ce09fc97755d5a07206c47c955cf9f0e06c481551c3832e0d1a8b8c67d2385204634184230ea91ac635b86b1085a20448b855cd83f6025c0ff55c98d5e2b9c1fa8ceeab8b1bd4022804306d155ce37a807f008a010c03e957296bb2d7400b8b50a43b487436851318ede48227f0cfe109f244c2ae0cf8f206606c484a50d78ede435a901c3dd240556fe26b81650ad51da62d28768ab7b1adc2b555afa59247dc90b55a38d0e5112997c671265d5686399965aaa870e3caa1558ba206175485c55818aee2c42abcccef002e330aab1c2f12c6955760ea922eaa8f005c6425543814e3c8aa9ec005192154ee6498005199954e63408c92aa6b15bc2be8b12a8eb107ca3a953eaa43107cb285507871e2b1aa72cce1290700146594c99800a3262a26c005191d3286212841f14d10ba634395b30c1a090c1744c05800a2b4a37dc00519411bd637a86fb251d12361fa8ae885d31234174487b883e21ea166c17927860a641664bfd97fa10ac60246b38ea61d4431e86b2a3f71dbc2d2920888531c4421451bf8b1a47ea8bec72f065645f48df52f5a5ea4b22a0bc38f2be950461c793a108c10a4620f8290a77b541c44c53a5872e4e8e212915d26994d569aa93d882ff025c0bf5353872e117a674cf9f0362411266ec3970dc61c8a669c6ff0e992b8666e8ae126a633a2570d50f19ba334c2b88ae0a71b456c8124a958e162a529a9c57715c14c1604380b6a5030afca8551cd883a54ea8e3c41d169139fe0a5919a91470cec1e9486b88a644823fdcabf0ff631e42bb8c6c8ff713a4a878c608ce73bfc0d08fbc89d35604982928107aa1b841d1838f07020c9c339861710d6100c27492af275a2a4c10f8223239a2ca2274c3270dc20e3c38287f30ff6228c993957f1cfe39ec274878c90d70c9c370838f0e0a2b9c9ae87f32afe39fc73d91c70f1919ce37083d52a7e226c3fa93ad043e0e3c19392af07022b9c2018a9310d62ca433986f10bde189c59795cf16454c169828c790afa2afa982d305064e55fc37083a3071e1cc4269856f166a4abcb3387f2a60b58046c85281a50255fc1d1838f222e4c141f7931f87da2cd2982d2812c2231e2957c3ed26b94a261f58aa0a50355fc3fc50e986661ce414e958707a202740bb4a11888e46ba48cd67f115d1fb60538f1e875f07841834381871e104c00283ad25020e8c9d18a110816443422083810dc61b7463c4381800a1fb41c083af1b211fb6169838f08260014195870512322cd4944920322be489c18e87fd102e226c874837d06f61184a9f80d104c60c64259931f0fd92846a878a10a5032844002950f25024c1495780050d5e4a241c08d90a60b001498286dd2623203c59a5305800a1abc1d792899526489c59a5281800a2844a8786af260a4a246c886dd07030e3cae284130656005c382920322be1ff440b889b07020df41bd846108be54fc0988263041212cc9408002a60b0a9400286af071e104c19587051232247459a86dd2406457c3fe881711360df41bd846108be54fc098826301a2185c25987f10436553459452af8dba3642944c005075e1b74407c5751a3d0ebe1c795c508260cac00b87330e0a18040b1880b101e45e41d787ff10c61df440a838106fa0deca9f8461026212cc13382090006135c28d95d48007317400180ea942b0f6c1ec8a929423005c0028b11142235a49288c612716356c1ed838f08260cac300880b22f21fdc40a9535068d28461ed8005002e2854508838f08260cac38286dd22be480c3fe881711360df41bd846108be54fc0988263041212cc07592818a2e18d292ec1631ab5494637a942ca49f0354a41515f87ba457a913d5ff24d548668e6944b0c1d480e36e93271136457e404877b243618de31b873ca2b30c84a90493f84c224fa826c6d52ca93ace39c92029abf0fc4ad74d27854255e25e6c3dd2b792e9e065944c823b01e408e4b758e125a3a2d3c7150b4d2ace2019218954b1b7c9574a3fa09a3f140d08f0494370cacb379276942f1a2cac549838b4a4faa4bfc5a1240925365e08467189919063899616876f214c42b8893244619041db44d589aa15b42bd8ab689ab31342b88ab0876735c42b88b16852719ccadf41618c4e17c206fc08b249d02ce3b780b2802f037c1d9832b0e0a0e3c209816109aa0014abf80b3002e0a4c6b840df929a0f741ed84d5000a55fc0598017071e1b8427384d301be2c5a4a6c3dd09aa0014abf80b3002e0e3c37084e71ae24e9406fc54d2c3239eca728eb2816716845524017929a0ecc1958705071e104c0b084d50ed619bc34480b3154a4b2c58980df1436285c6b6801725024c424a6c4d50ed624ee33796628cf303549de44d589aa19e41d98413000a0a4c6c844d58cde19e41d980052afe1b8449d830d129a0c3c26a8c290c2e4e324a6c67907660014abf8413071e1ccc31c833f2b46)))) (q (q (q (ReplayFast.packedGroup 6 0x364c6cd86e525ea2f921c5c385044638ba052c5cb0b9e0b4c12e82471c7e0e1436a865912ee0f441ea85c9014a2cbc5948abf0cfe0ffc2008a93166a495c95687e2814b172c2e782d304ba25dc1238e3f014a565c6be40a58ad21b5432c897707a20ae42e585cf05a60974716803d048e38fc1c5838d070a0e3c1ea830d0b9212245238d9318e22f8c33f870f08020a2c92b8d970fca1f8c334886f0fbe4a1c2ff82b1095a02949c844898b96173c12e8323050a3934b5784892a1e5a846ce49778b96173c169825d048e25dc71f8e45088e0ef40eb8e4308ae384a4bbc2d3048e172c4bb824914aa5b5c2238b97165e39bc10183731c425ab46f4456985a6172c6cf8977049229542b496d7088e396c93082db1b7915a62e585c90492364c16982470cb21b541e883d307aa111c2b48e551bfe0dcc1c28de118e607741ff84011c2a2f946cd8b2f03065b022b4c6d50cb20f441ea83d30b9617241248d93048e0b7416d82d5061e2f949fe95971b3631cc39683851c0236dc0fb8e770ad2362a6cfc5cb0b9e0b4c12e8e451c7a111c9cd83d5077a172c2e782d304ba37f46cf82471c7e17241c7838508b60c3c70981e103c636d472582d705c22fa49fe959718e231e463685698ad221529cdc2471c7e115472153799cd638640ca94810ab2373a9a7cde706e6390a75dd6c91cbd3ad6abc8d689d5f1c3c33f84272ad536666cc8cc1049230ca6ecc5a30c85091e8d2824685370a6c75d4dd7896212cc75143a18b96173ca2842478742091c36986bf1bae55fc2848d629baf0e8412394770ca21b4c32586bf0d4e51b40a6850f1bb2358e2e485cb2d4a35821d0d47702aa1944325946d0b6e1a9a14dce510bf23aba123d4771d7616dc14d8246859f5b5cab7429ba8ee0a0c72f829b1d221164b5b8e28853751dc13c8e4d0506397c13f8e391d4e3ac432886590b960a6c9a796d91bae13dc5e796cf05525a7c60e429ba8ee3ac475d8ea70da61afc28483d528ee0a6cb6c8dd685374ff41c184f71d6a35a2123d4771d4e3ac42e585cf04b23934b6d9379054a0b3c14d83a107aa091c9cd8dd709ee284c0414247809e12bc01f9477070617242e5812d02a205340a38e291bae37cc27b8d611ac6328c6b496cf048e0de4af892708743172c2e7825928ee393414d8e91074205440a68e291bae065427b8b108537194432c85cb00a60a6c4bb43a18c961964a3f8082859f5b6ca3b86d30cb21b5432586bf0a1e05349cd83a11d220d64ae496d5059e15641e85379a8e64de2b6ad6d514c54de6a3b85cf0b9208ecb6d8eb11d763a9c1c186d30d7e375c28784f726f235a41ea8eb4adb751dc3b88eba94af335c65183811acd25de4da8a57049225da9bcce910daa1afc1b593791bae13dc63056d986ae293271dcebb1d52175471d56d782e205cc8ea56d587ea247ab69c307088d5b460f783d0ad9f358c1248ca2968f300420e8b46a3a3196436a85cf0b9a25d46008977082630248e883d2ad9b194432586a728ee263ab65c2852bf95aa62e485cb2d522f8ab64c5c90b9e5a6ab63c3972a114ab63bd92849c2317242e58be917c638445f24eb58b92172cabf8d611ac6359c708ce112509376675a8dd8985f199461a8c2f18660fcc95656c5a4d2254a956d4b91c234ab49514da39b4638541548e109bef37fc700845b1bed4c4698885772d8715cc57a56c18dca575ab5fc27b04ad5af63508e7cad7701fc19156b99caa38bc1548da69c6b20ac24b4dd39c6a39bc1a08dd29b7736cc6db84571b755ade328864b2d6b16f43534e739c7e17e473956b3808a09f404156b18b96173429784a6ad5f38b42ea8e46ad4f192c32886a70da617242e686bf2afe5a9ab56c145041d5aae30b864b0ca21a9c36985c90b96173435f85b72afe121c28496a4ad532fa430c8be4ad4f16dc95b8d60ad4b358c30c8d66a4e349c494256a39526088c5944beb9b2e088c5f556a18aee363a946c6d30d7e16ec714928d0bc55a7e6d6969d811e0c1a516ca2d1c515a566a88d2d0b0e356aa3cc6d50d7e0da42e485cb1d7638ec73e8dd906825a52050c0e10141396672c9478857317242e782b92d3709f411d548981d25222b4cc6191d755a5e193837aac0b581448d51d989b64762b4acc7718e21864639569196662ca430c8b2ead1f193c32a86a6ad0b16843b2567facfe414c0c78f08acff061c0cd8efaacdf59bc7e3819b1dbd59be0cb966eaceb168c2a050cda19a44241548f38acdf068478456678cd252e2b32c7df0fc5598e07b82231f955836b0683ccabf30fe41fe8f7aa71b4e3444c4cd38d02334a346c68d0e2657e2a6cc04529b1596e4e2852f2cab00c424f521f8516487ab28c70b24cf107c933521787e619a42119645061e0a2c90b88bd0fc2066c158454980aa01642a45277883e47a204ac0af016219c404a51c988b2114c89751c586e6093a436c6850656104c38882490e1a21b443a88090efe200c93b91c92389592633b8748a5c3079c9f143e587ca4b82b23c14729610f7e20c83de8f0352ec3c09550ac7f211c2ae42e58cfe0b92b1ac42d2c5f1a0c403561987464482957c6ef255d282e05f9261261918ee0d58f948773162426b863b14160ee445c863d0ea9564e26b9592a2e31fdcb1f470d8e1a45c2425c4b7109622f2b0bc7070ea9286e3878a1aac03) (ReplayFast.packedGroup 6 0xd7e6fa82cf0c850c6608080a1061a0ebc1ea80a5048e172418c835f155639bc22f8437077a205c700877b048e0ae4717957f0b921a8418e8e792d52358c516848922de2faa516c2b9048e1b542e485cb0d7e0da40818643041e378c70c81a9145a2e5c30c8b909557172405280a1075e040418c835f061a0f5412386d5070a0e3c53c82cf145a118c40b877b1b3a4a146ca4a2d9732080c59947cf8b96173c3cfc27704b10b3e16780570ca2196421b9239059d0d7e18683d5185630d43e792708633029418c8c09070230ca18cc0a102020ebc0bfc31d081904061d780a1048e194436986590daa173c2e68319253605fc53c87fb0f3e0d7c2218a2d060e07ac0f080bd03e2263c6fb803501e655fc205810119ae49745884a2d848e0e34b5b8a2c94ab023cb5c435f81420c643fd879f077a1964328929b0daa091c0bf8a79059e29541ea85c90b9e1afc24483ff155628b41c6940f060e0da40478abf071e2ccc5cc8be904060d7a55fc2472d723842555c0a102fe12241ff83190ff61e7c1de86590ca24a6c36a824714f20b3c52a83d504022aac38286dd071e4b7c3914aab848e1b542e485cf0d7e2ccc5cc8be91b1e0d7c0ae8369281e383a167c6d5059d29e6ae289968ff7185c3fd435f86be190c53c808f2a2a368a53cc6510cb2172c2e7830704b202041078df71bbe06f46d94a55875e4c446c84a478cb2194494d86d30daa172c2e785cd23160d7c1838305088602f40f881eb270525de1238d7d1cf21feeb5596a68ab3194432586a682ff172c2e786590ca20c644bb830704b2020405083af067e1fec2ac817f064e291c107870f070a19643288319060e090c1d780a107aa091c2e48db71c320dec0d587fd17364ab45c8497782fe25dc2e485cb070a2954b488247030e386252ac6172d6d291e2e58b2f172e05746c54977867e0ebc050840f067e091c1c286590c9639e48cb966a8ff705fc0ac833f075e028432c86d507a6102a0bfc33f0cb2194418c929b075e028412385cb02fe156418283091c0e462c11e8dd28ab310dc205417f867e196432883192536091c2e585cf02fe17ac2ac830704b202048cd83851c01156611e8e0705fe156211ec0430b9e173404b80e3006905fe19f8319075e02842e485cf0ff605fc040823d12ed1fee19f82470ca219642e58309060e462c3fd417f8cb2194418c929b0142091c50a85cb024605fc022918b23aa025c2ac417f9ba637341de817e942b00a40604977867e0ebc05082471ba61fee6e687e5877a102a3efd60b171e29e23cfc6510cb20c141c68e9c8633029418c83af0f3e1f3e1c78c328f3f2e8c2e48c2b0b9630ba2e9cba30b9230ac12385cf047e0e2c5f843198ba602942e585cf04ba028412382a507fe2aac5f883851cde395471f8447077a098c70087cf1bc6061c70c81e11b6e032c5d3879f06311f3e0ee85eb1c3206046e745d3814a0ebc61a85c91856198437280a107aa302419592bd1556058c61443af8ee20ebc2e980a08d5f110474f45d3848e0e3c2e986a30f9d174e2e48d950ca2192c35382b9234a38ea1d7c0a1075e100412386510b92192c73787710ba639e435382b9234a287c67383811b29174e3b88401071a110412386510cb2174c35183068ba70bd43e743af848e0ebc2e986af0ee21f3e32586bf28ca263a357c2472d7a4ff412396a91cf1174e2e493fd048e173c11f83af1c5e029424485d31cde02841c587cf0fbe0c3417a8db70d5e10dc92c8ce68fbf194432584d88f9f17242e793fd047e091c3288659071a1f3cb4e96b88f9f091cb5e46afa7fa091c2e4844317220ef4b518e01040606f470c96ad1bc5174e6158223174512263fd8c76875f0e142e9438d8b96173c13d82588143029412384891cd63a0c050838d0d7e4ff412386510cb21b5422184411afa0d9482696c9075e39621c6c489048e39ac1c68d7c8143091c73580a1070a091c1c68e6b0ba70e3c63b438d8daa19641e88e6b0d5e172c35f95c506ca0d9cb6b918b071902863ef85d31bce091c73586af0b92172c2e78443034e079c0ee81f11c0a396470f8dbb011622140648e43016e1e6c3e780a118e231e462393b10dca38cc913937c81431b542e485cf0d7e57141b2836726f602822e9c7df048e39ac32c86d50b92192c2e585cf0d7e0dcc7218259231609ec8d183651c663a445d68c7118f2311c2e992268fbf091c1c28e6a8d5f015402b934e891312242b4c56927fa56122b4d611263e31e22accdfd1bb60dcc70044898d7e091c36a83650b92173c244807b04764ff4b6a44898daa029432c848907a2156439d95c88ab31b5432c80a509120f442e586bf048e0d948c586510ad2302467793fd2d923964183830503c2110a244c4890ab215a650a93fd0d5d156612386d52b8a19642ac8c0907965b5c2234559848e1b54ae286bf06ce038c8ea80970b960d948c586510cb20c1c18596c927fa33bc59a84371736190ca8a820326f2372c7094489848e1b5435f83670ab20fd41f98aab265e2a4a1c6c643269d02962e585cf05a6097405284411c8a091c2448e6e814b091c32c86d50b9615a44bb83d1014a0924597838d057e565c63983851c02063c6d3438d92ee15a436a865907a20ae405282490b9617246c982d3048e2f941c58c7308020e34244c38f1b310e362e585c90492)) (q (ReplayFast.packedGroup 6 0x92e09a851d01d5091e1238cf70aee33d2123c5750afe34fa11fc145268d004e8d280130b6e3aa211ec56d0af22e32009c0131baa08f40718e0b047e061c1af423f9d461afc369850900263754a3d8ded048e08f40718e0b00521b1c11f8e250b663a942a194fe848f145428e82b8847f538406680af1b5508f635f86d30a12004c6ea947b047e37b475194011c4a0c64936824b1d42147411e8e0b01b2061c5898c5d0ada2baa11ecea30d7e1b4c28480131baa51ec6f6810724da092c750851d029a39c412394011c4a0c6411f8135009a08f41c68dc1160a23d4064848887431b1c369805500b215121c6c0131baa06740cd8e871b564a04a688e5d08b639c218cc0131baa06a40d88e0b047a3702160c19b0262082a11ec05304790ae6750824b8b9617342534013802639c415c8e5d08b60d7a123c27304de0e32009c2470572397418c8e25032e04dc1d787cd0f4a114c22c8e991d0e0ef4125950b05820a949fe8e3708160cfc289801301f1092e1d782b91cba0c6471284591d0e114c74c83bd01a2065c09b82470f4a48f432c864b1b560e8405493cb001a0cfc12582cb080d0bd617a94c489131554a8143af9c160ebc12387a50b724e5475143af9c16035c12387a51c4a51a409b94ec874317242e782a505524ebc71b42478742391c1d78ded025e174c01d804f0f5e091c3c180d50d8e1b5436685cb0d7e15a4751926d09463a8428094af06f2069c74c84891cba03442ac45699c8e0ebc6f6812f0ba600ec02787af048e1e0c2f185690b563a922f1c0d5025e222c08c83791d32122472e80d10b723892123c5cb0b9a51dc75384ad048d08fe36386d50d9a172c35f8ea3095649b411f43af9d52391c2f18e5d04c6013c01d869f1d4e0ebc3e7878301a21aba3e7c1370d5f16f471245e3828e51b22ecc42b15c1174e1318267071b39741c68ea68ad314542e585cd0a3e129c7504489834e12246e082f5298a382c0d48559a32a3892244c1b10396389475285b51d510ebe6eb84ad2d623a821c6c6a11d510e2e17a80c486bf389418cc5bd1d510ae63528ea8849751bc4f88dd5067e064c09b80f8848f1284750423f89463a82080c26506e6092a052c41f17e5028611f80a1071a1f3c4bb40a1814210443288659057204045a3830b063208fc05282470daa10740bf892f16920f4c1c294891bc60de471f43198ca2196402980570615040605080a5063208fc08082470826311c67783ef070a102c73543198572028420891d1047e040432c86d507960b3c934840e8573029420d80a0847f0294050841b047e028420891d1168d08fe05084110ca219642e5823f23160c1418e96c8847f091c05084110ca2196411f831d060a0e343fd835e847f091c36a86bf06d20d9408080a10822194432c823f00ae1f3c184823d07a6103211fc2470daa1afc1b483650202028420886510cb20c141858053075d05fe20e841316c1040608080a5014205fc1b7844f1ca21f3c731417f8202091c73e4101a7fa02940508411048e1b542e485cb020205fc11f95c508022b846738bbb0836302418c838b0572291a1c5c5cb07161f3c3508e791ce646cc50f438b8ca2196452a8308863304049fe817f047e1004052838f19d908fe9fe823f014a028420d85d2847f040405280a1048e1b5411f8a79188e0b3c8e3423f8b9e4ff42e4823f02020c6432c86d5014210441e980a5048e1074244838b12aa2ce44a996d68913172452282cf17210c6605282470b92339c1c58bba82ff02940508411048e196436a85c90b9e0f2c6738bbb083630240bf823f0716311a0bfc6510cb21b5435f904d06ca5b2418241018142104c052c3191986028420886510cb205fc3e7810118020c2c4da8247063a2ed4b6483f30912172465c82470daa1afc1b280a489135b2436a86bf145a1b541d7c23d111e103218cc17f06321a840bf93fd176a028420886510cb21f3c0808c0106162b540478daf014e323218cc31902fe4ff4b648bb50142104432886590f9e0404600830b136a172465c82470daa1afc71c822318820da456a808f047a36b40c78e0e8633172c65e85c9063232e20bfc5cb197a172465c80a1048e05fc18c835f9cf2113c72f417f814210443288659071a0c146008101936226d405084110cb21b549f8842107a65b5c5ac40a1875e091c050817f02020d7c4c785cb197a26bc4d985c919721b5435f8cc30ab219843728617071a3a7c73e8e51250a398c13788b1115e495443195610bb2087c6608d7d0e020e741cb872106d252a4257814b0f0a083c06581e11b8d04060bf80a10c961afc1ea87430202330a1d7c64b02fe519a1afc17f0142172c65e85c919721a8cb4c8cc082ff1a7c2e580a1197a172465c817f06331864660417f814226c44da85c919723a740bf8cc327fa2ed418c835f1c72088c620840115aa110c2f18e2903ae078c65a8e0f0ace3ada1afd3fd0b92173c15c823f0802291c2204319848e39e436a86bf1d2215a422a8ebb06c905fe05085c919721b94330817f07aa4a1445892550bb211ec56a89b50da61afc2be8ca3251a14220bfc0a11d2204061fa8ad4814b498c62040a181420c6405286ae814302841d780a502fe0402052c31902021f3c05082b9014a091c2448e7d28f239441c7804306e60d7c6194a2d86d2103a244d6cb0201) (ReplayFast.packedGroup 6 0x127427885f324d224da2f9c259000a59044cf44f1a4d224ca24ec3df074e0964aad8401080a127449b43df874e49a44a743a784b20e9c52c8377141a0a941ef89c72c8226f44c943df874e0f7c512899287bf0e9c52c8377141a0a9403e807f067e0fac1d5840f072e1b8412c872f0086011c734910f1faa26ac27b84f12c390e9e1d383df0d2e01fc03e85f3067e0eac1118377008601040228047072e42ec7e48f0d09f20684477469786ee18365028a2b0ae224322f9c5c106ee09642f98a05131a1bacaad840107aa270c1468a2b09a6269c385917c8be717ccaad897c8be709644be8401136e00144cd43df84a6276c1d3c3df074e094c03e807f075217cc51d89a50c1a0e3c51289870132251448280430082029c07b8ed08be717cc1d3857b121917ce1d3847d00fe01f41d4804724d217cc34b89348be70e9c23e807f00fa0ea42f98a250de215b44d146f18082011c00b954311c517ce23e807f00fa0ea402385f312f21a5e1c78771224917ce02280470446251c85d43a784a60ddc12c807d00820114023807f140a27ec4cf8005137628944c083a7071249a449e82231e1a130485d43df86ee283452c86e104b21bfc397807d00860104023807f13561d5c5128993074e1a5c1ef8f231da2369427884f726010f7e1bb8a0d14b21d5c512869700fe01f41d389930086011c260925f1fad0dde4a185f307be27c437b950f1482088c37a83771226029c03e8041008a01fc1d386971e190f7e37882590be61bd436d8377128619ac15293750e7a22a48bc8573137e0f7c4c246f18be61bd43618943054a543c207829d0036006494a948b07a117ce1bb86f10ae620f437886dd128617cc96446f1aa1e0ddc5188575122517ce2f98259107a1bfc0218047115e218c39087230a960e0c28786d72b8a1bc22f9c9b91286543c41e82590be6286451886dd259222a48ad91d313d917ce02380450c2e17cca878259107a1bfc1bb872f13aa162426b85731482170436f89ab000a107c4e38751144a22ec99c899293ab543c1bb8573144d26e602180471371250ea878377128649a42b9894e928749a44a1483d86ee28ac2ba890c86ef27841bb85f513b50dde36f85c104b21bfc50f854b0abe0ddc44c88a90e4a0e0c934950f127227948b7892312f90dde4e782590e5e456c41e89d5055e135c29187510f1a0ddc4cd4a25866655ca50fc043008e142a4f8c6f50de6264a24ec00512690c0620f82fb871e117a12cc259093a279c12c849d2d8a297403e807f13e229844d88301132e0e9c1c482fa93e3096424e8573146d17d602280470dee19b42fa42ab855642d24dec40d2ab526e626d85109353010c0238510934307140de9016933b3ddc0e08f489243251c4c68385134d1276490849d0d221d8402180470b6e142a4a3c38f072e25e2491c043008e1bd4ae286d70a21248602180470b56142a48ec3dd2a6d127602180470d761b242884429a0964d7c807425984b210a424e48dd8086011c465cfdd09f24492463c13d1fb122061cb955688530964214801b003205f2214c2590ede10a44dd899f00fa006cab28983024e27d44918113153e27e2214c8811386269cab28983144a24ac2148a590ade28aa214c253147628ac3758428910301f4ab285651306231c00b8880918f01f400d8127008601044cc89bd124215340898fab1dd2400c0c488e29103010c02089a10a9a41c47f98f37031223723abc9ab002e271a306c609002e182e4e08253138d18264d2825313550966304825926b21dac305425988720a74440876b04b1182e4638259a4d2096499591fd0d9655cc2074259853a10e444086910036006400e807f0eae182c185830904b2491c34d86a12c6218348d08c4f02ed231e21c829d24d2581a04cc40301312206348807d00fe48a43b391890c160c2a378c9a3130a0e2451546979356264c1c48a588c17006cb3d4609942613264d88a5d060213a224ec9b11426297400b89ca860329744d8957307020ccc4e542fb808201141298a451236088c0538f0c855f273c2c489d48527170444087dd055d094e378829281330a5433b947e811f013c80e8253013219b48d3901b011e3bac820869d0d2e516c8139043207e0aa42ea894684a719c404c408f813219c4025808f1ead02660258f57009e40748208df104a6030c016809901361824250425380963d5c027901d208201246f88def05f60bfc180952b2076197c06084b508e64a7c24f860b04a2094c9f9849d1196020c9c48153029e405c7d681971239127682084c9133a231c215849d136a26e2264c04b00a213243408837117a1d34669870b135126d60b8833b2add26cea4f84a0935f00e40259458931f070ca49435ba6de1bd41ad49778e6a1ce420544fd89fa141436c495595be255456d950f15ca15cc56b49558ada2b5a497c01308f61b4c35f8509251d223e15f840e8ff70f2c0be424f842201b403587db0fa6216c127949d0712188a2e6c5cb0b9a12823e7c0d7035605b23c1c1a7254d1abe0d3941c8cf30a1c9d5465980f657f22f1c1a90a01174e0d595eb2a4515a6758948d1d591566564800515b9144e5758d110aee34221d9d5350765140606c8c5c89470a1c8d5448991ca243c00288e0875f04bc33c438d83ba4a9a1afc12f249d0c662b3851f27750ae633086e523d5))) (q (q (ReplayFast.packedGroup 6 0x60c3838a590e6a094c3378a3b149619943c082230b961a1c14989c3216242cc25a83bb0cbd060e157815b2c8608bc81288bd0fc2554452c82531475056e157822f02b6060c337955b05660e9cae1947f061a0a644e1897b0dfe108c1cb90251182206c1af845e874f056c11782af0306556c337809907be24cc4a586df0dfe5aec1d342b382b60abcaad82b31266252c19486ff276a0f8446742b382b6570caad83f9061a0abc0ad955b124254220c1c94f14b2570c338830d28fe556c14c89932d8e271a0adc22f0566253c52c867107aa0abc1178041008a1bfc0ad89c705320ffc1658993084640941868397246d056e37f83d5055e1a0c117804300820114023842d051e4ed43a793b72c8a1ab41928329113222e44c9880925ca57141da8a4112260e0c0ad845f08c21c8c189818322d61baa159c2b307ce1dc41fb43fd80fe01f41d58043008e270c4bd888113750fde20183d5055e0fdc18683fd138625ec37f8397084648dcb2243fd855e1a0c1478a9d07f20ca49da86ff134d0fe6157828f0d060ff21fbc07f00fa0eac3378253055e1a0c020804505963b74144861707ee0fe41fec8d7131a1bfca99898487f30abc341842d0e9e219c9db8043008201140238329276a1aa437f890d14760fe41fe8fcb1dbe3fc42eb880d097a27821fec341091e27821fcd4211e4e064c23043f7855e08bc4e1860b12f61bfc36f8397271a1c8a1f3c94b055e0264b5d822f07be0acc49986ed0cde1bfc1d3c397204a22ec43187232546185c4a4868709b10ace1ea82af0d0610142008937051e2a7449a42af845e02644b782af2ab61014498822f013225bc15782b30802256c1d380990d02257a1f1c16312c90e9eb38895885671bd404c8043008a0f548ba895912b600144b542af845e02644b789570cde0abc469809907ee0acc49842af8132255c117896f00860e9ca8789610ee20abc7f243a78132255c117896f00fa01fc1d389311e8a0f8ca87896087c702641298967008601143b89662874f0264117896f08060f8c1d3896087c70264378896a874f08bc04c950f12dd0ace04c83d507c251fc14c895a855f03dc469422f855e199c276809907c608bc48c82b30ba217d43908a0512c224f41fc86ff0d064b04218899e856708bc1f182af01320acc4ab893112ce088c04c893112ae1cec020804511a6103c55342b387c608bc159894512660e9c94288a922b647b449a42b3845e13b4159872122de22a48ad91ed13490ace03e807f2bf20a2c34182af0e5e01f403f928510aa22c492a82b3014e12f48b48f7a85674a14454915b23da22c43f082af0516199c159822312f108be1f1809900ee17cc117883d126108be1f182af00ee17cc3338683045e25144e0828b07ce201a117c3e3055e01dc2f986670dca08bc49b83dd251508be37288b5045e0ff4471422f8dca22d494288a922b647b44cc407780ee006c00c801f0bea08ba2f9c2af013217cc19995c507061bd4021804522ea0f541578861128a241444e80a70d52575a430c4230d060cccae283830dea010c022917507aa1ce4157866709da1b9415c927125820c3c384893d12924cf44a043e3808601141f186f510c20ffc8ba486187c6011c97282af0cce026446e886112b6270434184230dca4b04385899890c3011c97282af0cce026493a886112ce55244ac48dd87aa556a1f1c2af0cce13b41f188dd1232251c1ee9396928f19c44a383d528fe0a641f7897a928f13b448c88dd0d060f8c157866725821bfc4a1c70b134d246637286e90e41237615780990be715cc4b243e3813249e2157c4ed01320abc46e85f312ba25f449c8423139a17d44ed8661013225743418041008a0f8c4db829905960fbc18694b5133523761578099008a011c2f993f712ba276c49c84230dca1984aad83d507fe4e5c4db4861851e58ba157c4ed055e27342fa86f50132010c022886122ea0ccc1ea95c5070625744ed830f084649c2430c9b70cd20f9c146963510c1201e216880690c302644ae483d92ce256c4ac86e52c950abe2768099055e25844c0868307f20c3ca5a899e855f25f41fc8669013227844ae8a1f0d06157c15794c88e4326042fa898682c319b40b046f18132256cb2089568dd7185c76b8ecc82c3011402381608d2f0924b28460d87de4b022f9c671127113b62b7857d11fd0fee47380f712f90f7e4a7825312890dde91b875286bf0fb44714259809a0d7a04cc25906ee026434b86dd07be0fec276899f000a26ec512898122de0fe41118389064e2462276c4ed013215bc4d144ed87be026403e807f09da57e42768a2501320f7c1fe869704b2001447144ed8d2e0e3c34b83fb0132096494288af10c61cbc37f83df0b8217cc36e872509d6224c19284ed2b8a15bc4c244ed80fa01fc1d444eb80fa010c023807f09da13ac1d48fd68be745bc1fc8389064e58b2278c9fb134a005c4e0449d8cda17c21fdc25901321a5c1ef86dd259222cc40d88af10c61ffc1f986690dfe0b4c01b83fb071e107ca9f9327060247ac23084b3027e09c418b8621065a2184026807487f7011402389a50cda17c49fb8617128e1c8a1efd26907be02642bc893887bf0ddc934893c874f0fec467409986ee18341d383df093a13c403f807d07560e5c2f98099074e0ddc49e83df0ee223722f9c377074e) (ReplayFast.packedGroup 6 0x11403b801f008e0064021893725ca270400e955b07aa4a14459881b115e218c3ff88a913861b942e088c50e5a00dcab98999064a1c141c78bed06f654fc993878d08be04d413184b30a2e13ac18980ea80ef007c00e801900fa011c03f83dd082a01dc972815b2ae60ea419286d1244622cc942892309e1056e03b804700324b9451d801d2a9a269a03bc01f003208bc4de4043803e010c20a804588362662021c041061e00741f9801f008627049388999071e270a021c04105160c3c00e83f30cd2010ca5c92851475010e00c88a9116645e440d83b108be0c941c195c48083011402380190cda4fda00fca250031007600c8a25045e271c00e8041008a007c1ea83d9058e253a00fc22f14b208bc4e389ab003e02644b7828f243645e440a842705f5007e11789c7013225bc4d5828f003a056c5308019061e253c03b95c314820f5490d8a5910160e3c36f83e6803b006400e822f2ab60ffc52c86f52ae61d5c36b89a91419007604c96ba803706dc0e49008803300644c6801b0d460074117801f0816570a00fc0190132255c00e897b082a08bc4c983dd0dba01f4021807f2d7624cc204830f2bae56bc1d38fce803b08bc00c89930dba00740b088af10c6007a0b0c019045e264c96489330ce20a64a3f83d5250a235c2be87208037056c00c89970d1208bc4c98041008a006c4c386e502c2226c3bd928525920f541ee8933290e56ec4bd8671233d058611780191326263400d89870dca007400fd53f12f1007600c898d0032185c00d898702b6265c04c801d00fe18641af898a803308bc0ad809900fa01fc1d5801912ea298452e839707de058430b801b14920f7c9428953115219c48bc94bb1396007c186960924e105860ad8a5d072e0e94522816104ae006a1d2c22f02b629841f786e9250a22bc431953f1361095e0ad8043008e01fc31785f5142655fc465401f80820114941401b808a011c24e4019808a011c00d849d00fe01f41d583e50032006c1d28a4b003a026412b896b147642b44d3401b80fe01f41d583e50032185c00f8a3b1242006a00fc09912d605845258f9d134d006e04c801912d60fbc020804500fe17441ef862f129619c494288a9003645e4a5d89c305320b2c350890d2596080c2d2892a803719c404c896b0082011445488b322f2206ca5d89c305320b2c18686a108ba1044914401987de1ba403f83970036174494288af10c6007c30b862f0e461c0c389809900321dbc05991fb12c6030c4f492bb124d007e00d8397008a011c3b7912c80370114023801b093a0e5c02080470ede449479384c113b5006e1cb8099003201fc3b780b30036259c317871323f6030c4f792bb1251006e0218fdd008e449403e801b003e17d40b08565094e44a427b8127258a27d21f2c22f01320114023896f07ca290433681610be2294430b8f9d0c110f961178a59072e1b8c03f807d075602644b783e5138e52ec40583e790c608bc9518a51074a185ca9f89aa87cb08bc04c896f07be253c3388689003a01fc12a89ab215a29442e58713288a467c05991a087bf026402282a5061e088cb5d90ae876b104c50d43a58132007403f835f84aa572a172c7410cee101a159c28f05c90ac6376932c84a73eec0d08efc845f094c39d815b00fa010c03f8771045e292451d89052a1e02cc4ed89fb143a15942a682b1014e0f7c2338987075603dc1cb8fd88563094c4fd804300823b6407b8987286a13c2117c09900fa01fc1178f4512ba02642ba8964845f08bc515950f13c215b450242af8d76508a117c77102b6026403e804300fe0abcb5d950f08ce0eac15889e7139a25f411780b3072e1594b1989ce856301fc03e877101320abcb5d84670756543c0ad80470562246c47788d7016611f41cb8565224623da158c77101320abcb5d846727fa543c337815b0082011415882b30ada284c4dd8689080656ec8cf42b3aa1e056c4fc847d0992543c4fc807d0086011c15942b18ee2026415796bb08ce543c36f807d0086011c2ba89f908fa0ac4159c0b3130a159450c80f70a9a3fb2158c15b132e5814b1442afaa1e0abc47789cd0aea27e2157c771055e0c3c33787470562100c467857b12710ac6337877100fe01f43a086f50756543c1af82b1045e0acc2b688fe86bf056c03e89cb07fa02cc2b242b38af608ba158c6df0086010402382b1072e3fc476f84c112f90ac602180471fae508423e897c855f1dc403e80430082011c03f866f2a1e1d0437a83ab055e3c647e890ed072e06847bd42af855e0e5c4be847d13010abe02180411f9a3c54260822e85271994149422f87f627320c1c3292769056e0ad82af045e0c3c0c182b30dfe4094460881b0562264caad83d5060226aa158c2af08461a0c0ad82b30dfe409445e87e7243e230440d88b91012060c15280992d760c3c11780430082094c15889872ab610041ea89050c16118cad8819b25c603248b58ece8563060c0ad807d00fe0ac41ea83f12ab63dea158c2af0846056c15986ff204a22f42e08665074a0a2c18788c110361f84231835f05610e9e0c98f7a86bf066c25f88e68567060c157815b08460a2c1178943204a22f445c88c10fc2202440d8a5904a628ec4c6955b08020f5448689c32abe0f920c1c15b054a0264b5d82af061e108c1458683045e1cbc02283eb2c86)) (q (ReplayFast.packedGroup 6 0x3cfa4e0c9bf138206dc0d98f468633070418c4a1b94363dac0638efc8b03159c2c04a27a0a63de40de9018944b06c40da8f82925304c44944a1f827a04c47d34a19943242e21b4c27d05060da250ecf6b2012072c8424a1b819a03247604a19a93a434a434d2850dca21a2509cfa71f7a06c47a04a05861a28148ab4a0da066418c0de8f8e940b116422a909494073cf47d781b11f45280614f92a1060d27f606c81c128bd27ee38b918a93f31744a2d49f58196033c75f451181aa046223ad2bf093e11d4288424b809a092a4f8c14729b927be0dc81b11f5927b60e2808b02d124a60d8892893d3079c8f849e791164d9c9ec49e5aa7634f24f0c50328f5276e37a83530db127564ea89db04e2098c86d49db93aa433c13390f293ab0994139826f21a1273e86e826321e92736299880c939709dc12a49c7a61a00d22a2c7170a890e4e1c4824906f50df61c9837d026a1c924e1d377155e0f6453e49c19ffa412c0d88f60937f26fc0e181ad037e3d224dfc429035606a47a8498b933a262c0d481af1ead26764df898b133926fe7ad8ff7039641424ded355015126ee135826f217126e61c08ad4936f2b541c08b3293631b74a9f4769866626dc56089b10d96106c20f8a9b0ed22b9a4dbc9b10d9626dc3b48413082a2a5a420c67d108126de209841915a926c64d88417082629a24d8c33314d6107456049ab869a46624d4c1a51e11269e0c68fc6909f0594427917925ee45824d2c5bf134705441fd434f8dea0d3a4d0c0e326c9267e029808293371b0c36b8508933304ec09f81411f79265e259813f01d5264e0a580af016251c4041802d0466121a179c13f24850ad610982f30bce469ca6a82b4931b1accaef498b835626821dcc1630771261e1da8b0a930b00c424349818fbe2d824bec97d1db6063477c497d831e06847db42ab80ae09ec04142a7a8820aac15382ad1e350aae1558f1292f729bc2c8859915f525e62c4858d15f110ae5918adf08562b2a4bac6cb079525be2ea895886f71c2c1bd496ba00a06c47b34967a28645242ea90c892cb310c1938c7a92c70bf494e865e92b32a2c5ec89590ae22f2a3e0c6f5066610043e0495992b2543c5f0495992b22f624b0c6ff19b9257e19a823a92bb47c481e495b82261c822fbc2d30bee092497f80c51efd25662bb8a8a92af09c407549538db246942844891883a0c9c39884d7022622443fe9344929f0654784494b867605c41e6494981c605da146c3f3051a4eca4a3d1a71286462a4a2c281050e0da24a1c62729d125069d38c6f0dde35723c7c18f0f1d24f6063947c927300e4067920e926f107c8ae887a926b00ec09b80d10eed24ce29581df024924c606c851b07cd24ae21d92fc9253031caf586bc924f10b49b0492384fa0d92490c67b2c2d246e3248760923309d44fe46058c0a462a489c031006611e44628106921b10ec3b3c6890b4a1d9a484c41f16e92416106808290c310c443046e794521b9c500857112111b9e373950f149d19d633a829907fe565c11b948e8dcf28a42bb8908859f0b7c373401980320b3a47fc0192dad124e00c849291ef0064b3e45ed803217b2477c0191405239e00c92dc91c70064a8b417b803205ea46ec0192a3d235e00c92d491a7006496948cf80324c8a270c01909c1195e00c8656919700648ee48c5803247ba45bc019233922d600c9192806b006401a48818e7205e2435ca9b061e2a0a433cc0d061e2efa430c2491079215634496128fdf2ff4218842d18f913f63f784fd113120f638691d716e920c608f81fe901b1b4c36486cf0d8259b2403d4910e85020e00c80828f9f463c0e481b720311e0609981148eaf531c119848a844b00f4112435b829e0d6a160c0cd05811d3e396885487731c241dc47218e0a2fb2020c05100810f960c083e482ff107c0bf46b18d061ac2378c58b260d03e609780f88dd70fccb3346e78192548a368c7152d091af606393048d431bd4975460b8dea34e21b2c6f506c90dae37a836a86cf1bd41b3408f809a023a304c6f527a1141635e86bf0d821aec28281088c031bd45524225865208922fac6f52ad917ce04e88b68bcb1bd4ab3434586520d122ebc6f52ced174e377935c89fb1b8ca1344f18dc64ce2276c6f5282913ae209860089b3074c32140f981aa03e2264c6f50bc912fe15d950a897b4284228911687630fd41d8449d8d761b042a24497827e04f4392448f836e06cc7ab43c1881a103c1e083698dea0da2231c52b2605117609f94f88813051c09181290a7603b21fec62b23710fee00c94de87f3147ca704041895a01021fbc14f09fa0d6a1f3c1a9022d0f9606487ce87c703242e943df803a2cc46c685751a39007600e857f0ae62c7a1d8c3ef07e629f21d5c79d106202e40088496874f11a42548480874b06e4105435f84060e5c07f42fb826a03aa136d29f287d095e39c8333267908be36e86e71aad05865398b790afa2e320adc5930b322e0204cc4df02ed01fe1938389056101f67f281931e5d01de016803102f9011e02290a7089e4252022c45b10d5010e0f392a8808300f413640378dea0cdc1b5401f826a045a00ecaf10aee345a00cc099003200740208966803b007c04c801912b625641958037003a0f7433086e5257a0f8c4694037803e026400c895b0826256200cc01f00ee) (q (ReplayFast.packedGroup 6 0x40525e5c2791795367675a8d9c9b971b8c6e04c0595ca30145984dc78c9e0c1a6e0c6ff281a1c8a6dec3ed274936ee0cd90969b6f553c55a4db586520f5cb114bcd98c659046b7428d8cd20a32585cb0b1799325664a90849b67038cb2f44499b66112c224907c9b67563422a90809b5b12e495296929b57565c0f792d69b4f3ddc0e490169ac71a4c6b14da5947e542c6384da3871e24da6cfccb50702338a6cdcff51e72064c8554d99a0e63ce40c48ff49b2f00146434c05980a2cd26cac42322ba40926c9c7172b45177637f8419065217748b14d8ba95a358e34c865e9abb3fe47ae81b1208d35266c694e51b2130de1c78397186d313e3448c4e9a730c840414d2b8876169a154c2a9210134760ff83bd03f133de20f8c7a99db0e1449b4927a2da249a2e9c3270ba528e614d8a38937f26fc7ee47658e2a1d92175c2eb05ee197a674c1c51ee12ff694982d905be3dfa5ecc1cd039e3d6256ccad917b206fc0e18f5897b33da40e4900695b33e5c81e81bd20d926765818aff15b20014562434f88d212a424c4217869e085a022c045133926fe0c98f26933b2f6487a498b9056126217cc2f9179525ae4b58f75202606f4827496b92d63d940d8900092d706ac0d48f5486bb262c4ce896b036a26fa08bc7c30f8a1eb491e835d022d0f9e06c83e696972d2c7138df9038e388a5becb7d17f9339e321966e96fb2df46744cc381d24d921d2c0c9074933067c895a6866b4bfc19a48c7826e231a4c5c159131521a63308868926304fc49843e782620f9a0adc58d02b5098613093be976b04bca024511825e144217dc04d05f5000e09a800285d31c5c17448f78e2e23da5a5cb4b035e06ec7044b4b9d3606b4706401b9f02006c7a581b31ed52a3e20d841516952a065478a81000a29fa023c047176a440265ccee303423e92620cebf03423cfa154cf03055241e2619cfeb031a41b2617cc2f188215f42bb8d228fdf1fbc6198ced084e3302619c7ef18651226244891e992b424422a909c991b32344bc8afb0b262c4a646cb191646161c5814c7d9a9231f42c685891a6931f669e85931add0b0e09b80fa846708cc1614c7798ee061c0cd8ef898ef41440c78f0498e7513c0fc4ba5aa5e07e218dc31b01052d266398ba5169206447d74c73974a2d247df4c7198e241440c68fc498e3061c0cb8fb6866b4f3c12e833506c92eb65d68c711de206847d74c71831e06347654c6f86c609025d1c18d17452fa65f49053203207048554be997d206a40d79044988f3c2426090a8923737eca0047458e8a1d1c35d891a9887075c5024b7d837206d47ac416182c215c42bb8b7c97c35a340cb8be0988330bc69585711a7d30be57b8b010ade2bea615d3c303f12ff680c90ab03963de25f9c57f0aea32ca453c963114d2fc61de8a0480fb01f48504bed97da05541b34bed86ce4aac1b54a2585ca1bcc20542e585ca102a50ecd430972362250dca25143927d64fa8a1a944b2894ac8902697d704dc09e8fdc97d3401c0da907297cb5754850435386a60a049ea4be38ebe27025f0c1a321412f662289100974b068c5a4818d2091269e5d289a7030e3ee25e6cbcd15020fcc5724bcb843209525ddc181032a41a25cccb9922152ed6844845121e92eb60cb818703363b224fac0d113e92e960cb89a7934e414a5d1c1a103463bd25cdc131027a40ca5ccd0d30bf244125cbd37707e22e925c6c37906e644821b7d03d203e0dbc8194b29965215fc59485751719281650291572112115c87a4b6b83563e5a522cf73148a06ac0d48f5296c33f4c27c910294e329cc538856d14d92aae5b58aaa944f289c5b08f690362401a5b5c23d16ce08f42b78b6a9723562c8854b8fa42205a25b0c1ab03523d62514ca2920ad2d66b03840c9693065c0ce81871f652d1e5a3819d034a3bf25a3d07f03363c5a59cc191034a3bc2530c19d14c12ca65b5857716cd2c2e1ed83f507e22ee2560d5cd02fa07ea129c2530336065c7674abf889e41fa1b1c36306cd271e1d88a9107d62af24afd4471296271a1b1c95f06c529ae1de840c81df1cdc0778a6b2bb12aae5b18b790ae62df2553cf011dfa115477f4aa59e2e115c78a4a9f829e4f1a54bc0810ac92a2e22d8f1e94fb09f44cf4a7981220262520ca41222a116487940e5829e03949e983f694d710ec0bb4a698122038c0be4a618336061c77a4a5d94ba066c0ce8f2c94bb3c1c0d2909e94b319349844a2b94b228ac0d181a51d9529660ce819703363b4a515cf0103423efa395c43b03fd00460088a2a8e530e1464a46a98e521aa43954a55a9ba07fa528c17f169610645ac42c38dee4ffa15bc2c3056d293e32695f694970524a6e4a4980a2013c0258f7c945728ac7d281331f79001e260800693830f1c36c4429938210a2523c1bf20912326a2588c906d929167b181b11ffd26fe0dc8f46885310a44df8f5b03923fda50fc1a9036606d483542c1a06206bc7fc4011826e287a005c1b50581001e0058007007e1e1c3c984c129ae004495840078f26001a520d5db08ae43ea516c04d145909de02b8277010528ee7c481b31e9928dea589056946342247c281b1205128a684481a920511f3e3e78f97214e06c481e4a039452280a516c04b1e91231e4cc88c6945704e409b812f201528a651481ab03523cea514cfa5037a) (ReplayFast.packedGroup 6 0x189c711467d8d6219f494746b18afe342233ed1d30e1222ec45c87f710c61dec2bf92851a2e31346078d150dba0e5c66e8d950dee185c0cb933f27fd19ae38492c08c73532463444fb89ae49cc2c4894f048d13461f69352855f51749e1819e82c7058c31c82af19a215ec66442af8aea15c4662425b91720644428416384b6058c2d282af09f510b669e80171925058e12d863902c655f46ad83b98aea341a0b1c16307723264714877108ce15c45e88d0907b659321dcc163085a13442b8857b08322dd445c88090ee20cfc1dc44d18b261a0419f877107b610645ba88bd117247844048e110d6a200cad58cfc885b34a42b889e487732534b398c8682c7058c1dc8d731aa10ee69c58771271e19f42b8873318da363c19483970e064abc3f9878d0b8246d46c2416382c619ac1dc857117990ee634086b082c70ee40b185710859058e6288c590d02058a216cc69000a30f21dcc42d077215c43938709083213445ba4727ac8234f21dcc3290e4e1dc41dc85930d02355c20c83970dc658046e093dd17911c9e1dc8d228d67355c0028c9a8cfb31846b38d5b1a5a0f8433e46b182c63532335cd210ae234ba268c4d1117118e6a87825a82c7058c25c858d0d6510b6a87842d10e618e42b88c1f18260f6c20c87710e121a045ba88bd1172202426886b517de119c60795ab173d18e66088c19182e389c3be88bf17ea2dd2216d50f085a1dc4358877f07b61c9c2b683db0fba19ac31c47dd81ee1bbc80894208eff1dfc67c46b19a5a35446ad8e270ee2215c3be92231a0e356c0b18d2d0d0a0a3c39992651ac246141ea8818885b543c3b891b50fba10b42b8857b1a1219bc38485930e82223437a8c4c885b10b4147884b02c612e42c686b107b622b2425c42d19fa35346a9884b16e91f763ee8cf10aea348a3eec5710af633d2335cd5f0cd638dc3ee4873985215c460e480398b2119c5e4477f9a8215b46964727851e33e468d8d1302c6135c25c85871c0919f63818e128c6b3cbc0c790688bff063c832419fad1a067c03e45fb9e6a06847f543b988320ee2287c6c90a1d13aeaa38cfa87d3104c31a43b58aee30a2052c4230149096e48485a50ede47ec4c191f925961bf420883e9076a33646678c0719d631fc570867d092a09241c785ff0e1a21cc43a88710d5a0c9c912877f10062284622931706fe2ee412d8ce50c321c9c28d8ce10972131a12dd2e504364afc30b862d0e4e096c28d90e2876b13ac6118cab1af635dc1c783db076913ae20883db143a13ac1ed828f0bf6381c6a145fb9a8e21b465f43e98b4a1dbc96589830bf60fa42bf8cc687d338f44b28e3907d215dc7038ca492cb15dc6b645fb8b4a1dbc8fc84112596260c2bb898d180631ec5708ccd19be0fd41c784950dba4bd438685fb176e259430b86190436336a4c6c98d147a18d42bf8c86947b3094658886d1b0d263669e8c930c6b1b7431a49099aca24246778d7e921348d46cb898d19b2333c26b84b918fe242445c91e10ad638540c88da319d526366cb8163246a263469b868109721ace1ed86b32b7a28f24c6d2351319365e7178ce09acb35942bb8e330aee365a714d53d1a69365e2bf8d97003935962bb857f19911bee37d8d649a5351346944e21861a5a0a275cbff184e305471484ea9a8732cc64b84d702c6388250ecd43143a362461684d702c6161c9a04e3d8aee35ba71cc577183d353e2bb8c248c6b0cac31a92029a9721b460c4c999932353a677cd4b19de364471388572446579271bd179082a1ad4ad04e339b3e363a717d4831b1938b60c68fe29c5348ac713c5871c21384e26b81630b0e384c708488d87c2223231ac63522be145c3fe872090ff0abc43f4db5883619fc6da4e2588e6546a711c31d24662f0ca0f94092316293a710c5872b8d387e37b94e88e1b1c44124841b24421c321dbc3b70ad5386689c90390a3644f26dacd5f2cca4c5a4c6c3db131913462688db49c2b061c2b54e1386521b8c1dbc733076d38460b195929bfb1b1c6fe4e0f8cc21b949604e0b806619b425d865e9c0f0e3c1da494f89724a9237cc29d0df1067e0cf894e9c0b10544564db58dde36d2493cfe521420604834488d885a249c4464e018806592251ec419147a1d4a6edcddb1e5d325625e912e98df31bc64a4dffa0d2061c8504a5594aa07f219cc2a1067208723a1c6f30e8537d678f8fd5031241626f7d049038240326e7cdcf1bde4292637cdf52226116c87c4b3d957e412c0e68ff69677099413790d2951f2a3c59e841316750d2e637834b048137f635f86d50da6254a119d45b046622d21e2c62d010503cea0183c5054603cc01a4dcf9bde373a6fdc135027605047d34df9ac9e55ec851845b21fd37de060802d093d37d622c845721e118ee6fa81ad0c7537d683581b71ecd37be6f78a1f200a06ec7fe4abf8382071c8074aa5a0a63de40e190a68893112484b8abf211511368e490fd089a4402545caa508b22a2a6f8d13d08b244226f7c1ad035240ea6f6c3710f0127be4f78f429bd33e5481d81b12149379e84e819b1e55378e06a8c5c9bc349149cc4ddf9e02063c8244ddb833642826ebcfe109e613d47ef4b95972a45026eac1350282402a6e9c13d026240ba6e7d051037e405a5bbc6c90a1126a60ce89a88ab3156458a4b5d96ee2d745c24dcd8266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28bc51f83a30e5219ca517c5eb28ba510c42bc541121248b442b4a1da78626324f2c90925e126660cd81971d7926362de83a3119f22fc40788cf0bd631c439486b0919f0e8c40781f9281231dc39484348daf150c48486d7119d22fe2d1825a8fdf1bfc38588be85fb1b1438b929f0942197c01682fd0185029605287ef27e230041c08c088327064c7ed47dd8fba1ca46fa496fa27642fc89982a712dd25963808cbc8f1305343c4494f8e7258924a6c5eb28ba07e24a1c3851935138e0eb81d309c6150a484c6bb0d82150a47fc02d0941232604987f38ae21d4e3a987f318bd231e463818f031a3b42463cef303423ec2377c0931afa1ca42b887530ddd22fe3838cba8007013400147298e52024a3fdcbff0aee2fe2271c6d709c61fea3c6ca611672377a296d04b031a3f02293c52d0a4d1ca6394858d1af91ca63c68c370e5122b609095dc914b1c7cb0748a1a1061c7c8434851918e2664428488da92e097243ad201023921ce09f8dd490af480438b84a090a3423c09c813d1f85212e01d803f1fdd20f6026804b1e9d20de20f870b24922a521d8c3b1175506267d48ffb03123b9a052c4190149203e059825a8df70fb437d4803a116065c7ea4193a122064c79247fb81221fea400c55f23fd0476086810b26de04723c2c3db172d096e3c2825b121a058a3f9c38f18711fb661d838f18c91f768338fe303123caa3c6cc3718a91e1612d876d00311dfe7ee906303123c9a3bed5750aee024a3a9c385072e327a387c385072e32a212dc25b00311bee1ed83f51889096e3a9825b0ff118e6387867f0c711bbe62f8da3187119f61cb86ff1b29188637f839706521064a1293e486931bec66a42e585ca1d12157cab303de4d2212dc0192a1e00643a9816307aa0abc33e825b0ae20d248da942d0db61bbc3108575189118862c685750c42320a377d5710e5e31446908d2509ae17045508c8e869315c42ba8bbc84b746d4377834904b61df42bd8d088efb1c2426a877d0af6345a1a4c25b1a7634f46298d2f04464e9c1cb80f72b0629941a4425b98b235346918d571aa6164c12d88bb0fee01fc64d46ef97522f6c5e38bc917a21bbc37f854d072e164c985825a8cfb058c00c875307aa46d4157867d0e621dfc2b8938b1ace31846a88d6119461c0c9c795b68eff15c45e7477d8a9a4ef48b147538ee20062399cfdb03423c9221ac4350336061c7794435886a411a358c6b1032e061c7d846b1a08e06347de46738ce6065c0cd8ed0886b063c77f42af880610d43b88ab32692075c157467d9b1e32d42748d5a8cd72eb41de8ed48c7f0e3c31f4663884659148db92568127024c61e838f18d118fe20d845e8c73092420d8327070a20022b5c6dd25e900660b184fb0031134621d84d089f710ec2d284d18ede47e2239cfdd212a2294793425ba3a6334c6b740bd830e41a2049c39714bd00660b18019012602f4407923504b6091c23985751a2111ce25c833309ae474c45c88c123c2206c2b58e1502b20644ab7847309a22ffc6d18c3089a3108c90a447397ce368c5d9425ba46a4b5cacb8411086e0564b4387531172478412d84b90ad615d426b8d1084b75a1cacb815909f634da05ec577012700640b180931b2202f469f8d7123a6230440d825b1b1a0cccab78437053a2f741f892351a32542c0538cb3083e0c04799830d03da48c212dcbdd07e21c246139595113902f614c92d707fe19d4acb843702e6309cb438cb31a7e35c451a92351b06218447f8d891b1a19c4343838f0dbe467c6e086170ce2523c25d93cf08e61842049c7270126091c05e825b0e16329212dc093048e02f43408bd11ade1b74b1b841f194902f68e988b90ef615fc5e086eb1a2d024e00c816325ae19d4208843707ea024c34080bd194a35ac3858e0e817b0fd48e988b90ef64a142bf8d14812734bc6098d3b0d061984372866a8033058c00c8093017a096c1f68c7884b748d41f68c6718ae135c8e984b904b502f600c880f003248d405e8c6718ae135c8e984b91172478470a8c3f1b4631d205ec019246a02f42688cab0c4312e41c2832710f633b445d88b90fee478470a86ab2385134625c84d723a615d445c91e11c2a33b464540bd803248d43988d3709ae351c64b887b1b4622ec45c84f123c218fc70a409382c615dc00cc01901260ec47f440938032103c0498bdd18d636446c683972c86309c21b8cb30746107c8864093817a31b45ef8d8f072e134461484370746024c3f68d1a89a345bc45887e11abe346a05ec0bd0d0213445d48c630cd2164c31c44d18d021ba426891d317a235bc33486ff194a107c96044d18dd222e43bd92c9099b15fc5e040bd98a634bc5e38709242e304c21b8c93083e0e141d1910c803300641fa83ed18d5006600c8c6b1b2234fc6b892351a3236448e988bb0ffe1c2494c8d8d017a309c21b8bc31966090c93340bd8e12474c45d886322c6153c2a88cdd072e12dc460881b117a20dc3408a2f1466108c6ca84d1041209c43c2885b017a18842e08663237a21f205ec681092a20f416d84cc80331c9c14c86b1048e1ce433e8671063a1a2c00c84372ade48c432f83051c461b0c04a80bd2b4a293c4a1836c8d631ac4393c57f1a351ac60b982470e7219f400c941f2b4a10dc9478bc3063a48cca0480190e72507c527836d1192) (ReplayFast.packedGroup 6 0x2cf20e1c64b0386071c0dd81cf1eb5070e325863b20a2070c7bb464b8c961944674904a8ca306bc0dc8f608c9718ec85246219982286c22a9540835b10440d645dd8e1e1fb212ac9cb04a9173e1eb86208b9b1a0c33142338466538a2e5c41b262d0e4e1938392804f00b401345c98b6e50aa2b4c1af157d15261eb85dc88631e144e140ad8dfe02b21bec70506f90bee28d82fa872710c41c943a18e222242013c02712250d7e09b835e849712ac125429b84022902009c0130b721afca16892e8143262c3bb401381420a6c2d583a10b6e004c2e584c11b5e028414d85b70cb2192c32880590b9e1a9a1d0c05900a61b4c36385490cb201546f98dc31d5a27ac75b429b8cb2016402a80130d9a172435f83a11bfa0a6c47f85690b9a15e423e942d1485173601180210b9223bc504861913fd172e2e485cb13c6277c30c89dc8537016402a86590d9a37f41d088ff0ad2015c2e589e313be25342a68e4881431afca16895f0ca224bc2db85ab0c961a9c2e6928f0abe158cb5982770ca21b1c3b080a1002611ec2e485cb1d720a6c71d8d311b01257e49785b72d965b324a6c5c90b96518215cccff05723402493c0d5036205b22e7c0570b92173c9bd892687cb13dc1f24927802611ec2e485cb1c7628e2482c1f5283923fe00985c913a227dc23e8a20919f3764a2748c989e6493245fc41f158d22b61408364911f168c0b14889804601e408348738cde2a62407ca8b154d1fce0bc93c1235d0dc629d85330c150dbe37a942a857f0dbc1b882be8fbb19b4243477f8caa196c3278db28ea7231428647439676273a0d6caa5036e06b47b4474193422f82394cd5d0e523db40de900a8e5306ac0d48f4c8ddf26a46ed46d588e63b540db81c9197118d616f8473933231021e7c3cf08e6291c80645a78ce21a24ac7450fa1c22e3481e44e3ab9e422a0c2c92714be06147e34473836606b47fd43cfa12e40d40d4906487972e8c769818f1f650bf637991b5256d0bde4398dd31b9a423a165c08126310b1635d850e84b7257c0b98034823b1bfca14872481cb5024615407d874601f2056c70512c901f603e880f04b602b4072820d023a518c162950b11920b2a162c25b101e01f4072820d023a518c16288c90efd0b1605680b0823b1bcc8ec91c10abe04144c292b881cb233c056880f04b622fc444945d2a1659ba056c2c5015a074c12d880f00fa19dc08e40ad80fa19dc40791bb058a518c100825b015a169c07242c5901e01f40568ab30cee46ec45f95d1134e096c2d382c5115a50240ff42c59b361ca44df40ad80fa19dc40780ad04b6077408ec8bf0e8216e448440e58e8e0f5437786351fb902b603e8677101e02b4201934927860392056c07d0cee203c8dd88bf04b602b438a811d058a0bdc84a42c5901e01f433b91bb119102b603e8677101e46ec9fe88bf04b611040568729212a0b1417bc1971fb90b162f5936f129a04742a0830305f902b603e8677101e46ec9fe88bf0e6a096c89590ab24a6115c17b8a4f227a02b46cd42bf86f24372072c19f0e865172049c437053a48c203ec25b101e01f469588bf058a17ac04980e503a60afc447877f0e52366215fc8bf00fa0b1407281dd03a6096c4078d2b0bd62a841e78b390fb9039604980e5081e0afc40782c50bd659ba03ec80f058a01f40e9840b0bd625d203ec25b101e0b1409085eb08161bec49395dd00f9039616285eb01c90c862f58b4885db5b441e542c581260bb4207832104b60b1410685a30b7222d42a042ed858a16e41768093058a083412d85a30a82279402c8d390162538c1d8875285db0b1412d85a310ea518c35d86c50d96157c4a942c584b6168c04984730b4621d452786c50d8e1c5c2af854104da1284176802d006207e40ff83c902f903964078be0812726cc12d84e308160b1407285eb03a60774463960d012620043f942cb9fba068479340e5858a138c205825b081e0a644bb89b30b4619c416580e508e7264494740e5a8c628bc43a80e50abe1aec4a942c589c6102c12d880f12ee26cc10080a3058a17ac0e981dd2c1a1b0c36586d5100223242398635831a418a162c25b101e26cc271840f058a16e42d1854100b2241405783fd11fd138e4d9880f09c617ac0e9897489c726cc4078a6109c618d473f86d794ca06940d18ede8c6b096c40784e30b4625d4a3186350abe0ec414c86d689c7096c2d185b909c525d6519819103463ee2271cb390dae075c4ba84e296730a649684a619366203c37d8a610c6a299679781a11fc918d64078e7f0c69298637d89b3101e299440789b3041a4c6437d8a33a0d206347f246d78a82016436b49bf937e42524d9ca6113661f9440780469367096c4078a610816269c2d189b3288616fa4d9c5a30bd621d4365956f0b4617ac4d98a3303f1299688b90fd03ae2992550c6fb26da0ec2532c44f225d29864078a0481cb1b0c36586d501ca150a527d45d149d297e5dd818b20a5293e2f59173136717ac4a6936f136604720c2c1851f7128f67e98197211128ce2af92011367150438b89b2945f1b0436786c90da6136caf442e397fa440486982e31f09095612a83fd04b91b5ea0986d6941f181cb5f495389b6254c2848a0f0a811d4e50e8dd70ea5203e2de880e943b3f540d08f1e931b0a64b2b480f943a22fc4c6880f04b6)) (q (ReplayFast.packedGroup 6 0x131428a84a52209180e0f792cb27d6079c81483bd06e6434c9fd825c8bc31e5c22082d30d7a29a478e44c995022a4a1a5c201147a061c82b819d21fa53440cd8f1d008a0ef453442178402085c5148a31205206d4a7a9108842f069c10b9109037206bc0dd8f8520ae440407492a7012e08045f88174842f069c4339107145e145429c91050c863f4c01d82b70956014440b821705f313d407542b7819a032478e94f71f09085e0d38a2f0a6614ec3d490570c862574733825f0f0643d43a182731376084c88584c90db2180c02283c705f226fc10b864d0bc20d2c15b96568f0725743c147a990ce28bc29c91050a2a069c3d491070956528a517c95d034e04aa4fcc4af0956440c882846d27892576074905703563e1401481a70181219e0d384630292069c88481af22fe415a40bc131026e40a43d4c6431fa50a160648f85060651aa108c2850422440c260893a84230a144ae88670f52174424584e70422140c40b910692bb066c49dd4091e39205e142828721ea04f414090b9007a09ec869804f04be502478e819b019a205c3d489f922090846142828721ea04f414090b904f6434c1088201147a3f4c433952928161e9415287c501623c74066820b034e24ea433c27b050a434c027828721ea0a0485c825f010201ec1e287d10f4e1f54426813d007a122ca2d84e7220a54a47e9850310ce441c03680cd0aae3c7428e8519205253dc884493b8f521744243802d01811ea6142828721ea04f414090b904f6434c108804f04be02041138229054a0cfc1a080b11fa63c743d4810c90cf139c2818817220d1ea6066825f0072139c2819107102e1ea488248178956092ca7880eb2052069c28a81248f5318ac8d947918cde26ca388c711145d1d8e5bc8c590222326a31fc6910ec5186e27a8556822b03641bc81148bfb19fc12485fc802f2e4c00b8b7a892f044c38240ed81da1e420afc3e902bd0e7624b839d08c11246248861b270d18c62cb958326fe4b1a2e9c771100d144e06a84f901f513ae02a9296871303b409542b187d6554493f82b086fb1db44c1434792ba4d62149c3471a221dc41a38d1105264944625429395d60d1c688950f19f632146878389067e33cc1498d1300fa2d948c188bb0fee24ec2e9429386fa0a4c679437d868e34443b6837d198e479435d942c85270d1c6888d090972144c3b6837d198e201c5df8c850e6230344338685051650d4625863907d60a4c6868d0b0e2629821becd0f068e3444a8784ea868f34242bb8aea822310cc385872d0dd20c9c1f7838506260df496492850e7a18c431991cf106e22ec46081110fee1ffc449881b275a0d1cb2891cd22ee09a4108822709de1ea4161437d88661c2c45788a911661ffc8ad881b268a4cec0da917686270e141f786e9296a117c31892b3102d0c4621095ae82bf0f74147921b22f2205440588630ffe0cac20a863f0dba480c00b953f06fa0c4c188815e8a2729942d2843b23f21dac2894a09a5b2282405f4a6582c62baa530c6870c4e4862427c4d70b16213a52fc07d111e50dc4324a4fa45207d496545218e1249cc2c484d70a411f0603e87c102c5258e0d2819d2b351f7e3ef8fc51e7e07147d747df8fbe3d0c0d58fb68fbf06e40d78f3c8ec304d406a94f3111505763ef8ae702ba338a31dc7ff0e0916564b18be88ad3373c31d856882b716543b0859502b616242c88b6e948f1a0c2118376948332cc6c6801719c128e637a9558946735546a68c9b1a46352c66849778ce225da376c5c10dda0e82517d3252695288620e838f07de0c9c1a387050222482a50fc0cd05e5286e20c8cf6942b266494e92328e0b1c149a146b38d663342504c09b0cbd24be4978ad6940333144ffcd030702320a2d3c5a7016110c61ea9331086127de1018dbc87b7080c1ed961e89d32c442748b32900f100c40349ef8dfe355a403d3c90cee0a649a4948f100e09f416649eb96562b445718aff10da2c524f2cb1515922c1400b8adc92c749845be476182b61d821b8c0c50606258a009c01306e1169e00985a68eff004c3bf494f8026253a293c0130a4d278e0098e0a93bf004c711434b80260d2a4edc01313b527760098d6285d7004c17549d18026362a10bc013042d229e00988a681df004c07742b780260ada4e7c0131401258e0098962856b004c15a49cb802659824e1c0132b1d1026009840884db004c13643f780260fda1adc01306b5025600980949383004c87449bf802656e24d9c0131d650276009809c9333004ca0f498b802654aa305c0130c1504260098108930b004ca1f49818026514a076c01301d925de009919e8be7004c2f9465f8026197a36cc0130db12596a0b8d5692bf19d46a9495796b62dcc5b68017169d17d6199936b279217d2234c469093125362119418925f2b0c0028af092271bfc3858ad091ff2854095475980261cdc3ac89c091df1ffc9a5489196a216245a948658b4600622adc8650ab51fb60db902c8e03004c39b8be284b7511c12d461d8e46255c392439b8e020e6c30e87228f0b0c544cb47619a5e165c5b8470fa3e21f3a369c41d0e411b36071967a82bb05744c046c780261ce4305925a8d7f2b2c2c48ac88cc727bcace4659a3ca2a6a274c4e915a919466f781af036a3fea2b4cdcf0ad22cf450f8ffc8c971bfc391463b8376) (ReplayFast.packedGroup 6 0x481411e81dd16461b1c50d9100847b003c204421d801e40a426c90572212210c321883b0f7214542b3800f2052069c0ee80e70b3a10648804155801e055481441df83be190a0b7c00f2052152c2df81558202233c7e941018a96003c81480f509ea05540a3816f211216fc51e8217056e27e40b694ab01ae04020b7c1550a96003c81480550b6644244d2910b096605bc28a94a320ae03a40e992a682df003c814823f20ae06349ca80d70ace1e8c3dc941d034e076c0b4808b1f0905560b7939520ae05540078015205105560b790f509ea03d401d854b001e40a484485bf147a085c16182b713f203fc004815529e21f1c1cc963e82df03d42a5800f20521e943e2816f211216fc51e82b702a905be87a816f1e3a13d43d5884d08fe442c3d387d1001e40a40a2821d11ce0aac12f828121a642e40278341293a52549be85d122060a94a98421da1ea05bc78e800f20521eac42687a30f7201b430d8515047e415c0c680d70b6644242b3940913da3e120b7c4f50f56213423f87a50f8a21643d387d10f2a003c814816f00da0334063861b21123e1428a85b303b637dc8848519220905be88581a1001e40a40aa9089028a16cc473801505564424140905721a6159c85c858128fa160c1a0949d09820ab44344155842e082a080c515146d037e0b18019286601f201ac1d322fd005607481d325cd003e00785b30b72442488381350a3600d488184f3095e04044fe8fd320ae055462e8015104a130422640358b6644242dc91070a36399c11e846d006a3f4c27a93d70202415c25993c322163c742ef9519034202743b081a7039603047c24035847a11b42dc91070b664424087814b116a00d410891b3093e415c23a871713fa480425994550c52442a01ac5b3221205540a5823d08da16e4883851b026a043c7338f85006a415c06c85670116007c06f87af041e064403e87bb21fa1bd40b78351090a0eb44a98162806b08f40a588b504be11b402c85b9220e16cc8848e672a8a038c73f84e727863c7401c80c705f612cc88589a50bbe53641559519013a00d4471821d06ca0f0c0be423d8b6644242dc91070a3604d488284ab02023f4c0aa823d2a8a08442738f8518ba155c26280151c6a210a11ec5b3221216e48839105095604047e98155021e150428d90570ace14045c08b130f820eca108c0e303aa4d8a0aac1a72a29040628d84f501aa0ebc90581cb034224ec7c2400fa112003c2d58101220e440c11e833c820300fc007908902620d2c10b804d0b56441c27984af02023e14064892704160bcca788fd30f8e147412f8847220a493402c80432356415c87a83912949040600785ab220e4224a7a905702aa24ea007d089042e16fc021905701b242241a585ab2212159c0078f1d001602245c7400fa1120d2c82b85ab2212159c0078131020246340168085093e0c648824101a1120d2c82b85ab2212159c00781310202084410583f9294a1f0c88287b9116a4afc25280e7029e158c5b092cb2d2a001463e4211a1120324a048f84820319c42d5910920ae4224087810107fa07ec25293b9220a3e1406483f8820316ac884867107fa129488283f90a3e032414282931f0a0844b41400f8b56442409885150ac253841f394fb27761af43da87af0f6e3e14042800f0fb61eec40980e70b3a1064061910105a60bfc18190d3231a040471590f488eb139c88384f3220651ec23a94e30a8111d611e91068813190c81443af89ea378a11ec5a30a2a16cc844834b047a01b44fc902929c207b211ec5b32112085c11e8f1d27720ebc7c28fd3019252aa11ec5b3211204fc1a58217019a055450f820b20ae139c3e294f5247a3e14055823d236a122a1d7c34b00864ee482b8f85019253844679028867b010c82b92bf220a12ac28e85e30526139c2bc856d091646d46b841ed8086415a0aac13f042e0d2c066820b0f8a055488187a50f861eb49ca8fd3119e40a406c94e1295e145495f910482ab12bc279833c808b146c3b04043808a07b40aa86030696085c1d78a670dea010c7e994d110f226ac9e68409042e0ebc1a5881704160334226d3c31e39010e1a5860303da0ebc10b8a670b56010c88443af83da16ac1a580450c0607b40aa9109075e3f4c071850529a2566443c89ab279a157c4f89029026211340f58f85074a10263e287cd0752578c1438b9114310ebe88485e1008704dc07a81ed008a0554301834b042e1bd402189f120520ebc07c851f0f4a44143e2820b0d7a11d454b40438dea399c28a83af2052010c294853122021da436c41ed840216fc32684092052441c09f8603008a0d2c10b81ef03da3e14064820b0f8a1e9407c8fd329a21132326c4092052441c09f8603008a0d2c10b8201119a16fca7a8f850192082c3e287c90f4a03e47e9814d10f242e4a5383fb2215102630180450696085c1008e670e861bd432684090b7d1936100864c8e87193453346bd8192267c7c2464d83d216fa301c33f0bc30e8c022c34b042e080487a813d008a178419f860303d6079c0f78f85205244241d287c30f5a28141c283bd290a1e045128fd301a6042a301c5e121ea0d2c10b839714e917860228201140a4ba40228201140a0ef487a813d0696085c0f581e703de3e14814910901920e943e187c50f5a1e9407c8fd30bc24b2c301950d0236))) (q (q (ReplayFast.packedGroup 6 0x4592282c76f0a034b5cb0c434796f2326c089851508721dbc1a344ff8b4a1dbc9f588870b4a47e4965843b14650d16194841907ae45c41a244fd8dd2199c3064467abda2c1a218c6b30ec6326c3858b79084a19d45e48431045e58da218c6811a450946343862b04a24c5208ec55f023a02cc588411d8abe22fc58686ff0a9613bc8e7811d117a22ec45c8b0f10c620248b18ab5286e2b6c3b8866f08ce10c45748a850d6a56ac57b411d8abe2c3436e84ef0a96541c08e44ef8d022bda08dc1312482046a077c09d01dd096e536825b14ee15cc539425baa1e29c2002c00504b513ae00289a289c300143a940f3800a03ca1e2c0050789136600296788637001418d44a3800a19e2244c005094510a600285ec82f700140bd43db800a52fa19ec00511b9058e00288d681070014469407b800a138203cc0050cad016600288ca80af00144624055800a020a029cb15071e2b22024cbad14560ef436a402587922772011c1b51ee1001600280490afe15dc4ec40218876058a002c33d0092008c010805300aa00944e48057000a297c0ba892d08520f6c206807b087d001602b8025067a008c010805300aa00140ba835d12590016012833d0092058c059800480af009419e804900f2083c4478056804b0cf40248079004a083c52f8057809201e4107805900aa00642dc8540804b1364948833d00920164012805300aa297c6bc872b146a10dc4f98a63003226b46c9897300ae16343858a531022225c52d848912a1136619e804900a6015427584d9125913ae029805506ba10a42c28411144e0cf402482030ede296c53192c71182206c9b989952b2e25441f88da313590cf6011833d004213ac0ba8079041e0124a87888928e22eb2275c04924a201f226cca5f03f11276344865e867b19bc024833d27be01f219ec49d08021bd44398023004205dc19e449d804202bc948807900460124082820f1759122645d87ff117a21c4aa58393148619d44ca400594c626b44e4800514b511d66f890aa80f70a5418e868b2535015e4b98a53049226b2024c049122e543c48188e90ada23ca024c07b11d6012448f847511c21a0454a88bb10c6122447d859300ad1226275890f0a964ca223ac05300f60154466847525220d7223ac079041d01ee024891f00f211d410785b511c2243c03c807b03c60ea414844758b0a11d446685a311f623ac02bc90309ae012448f86810e121cb402c805711c2122448586110d0e185430b8627121e1b2c48386dd19a6170433084fd155223641ea860089132384024891f00f2016403d849510c223544878489075210dc1c7841f223111d60d392910b0a012448f805300aa10a4208847512161364487889922b64d3223ac05300aa10a420885850092247c03c80590046248445c88090ef611d447d890f120615bc51388f30b5a1274978889f0dd60414472959711a1136602c80570c22185c48786dd2a7e238223ac515034e16a4024c07900b2008c010805300aa1a3448580b311f60124466820f11d605dc24a896a80931dbc46180490b4a260c48791f911c22a6c21d815f11c90a36340828c889b4fb4978850b0a7e1bdca2d442d8eda4b2a204d59f05830b040da81a920bd0bee1958eaf05f64c4a1fec6272b950fee1c783850a8d0ece22f91f722c90ebe644857319610e66565857315850e3648e838d0df62b921c6c6fb07de0f7455742c98ce20c74b45821305910dd62128c8086a3429c5b5906c869740dc0d4909c867b10049b8431986ba190c3ef4199a0a2419c0ca81991f6e3be4321940906b903b6076853126050c0e90e873c85f7185c71042b78cc20fd4a5c42ad830e5382080c0e10202049a142c6bb16ed08f625594a0843b25ec5378b230b1e2c0a10bc2ff04264ad20f6c7a12731077e9fa83e682df544c2cf40ad86e604c49ce404380fa2a6a01ac13f096653c2007c00f205202b40968043220e04ec7e980e1024e003c81480ad0086441c09f9089028243d409d8fd301c20e340ef8043001e40a40569107028243d401a90572212159c09d8fd322021d942f5835702ab4c3c50d8e32808702b400790291cce16e4844813d026e43d47e980e102aa02b42dc9089001e40a409b8fd301c204b40934035815a04b40079029008600d484441558abe04062988529021102b60aa908903da05bc0aa9089042e0d2c08091070b56442405681211f0a159c10e85150abe166c691885d085a1eec073416f8202441c0aa9089042e0d2c2d591090ace29ca090c0c91bc20e92056c101220e16ac884856702aa42241a5821714e6040488385ab2212159c0aa800f2052052402a8e671cca39840b781f12202596c10e855f0a6214a40908765008e0e0c1fd88b702122e6430990d31fa632bc6c380ad1aaa0dd4370872509de4e7a10ec00f2052040488381550b5644242b3965b03e244040a48055024e00a40618983136a011c1fd88b717321a3c65785d91a8905be08091070b56442400790291f0a1314b2d910482ab04042dc91068203003c81481011fa6513c0b78155001e40a40808fd309b2415c8848567043a06440c786430bd643f478e81dd22021d94058846707fe0f7c50d8d9e843b003c81481011fa605bc26c854b08ea145482b81552212159c0a1821d0aae12cc25784ab2216440c882947b09fe141c29e846d2a32) (ReplayFast.packedGroup 6 0x3ac1a28ab5160a2c3419a934c81d70d1417d851507722ad447888ed04b622fc58692c7072e1b8c37f88bb1182218c40d8cdd22c612cc27785d3150a36dc2308377073a081418a80ea877308bc2ba822086fb28fc9e18c70868b0bec11785910b1a2db403e8af6866b2b1c47788ba85f70bec11783b916210bee117876b236a02cc110890d0aea0bea197d5ad041d0bee12d8ab516122b1c3768b0485d31b8437186df18b50b26ad284bb08ee1422095c125260604ac406850d0a1600c497c42b98dba506c96442b78fd24b1a159c66b08e6073c51f4255aa1e4dba128c5eb10e9062e0c5909c8483198c0d18cc084473ed4296422184a21a241108c0b044634043b78255198a10541208bbd19060bec1c78d028483095466282211816088c680830f07b2090212ac2510ede088c6808221181619fc6418249083609545de830f0516495c31c87e318921deca1a8d050dd6340a12ac2231a0208846058251190609240598cfb0d1225dc12a8c490dea0ffc96b9597066a10ec4f482b1052e2d8c2c5805902261c0480e425584a202cc67d82211816088c6808327070a1c346784251844634041108c0b0cfe341c3838423239e22ec3ff8255044608846058d0704a234141f68cc508460adc1598bbc856f088c1108c0b1a0e340433f87070846473c45e87e70b96320a159c675091a0ae2128c2211816341c21182231a0247a445d87ff04a209566248697190509461eb8d0684830acc6414221848233ec1108c4905620944683858915d201f45b189f71a0509461208cfb0562135c39882511a0a088462482231a02170c6418d03064e1b8c388837d16c509461108c4919061ba41208cfb044634042e182b10742104a110c251056250dc1108d0484a333144ff8405048233ec64183e91a0509061208cc507da0942120cd03048202cc68382231a0219ec39c8c83071e2a5445d88b910c61dec9518cff142e2ef437594371a09090612082518166341a120cc49056e088c6808b631906044468284010f22340c37194750c2e186467f9589247d08b6102861c84470d1412a8d0707da33141748c0b053a08b41288d030e2e31243438c8307460adc5b181111a0a0cbc3c88223063a100c8ed8a5928924ee4164422399fe31240888d05072e2ef412082230ee242f2174c2551a0e340c37f822d1892409445d886319ba185c2098d030dfe0ba46784255816608b62178d07086219c42338cff0c4e1904a7185f10ede08b41fe86270ce2262412a4467885e341c3898c491a06320c2e08cfb0dc647ec15883a116c510c65de842f1a0e1c4c67d8c49190610c468183eb26961ff43bd87f50dd601fc682832f19fd10c68fd8b62885f312467d8d03056e2d8c2cb89f715d1104e15b8b62880b341437a9422868b0d14682866f080a341c3b5962a880b0d1468283d78cde0fb49ef8cc4868b0ac4110c57715d1060e36f86ff08320f5c19483970b9e15249378183284a0d1409f88151132088422f8cdd01a2187c3f844018e9628021f6c74b13fd0ade03e8ae8856308bca5b8d58845f355c58382b707da31642028bc9045e0ac464d43ed856e0f540788cd1067e01f45bc8361872e105c10193e725d908be1178d5a856f03c466882b71ab20d845e4964927c219dc36d8c591aae0f5c194839707da356c37f93b5068a306410f831d085d0fb615b8d5906c22f2433b876b0e8d0d8615b8d5906c2356c3b587f886c303c46688419056e35641b08d5301e233443378d570e9249bc37a8c58856f0adc5e48c9b01e23344935922311661bac6ab42b781e20adc3598d5a856f03c46688c9b08260f7439b876f09fe02cc8978b79087e35344cc8113107204ac81c42b181e23344195841324d6202c3ff84ff01661c845bc81131a9908be35980f181e22c1a0e8c4eb2d1d03c607881d11832355c1178d5b0dfe409445c877b0562356490b82b712be2f22158cd57045e356c37f81d11832409445e87e105622f246af8cfc856303c437a8e00845f03c437a822f10e60ac46ab40f1845e316403e84011ab603c46ac83ed1aae0e5c3b6880719fa2f2405383a301623c7a078cd57080203c46ad440193de074460c8c5907da01f45bc820312863652117c1d118320f541178d5b160e100462c807d1aae2de437f839704063652200c22f1ab6074460c840107fe35645e489ef242d08be6ab8c9b071e08bc158c0f11ab108be0e88c190802100c3b68c5917920c9c15891b51aa503c607880b31a9907460e88d5b087221fc11781d12be6356a117cd591a9a03c46ab41d1960e07445bc807d2b0e0ffc2008bc919361c2c6ac822f2a42348a0e8cc9b03a20f54583843118b2080c67685991a4510c60e883d5034e2c1c2008d590862354c94288b3103625920e8c1a70e962c1c233833326d6056410194371ab210c42fa81d1068e3532233c1a7160e31643b1838507da35641d18771222d0d1e345956906661bd414e87390ce225dc18e932f2aa64b3c02c94db0db227ec18340f181e2356c64d838f083e0d1c5bc88ab1182206c23343478a2a1cec00c8b0681e31a2428a84ff16f21b7464d838f07d210740898cd1068e306497a8bc912ee33f4282850718b21bd4199959707fe179428c875901e2139228cc3ff2b2e0ccc37a868912ee40cc8ac92ef1d56165411580590e01141e1f7934b24f6)) (q (ReplayFast.packedGroup 6 0x1a640f80011bca01342e385c501b201a43b9406380c601c674685b51d25018e41088450002379402d851b0aad000602d85c50b82000474280711ba20384a278515025a3a244e28e8b095e281c0388dd101c202fc031412d80c601c46e8944f0a2a03840008e850b8617041a7882d10420e9c05fc4e7280101c603180151c060004742803f0b8e171406b807103b636e4025808b0ee6207c09c841280e3018c0008e8500b6170c9b4851500e220b4422834f1d1214bc74584af09ee155a038c063002a380c06b80011d0a00fc2e385c5104204e4745852f1d1201443ba8069811602246dc94091b51018e03480631c06079c0f48e811d1a04b46e8944f00e2145405f8e88825b01a40318e0303d23a340f28db900023a140948e8b095e387402d812d10421f140cb83a480c7000474281291d1612bc70e80631ba213dc09693e927f1018e0008e8502523a2c25780690b8a170c2e0944f0a2a018c6dc81f11d0201c47448469105a208409dc4f3090101c6a278e1d027603440388e568277513c28a80011d0a04a474584af00d238746d0813b0dea26041a684511cd1018ea27851502823a340008e8502523a2c2578069034e387401f805b1b42171c2e285c10096032409d833f0dea018c744853d0a6a26044ed834d1c6239a4135839a8283000474281291d1601a470e81f31b720f944678dd0825316dc74940bf80023a1425485c308d2207442f8069034e38740f281e71b723a04262816e80d338743218dd100d23a2c9f184631c0602fc74640698c8637440008e8500b612bc27b812d104220a442287ab0aae4fe428a91f11c0500060008e8b00d216e470e406980023a2c03493e308c6190c7018e8d1ba202fe0d7819704b501a60008e8b00d227846e84069834e04a474481411cae03440008e8b0292016c0cb820b0f8620ac3eb81ed09ce16ac7468069024e00c42424069829217142e1851500d2126424d8e8f00e6131405f8db91c8209ec4cf41ed80b6069c10587c50f4a1f0c41581490b8a170c0b693f901a6380c09394cf03ca14547468db9098a126a094c1411cae03440008e8b0292271429794e301a6038409484e71ba2069ca4c40018282395c0f68e1d000201540a38276849b06bc12d40a18b8a170c25580a0843311b4a8c85df29ce181c10c929f0cbd02fe2e385c3049900060a08e5703da387405f80011d1e0a1c13b424d849a0b6416d8e8103e236e2000c25f09660004720827904ef116c7344001834e034402d80011b7207c42298e808003013c2e385c305b609343eb87d90eee1e6c00080b6817f097c04081ed1c3a050472b85c70b8a45fc09186431c0600a40698dd1017e00ec73484a3116e3a3c72084b3009e030449a8db901161dca0f6c1411cae016c2e385c5028a239c00a825f1c0607b497386430052034c6e8803b017e39a425188b71d1e3904259804f018236e4065808b22cd02fe6e880290b86170413b8e8f05020aac7188e41068224fc16982db017e36e213bcdd11c0604cc43b824f8f4a4e520f6c0151c06097c0a281411cae171c2e181dd03b63a046dc80cb05be263c3cd87d9105e09347208279055639a40998e8e82831a9474940718a2a016c0a184d9067a015413b8e691d1e097c13e8e411c6201c474580ff8e3e12cc2ad8132801300ec27a861b2416211442480090f4a483c1ca80fe80e300f42e185c100d201c412788328277069c8bd807d09ce0bca09cc4af025904ce2e185c10e3e09cc2598622825b17142e084f7090101c62978e8900a2016c03484ad106901be06882771cad01a62e285c30a2a14bc74484ad0931016e02d8e1d0262379409b8dd101c204f4734813f1d1601c40968da10b8a170c2e0944f0202271428a84e70a063a24a5e8e8480b701c403785c50b82016c00a8de5025e04cc6e88e692a8a100427387d51052101202dc06900e21714701805b1cd2050409c81331d1637446f289330c86513c74681a703b614542978db91d12018e26281ec80b7380c1fe8dd1074604bc6f2813b1d16035c034806300b601bc6d085c70b8a170419f86f501da069c0ee81db1d0236e404587750ef21e643e9898f299608a41698e41279e38c21fec0711b4217142e183fd105a10546f2944f0bd6145437a834d093226047444415826a104e74585bb1d250ff6038806f0b8a17043e6882107fa17ac5268de509ce101609a84811d16140c74243fd8b8e170419f835907f910062e385c11cfe21e419f83fd845238c2051c0a30c8a36ea1fdd11d03963e221f6d0c50a06431a1f0c64307ee150a15bc2b70dd50f662d2825a87af53c409f81310a450e6e9c98228860713d40d093d882bf0c0c58b855916322b7447a88f915921dbc58a86dd02be489c8af8a9b150e226cae989888607543c4f2400592960012112c5731625023694288a922f2206445788631162495437284150cc20c0c147867f0c320e6c3a788692ac20234235822487130c7414a9658868b0d141b0c57109d10d16630834519ae2c4403e8b7f07c20d846b3434581d656046b443358b1656fa17dc3892606190c9f642af89be0cec36c422f87f62b441fd83971559081654d8ad50bfa2cba075d43705f60d14075807d156a2c341cb8771040a2a14b21873f086e2c3455a8397074622fc8904205855e4cda075c221045e15d412d82fb084a) (ReplayFast.packedGroup 6 0x262d9800880bb43f419e913e80a30054834400980a244dcb2d90a100120174b2390690d5e241489780bf015a44e409f820b0f861e5c0508f9301160f8c16794cb05a643f486f8283286259a2050c1f304b501760289137001201740f98df680bb014489b80f9227202848508009017e02b402e944f017903e6028965b226d01462d58009289e44e425590a1027e014400480bf015a3f9405e964720d21abc105824f0f8901be88b826b00dd02f689c8fe509ea428401d911708b643f409f80bd241e53c491d87a706bd02f688b826504d6437c861821323623252037c06f2185002607c80bd0a5614e489b90a1017e02b488b8fe5227212ac850813f0a2a002207cc5a3015a14542958539226e44e425580bd1fca44e427a920b01a64a9a05ec0e10a6614ec74b90a1017e02b428a852b227214e489b84ab017a04242738643034e0bca05fc0cd01923cbca7b8f92817b050c070812303ea3252056d0a1015a190c0f480bc815b06140cf81e91985028603193c481333f9436b94a080e350247c9406fa22e3a5c132826f04e6437c87e82b5227d01a60c393c720d1019e243951d0909019619b836480c712ac257913708da44d2030c14b00a9017e00c8c8c80b7136c226400182523a2c03280011bca016c6e880d500c201342e385c500be007c3d7877500c602140578da880bf017c0008de500d238742d98e8d039607046dc922f1c05018e0948e8b0002379402d8dd10f4a0c0a02fc1291d1601940008de500b6374406a8061009a171c2e281a7003e1ebc3d28775010a02bc1818da880b704a4745805f00b636a202fc05f00ca018c74280011bca538c48d93c31d12387470184ab03be01ba02dc05f00ce38c4038805f00ce38c404c80631d0a00046f28da10b8e170c734805b1d1e4f6c2f3803308e211b41a986091d121b64255806f0c0a20cc72087db2389016e032805b01fd02660318e851b4201c4734827304de09947478e57056a3902038c3591499019e033826904d6395c26c8e6880cf01940008de500b6019c74784b301fe39a403887c91d2616f42d88e1d00163a32038c0011bca013402d893909b2395a033c05f00c200046f2804d0b8e17142e184891cd2019c70e814b2a8a0aac7018e4101b20224af3826080cf019403080631d0a00046f2804d00b6368403480cd0336028408d8e8906e60864720405f80ca018c74280011bca016c6d085c70b86170427380991b52019c70e8069019a066c02f82f304163a2403984b30f861f142368e8f04321f5c3e694cd1c8238c413082291cd20cfc3c4406789ce02646d480671c0601940008de500b6171c2e185c1029639fc02a833f04be01c471882290f961f543eb884d0aae12cc74784eb055639a41308e4080e3097c032806100023794026805b050209fc13e8e8f1cd2395c06788a480cf019403080011bca01342e385c501b2019c0448e1d0eea1ebc00f81c100e102660318e8509ce019403080011bca01342e385c50b824f0c70180d900ce38740a5899307b602bc0588e3104be021415285da80cb14540324067855a01b42f1405f8956017c037406580c63a1400080bf1bc901860318e850002379401d803d0072019403380611ba238c46d489931c3a01a404c8e8b015a139c0018515017f147495f8e88815b018c742803b1ba200f471880391b52026474585c30dce00046f294e30eae4b349d48e8928e61514747851d1cd21c7c5114099829e140c3ab805480eb1c5c2b2406f8b8a170c28e849880c717142e0806302523a2c257813a80d300046f281a9036206d47018db929ea3a32031c03f104e207c41487db0f56018c70e806900e612bc2588e8b1d1e01bc03a8dd080df1eb40008de5009a171c2e280d500de1dcc0d381b1010a03046dc4075800237942e385c3029e12241558e69238a3902037c0011bca065ca4280f9067e0e141688e6880d3018c70e881f0f5a209c3e98829007e00046f280691d16026408a8dd1029e01d4068806f017e395c7208e0302f602b4734407580023794026805b105200fc03a825f00d23a2c08a8dd1029e015208ac0631c3a20a43d580011bca016c0cb8512813300046f2804d00b606a40d881b31c0636e474082f51cae034403a826304e209a47208e8f042e38c2034c0631c3a20a43d580011bca01a46e880d509ee065c16140698b8600046f2881f10560454744803f1052018c70e80691c061eb43cb882710b61f4c026805b0132053473481331d1e02fc03a826b04ca09bc7188e411cae084c3038a0f110a0b4c1788e811b7206cc6f6800d016d045628e834e817f171c2e0806b01a2033472b8da92a1612fc15282271c61026601f881f1052018c70e80691c062084422847b017e02646d4809109ce152c0008de500b6266ca88805714f2534c2ab82a10a360bb47464099807e207c41480631c3a01a405f8e0310461e4c41087c500b603342a5847b0336535ca88820b010a069c04c40bfa78e380a034c7ad00023794026805b0b8e17141f381a901b224c428a851d0ee63a347448085011602246dc8da92772030c0fb8e81022a390417891a91cae3a3c068827100e9018e41387db007e02fc03184e70b723a2c27b8dd102964f1c0348e02817f00046f285c3095e12c42548e8b1d1e3a240a982ab09d653647208e6904c238c2031c0630825)))) (q (q (q (ReplayFast.packedGroup 6 0x2c89c8001001240e47f280d50b66386404c403f8012013401f800b1c3216cc028404d807e002c89c8009207200047f280d5025e0174031804d04be01a42ab8c5d108a1e9407e833f00de50e45f2406f8002502436b404d807e01740059139001240e40008fe5025e00ec02682f880c700fc02e800b2272002481c80011fca04bc01d804d05f2445c0059139001240e40008fe5025e01bc89a96390aae210c42287ad0f4a14441c3940680bb002c89c8009207200047f280d5025e01cc25784b30956018c89a913f226e2f84275911700ba04643da87af100a1e94a66927d176a154c1cf405d801240e474b83730432437a01fc00b227200047f2803f09ea002c89c8009207200047f280d5025e3a5c90580fb13ce12bc25984ab00c61e8c0d39135227e44dc2ef87ad2a32144410c90df06f20dcc8979117114e13ac5f2403f801644e4004903900023f9406a812f009a145428e913700d203ec3d3803f292a017201fc0090016386401f85b3214100fe0348009207200047f280d502da08040049039034e2f940d481b320d244bc01f926080d3002c89c800109ea3f92005c00b0b7242840388009207200047f280d5025e16ac5f0913d0416549c3e191350f5a222c28a851f257e44da028c00117c1002e2dc90a1001240e40d490692142002481c8be5036a53d489e400180d2000402890690b66551473f800b001216e4a618e1900d6075c89780df02be24acac38a9b08462c62035c25b170e15dc5c040698002014483485b300120844b1340518002002481c8051038201aa028c0092072036400080510b72000400490392272007c2d98e1880a301a4028913880d31ebc3dd80691f26002481c80d9000250247978089031e05a42b3806b8b6644f2034c001029601a4035806d018e032c79790fd067a01d489a80af00aa02c4165802d0436121a03ac00102960cf489f854b0f6a216c02a952d04fa594c86185d50c4901a600490390f6600040a5806921fa0cf489f94a7218609f402a4069801240e409a879d0002052c0268ba721be0aac89f84b304e2529ca4a89af218644d44c98f2e807f0e2c17f80ad001d002e000803f00a2002c73f80bf2a89002e01f913500a244e42578009207241a4005913d09e627f2028c5b9000100fe00085b90012002c2a0846d10ae1212005c5b300030144273800b007e3cbc37785ab214201c42c28009207204c489c800129ea41a40d482ad02d6145428e84c1226e017695f91348003002481c90a102623a540008f9317ca24a4043820b0f861f143cb923d017202ac05484b70d0a130c1458647244a131c255851d05e500fe8508071001240e401f82ad00d100fe00585ab2272002481c85150a3a44dc95f9135007e12bc02e8069a78641a202ed0a100e201442738009207204c402681a9030e1174a7894a50f8e097c42394730aba0e4488b4051801240e48508131009a014489c805d00d241a40d4807129c2529410585150a3a1f1c3e49137108e4afc89a88c9292a0e4412f9473222d01a6004800b29ea2f9402e959904b607bc64a405d801642846ff80e328ba566488b86ef0662024443281750bae12fc22d800e80a3053c8508a9f20d201c4004903929de0ab2005c5bf001240e48508071001614542af8a9f055a41a2005d0a100e216fc89e805100ba595489e85bf214201c4028805d0a0644d40a78105093e002481c90a1227a06d4098802d00d23cbc377800b0982096c3e2816b247a41a4055817d1f26561c0614069805a02ba02ec5bf0a0644d48508071227a002481c91370a3e0ab483493c3001240e485081b502623cbc377800b0982045a028c14f001240e48508e97020e2a7c1ad803120d2014489b806907f1014603a84a680130284042805d017a01448508009227a052407a80f92606513c52581271fca41a40698137024205b47c980d103e243f4897817b0979021602890a100e2033489c80f909ce02ec04240f980ba01448508009227a069c0d794c120d10216066913901ea017402890a104161f0c3dc944f1496021207ac05d00a2292c6ff40cd80a200242a585be80bb014400485bf00a2428403881490abe033402e93e300a2428400480f9227901760288149019a14bc89b851501760172066d0a100d22f8205dc14900a2428474b813d026e445c0808fe480bb069c05e80512142002489e820b0f861f243cb883b0b36159c83481e703ca44bc7c983ab017612b416f805c817b01448508009227a02f47f2813701ea2f8403880a10a5e03fc89b81a7098a082c7c987c303ca033207fc0bd00a22f8407a8009227a14bc89b84c51f2603148fa821c81eb014400485bf017a01445f080f52142002489e94c101f3093483440f580a202f4004913d01ea07947c984c5226e2f842528a4f191903d60d38051214202f47f28137030a01c410587c3019b1ee4042cfe520d2035c0288185001244f42b38169010a02240578f2e817b51ec050855f289d01c606680c900e23cba050c0090b7e014602880a1001244f40ac8567017a25d432185eb03ba44bc3b28154817b00240508159227a159c2dc9139017a3f9432185eb03ba44bc3b2930f085502fe37a92b8817b159c07a84f500b60ac2056c26321bd02869b4823f20d216e489c8009227a069c0ed8f930116513c8348fe501ae25d49ca85672a09) (ReplayFast.packedGroup 6 0x25dc02c822b2bde0a5a002c02f066600141e88739006626149e19656806700dc0178675066600141e891af0066009c329809f007a1a841b280e304620d1c22381e702d608ac9e788f70c5d00f671583a8805f00cc1998037007a01740178365147251b41439688805f00dc01e805d066600141e88033245e46bc22388550e7200bc99e918b01c20c1a017d1af088e215419986f52b12251c183833d028251b4017405d8e7200144c2833307a246bc42a84470cbe48bc0868155020628e201ec037066600141e891af004e05b201bc333000a0f448d780270e721a4c34f89dd006e561c17681e70a8205ac94f82570bad00de39c80050d321a943498333235e00cc453805502aa5b4a002c005053a111c002803306664c3c02a80370fe5006e637827f054e01944ac89671556112c00d403781c600dc13f8366800b0ccc37a80790e2e1bf4150829d2bea0a6415186550c9e0a240198515004e0204002894b016250dc02a85a30186097c0a0811f070609fc143949b06d613b435392b9245a16f423d89f51492139c097803d00ba2974099807a80bb27d4524805d014604cc5a3844b1bce42647b784c5048d028e8408f71055241ec84b8f03010e0b6c32287ea80bb04ec09e80a315360174b48413d932e3cc209dc13308a62d1a097c12f027604f47888f0f08963c2a09ec4e70072265c1f6819b026504ee85b8459218104be83b9079089641d208fc3330282097c002930f05420a7437a95f50a2a1a841b293c70502139c42b922d03a629244fa8449101e37e414d8039132d03fe19981410df1020632786550666047c1b287391386009c0198299053a29ec09783c908221bd403c87170dfa0a8c144943700aa1e3411a808107be0e3c07f412f8caa193c0ee81e30a825364b5a411f8caa193c019946d07520a1c35385bd0dea00cc32783a90666526c1c183c9082201e438b86fd053a0a6415182890e9202068c6878d00f72a6c02e969115260c3c102405da04a22e43bd83df00ba2c9c375895880bb4e0436f8b2d159e2a340488afc80670ccc37a80810066051c32e82a305420a7403c807b0e2e04bc08f813d079228e437c968f29d604ec0a6815100ba11e4061853703f104ee14c813a827b047c19986f500f21c5c15182a100f60a7414c865d000a05bc3508365029629ec09e416f823e1c5c32e80810dea054475595a9027b5a3ca7584790a6e58f2097c147053a0a64019816f027a0544ad48b390dde04ba09ec147053a0ccc14c80330d420d940a5813c82df4b6c0a3c33307a246bc0198027028e05b617681d70b7d051e508833307a200cc04087392b0e28e4081868b245e0c1c34e8985013a477c25d410386660f448d782ef0426462cb2e8347047500ce01383330dea1ce434986a50d3e1a64019814d028e0dac08191af07a2277404e816b2b0e03041838213231601ec990416ba79e111c98a82ed02d5040e0a3808105320a8414e8bcb04724c548d985b10a8100ce34c8693004e0ccc37a87390d420d940a18103138600ca0b5d29f0a8100ce34c869f0d4a1a4c04085b1131a1504a718239128e00cc98a84a082d300cc015821509762772080d00d2a4a408a013c33317da053c02a8333029e038401385b72d1e0a1c456402782d20ccc01391af07a216e49709261278616ac2db86ef020105a61998155029e0384013868b053a586c183922f26d5055613c827506c903860a08054804f0ccc37a87392b0e03848d7930f000a19741518155029e4f3401380c30a4e16e42d58a5482ab0ccc5f6413d94f62812070c33317da053c02a81410b5616e4ac3873907ee038409e41418506248a070c2a30792030c5d280e103f104f61998bed0b6e0f4409e813f8abe2a7a09ec33305da16e421d94350032323423a413b86660d9421b8a7b18860f44199836514f61a84b47828100aa052c50241398b7a5a3a09ac40d000104ce54d894d08362b52097d4472ad20ccc54d8a0b2bea0b8a096c1ad06a1001e25780068253190c4d34127aa1e048e2b883b8823705440844119841a16cc08d8159029604644be825a8233046c0a581530246046c08c80d90a36007c3d787a502964e542de8ede8233046c0a2814b0232096a091ced9031a096a08dc11b038216f42d98f38823705140a8814b02a63b1c7748ee5272a13d43d5884d1dde11fc34f8eec823306347634117853e273c4c58308822b04540c7818d1dbd04567dc81a11df504363248dc6821301f4107410196fa096a07fc39915a503f64b18cc081f716940bc40f9ac2a426a07ac3491b3900bea74802e802f005c57040f38e6e127206fd45d2cfd03560d38199063206040c540cd925e2bd2063d1df090902fe1fd902c817b070c0fe825a817746341e540b98ee246d2056cab7015a2af42b98ab0815b543c26a8ab4815715d42bd950f056100c61b78105021a00c426f82fc81431a6c175409980ea18d412940918e165482042c7370b4d01d63358a2a80bb0eec02e40738d262742026c43b009901c6068800e80df107c189406d8e720aba034c2e912810196163896e80c7069c2fb405d879203ca028c2bf0a1d013697e81d926ad00be1b18107005e5a6c032403f8abe215a005c6c50d9e150a004c1db2d59000601f800100e24282000c03f1d2e00047c980c701963cbc87e869501290006a04803f00da)) (q (ReplayFast.packedGroup 6 0xe64013857f00322d32032c02700ca2eca042c3ff000501ae013806a810305fc528841706e90136026905e80af015c8058f6d03924232034d2c52251009e01380810ee201a42d780a1285901a6013877106de543ca3191b5010a01a48ca848b0146027c07540a3804e16cc040877106de0b9435d913080d3009c3b8836f2a1e518c04091b5010a260c2d2805b07462a6c216874507aa122caab80eb15b6261c5634027804e028c3b880810b7e169407d91df2a3619bc344894f0905009ea8780270ee20214040836f015a46d439a848b014616fc2c285a50b42096c034866f090621fc1b883d5016e02aca0e8a4509f2280a055c771010a02041b780ad0b7e16142d085a504b646d4034848307aa02dc0559556816f02141588af701d62b6c5828b0d02ca135c25c83290e060eda055c0850ee20dbc11740a38b5602043b885c901431aec9044027aa1e0214040877106de009c2d2825b0bd6042c01480c1144d0216040950f01660214928807d015650b4241887f07720a4c35d92e92262049c68b8c4d0a9a03dc1cb80a1086a29345d640a1a8c6046c2d78fd8811f44ac2b3906281034944040942d0de6023c0758361010250b4379808f01d602842b68af1010250b4379808f01d615b492880a1015a134c36d873101721bfc57785c10906100c541928915850286040942d0de6023c2b880ea811f50b43798081011e048c4aa408f81720204928942d0de60d14050808f07722c3447688f1030602b2047c77101024944a16808f0cee1d1c1ea86f3068a1b6c2b880ad0652134c20c89130d71028637980a3014215c44aa40a387722c22050c57115725904592408fa4a2101c241408387e20fac0564081810602e43b8836f011e19dc40391bb010202ac05e408f811e16143b8836f010602840558d1b189a2d9c4fb8d168143023c2d9808301721dc4a87848309160282040c0811645023e3b8836f0172020ca8782b10916023c2dc8027285a53f4473890902b62a8a047c483285a1b0c36086bb0ee202e4a87848b0106023c05180b6817b274c68a8d1b189a275c66481831a2d02de39a83e101620dbc3378407007a028405582b316cd02860508aec81471dc40418735100e028c2218a14814705e422280c5038602f40558b66811f1dc42df848306de02e4a87848b0106056c15e814f0292212c04780a3100e0df458d8ab7163e2b7c0c18b228147056c2458da506de2c8c05680b106de028411082930146037cb3740a384b62bc41cb8630814302c4337836f0156311c12d8407007a02842608ec5036e06ac79a83bd1df502867cc81b7035645141de906e813f08bcaab408381721dc4928807d156e2c6ca8782b115960e1457683a308fa122c8924081956e2c7c158964115bd01ee0d3815a80f30e3c9c0406da46e1d42035cb0b0269019653f8577176101862bb82b080bf0f7420b884f09ae5884454863680bb2d441c78b8480b701f411740598f3e0c2a02bca3b03621fb2026c04d1eda06bc7c6404d83560714848403386665782018c64301d24d9403a402f8c86016c095402784aa16fc0a58030804b009479481911ded00960d285fe8037009400d8cb6804b32b4a878c9d0ae22b3200dcacd0aee32b2006c739012e05cc04f8855088e02841834005846a0152001c003001a006c0178005004e16a42df400d801a006e0018333003603fcb47802503a257840198364804b006c07f80032d1e0a8414c82a3286a00bc00283330dea1ce45028489050e0dac11d965d0e321b6402b928e8037000c0138333235e05b41e8400da32a545435040038b6216f434c869f0d4a00bc002802700361a840128125007a31bc310804d00b20034068829b08b209c441e8101222212cc28d8003124a2e14a1b84e702c21552006c2f7145a46b4847900b1c2e3db470d90930966146c0658925170a2e2492587870e3a1c6c00680dd01b61e6c44995ff016d016601380050d4a1a7c2de801b004a1a840928699007a31bc310804d204243bc28d943700d50136026805908ae420c80488a127dd016681190f721f61c7c9f7404d88aa116c84d810101f24fba01ed29d13660312012c01b0d4a16f4637802f000a50dc02f401b807a006cac385bd0d321a4c00280270dea1ce4026809d2c7627c4164802503fd0136ac383330dea0f44a0182a309c2030c639403da86e4a3a00dd4370b7a1a6434f86a50d2600bc002802706661bd49b592a9245e00f40ad804d06d655542f78a392bc62684245801b07925b4a026c333005e4dac013803d0d321a7c352873904fe05a406382cd047100f634986990e72027437a82c913ba0a844a484e080670a04030402f8ede2434019802f004e013401e80e30b7e1d7c3f9403d805e00cc0138059007a4b5a02cc02f06660d9c1b5961b0e261bd443980272b5201643af91af2d1e53ac162928e80b300cc01385be809b00bc0198333004e0f3401ec75f0b7d00ce199804d2a2a5782017c333004e1bd439c86d90066020c0b184dd235e10eca8d80f30fba00bca8a850a805f1ce419986f50db200cc0418163235e1a24017961b007a542c43980590dde1964435830f152215cc54440598e720ccc01986f500da1b640418163235e1a2401e92090be61a74007403d8dea1a2434c80ee806f08ec51c40338dea21cc947400581660012017c3330dea) (ReplayFast.packedGroup 6 0x2554ab2898302be096c1f48ac500be2b2a035c76f03f9006e05b80b3003602dc3b780ab259627ac54d401b816e02cc0af801b00d602dc3b7895507ba0004063821b0c2e02ac965801707d20f1421f8acf1596083426b85bf158a152c2c38840815702dc0558016803702dc00d808d8166057a00dc0b70ede005c54d806b054a25541ee8515087e169496589eb07d2006c46f808d159d02de4aa89b7153625541ee828f0d062a741cc406b816e1dbc03540b7899225540fe828d133902ae2d2843e813f2a240978573150501a606a803103a1017637a80ec80a310e400bc0170ede260c39b8a150c7e01440354041835a0ac200bc76f0ece435c00b80c500b9005e86b80510ede48a43688069016e005c8c380ab21c1005e04f876f016e429c86b86bb0e6e1b4400b82fb207a04c491484a5228e0144034800f01a2062c10587c90156438448c8895219601048a640ab815615cc5a68b3f04922da205bd0d700a22a3a00bc76f0da248a486b8051002e2d744ab8495151e12948a3409f8ede16cc8fc406996be2e045c58b4316e22d4c2528495084e451a031c577190d01763b786d1034e018c028817880a71cdc028875d012a10ec21c876f0ebe014c2df87152606104405b8075029e59fc02cc3bd0006466a029c05108761b2435d85b92a2a14340b640518ede1b2c028935113064834a7a8d27053a1a44389805923950146028805307464b5cad440538ede47e438a876f09f61b2c04f805300d201741ec40698e1e04b202ec6cb09f6027c3b7805d0315014e02884fb0ede014c389871526d247e42d780db094a01a206dc32f25ae029e0da822e80a313ec38a876f014e011c9b486cb013e1c4c06d82e300a1036e693825c80a301440cb8a9a814f1dbc36584fb013e1c4c38a941d25fe0b8c8ca876f0f9e04f45a18573167d018e096936915b1014e39b871500a61dbc03184391306285406d8bd10ae60a4a031c71500c6051c0a4829280c71c543b782030ebe10ec39b875d0e26014c20880630ce228244bb91550422029c25a80ef0281029e7bf90e521ce029c2628b6f19220e3c0e590dd283a407a077c30d02c21a8c1498213194e03bc6ba8b83071e02d47c783b307460f54001421384922d4405a8f9b0bf23e820b0cd33049232420a0c76f0e261c5437e800f2d060a4c30b814105ba0b6c16a8dc91b8a084c0b0824901dd084e333878b10fa21bc43188b104264a1c4d88d74842732a436e916508aa1c8a0a0ce531efe43948738e4f05ae0b8426281411a66199c4414211912a461cb444063975e2f5459b838f175e2f4c5ce8249178a02d403190dd111a3e3a101c76f00a61c5436584fb0406027c1088b9d166e4b0c5e242118ede1c5496b83a30bba4482101c203084210745fb42039682106c5a840a7970a308405a8d34813f074c93083d280bb027c09640538e261c5405382930ede243402e8053195205845648bf70dba080c1884053842210741878213024e014c58a83f30765084e6da857f01dd08460a381498afe2a6a02ec14916a22d045c2805d0ad5029e3b782a5087202c438a829323ce16940538225024d029e0538f35032210740c542058d1619c44e1838883fb03fc0f9d6c3164507c656a81f1010a02b20f8c67101fe2bd4333831d0d160a6439c86e907de1cf445787f7275a087c4e1965881bf332406f857715ad07b619395fa83d303a4591415382a6083a074c72701d1077e8399045037a3e7a08dc3570235076e80381cb1ed1008e0e5802283a70a7496c41d181aa069c07e89a1048103d6328834b20cd009e01380f48387009c4e341b5804e1df20d8c027071906be0138c04835b009c52041a1804e0d220cfc0271a91066601383b0832f009c3fd4019804e00620c8c02717e5062e0138b28830b009c6174183804e2d620bfc02714d505f601387e482eb009c1e0416f804e0f7a0b6c027251d05ae013891082d3009c4b64165804e25c20b1c027081905860138caa82a3009c613414d804e30b20a4c027170d051e0138c228283009c69b413d804e2d1209dc027166104d60138b20825f009c5484129804e2b4a093c027162d04960138b0e8247009c596411f804e2c02086c02715e5042e01389148207009c6b84101804e306a07fc027166903ee0138bfe81f3009c61840f7804e3052079c027186903be0138d7681d7009c68f40e9804e3642070c0271915037e0138cca81bb009c5d040db804e2f5a065c027164d031e013840a81832e5427984f51fcd02f6138826720a902e60138b0a816f165412d4017802e2d52055c02716ad01ee2d8807a81473fdc0c78ee28143009c20740818dfe10cc8c184cb117606c431d407b8b4601ec04085b3013f027c00092e90142339ca7a87ce81434ee466187ce813f0f543a089a880f7020403d85a3013e16ccb3f409fa77216cc513407b8b4604a42d0807a8103009c2d18b2880f70514a7e810907b6004c0408643088617ea032c06507e619a403d809f15a253243408ac4813f019403d83f30cd215dc6589539299101ee04f807b0aee2d4c2cc8c9280f7019403d809f0b0a157c1f9866900fa02842c6828d10ae31ec12b8cb10fde32bc36e921723d62fe42089603053a0794918831f092502866498577013f2b2c2c68ac480f7009c04f807b00321afa03dc8910e9601ea04fc3af056e))) (q (q (ReplayFast.packedGroup 6 0x4f3c91e90dd05b6003c15d80871e4d015e34986a501f5013e042817d0086111c18e885501f500c6042807d01aa10441d180a7009a013c03481cb00ae053401886b0809f02141d180a7281204b4463404d809a16cc02740699e8206340d18f5d02fa3e1a02bcfa7031a068c7fc817d20550136042804d00fa035405383a3009e04240a581451fb640c40348f8d00ae068c8894069a8121cca02bc1bd0392417c0be911c809f02141d180a7009a01f406a804f00f601a405a806f01b2015c1de84e3034a068c77f89a114250366a0486cd0ce502d606a8729281210d2037c07d00de0354071967b00ae0ef40ce95ce80df035433986b12812015c50983bd032a573a034c07d0bd647c4358404f810a0e8c053804d00fa0354848804f036e06cc7c69031281217ac0c9404f810a013405383a3009e01f406a911d077a04b4034404fa12201f406a840920be17ac0c08fda809b02141d680a70746010c02681a7009e44ac03781330a0207bc0f181f503ee418c84a90331f1e03645cd808b0192484a037c04d010a013c39c8437063a08145e189df2cba0db2027c04d008602141d180a7015a0a64027868b063a10dc080404f80d6244c0d3801d02664ccc45d88c10ffe218c40d80db009e01bc12186e30e4a12ccb4b812911be02d206dc6831b9601ba027c06b122604cc00e80db009e01ba06dc5b121b101be341813b09fa2bc2027c267009e185c99988c1103622ec4318913034e1b8c39284b300de04a405ac8db00be062c1ce91811b2901be99988bb12261ffc382806f0ffe0e4c43186e312261c9439781a702461a1c30795b30d96049c28b811709e20f541768e7480df0c9c37188b90ef622ec3fb872f019a0524037805f01a218cc0f6942f04b1013602180850746029c056873901aa02d4035891319421d4445d88b90fee1ffc43180eb0dc61c943258617009a12cc28a8147064e0dec12195b301b62a6c22383931cda048c58e95770281036e4cc831d253a036a0a3c7511176218c392864b0966230440d812911be236c565805f274601b42b7839d045903ae09d811115a1013602180850746029c02680ea825704ac0b6404da3e24da406a85a911fe0132075c0b500d6328448980430ea2230440d80d5010a0e8c05385a9223a111c42a831d01f60f540be82c108c102d604280a7074644ac0218085014e0e8c06a85a9016a418c0759033035216cc84a40eb8a2a17ac23185391fba44a489380d7047902d604280a7074648bc06a8f8f0b664254ae081ab0bd6118c4e6906323be0542021c0850e721a2427d80510ede051c3388a0901aa2a6c1d180a7015a39ec7c780b5158a047c57c8afb00860e82074c0e90aee15d4075412d877a50240964151a5f605b208bc6830e9a230440d88bb10c605ac09d810b08461b8c1cb867d12c20e748b183770a9e4602080c69f010a0e8c053807d034e25dc33882990e7216dc2de89c32cb204049e7813313aa3c8486a90eb223e446c8468039019e013c01a41018ce22f0c08b836d2b4a387c0b640fb8532595c39c8671138503e62478da681ef0ef400140c78ad207ec06a405380a6482205bc0b702f2031a07ac0230376073c7a440c7818e03dc07c81b1003602dc06a80f506420f3a07ac101016e035407c81b10bd603ec07a410181f22d2400d40fb8eb6110a07cc1b1003603e406380fb20ce04240a58e2c81f706c400d80b701aa040407d814d828a0422080c1b1003604047af9409029a052c1e5414d816e083a080c1b1003602dc06a81c1021205140a58f4f2812062207dc1c503963fea07cc0c70b6a03de0d8800081e701ec2d440ab82be02aa06ec55f25720a1428586f504a1010e36e86e90a8d007654d801d09f60ed454d801d0082007402180dd083e019206eca9b003a353c00e8043011a007454d86dd0cd2058402f93a100fa0074020801909ce1bac45788630dba017c28a825717f625a437380cd060254fc99382090f09010e54d807d003a06b4acb8dab03ce006401f8040803b007406e8a9b010a01f200ec01d00322a6a00ec0430666313c07980fb0e72007407c815115360fc407b814d267a15c408040f7953603cc1c781af040e0824385851502d2059493b88bb1172230443191e11036117c07b858d097215c42488e150d5618720d7c9370b1a03da0d6d2d7008506862c68dac833307540bc4197873204a20c5c05f148d058602f91ea80470734011415f8332070a0a4c05f2971051e3b7897e82831ba4510402b8056278a090c1b90241033620f80cc827b049c0898128826311b42f440a9898a596c8934087a8fa02a4831808705ea3e3a096c2f5131903c620f88bb11821ffc40d837b08be090c186920681df452c7cf81c92089036e32e968081ab062c12d4041808215dc2be80f080c315f4030404180360104030801b0afa01060d085710081008600b876f01662434010801a811b02342bb809e819b017ca0840b780fa006a055c0a1000102362668a8880bf0f5402f83ef07ea000c056405f87ea006a00ec41f01f5006e02f801b0276255408f8135011a12e400b8411003a096c19a88530ffe04a4195895a803b1dbc00b843d0b4a0074094405f803606ba00ed2cb153621b4091401b92aa007400d86ff08320f743a586dd133a1a0496086670199006e00e895500d626e400e86dd0036) (ReplayFast.packedGroup 6 0x37042fc832c809b006c0268333008e005c07f8135009e04ec4898129071e107c0288a9b053a55bc21b956902b20f5408f91bf03421adc0784051808e005c07f841f02760e3c19986f5008a04bc2e6889d04920f5409187170852182c08f8159099e0682027c047026a013419981a7002e03fc022812f02d6042c09387090b12065c20f804f15361a0c18788971022091445e88bb11821f9c41f88631036487c09d838f08ca03241eb854f0d5212b4290404f808e04d409384d7002e03fc384956f02b2068408f404d808a0284023812f010602b400b80ff0276016c09483a32c86107c88684371535012e0ac8006808f011c00d8011013d011e02582a5008e2b2c032856f158d012e0258047009a05bc37588a922b625e443d404d963e011c36e809115f5012e02385150096006c02f804f034e23f44808acb0022244c58f841f15124e841c780cd0602013415c80d1062a1552027c0d50036012c023874b0022027c58f821d056d012e00d804b034e1454023801112260234a5984e700ca05bc026c41f0cd2017c36e8149071e03349d088af0572117c068886305e612cca9f404b8036004404f80d5008e164415b816e808f005c0f940458022006a01ec055063e024a000ca5f007a4ba4000404387921dfa000c5b10b6600049e189a8807b297c06a85b129ea16cc01e86430f9d00f69e185b10b6659ba01ac07d005f005c0794023814e2872010c0d501de2f647cb81cb2079007e0bc8006802f0084059812b0ede005c01e8035005e007a00bc03d006a00bc00880d50166005c97491f10006057c011403d806a1dbc2d98052807705bc1c780398322018c07040358ede1a2439b803502f216cc003403582f2006c04a967e805f01440624023814e0e8c271401f944e0352007c023003d0026030819f0ae2009a003c03b001200bc06a803d000e07040e2820f028a3d62004c035000f00bcb5680d5007a001c0178009037e16f48a540098b7a4112003c007005e03542de81de800f00bca04951512fa00bc2de803d005e0024a04820f0232022401c8043232a54546fd838b2256003c7fa904506e209bc06784f5137a001c12590cd229e04c48a84043805e010c2de91528087054c017403d807a00bc2de9072807b00bca7e88e7006a00ec0ed80d4806b00ec0179515281200f40ad8115006900f60179515281202cc08a821c807716f401740358ede014c00d4009a3221ce439b80d500123a6c706842502b9002601780d5006a071c0e281c11bd600246df4035805e035470481cd039e37740048db0805f035401787390e6e110c5a5402f82da00ec06a8035005e0d7201dc5b701aa00d41ae805d016e035401a835d00ba0044055403581aa00d4321803a806b502401a8bad003500d606a80350077031c1b8803b0d3216fa01ac03d002200d201ed29d0b7e074c4ee403580ba00d405081d307a100ee2db8be8806b1b0c0764031802202da011c0f500463d440dc900e803f03e46f44011806a021400f807d009a16142688031026600441d180a70d4a448201ac04d0b0a007c2688011010a01f405383a3006204cc8908693020100c60188011246500c60268585003e1344008808500fa0e8c0188009007600d4099403b80220a6400f803103ca0f4c19280850bd6043c026858509a201f41d180a72242416c0358c8d1002159c0c28acb0d0220da018c04d0b0a007c00880312c7a01342c2801f09a20044042807d074600d66468035063a1a2c08040358b7e158418d8046806301342c2801f09a2021403e8011053207541e98c8d0b724e1200fc299009a021405383a30022007c338803c803f035400f8031006a56d47c44035839e06ec7b64031802a228c973401f8b0a02fc0e781cd1e99004604283a3014e01342c280110bd6007c06a80312a2a04b42044031803e035404280110bd60e8c053804d0b0a550473f814b021202b4027806b1419007e04280110bd60e8c053804d05320eb40d3807d086e007401880350402075c0a5810501a60cec1e883d5003e01f4053806b1226365200fd0631f1e40cc04581670f7a1ec42dc91290a36007a01ac031009a161404280110bd607e468e944300ae16fa018c437010a00441d180a7054a07ac0f0803b0bd6418c819909528ae536c79340118022010c21b803103c2011404283a3009a069c05382990e720a94a35803513ba26147ee90951e4e01c406b878e808b02141d180a720c600ee3498977006b026c0614031808610dc018804d0b0a069c00880850746029c14c8739075a01140fc8069009601bc7d8904720c600ec06486710d2616dc352869f13864174b2c9061279e02f401a406f809a161404283a3014e01bc2df909501522fac090406f809a069c04283a3014e1ce41d682a50ce21a4c03787bf0f761e543e2893d0b6e270c42883a51dfd01a60d380850746029c39c82a51eda3d747a08f8f026e4c743388ec30d26270a022c1a703ba021c0348f411f1e3d342dd80451f15021e7fc8fb120c616ec022905c80d316f4034406f8ace039a034c08b1fba40cc06b81670f7a1ec4445851b0b7244a2021c0d5010a00c4056804d0086111c0f8804f8b2204d40888aca802304b4042817d00620e8c02781d703ce004421b801d0062013404280ad0746029c1528057212a3f747c78001068603241d290bd0f8a)) (q (ReplayFast.packedGroup 5 0x44a8580068053001ca858672804b0e8c05380a102be200a004c00702f202dc37a8008800f0094003801700521bd4acb802f0013002400c40298062001a004d2f30011001e0588033004a001c2da8114800f00b4014818300660094003801903ba26440b64033804a2eb401681630e7200a40128073134d00b6014802d2636009405880b9079500b6012815f01620f2a014c65d0cb600b40148033004a00fc0508163077e0a74023803b0b66001c1068055128a04e2023c369064500fe968802d004a0f2c027815e8077195432d864f004a270c5d640338022266400b80a4805b009400b802d007600fc14e844700fa00cc5a4403f802e00b432e865b004a1104025829f017500ee32e865b0022011a016c3bb08820a540b14029804a00a411185bb0b6a001c03e80190dea4bc40b64029986600960128029029600ec03e801914be02c402a891b015e08c406e802d00ce0f14243403baa2a00a6014802f805e001a014c02500fa006452f86f5005216fc34f80b10d261a644e180e50d8a1b3ca3d81430a7e08cc95c4029802e006401285610abe041c014805123190096012800700f6190c06a803b0b6a0104777818f200d00ee012800700f6190c02980d4804b00ec03e816d0072005c52f801902de0e0401f81dd071e16f402d81e9083e0a4408d802480b715d406f808f02364c3a02bc03f003100ee03e878d06ae00ec21a40538082028c0c3819b1dc1010601c8113052615d42bf8102804f295c020802680a30044004404fa61e02e2026c2b31455012e05c804793321102022d1f126b500ae51f81bb039a32e200dc0470276011c09a811f002e03fc37f804d01aa011409780512d2622f43f3801b05ce2a6a00dc047002e03fc09a811f0dfe0144b4988b923c200ac25c804d01aa1644022812f003602b4041839727460204094402b808e04d408f84b9009a035400b80ff0b22049c2d4804b2875006e0238135023e014402780cb0d16006c39c829d00a6049401586f50cda197c00b804d01aa03fc2c886ff023a095c41c812923c627041c783d500da0c344e782c880a7011c02d404f802e011c07f86ff09725a4c45e88b923c222ec3fb86810e5e011409785c10cca21f4027805700a6049402dc56d0219015e0238045025e02b4041807f0251014e00b8047003603fc12b812900f2048a027c04d01aa011c00b80ff0b22049ca1e804e80a3013406a8047002e03fc2198128809f011c09384d7002e03fc37f804d01aa164400d8045025e05ac144863d05161d5445d88c10ffe20fc40d8129027a1bc424b85250aa2153c056833307a20f5418086d3071e0c5418b86ad06fe) (q (ReplayFast.packedGroup 4 0x1c0008015016e1bd4004801f033200640eb820d2cea4e1497895e1004e058c91980a50182515445a82370c5a5402004c001000e00160ec81788003005c003800901c6000452f8019027e16fc3498699001600140f2809701862b04b3a8e251365002e03e800703ce03dc00589ca800b000452f8009000e006409f85bf0d321a7c349807d03fe20c4a3d80dd000a01dc237894f000500160338005090d000606a8001000e002432180e30062003c03d803901d201042198aba8003001c00480e326c6110c00480070086220432180d501c60ef41e380110002215499a89a102ee03f4006809d006a055433680368003001c02c814f000216fa004c009000e0044012950b145605fc1e1801d245e004a00ec0090022009401480072a1628ac1aa83c302fe1ce400c817102e600740f2802b2b52558c0bd868b067259d447b826c8057001c0f2801914be030c3458305116e1584b3a85bf1c4a277200ec01914be0044003950b145605fc418946d007a0072014c0090022009400386a102ea05fc014802d00ea00ac52f8019005e20c401e8a7b003b026400e402f8032001c0f28157089e29f4129402b801200b403a80070022009435083c302fe03540098097005e00040154031a6c6001a017d1f3000d004e06a8049009a004c022402d8012) (ReplayFast.packedGroup 2 0x1b000200140038009077a0034001800a801b0044002400b800e39fc00481d7000a46541de950b02be008a004c5bd000e00542d9955d004205b4003801500ad001600b80010b72001c0008005000e00040049545002a007c42b80188013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30523 : (runProg 6 (evenMask 217) (s30523,get4 s30523 0) p30523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h91 h96 h104 h109 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30523 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z7181,(R u1 Z4 1)⟩,⟨Z758,Z4569,Z758,Z758⟩,⟨Z1533,(R Z5221 u91 91),Z1533,Z1533⟩,⟨Z2645,Z6250,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z171 68),Z3801,Z7425,(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),(R Z4754 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1736,(R Z5430 u91 91),Z1736,Z1736⟩,⟨(R u53 Z2820 53),Z6533,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z476,(R (R Z4019 u78 78) u109 109),(R Z7659 u64 64),Z476⟩,⟨Z1174,(R (R Z4857 u78 78) u103 103),Z1174,Z1174⟩,⟨Z2176,(R Z5667 u102 102),Z2176,Z2176⟩,⟨(R u57 Z3001 57),Z6783,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z653,Z4274,Z653,Z653⟩,⟨Z1367,(R Z5021 u109 109),Z1367,Z1367⟩,⟨(R (R u46 Z2370 46) u48 48),(R Z5823 u109 109),(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩,⟨Z3341,Z6973,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3633,Z7227,(R u65 Z24 65)⟩,⟨Z879,Z4600,Z879,Z879⟩,⟨(R u32 Z1561 32),(R Z5282 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2689 u56 56),Z6314,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z225,Z3862,(R Z7452 u64 64),Z225⟩,⟨(R u117 Z1067 117),(R (R Z4776 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5471 u91 91),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2903 120),Z6602,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z532,Z4066,(R Z7704 u64 64),Z532⟩,⟨(R u120 Z1221 120),(R (R Z4881 u78 78) u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2210,(R Z5708 u103 103),Z2210,Z2210⟩,⟨(R Z3073 u64 64),Z6830,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4334 u91 91),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5071,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2433 112),Z5914,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3390,(R Z7036 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,Z7275,(R u68 (R u65 Z62 65) 68)⟩,⟨Z916,Z4686,Z916,Z916⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5326 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),Z6409,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z329 u72 72) u103 103),Z3886,Z7529,(R (R Z329 u72 72) u103 103)⟩,⟨Z1119,(R (R Z4799 u78 78) u91 91),Z1119,Z1119⟩,⟨(R u46 Z1942 46),(R (R Z5507 u91 91) u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2933 121),Z6719,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4154,Z7771,(R u4 Z566 4)⟩,⟨Z1302,Z4928,Z1302,Z1302⟩,⟨Z2237,(R (R Z5731 u103 103) u109 109),Z2237,Z2237⟩,⟨(R Z3205 u110 110),Z6890,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z718,Z4398,Z718,Z718⟩,⟨Z1479,(R (R Z5130 u102 102) u109 109),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6070,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,Z7073,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3756,Z7351,(R u4 Z148 4)⟩,⟨(R u4 Z973 4),Z4730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5381,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2758 53),(R Z6489 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3992 u78 78) u91 91),(R Z7604 u64 64),(R u65 Z415 65)⟩,⟨Z1139,(R Z4821 u78 78),Z1139,Z1139⟩,⟨(R u121 Z2123 121),(R Z5564 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2949 57),Z6748,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z607,Z4214,Z607,Z607⟩,⟨Z1334,Z4978,Z1334,Z1334⟩,⟨(R u112 Z2275 112),Z5778,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3258,Z6923,Z3258,Z3258⟩⟩,⟨⟨Z739,(R (R Z4502 u102 102) u124 124),Z739,Z739⟩,⟨Z1506,Z5181,Z1506,Z1506⟩,⟨Z2599,Z6186,Z2599,Z2599⟩,⟨Z3531,Z7132,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7190,(R u1 Z9 1)⟩,⟨(R u32 Z772 32),(R Z4580 u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1548 u96 96),Z5234,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2658,Z6260,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z180 1),Z3808,(R Z7433 u64 64),(R u1 Z180 1)⟩,⟨Z1023,(R (R Z4760 u78 78) u109 109),Z1023,Z1023⟩,⟨(R Z1762 u100 100),(R (R (R Z5451 u91 91) u102 102) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6541,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z490,(R Z4029 u78 78),(R Z7686 u64 64),Z490⟩,⟨Z1179,(R Z4862 u78 78),Z1179,Z1179⟩,⟨(R Z2183 u110 110),(R (R Z5672 u102 102) u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3011 57),(R Z6792 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z657,Z4291,Z657,Z657⟩,⟨Z1398,Z5028,Z1398,Z1398⟩,⟨Z2413,(R Z5830 u109 109),Z2413,Z2413⟩,⟨Z3355,Z6983,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7237 u64 64),(R u65 Z28 65)⟩,⟨Z888,(R Z4629 u109 109),Z888,Z888⟩,⟨Z1565,(R Z5291 u109 109),Z1565,Z1565⟩,⟨Z2696,Z6342,Z2696,Z2696⟩⟩,⟨⟨Z249,Z3873,(R Z7467 u64 64),Z249⟩,⟨Z1088,(R Z4782 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1822 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2914 57),(R Z6626 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4098,(R Z7726 u64 64),(R Z544 u91 91)⟩,⟨(R u57 Z1242 57),(R Z4893 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,(R (R Z5714 u103 103) u124 124),Z2219,Z2219⟩,⟨(R Z3077 u64 64),Z6839,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z706,(R (R Z4359 u91 91) u124 124),Z706,Z706⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5080 u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2453 u103 103) u109 109),Z5989,(R (R Z2453 u103 103) u109 109),(R (R Z2453 u103 103) u109 109)⟩,⟨Z3418,Z7043,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7297,Z88⟩,⟨Z935,Z4692,Z935,Z935⟩,⟨(R u32 Z1607 32),(R Z5353 u102 102),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u117 Z2737 117),Z6430,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3963 u124 124),Z7536,(R u4 Z339 4)⟩,⟨Z1124,(R (R Z4804 u78 78) u91 91),Z1124,Z1124⟩,⟨(R Z1999 u40 40),(R (R Z5524 u102 102) u109 109),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u121 Z2937 121),Z6732,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4170,Z7794,(R u68 Z581 68)⟩,⟨Z1314,Z4951,Z1314,Z1314⟩,⟨Z2241,(R (R Z5751 u103 103) u124 124),Z2241,Z2241⟩,⟨(R Z3209 u110 110),Z6902,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z722,Z4416,Z722,Z722⟩,⟨Z1487,(R Z5149 u109 109),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6099 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,Z7084,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R Z7361 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R (R Z4736 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1663 1),(R (R Z5394 u109 109) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2762 53),Z6493,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4004 u78 78) u102 102),Z7633,(R u65 Z424 65)⟩,⟨Z1155,(R (R Z4839 u78 78) u102 102),Z1155,Z1155⟩,⟨(R u46 Z2137 46),Z5579,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z2953 57),Z6759,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z621,Z4235,Z621,Z621⟩,⟨Z1338,(R Z4997 u102 102),Z1338,Z1338⟩,⟨Z2310,Z5788,Z2310,Z2310⟩,⟨Z3263,(R Z6931 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z744,(R Z4518 u103 103),Z744,Z744⟩,⟨Z1510,(R Z5191 u124 124),Z1510,Z1510⟩,⟨Z2605,Z6198,Z2605,Z2605⟩,⟨Z3543,Z7140,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,Z7194,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4585,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R Z5258 u103 103),Z1553,Z1553⟩,⟨Z2662,Z6294,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z206 65),Z3835,Z7441,(R u65 Z206 65)⟩,⟨(R u53 Z1041 53),(R Z4766 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1771,(R (R Z5455 u91 91) u103 103),Z1771,Z1771⟩,⟨(R u117 Z2847 117),Z6562,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z505,(R Z4041 u78 78),Z7692,Z505⟩,⟨(R u32 Z1187 32),(R Z4867 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2187 u110 110),(R Z5678 u102 102),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3015 57),Z6797,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u46 Z662 46),Z4305,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1403,Z5046,Z1403,Z1403⟩,⟨Z2417,(R Z5837 u109 109),Z2417,Z2417⟩,⟨Z3373,Z6998,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z7245,(R u65 Z32 65)⟩,⟨Z901,(R Z4642 u109 109),Z901,Z901⟩,⟨Z1571,(R Z5310 u124 124),Z1571,Z1571⟩,⟨(R u53 Z2721 53),Z6361,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u102 102),Z3877,Z7502,(R (R (R Z280 u72 72) u78 78) u102 102)⟩,⟨Z1100,(R (R Z4787 u78 78) u102 102),Z1100,Z1100⟩,⟨(R u4 Z1834 4),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2921 57),Z6682,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4122,Z7743,(R u4 Z551 4)⟩,⟨(R u57 Z1254 57),(R (R Z4901 u78 78) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2225,(R Z5719 u103 103),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6851,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z710,(R Z4366 u91 91),Z710,Z710⟩,⟨Z1469,(R (R Z5094 u91 91) u109 109),Z1469,Z1469⟩,⟨(R u112 (R u104 Z2488 104) 112),Z6040,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,⟨Z3425,Z7057,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,Z7304,(R u4 (R u1 Z92 1) 4)⟩,⟨Z950,Z4702,Z950,Z950⟩,⟨(R u32 Z1612 32),(R Z5363 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2742 117),(R Z6446 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3980 u78 78),Z7576,(R u4 Z351 4)⟩,⟨Z1128,(R (R (R Z4810 u78 78) u91 91) u124 124),Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z5543 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2941 121),Z6737,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4184,(R Z7831 u64 64),(R u68 Z589 68)⟩,⟨Z1320,(R Z4957 u91 91),Z1320,Z1320⟩,⟨Z2252,Z5760,Z2252,Z2252⟩,⟨(R Z3234 u64 64),Z6908,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z728,(R Z4480 u102 102),Z728,Z728⟩,⟨Z1498,(R Z5157 u109 109),Z1498,Z1498⟩,⟨Z2560,Z6129,Z2560,Z2560⟩,⟨Z3493,Z7110,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,(R Z7391 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R Z4741 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1694 65),Z5407,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6502,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4011 u78 78),Z7640,(R u65 Z431 65)⟩,⟨Z1161,(R (R (R Z4846 u78 78) u102 102) u124 124),Z1161,Z1161⟩,⟨Z2145,(R (R Z5653 u102 102) u103 103),Z2145,Z2145⟩,⟨(R u121 Z2977 121),Z6764,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z637,Z4247,Z637,Z637⟩,⟨Z1347,(R (R Z5004 u103 103) u109 109),Z1347,Z1347⟩,⟨(R u46 Z2355 46),(R Z5794 u109 109),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u120 (R u112 Z3304 112) 120),Z6937,(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z748,(R (R Z4543 u103 103) u124 124),Z748,Z748⟩,⟨(R u32 Z1514 32),Z5207,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2609,Z6224,Z2609,Z2609⟩,⟨Z3550,(R Z7151 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7201 u64 64),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4590 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1557 32),(R Z5269 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2668,Z6306,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z213 65),Z3858,Z7446,(R u65 Z213 65)⟩,⟨(R u117 Z1058 117),(R Z4770 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,(R Z5464 u91 91),Z1789,Z1789⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6570,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z517,(R Z4045 u78 78),Z7698,Z517⟩,⟨(R Z1205 u56 56),(R Z4875 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2194,(R (R Z5685 u102 102) u109 109),Z2194,Z2194⟩,⟨(R (R Z3050 u91 91) u124 124),Z6821,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z666,(R Z4314 u91 91),Z666,Z666⟩,⟨Z1409,(R Z5055 u124 124),Z1409,Z1409⟩,⟨Z2421,(R Z5867 u124 124),Z2421,Z2421⟩,⟨Z3384,(R Z7015 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,(R Z7256 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,Z4676,Z911,Z911⟩,⟨Z1594,(R Z5317 u91 91),Z1594,Z1594⟩,⟨(R u53 Z2726 53),Z6394,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z303,Z3882,(R Z7511 u64 64),Z303⟩,⟨Z1113,(R Z4793 u78 78),Z1113,Z1113⟩,⟨(R u53 Z1885 53),(R Z5498 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2929 57),(R Z6706 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4142 u102 102),(R Z7762 u64 64),(R u4 Z560 4)⟩,⟨(R u121 Z1279 121),Z4920,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R Z5724 u103 103),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6882 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z714,(R Z4379 u103 103),Z714,Z714⟩,⟨Z1473,Z5113,Z1473,Z1473⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6061,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3441,(R Z7067 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3749,Z7343,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z967 u91 91),(R Z4722 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 Z1620 32),(R Z5374 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2748 117),Z6454,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3988 u78 78),Z7585,(R u1 Z398 1)⟩,⟨Z1134,(R (R Z4815 u78 78) u103 103),Z1134,Z1134⟩,⟨Z2105,Z5557,Z2105,Z2105⟩,⟨(R u121 Z2945 121),Z6743,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z599,(R Z4194 u91 91),Z599,Z599⟩,⟨Z1328,(R Z4965 u91 91),Z1328,Z1328⟩,⟨Z2266,(R Z5766 u109 109),Z2266,Z2266⟩,⟨Z3244,(R Z6916 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z735,(R (R Z4484 u102 102) u109 109),Z735,Z735⟩,⟨(R u32 Z1502 32),(R Z5166 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2581,(R Z6166 u64 64),Z2581,Z2581⟩,⟨Z3501,Z7123,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3795,Z7402,(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R Z4750 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨Z2806,Z6526,Z2806,Z2806⟩⟩,⟨⟨Z461,(R Z4015 u78 78),Z7649,Z461⟩,⟨Z1166,(R (R Z4850 u78 78) u103 103),Z1166,Z1166⟩,⟨(R u46 Z2154 46),(R (R Z5662 u102 102) u103 103),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2981 121),Z6776,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4254 u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1358,(R Z5013 u109 109),Z1358,Z1358⟩,⟨(R u46 Z2365 46),Z5810,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3325,(R Z6945 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z753,(R Z4558 u109 109),Z753,Z753⟩,⟨Z1518,(R (R Z5214 u91 91) u109 109),Z1518,Z1518⟩,⟨Z2623,Z6236,Z2623,Z2623⟩,⟨Z3568,Z7177,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7183,(R u1 Z5 1)⟩,⟨(R u32 Z761 32),Z4572,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1535,(R Z5227 u109 109),Z1535,Z1535⟩,⟨Z2646,Z6253,Z2646,Z2646⟩⟩,⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),Z3803,Z7429,(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨(R u68 Z1013 68),(R (R Z4756 u78 78) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1746,(R (R Z5444 u91 91) u102 102),Z1746,Z1746⟩,⟨(R u53 Z2821 53),Z6534,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z482,(R (R Z4020 u78 78) u109 109),(R Z7666 u64 64),Z482⟩,⟨Z1175,(R (R Z4858 u78 78) u103 103),Z1175,Z1175⟩,⟨Z2177,(R (R Z5669 u102 102) u124 124),Z2177,Z2177⟩,⟨(R u57 Z3002 57),Z6784,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z654,Z4275,Z654,Z654⟩,⟨Z1394,Z5024,Z1394,Z1394⟩,⟨(R (R u46 Z2371 46) u48 48),(R Z5826 u109 109),(R (R u46 Z2371 46) u48 48),(R (R u46 Z2371 46) u48 48)⟩,⟨Z3351,Z6979,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,Z7228,(R u65 Z25 65)⟩,⟨Z882,(R Z4609 u124 124),Z882,Z882⟩,⟨(R u32 Z1562 32),Z5283,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2690,Z6316,Z2690,Z2690⟩⟩,⟨⟨Z228,Z3864,Z7456,Z228⟩,⟨(R u117 Z1069 117),(R Z4778 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1815 u100 100),(R Z5472 u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6610,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R Z540 u91 91),Z4082,Z7707,(R Z540 u91 91)⟩,⟨(R (R Z1229 u72 72) u96 96),(R (R Z4882 u78 78) u109 109),(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨Z2212,(R (R Z5709 u103 103) u109 109),Z2212,Z2212⟩,⟨(R Z3074 u64 64),Z6831,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4338 u91 91) u109 109),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5072,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2434 112),Z5970,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3412,Z7037,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3725,Z7290,(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,Z4688,Z917,Z917⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5332 u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2734 53),Z6410,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R (R Z330 u72 72) u103 103),(R Z3894 u78 78),(R Z7530 u64 64),(R (R Z330 u72 72) u103 103)⟩,⟨Z1121,(R (R (R Z4801 u78 78) u91 91) u102 102),Z1121,Z1121⟩,⟨(R u46 Z1944 46),(R Z5508 u91 91),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u121 Z2934 121),Z6720,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4158 u109 109),Z7773,(R u68 Z574 68)⟩,⟨Z1305,(R Z4929 u109 109),Z1305,Z1305⟩,⟨Z2238,(R Z5745 u103 103),Z2238,Z2238⟩,⟨Z3206,Z6898,Z3206,Z3206⟩⟩,⟨⟨Z719,(R Z4410 u124 124),Z719,Z719⟩,⟨Z1481,(R Z5138 u103 103),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6094,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,Z7077,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3757,(R Z7352 u64 64),(R u4 Z149 4)⟩,⟨(R u4 Z976 4),Z4732,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5382 u109 109),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2759 53),(R Z6490 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3994 u78 78),Z7615,(R u65 Z418 65)⟩,⟨Z1146,(R (R Z4823 u78 78) u124 124),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z5565 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),Z6749,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z609,Z4218,Z609,Z609⟩,⟨Z1335,(R Z4992 u102 102),Z1335,Z1335⟩,⟨(R u112 Z2281 112),Z5782,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3259,Z6924,Z3259,Z3259⟩⟩,⟨⟨Z741,(R (R Z4504 u102 102) u124 124),Z741,Z741⟩,⟨Z1507,Z5182,Z1507,Z1507⟩,⟨Z2600,Z6190,Z2600,Z2600⟩,⟨Z3538,Z7134,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3593,Z7191,(R u1 Z11 1)⟩,⟨(R Z780 u48 48),Z4581,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5248 u102 102),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2659,Z6262,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z186 1),Z3823,Z7434,(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R Z4762 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5452 u91 91) u102 102),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6549,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4032 u78 78),(R Z7687 u64 64),(R Z491 u78 78)⟩,⟨Z1181,(R Z4863 u78 78),Z1181,Z1181⟩,⟨(R Z2184 u110 110),(R Z5674 u102 102),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z3012 57),Z6794,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z658,Z4294,Z658,Z658⟩,⟨(R u32 Z1399 32),(R Z5031 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2414,(R Z5831 u109 109),Z2414,Z2414⟩,⟨Z3357,Z6987,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7238,(R u65 Z29 65)⟩,⟨Z895,(R (R Z4638 u109 109) u124 124),Z895,Z895⟩,⟨Z1566,Z5302,Z1566,Z1566⟩,⟨(R u120 Z2699 120),(R Z6346 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z250,Z3874,(R Z7487 u64 64),Z250⟩,⟨Z1090,(R Z4783 u78 78),Z1090,Z1090⟩,⟨(R u4 Z1827 4),(R Z5479 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2917 57),Z6634,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4110 u124 124),(R Z7731 u64 64),(R Z545 u91 91)⟩,⟨(R u57 Z1248 57),(R (R Z4895 u78 78) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R Z5715 u103 103),Z2222,Z2222⟩,⟨(R Z3078 u64 64),Z6845,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z707,(R Z4362 u91 91),Z707,Z707⟩,⟨(R (R Z1446 u96 96) u124 124),Z5086,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z5998,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3420,Z7048,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3730,Z7298,(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,(R Z4698 u124 124),Z938,Z938⟩,⟨(R u32 Z1608 32),(R Z5354 u102 102),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2738 117),Z6438,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3971,(R Z7538 u64 64),(R u4 Z340 4)⟩,⟨Z1125,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1125,Z1125⟩,⟨(R Z2001 u40 40),(R Z5530 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2938 121),Z6733,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4178 u124 124),(R Z7795 u64 64),(R u68 Z583 68)⟩,⟨Z1316,(R Z4952 u91 91),Z1316,Z1316⟩,⟨Z2242,(R Z5752 u103 103),Z2242,Z2242⟩,⟨Z3211,Z6905,Z3211,Z3211⟩⟩,⟨⟨Z723,Z4418,Z723,Z723⟩,⟨Z1495,Z5151,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,(R Z7094 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,Z7367,(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R Z4737 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u1 Z1666 1),(R Z5395 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2763 53),Z6494,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4008 u78 78) u103 103),Z7634,(R u65 Z427 65)⟩,⟨Z1157,(R (R Z4840 u78 78) u102 102),Z1157,Z1157⟩,⟨Z2138,(R Z5584 u124 124),Z2138,Z2138⟩,⟨(R u57 Z2954 57),Z6761,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z622,(R Z4242 u124 124),Z622,Z622⟩,⟨Z1339,(R Z5000 u102 102),Z1339,Z1339⟩,⟨Z2321,(R Z5790 u109 109),Z2321,Z2321⟩,⟨(R u120 Z3292 120),Z6934,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z745,(R Z4520 u103 103),Z745,Z745⟩,⟨(R u32 Z1511 32),Z5192,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2606,Z6200,Z2606,Z2606⟩,⟨Z3546,(R Z7144 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7195,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4586,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1554 32),(R (R Z5260 u103 103) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2663,Z6298,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z207 65),Z3837,Z7442,(R u65 Z207 65)⟩,⟨(R u53 Z1043 53),(R Z4767 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1776,(R (R (R Z5456 u91 91) u103 103) u109 109),Z1776,Z1776⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z6565 u64 64),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z512,(R Z4042 u78 78),Z7694,Z512⟩,⟨(R u32 Z1190 32),(R (R Z4868 u78 78) u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2188 u110 110),(R Z5679 u102 102),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3036 121),Z6803,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z663,Z4306,Z663,Z663⟩,⟨Z1404,(R Z5048 u124 124),Z1404,Z1404⟩,⟨Z2418,Z5856,Z2418,Z2418⟩,⟨Z3375,(R Z7000 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R Z7247 u64 64),(R u65 Z33 65)⟩,⟨Z903,(R Z4643 u109 109),Z903,Z903⟩,⟨Z1572,(R Z5311 u124 124),Z1572,Z1572⟩,⟨(R u53 Z2722 53),Z6362,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3879,Z7503,Z281⟩,⟨Z1101,(R (R Z4788 u78 78) u103 103),Z1101,Z1101⟩,⟨(R u4 Z1838 4),(R (R Z5486 u91 91) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2922 57),(R Z6685 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4126,Z7745,(R u4 Z554 4)⟩,⟨(R u121 Z1268 121),(R (R Z4902 u78 78) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,(R Z5720 u103 103),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6853,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z711,(R Z4367 u91 91),Z711,Z711⟩,⟨Z1470,(R Z5100 u91 91),Z1470,Z1470⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6042,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3427,Z7058,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,(R Z7306 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,Z4704,Z956,Z956⟩,⟨(R u32 Z1614 32),(R (R Z5365 u103 103) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2744 117),(R Z6447 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,(R Z3982 u78 78),(R Z7577 u64 64),Z387⟩,⟨Z1129,(R (R Z4811 u78 78) u91 91),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z5546,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),Z6738,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4186,(R Z7847 u64 64),(R u68 Z590 68)⟩,⟨Z1322,(R (R Z4958 u91 91) u109 109),Z1322,Z1322⟩,⟨Z2256,(R Z5762 u109 109),Z2256,Z2256⟩,⟨(R Z3235 u64 64),Z6909,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z732,(R (R Z4481 u102 102) u109 109),Z732,Z732⟩,⟨Z1499,Z5160,Z1499,Z1499⟩,⟨Z2575,Z6134,Z2575,Z2575⟩,⟨Z3495,(R Z7117 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3791,(R Z7396 u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R (R Z4743 u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1698 65),Z5411,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2784 117),Z6506,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z436,(R Z4012 u78 78),Z7641,Z436⟩,⟨Z1162,(R (R Z4847 u78 78) u102 102),Z1162,Z1162⟩,⟨(R u46 Z2147 46),(R (R Z5654 u102 102) u103 103),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2978 121),Z6768,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z639,Z4248,Z639,Z639⟩,⟨Z1349,(R (R Z5009 u103 103) u124 124),Z1349,Z1349⟩,⟨(R u46 Z2356 46),(R Z5795 u109 109),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3317,Z6938,Z3317,Z3317⟩⟩,⟨⟨Z749,(R Z4548 u103 103),Z749,Z749⟩,⟨(R u32 Z1515 32),(R Z5208 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2610,Z6226,Z2610,Z2610⟩,⟨Z3563,(R Z7166 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7212,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4591 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1558 32),Z5275,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2674,Z6307,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z214 65),Z3859,Z7448,(R u65 Z214 65)⟩,⟨(R u117 Z1059 117),(R (R Z4772 u78 78) u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1791,(R (R Z5465 u91 91) u109 109),Z1791,Z1791⟩,⟨(R u120 Z2900 120),Z6592,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z518,(R Z4046 u78 78),Z7700,Z518⟩,⟨Z1209,(R (R Z4877 u78 78) u109 109),Z1209,Z1209⟩,⟨Z2196,(R (R Z5686 u102 102) u109 109),Z2196,Z2196⟩,⟨Z3060,Z6826,Z3060,Z3060⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4322 u91 91) u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u32 Z1412 32),Z5056,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2423 u48 48),Z5868,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3385,(R Z7021 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3697,Z7262,(R u4 (R u1 Z37 1) 4)⟩,⟨Z913,(R Z4682 u124 124),Z913,Z913⟩,⟨Z1595,(R Z5318 u91 91),Z1595,Z1595⟩,⟨(R u53 Z2728 53),(R Z6398 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z306,Z3883,Z7514,Z306⟩,⟨Z1114,(R (R Z4796 u78 78) u124 124),Z1114,Z1114⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R Z5500 u91 91) u124 124),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨(R u121 Z2930 121),(R Z6710 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4149,Z7766,(R u4 Z561 4)⟩,⟨(R u121 Z1280 121),(R Z4922 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,(R (R Z5726 u103 103) u109 109),Z2234,Z2234⟩,⟨Z3158,Z6884,Z3158,Z3158⟩⟩,⟨⟨Z715,Z4382,Z715,Z715⟩,⟨Z1475,Z5114,Z1475,Z1475⟩,⟨(R u112 Z2499 112),Z6062,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3443,Z7070,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3750,Z7344,(R u4 Z145 4)⟩,⟨(R Z968 u91 91),(R Z4724 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 Z1623 32),Z5376,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2750 117),Z6458,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z3989 u78 78) u91 91),Z7586,(R u1 Z401 1)⟩,⟨Z1135,(R Z4816 u78 78),Z1135,Z1135⟩,⟨(R u121 Z2112 121),(R Z5560 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2946,Z6745,Z2946,Z2946⟩⟩,⟨⟨Z602,Z4198,Z602,Z602⟩,⟨Z1329,(R Z4968 u103 103),Z1329,Z1329⟩,⟨(R Z2267 u48 48),(R Z5767 u109 109),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3247,Z6917,Z3247,Z3247⟩⟩,⟨⟨Z736,(R Z4490 u102 102),Z736,Z736⟩,⟨(R u32 Z1503 32),(R (R Z5169 u109 109) u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2582,Z6170,Z2582,Z2582⟩,⟨Z3505,Z7125,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3797,Z7414,(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),(R Z4751 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1712,(R (R Z5423 u91 91) u109 109),Z1712,Z1712⟩,⟨(R u53 Z2817 53),(R Z6529 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z462,(R Z4016 u78 78),Z7650,Z462⟩,⟨Z1167,(R (R (R Z4851 u78 78) u103 103) u109 109),Z1167,Z1167⟩,⟨Z2164,(R Z5663 u102 102),Z2164,Z2164⟩,⟨(R u121 Z2982 121),(R Z6778 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4258,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1363,Z5016,Z1363,Z1363⟩,⟨(R u46 Z2366 46),(R Z5814 u124 124),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3331,(R Z6958 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z754,Z4566,Z754,Z754⟩,⟨Z1519,(R Z5217 u91 91),Z1519,Z1519⟩,⟨Z2634,Z6238,Z2634,Z2634⟩,⟨Z3570,Z7178,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,Z7185,(R u1 Z7 1)⟩,⟨(R u32 Z766 32),(R Z4578 u124 124),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1544,(R Z5232 u124 124),Z1544,Z1544⟩,⟨Z2648,Z6254,Z2648,Z2648⟩⟩,⟨⟨Z175,Z3805,Z7431,Z175⟩,⟨(R u68 Z1015 68),(R Z4758 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5445 u91 91) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u53 Z2822 53),Z6537,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4026 u78 78),(R Z7672 u64 64),(R Z487 u78 78)⟩,⟨Z1177,(R Z4859 u78 78),Z1177,Z1177⟩,⟨Z2178,(R Z5670 u102 102),Z2178,Z2178⟩,⟨(R u57 Z3003 57),Z6790,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z655,(R Z4282 u109 109),Z655,Z655⟩,⟨(R u32 Z1395 32),(R Z5026 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2401,(R Z5827 u109 109),Z2401,Z2401⟩,⟨Z3352,(R Z6981 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,Z7229,(R u65 Z26 65)⟩,⟨Z885,(R Z4610 u124 124),Z885,Z885⟩,⟨(R u32 Z1563 32),(R (R Z5289 u109 109) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2692 u56 56),Z6318,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z242,Z3866,Z7458,Z242⟩,⟨Z1076,(R Z4779 u78 78),Z1076,Z1076⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5473 u91 91) u109 109),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6618,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z541,Z4085,(R Z7711 u64 64),Z541⟩,⟨Z1235,(R (R Z4891 u78 78) u124 124),Z1235,Z1235⟩,⟨Z2215,(R Z5711 u103 103),Z2215,Z2215⟩,⟨(R Z3075 u64 64),Z6836,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4346 u91 91),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5074,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2437 112),Z5985,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3413,Z7038,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,(R Z7291 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z922,Z4690,Z922,Z922⟩,⟨(R Z1603 u96 96),Z5338,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2735 53),Z6414,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z332 u72 72) u103 103),Z3919,Z7531,(R (R Z332 u72 72) u103 103)⟩,⟨Z1122,(R (R (R Z4802 u78 78) u91 91) u103 103),Z1122,Z1122⟩,⟨Z1995,(R Z5522 u102 102),Z1995,Z1995⟩,⟨(R u121 Z2935 121),(R Z6730 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4166,(R Z7775 u64 64),(R u68 Z577 68)⟩,⟨Z1310,Z4935,Z1310,Z1310⟩,⟨Z2239,(R Z5746 u103 103),Z2239,Z2239⟩,⟨(R Z3207 u110 110),(R Z6900 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z720,(R Z4411 u124 124),Z720,Z720⟩,⟨Z1484,(R Z5139 u103 103),Z1484,Z1484⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6097 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3470,Z7079,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3763,Z7353,(R u4 Z150 4)⟩,⟨(R u4 Z978 4),(R Z4734 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5387 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2760 53),(R Z6491 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3996 u78 78),(R Z7617 u64 64),(R u65 Z421 65)⟩,⟨Z1151,(R Z4824 u78 78),Z1151,Z1151⟩,⟨(R Z2131 u109 109),Z5575,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2951 57),Z6753,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z615,(R Z4222 u109 109),Z615,Z615⟩,⟨Z1336,(R Z4993 u102 102),Z1336,Z1336⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5786 u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3260,Z6925,Z3260,Z3260⟩⟩,⟨⟨Z742,(R Z4506 u102 102),Z742,Z742⟩,⟨Z1508,Z5186,Z1508,Z1508⟩,⟨Z2601,Z6193,Z2601,Z2601⟩,⟨Z3539,(R Z7136 u64 64),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,Z7192,(R u1 Z12 1)⟩,⟨(R u112 Z791 112),Z4582,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5249 u102 102),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2660,Z6284,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z193 1),Z3830,Z7435,(R u1 Z193 1)⟩,⟨(R u53 Z1032 53),(R Z4763 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1765,(R (R Z5453 u91 91) u102 102),Z1765,Z1765⟩,⟨(R u117 Z2843 117),Z6557,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4038 u78 78) u124 124),Z7688,(R Z492 u78 78)⟩,⟨Z1182,(R (R Z4865 u78 78) u124 124),Z1182,Z1182⟩,⟨(R Z2185 u110 110),(R Z5675 u102 102),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3013 57),Z6795,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4302 u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1400 32),(R Z5034 u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2415,(R (R Z5835 u109 109) u124 124),Z2415,Z2415⟩,⟨Z3359,Z6989,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7239,(R u65 Z30 65)⟩,⟨Z897,(R (R Z4639 u109 109) u124 124),Z897,Z897⟩,⟨Z1568,Z5305,Z1568,Z1568⟩,⟨(R u120 Z2705 120),Z6350,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R (R Z275 u72 72) u78 78),Z3875,Z7490,(R (R Z275 u72 72) u78 78)⟩,⟨Z1093,(R (R Z4784 u78 78) u91 91),Z1093,Z1093⟩,⟨(R u4 Z1828 4),(R (R Z5482 u91 91) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2918 57),Z6646,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,Z4116,(R Z7732 u64 64),Z546⟩,⟨(R u57 Z1250 57),(R Z4896 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2223,(R Z5716 u103 103),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6846,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z708,(R Z4364 u91 91),Z708,Z708⟩,⟨Z1447,Z5087,Z1447,Z1447⟩,⟨(R u112 Z2486 112),Z6022,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3422,Z7050,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3732,Z7299,(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,(R Z4699 u124 124),Z940,Z940⟩,⟨(R u32 Z1609 32),(R (R Z5355 u102 102) u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 Z2740 117),Z6442,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3976 u78 78),(R Z7565 u64 64),(R u4 Z345 4)⟩,⟨Z1126,(R (R Z4807 u78 78) u91 91),Z1126,Z1126⟩,⟨Z2003,(R (R Z5534 u103 103) u109 109),Z2003,Z2003⟩,⟨(R u121 Z2939 121),Z6734,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4181,(R Z7796 u64 64),(R u68 Z586 68)⟩,⟨Z1317,(R (R Z4954 u91 91) u102 102),Z1317,Z1317⟩,⟨Z2245,(R Z5753 u109 109),Z2245,Z2245⟩,⟨(R Z3232 u64 64),Z6906,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,(R Z4474 u102 102),Z724,Z724⟩,⟨Z1496,Z5155,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6106,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,Z7107,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R Z7369 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z986 4),(R (R Z4739 u78 78) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1689 65),(R Z5396 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6497,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4009 u78 78),Z7635,(R u65 Z428 65)⟩,⟨Z1158,(R (R (R Z4841 u78 78) u102 102) u109 109),Z1158,Z1158⟩,⟨Z2140,(R Z5585 u124 124),Z2140,Z2140⟩,⟨(R u57 Z2955 57),Z6762,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z623,Z4245,Z623,Z623⟩,⟨Z1340,(R Z5002 u103 103),Z1340,Z1340⟩,⟨(R u46 Z2353 46),(R Z5791 u109 109),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u112 Z3293 112),Z6935,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z746,(R (R Z4522 u103 103) u109 109),Z746,Z746⟩,⟨(R u32 Z1512 32),Z5198,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2607,Z6202,Z2607,Z2607⟩,⟨Z3547,Z7147,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,Z7197,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4587,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1555 32),(R Z5266 u103 103),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2665,Z6302,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3841,(R Z7443 u64 64),(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),(R Z4768 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1782,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1782,Z1782⟩,⟨(R u120 (R u104 Z2895 104) 120),(R Z6567 u64 64),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z514,(R Z4043 u78 78),Z7695,Z514⟩,⟨(R u32 Z1193 32),(R (R Z4873 u78 78) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2189,(R (R Z5681 u102 102) u109 109),Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z6818,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z664,Z4308,Z664,Z664⟩,⟨(R u32 Z1405 32),Z5049,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2419,(R Z5861 u124 124),Z2419,Z2419⟩,⟨Z3376,Z7006,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z7248,(R u65 Z34 65)⟩,⟨Z905,(R Z4644 u109 109),Z905,Z905⟩,⟨Z1573,Z5312,Z1573,Z1573⟩,⟨(R u53 Z2723 53),Z6366,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z301,Z3880,Z7509,Z301⟩,⟨Z1103,(R Z4789 u78 78),Z1103,Z1103⟩,⟨Z1871,(R (R Z5487 u91 91) u109 109),Z1871,Z1871⟩,⟨(R u57 Z2927 57),(R Z6686 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4130 u91 91),(R Z7747 u64 64),(R u4 Z555 4)⟩,⟨(R u121 Z1270 121),(R Z4903 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R (R Z5722 u103 103) u124 124),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z712,(R Z4368 u91 91),Z712,Z712⟩,⟨Z1471,(R Z5101 u91 91),Z1471,Z1471⟩,⟨(R u112 Z2490 112),Z6050,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3428,Z7059,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,Z7320,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z964 u91 91),Z4706,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1617 32),(R (R Z5370 u103 103) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2745 117),Z6450,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3984 u78 78),Z7579,(R u1 Z389 1)⟩,⟨Z1130,(R (R Z4812 u78 78) u91 91),Z1130,Z1130⟩,⟨(R u57 Z2091 57),Z5549,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2943 121),Z6739,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4188,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1325,(R Z4961 u91 91),Z1325,Z1325⟩,⟨Z2258,(R Z5763 u109 109),Z2258,Z2258⟩,⟨Z3237,Z6910,Z3237,Z3237⟩⟩,⟨⟨Z733,(R (R Z4482 u102 102) u109 109),Z733,Z733⟩,⟨Z1500,(R Z5162 u124 124),Z1500,Z1500⟩,⟨Z2576,Z6138,Z2576,Z2576⟩,⟨Z3496,Z7118,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,Z7399,(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R (R Z4748 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1700 65),(R Z5415 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2786 117),Z6521,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z440,(R Z4013 u78 78),(R Z7642 u64 64),Z440⟩,⟨Z1163,(R (R Z4848 u78 78) u102 102),Z1163,Z1163⟩,⟨(R u46 Z2149 46),(R (R (R Z5655 u102 102) u103 103) u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2979 121),Z6769,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4250,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1352,(R Z5011 u103 103),Z1352,Z1352⟩,⟨(R u46 Z2357 46),(R Z5808 u124 124),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3319,Z6939,Z3319,Z3319⟩⟩,⟨⟨Z750,Z4554,Z750,Z750⟩,⟨(R u32 Z1516 32),(R Z5212 u91 91),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2611,(R Z6230 u64 64),Z2611,Z2611⟩,⟨Z3564,(R Z7171 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7224,(R u65 Z22 65)⟩,⟨Z859,Z4598,Z859,Z859⟩,⟨(R u32 Z1559 32),Z5276,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2675,Z6309,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z218 65),Z3860,Z7450,(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),(R Z4774 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1805,(R Z5467 u91 91),Z1805,Z1805⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6594,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z523,(R Z4047 u78 78),Z7702,Z523⟩,⟨(R u120 Z1212 120),(R (R Z4878 u78 78) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2198,(R (R Z5705 u102 102) u124 124),Z2198,Z2198⟩,⟨Z3066,(R Z6828 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u46 Z668 46),(R (R Z4327 u91 91) u103 103),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u32 Z1413 32),Z5064,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2424 u48 48),(R Z5872 u124 124),(R Z2424 u48 48),(R Z2424 u48 48)⟩,⟨Z3386,(R Z7030 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3716,(R Z7264 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z914,(R Z4683 u124 124),Z914,Z914⟩,⟨Z1599,(R (R Z5319 u91 91) u109 109),Z1599,Z1599⟩,⟨(R u53 Z2729 53),Z6402,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z321,Z3884,(R Z7521 u64 64),Z321⟩,⟨Z1115,(R Z4797 u78 78),Z1115,Z1115⟩,⟨Z1931,(R Z5502 u91 91),Z1931,Z1931⟩,⟨(R u121 Z2931 121),Z6713,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4150,(R Z7767 u64 64),(R u4 Z563 4)⟩,⟨(R Z1282 u91 91),Z4923,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,(R (R (R Z5729 u103 103) u109 109) u124 124),Z2235,Z2235⟩,⟨(R Z3180 u64 64),Z6885,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z716,Z4386,Z716,Z716⟩,⟨Z1476,(R Z5128 u102 102),Z1476,Z1476⟩,⟨(R u112 (R u104 Z2500 104) 112),Z6066,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3445,Z7071,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3752,Z7348,(R u4 Z146 4)⟩,⟨(R Z969 u91 91),(R Z4726 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 Z1627 32),Z5377,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u117 Z2751 117),Z6462,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3990 u78 78) u91 91),(R Z7587 u64 64),(R u1 Z402 1)⟩,⟨Z1136,(R Z4817 u78 78),Z1136,Z1136⟩,⟨(R u121 Z2117 121),(R Z5561 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6746,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z603,(R Z4206 u102 102),Z603,Z603⟩,⟨Z1330,Z4970,Z1330,Z1330⟩,⟨(R Z2268 u48 48),(R Z5776 u124 124),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3255,Z6921,Z3255,Z3255⟩⟩,⟨⟨Z737,(R Z4492 u102 102),Z737,Z737⟩,⟨(R u32 Z1504 32),(R Z5170 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2585,Z6172,Z2585,Z2585⟩,⟨Z3527,(R Z7127 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,Z7423,(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R Z4752 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1729,(R (R Z5428 u91 91) u124 124),Z1729,Z1729⟩,⟨(R u53 Z2818 53),(R Z6530 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,(R (R Z4017 u78 78) u109 109),(R Z7651 u64 64),Z464⟩,⟨Z1169,(R (R Z4854 u78 78) u103 103),Z1169,Z1169⟩,⟨Z2166,(R (R Z5664 u102 102) u109 109),Z2166,Z2166⟩,⟨Z2999,Z6781,Z2999,Z2999⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4266 u102 102),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1364,Z5019,Z1364,Z1364⟩,⟨(R u46 Z2367 46),(R Z5815 u124 124),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3337,Z6964,Z3337,Z3337⟩⟩,⟨⟨Z755,Z4567,Z755,Z755⟩,⟨Z1520,(R (R Z5219 u91 91) u124 124),Z1520,Z1520⟩,⟨Z2635,Z6242,Z2635,Z2635⟩,⟨Z3574,Z7179,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z7187 u64 64),(R u1 Z8 1)⟩,⟨(R u32 Z770 32),(R Z4579 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5233,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2649,Z6258,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z176 1),Z3806,Z7432,(R u1 Z176 1)⟩,⟨(R u68 Z1016 68),(R Z4759 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5446 u91 91) u102 102) u109 109),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6538,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4028 u78 78),(R Z7681 u64 64),(R Z488 u78 78)⟩,⟨Z1178,(R (R Z4860 u78 78) u109 109),Z1178,Z1178⟩,⟨Z2182,(R Z5671 u102 102),Z2182,Z2182⟩,⟨(R u57 Z3010 57),Z6791,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 Z656 46),Z4290,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1396,Z5027,Z1396,Z1396⟩,⟨Z2412,(R (R Z5829 u109 109) u124 124),Z2412,Z2412⟩,⟨Z3353,Z6982,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,Z7235,(R u65 Z27 65)⟩,⟨Z887,Z4614,Z887,Z887⟩,⟨Z1564,(R Z5290 u109 109),Z1564,Z1564⟩,⟨(R u120 Z2693 120),Z6340,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z248,Z3868,(R Z7460 u64 64),Z248⟩,⟨Z1087,(R (R Z4781 u78 78) u124 124),Z1087,Z1087⟩,⟨(R Z1817 u103 103),(R Z5476 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2907 120),Z6622,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z543 u91 91),Z4086,(R Z7717 u64 64),(R Z543 u91 91)⟩,⟨(R u57 Z1239 57),(R Z4892 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,(R Z5712 u103 103),Z2217,Z2217⟩,⟨Z3076,(R Z6838 u64 64),Z3076,Z3076⟩⟩,⟨⟨Z705,(R (R Z4358 u91 91) u124 124),Z705,Z705⟩,⟨(R (R Z1444 u91 91) u124 124),Z5078,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2446,Z5986,Z2446,Z2446⟩,⟨Z3417,Z7042,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,Z7296,(R u68 (R u65 Z65 65) 68)⟩,⟨Z926,Z4691,Z926,Z926⟩,⟨(R (R Z1604 u91 91) u96 96),Z5339,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3931 u103 103),Z7534,(R u4 Z335 4)⟩,⟨Z1123,(R (R Z4803 u78 78) u91 91),Z1123,Z1123⟩,⟨(R Z1998 u40 40),(R Z5523 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2936 121),Z6731,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4167,(R Z7781 u64 64),(R u68 Z580 68)⟩,⟨Z1311,Z4936,Z1311,Z1311⟩,⟨Z2240,(R (R Z5750 u103 103) u124 124),Z2240,Z2240⟩,⟨(R Z3208 u110 110),Z6901,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z721,Z4414,Z721,Z721⟩,⟨Z1485,(R (R Z5140 u103 103) u109 109),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6098 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3471,(R Z7081 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3775,Z7359,(R u4 Z151 4)⟩,⟨(R u4 Z980 4),(R Z4735 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1659,Z5388,Z1659,Z1659⟩,⟨(R u53 Z2761 53),(R Z6492 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4002 u78 78) u102 102),(R Z7631 u64 64),(R u65 Z422 65)⟩,⟨Z1153,(R Z4825 u78 78),Z1153,Z1153⟩,⟨Z2136,Z5576,Z2136,Z2136⟩,⟨(R u57 Z2952 57),Z6754,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z620,Z4230,Z620,Z620⟩,⟨Z1337,(R (R Z4994 u102 102) u109 109),Z1337,Z1337⟩,⟨(R u46 Z2299 46),(R Z5787 u124 124),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3261,Z6929,Z3261,Z3261⟩⟩,⟨⟨Z743,(R Z4510 u102 102),Z743,Z743⟩,⟨Z1509,(R Z5190 u124 124),Z1509,Z1509⟩,⟨Z2602,Z6194,Z2602,Z2602⟩,⟨Z3540,Z7137,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z7193,(R u1 Z13 1)⟩,⟨(R (R (R Z805 u72 72) u78 78) u96 96),Z4583,(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5250 u102 102) u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2661,Z6286,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z202 65),Z3833,Z7439,(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),(R (R Z4765 u78 78) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1770,(R (R Z5454 u91 91) u103 103),Z1770,Z1770⟩,⟨(R u117 Z2845 117),Z6561,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,(R (R Z4040 u78 78) u124 124),Z7689,Z493⟩,⟨(R u32 Z1184 32),(R Z4866 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2186,(R (R Z5677 u102 102) u124 124),Z2186,Z2186⟩,⟨(R u57 Z3014 57),Z6796,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4303 u124 124),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 Z1401 32),(R Z5035 u109 109),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2416,(R (R Z5836 u109 109) u124 124),Z2416,Z2416⟩,⟨Z3372,(R Z6991 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7243,(R u65 Z31 65)⟩,⟨Z899,(R Z4641 u109 109),Z899,Z899⟩,⟨Z1569,Z5306,Z1569,Z1569⟩,⟨(R (R Z2716 u100 100) u124 124),Z6358,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R (R (R Z276 u72 72) u78 78) u102 102),Z3876,Z7501,(R (R (R Z276 u72 72) u78 78) u102 102)⟩,⟨Z1098,(R Z4785 u78 78),Z1098,Z1098⟩,⟨(R u4 Z1833 4),(R (R Z5483 u91 91) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2920 57),(R Z6650 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4118,(R Z7740 u64 64),(R u4 Z548 4)⟩,⟨(R u57 Z1253 57),(R Z4897 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2224,(R (R Z5717 u103 103) u109 109),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6847 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z709,(R Z4365 u91 91),Z709,Z709⟩,⟨Z1464,(R Z5093 u91 91),Z1464,Z1464⟩,⟨(R u112 Z2487 112),(R Z6026 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3424,Z7053,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3733,Z7300,(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,Z4701,Z941,Z941⟩,⟨(R u32 Z1611 32),(R (R Z5360 u102 102) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2741 117),(R Z6445 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3978 u78 78),Z7567,(R u4 Z346 4)⟩,⟨Z1127,(R (R Z4808 u78 78) u91 91),Z1127,Z1127⟩,⟨Z2083,(R Z5540 u103 103),Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z6736,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4182,(R Z7816 u64 64),(R u68 Z587 68)⟩,⟨Z1319,(R (R Z4955 u91 91) u103 103),Z1319,Z1319⟩,⟨Z2250,(R Z5758 u124 124),Z2250,Z2250⟩,⟨(R Z3233 u64 64),Z6907,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z725,(R Z4478 u102 102),Z725,Z725⟩,⟨Z1497,Z5156,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6126,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,Z7108,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R Z7376 u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z987 4),(R (R Z4740 u78 78) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1692 65),(R Z5405 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6498,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4010 u78 78),Z7638,(R u65 Z430 65)⟩,⟨Z1160,(R (R Z4843 u78 78) u102 102),Z1160,Z1160⟩,⟨(R u46 Z2143 46),Z5586,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z2956 57),(R Z6763 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z625,Z4246,Z625,Z625⟩,⟨Z1346,(R Z5003 u103 103),Z1346,Z1346⟩,⟨(R u46 Z2354 46),(R (R Z5793 u109 109) u124 124),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u120 (R u112 Z3298 112) 120),Z6936,(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨Z747,(R Z4530 u103 103),Z747,Z747⟩,⟨(R u32 Z1513 32),(R Z5200 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2608,Z6222,Z2608,Z2608⟩,⟨Z3548,Z7149,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7199,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4589 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1556 32),Z5268,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2666,Z6305,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3854,Z7444,(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1787,(R (R Z5462 u91 91) u103 103),Z1787,Z1787⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z6568 u64 64),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z515,(R Z4044 u78 78),(R Z7696 u64 64),Z515⟩,⟨(R u32 Z1196 32),(R Z4874 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2193,(R (R (R Z5684 u102 102) u109 109) u124 124),Z2193,Z2193⟩,⟨(R u121 Z3039 121),Z6819,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u46 Z665 46),Z4310,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u32 Z1407 32),Z5050,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2420,Z5862,Z2420,Z2420⟩,⟨Z3382,(R Z7008 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7254,Z35⟩,⟨Z908,(R Z4646 u109 109),Z908,Z908⟩,⟨Z1593,(R (R Z5316 u91 91) u103 103),Z1593,Z1593⟩,⟨(R u53 Z2725 53),Z6370,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z302,Z3881,Z7510,Z302⟩,⟨Z1108,(R (R Z4791 u78 78) u109 109),Z1108,Z1108⟩,⟨(R u53 Z1874 53),(R Z5497 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2928 57),Z6702,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4134,(R Z7753 u64 64),(R u4 Z557 4)⟩,⟨(R u121 Z1271 121),Z4912,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,(R Z5723 u103 103),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6877 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z713,(R Z4374 u102 102),Z713,Z713⟩,⟨Z1472,(R Z5107 u109 109),Z1472,Z1472⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6058,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3430,Z7065,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,(R Z7342 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,Z4708,Z966,Z966⟩,⟨(R u32 Z1618 32),(R Z5371 u103 103),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2747 117),Z6453,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3986 u78 78),Z7580,(R u1 Z392 1)⟩,⟨Z1132,(R (R Z4814 u78 78) u102 102),Z1132,Z1132⟩,⟨(R u57 Z2095 57),Z5550,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z6740,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z595,Z4190,Z595,Z595⟩,⟨Z1326,(R Z4964 u91 91),Z1326,Z1326⟩,⟨(R Z2264 u48 48),(R (R Z5765 u109 109) u124 124),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3243,Z6914,Z3243,Z3243⟩⟩,⟨⟨Z734,(R (R Z4483 u102 102) u109 109),Z734,Z734⟩,⟨(R u32 Z1501 32),Z5163,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2579,Z6162,Z2579,Z2579⟩,⟨Z3498,Z7120,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3794,Z7401,(R u68 Z159 68)⟩,⟨(R u68 Z1002 68),(R Z4749 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1703 65),(R Z5416 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2788 117),Z6522,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z459,(R Z4014 u78 78),Z7647,Z459⟩,⟨Z1164,(R (R Z4849 u78 78) u103 103),Z1164,Z1164⟩,⟨Z2151,(R (R Z5661 u102 102) u103 103),Z2151,Z2151⟩,⟨(R u121 Z2980 121),Z6770,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4252,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1353,Z5012,Z1353,Z1353⟩,⟨(R u46 Z2358 46),Z5809,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3323,Z6943,Z3323,Z3323⟩⟩,⟨⟨Z751,Z4556,Z751,Z751⟩,⟨Z1517,(R Z5213 u91 91),Z1517,Z1517⟩,⟨Z2613,Z6234,Z2613,Z2613⟩,⟨Z3566,Z7173,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7226 u64 64),(R u65 Z23 65)⟩,⟨Z864,Z4599,Z864,Z864⟩,⟨(R u32 Z1560 32),(R Z5277 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2680,Z6310,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z219 65),Z3861,Z7451,(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),(R Z4775 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5470 u91 91) u124 124),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R Z6598 u64 64),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z526,(R Z4048 u78 78),Z7703,Z526⟩,⟨(R u120 Z1215 120),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2207,(R Z5707 u102 102),Z2207,Z2207⟩,⟨Z3072,Z6829,Z3072,Z3072⟩⟩,⟨⟨Z669,(R Z4330 u91 91),Z669,Z669⟩,⟨Z1418,(R Z5065 u109 109),Z1418,Z1418⟩,⟨(R Z2426 u48 48),Z5903,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3388,(R Z7035 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,Z7269,(R u4 (R u1 Z39 1) 4)⟩,⟨Z915,Z4685,Z915,Z915⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5325 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2731 53),Z6406,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z328 u72 72),Z3885,Z7528,(R Z328 u72 72)⟩,⟨Z1116,(R Z4798 u78 78),Z1116,Z1116⟩,⟨(R u46 Z1933 46),(R (R Z5506 u91 91) u124 124),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2932 121),Z6716,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4151,(R Z7768 u64 64),(R u4 Z564 4)⟩,⟨Z1288,(R Z4925 u102 102),Z1288,Z1288⟩,⟨Z2236,(R (R Z5730 u103 103) u109 109),Z2236,Z2236⟩,⟨Z3197,Z6886,Z3197,Z3197⟩⟩,⟨⟨Z717,(R Z4390 u109 109),Z717,Z717⟩,⟨Z1478,(R Z5129 u102 102),Z1478,Z1478⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6068,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3446,Z7072,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3753,Z7350,(R u4 Z147 4)⟩,⟨Z970,(R Z4727 u124 124),Z970,Z970⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5379 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2752 117),Z6486,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z3991 u78 78) u91 91),(R Z7596 u64 64),(R u1 Z405 1)⟩,⟨Z1137,(R (R Z4818 u78 78) u109 109),Z1137,Z1137⟩,⟨(R u121 Z2119 121),(R (R Z5563 u109 109) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),(R Z6747 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z605,(R Z4210 u103 103),Z605,Z605⟩,⟨Z1331,(R Z4971 u109 109),Z1331,Z1331⟩,⟨(R u112 Z2269 112),Z5777,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3256,Z6922,Z3256,Z3256⟩⟩,⟨⟨Z738,(R Z4496 u102 102),Z738,Z738⟩,⟨Z1505,(R Z5171 u109 109),Z1505,Z1505⟩,⟨Z2598,Z6174,Z2598,Z2598⟩,⟨Z3528,Z7129,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3800,Z7424,(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R (R Z4753 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1734,(R Z5429 u91 91),Z1734,Z1734⟩,⟨(R u53 Z2819 53),(R Z6531 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z466,(R (R Z4018 u78 78) u109 109),Z7655,Z466⟩,⟨Z1172,(R (R (R Z4856 u78 78) u103 103) u124 124),Z1172,Z1172⟩,⟨Z2171,(R Z5666 u102 102),Z2171,Z2171⟩,⟨(R u57 Z3000 57),Z6782,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4273,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1366,Z5020,Z1366,Z1366⟩,⟨(R u46 Z2368 46),Z5816,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3339,(R Z6970 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z756,Z4568,Z756,Z756⟩,⟨Z1531,(R Z5220 u91 91),Z1531,Z1531⟩,⟨Z2639,Z6246,Z2639,Z2639⟩,⟨Z3575,Z7180,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30523 ok30523)
