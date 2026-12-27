import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s27290 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113258757996572) (lf 155659) (lf 155659)) (node (lf 105014032031887) (lf 981871586225848350) (lf 105014032031887) (lf 105014032031887)) (node (lf 499769) (lf 1022438071088152588) (lf 499769) (lf 499769)) (node (lf 15638241449) (lf 882809990501924884) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 102263507337268) (lf 1006739467) (lf 1006739467)) (node (lf 7046766631) (lf 1135024765519183918) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 1022418281489170468) (lf 15638143177) (lf 15638143177)) (node (lf 2056439) (lf 6494001599448057430048) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 1026938371710943318) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155307) (lf 8486430117691059191866) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698602707) (lf 7969660049559096819724) (lf 14698602707) (lf 14698602707)) (node (lf 3244303) (lf 7969885255928744820796) (lf 3244303) (lf 3244303))) (node (node (lf 14564139161) (lf 963883575726948380) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925158) (lf 136354475917390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 855768601125404686) (lf 139103322218715) (lf 139103322218715)) (lf 3260743))) (node (node (node (lf 1335435) (lf 774706006252159006) (lf 1335435) (lf 1335435)) (node (lf 1008894837821472912) (lf 138553498779678) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 1022413882368851988) (lf 1613893) (lf 1613893)) (node (lf 2056431) (lf 6936696430122569564182) (lf 2056431) (lf 2056431))) (node (node (lf 42333143965709) (lf 138550680002614) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637881001) (lf 981897974504865844) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1130506872374657072) (lf 1679437) (lf 1679437)) (node (lf 16980549861) (lf 7969840204539308245024) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 16644833413) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 1117012566838296634) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401671) (lf 8117261023746805940236) (lf 5973401671) (lf 5973401671)) (lf 3490077)) (node (node (lf 981871590588432522) (lf 1026940568519524380) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1531963) (lf 125359358771284) (lf 1531963) (lf 1531963)) (node (lf 15101305049) (lf 5682272796012252938260) (lf 15101305049) (lf 15101305049)) (lf 3473755))) (node (node (node (lf 188423) (lf 123155906600990) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 1008919577772015660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1044959918186889238) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 8117459187627968741398) (lf 1941677) (lf 1941677))) (node (node (lf 43433863667727) (lf 963882479369502796) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941055082509) (lf 126458870415412) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 1130524465097834552) (lf 15906480269) (lf 15906480269)) (node (lf 9187586568371679461560) (lf 855785095276462116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 100615985504407) (lf 136350045290524) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 123158993207372) (lf 12550856883) (lf 12550856883)) (node (lf 1108003719927611542) (lf 6936768482219049484300) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457325)) (node (node (lf 33537319477269) (lf 1008900885134540830) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 1135032464785047638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 6789122476433113088020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359083))) (node (node (node (lf 1187975) (lf 123156846125100) (lf 1187975) (lf 1187975)) (node (lf 100617059377319) (lf 136354475638828) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 1022413883174158368) (lf 1646665) (lf 1646665)) (node (lf 1941737) (lf 855785094605373466) (lf 1941737) (lf 1941737))) (node (node (lf 3288473615) (lf 136353267359822) (lf 3288473615) (lf 3288473615)) (node (lf 130304007577741) (lf 1008926175512969270) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695945) (lf 1022435875957178438) (lf 1695945) (lf 1695945)) (node (lf 3449251) (lf 990896383438061616) (lf 3449251) (lf 3449251))) (node (node (lf 5972893719) (lf 16643424284) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593222676) (lf 123159127425102) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1794139) (lf 5534689832924518449166) (lf 1794139) (lf 1794139)) (lf 3473719)) (node (node (lf 2214846491) (lf 1135009371282423838) (lf 2214846491) (lf 2214846491)) (node (lf 12685099180) (lf 1117019166726733924) (lf 12685099180) (lf 12685099180)) (node (lf 128108608413863) (lf 7231871355800711905300) (lf 128108608413863) (lf 128108608413863)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 117656804573212) (lf 548883) (lf 548883)) (node (lf 855771900802187406) (lf 138549068988446) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 466993) (lf 1130500273023090702) (lf 466993) (lf 466993)) (node (lf 16712016041) (lf 8117450179329202356244) (lf 16712016041) (lf 16712016041))) (node (node (lf 10403029131) (lf 8926167092) (lf 10403029131) (lf 10403029131)) (node (lf 3825606697) (lf 138553498910766) (lf 3825606697) (lf 3825606697)) (node (lf 5167996939) (lf 1022425978070679588) (lf 5167996939) (lf 5167996939)) (node (lf 2056419) (lf 8560036935707285307424) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 138552827502678) (lf 10403094675) (lf 10403094675)) (node (lf 105015240155279) (lf 981886979388637242) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 6493929530858903093260) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 972885284402954308) (lf 3227925) (lf 3227925))) (node (node (lf 50029859676187) (lf 138552290164764) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653868811560468630) (lf 1135033563759820878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155916) (lf 6493974567954688507918) (lf 123160135155916) (lf 123160135155916)) (lf 3375445))) (node (node (node (lf 1597603) (lf 837756401035460638) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 8412499018511429255212) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 124807321649172) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859755) (lf 7969714098252183502870) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 963872583764852794) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959808043) (lf 117653516222516) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601153036) (lf 1130511270421233712) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781975) (lf 972881983854805024) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 16913268871) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 136354475753530) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839052823) (lf 855771899526119436) (lf 5839052823) (lf 5839052823)) (lf 3244321)) (node (node (lf 8043618172539877081226) (lf 126458870415388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11584825526706189451290) (lf 136354743484500) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709823844512) (lf 7305586274501646270484) (lf 123709823844512) (lf 123709823844512)) (lf 3318163))) (node (node (node (lf 1237127) (lf 136350046134302) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 963864884029325356) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 1022413882771505178) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 6936696432321592819738) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938927759) (lf 1026932874152804428) (lf 96217938927759) (lf 96217938927759)) (node (lf 90673421238057828838834188) (lf 16913465396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302181903) (lf 1022424880169648188) (lf 5302181903) (lf 5302181903)) (node (lf 2056411) (lf 882809991575666724) (lf 2056411) (lf 2056411))) (node (node (lf 118208171532435) (lf 123156845395996) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 138552155996236) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509769) (lf 8560081960708442816524) (lf 123709622509769) (lf 123709622509769)) (lf 3522863)) (node (node (lf 51131384602653) (lf 927828389891833886) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548349) (lf 1026943874973335642) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 7969714097152671875092) (lf 128108474179749) (lf 128108474179749)) (lf 3539307))) (node (node (node (lf 1187973) (lf 136350985658412) (lf 1187973) (lf 1187973)) (node (lf 127005338427555) (lf 1135032461966475308) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 1022420480244023328) (lf 5973286981) (lf 5973286981)) (node (lf 130857723297968) (lf 8117414153830718210074) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 9731956877) (lf 119855693643860) (lf 9731956877) (lf 9731956877)) (node (lf 130304812884109) (lf 138553498976310) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679561) (lf 5903597691702104670220) (lf 1679561) (lf 1679561)) (node (lf 3178761) (lf 8117414170323392626744) (lf 3178761) (lf 3178761))) (node (node (lf 3825475609) (lf 136351656099868) (lf 3825475609) (lf 3825475609)) (node (lf 1396146674501828630) (lf 8043744299713359953998) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 121510733373595) (lf 6936642382528994508814) (lf 121510733373595) (lf 121510733373595)) (lf 3440955)) (node (node (lf 17044242358287) (lf 8043699237328807100446) (lf 17044242358287) (lf 17044242358287)) (node (lf 16912982188) (lf 1022398488668962828) (lf 16912982188) (lf 16912982188)) (node (lf 9076870068535266394278) (lf 7231916391796985692180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 86870478536732)))) (node (node (node (node (lf 1204357) (lf 15033491484) (lf 1204357) (lf 1204357)) (node (lf 2214846493) (lf 1008926173902356510) (lf 2214846493) (lf 2214846493)) (node (lf 4765294659) (lf 1130524462279262222) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 5903651740395191353366) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 15033491508) (lf 11476787339) (lf 11476787339)) (node (lf 11879653543) (lf 927843783054671924) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 1022418281623388198) (lf 14698520779) (lf 14698520779)) (node (lf 1859763) (lf 8117360113933724549152) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1026940570868416602) (lf 12013723795) (lf 12013723795)) (node (lf 105015105904783) (lf 136351924781114) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 8117243009348296425484) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 8117540278809540624454) (lf 3211543) (lf 3211543))) (node (node (lf 102815008776339) (lf 125351037141020) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614297257) (lf 1026938369496236116) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553499295948) (lf 8117288046444081840142) (lf 138553499295948) (lf 138553499295948)) (lf 3539285))) (node (node (node (lf 172037) (lf 927828393583034398) (lf 172037) (lf 172037)) (node (lf 12013887651) (lf 138550008250412) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 1022438071625023508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023323630321834) (lf 7969822184643240591382) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 774698310208405636) (lf 123157785665594) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234443) (lf 16643686452) (lf 11611234443) (lf 11611234443)) (node (lf 14832738507) (lf 1130524464560963632) (lf 14832738507) (lf 14832738507)) (node (lf 136905775456441) (lf 8117540257918819696672) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83572884127876) (lf 138553901228134) (lf 83572884127876) (lf 83572884127876)) (node (lf 11879702673) (lf 1135033562417643578) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 8560009903114404757516) (lf 119311441649815) (lf 119311441649815)) (lf 3260709)) (node (node (lf 51129505521691) (lf 136354743484444) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 8486484176279750525014) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 6789095454835348815892) (lf 1876195) (lf 1876195)) (lf 3424613))) (node (node (node (lf 598021) (lf 94566925893676) (lf 598021) (lf 598021)) (node (lf 1026915284114751620) (lf 8043744281021662281772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486173379) (lf 1130506870898262042) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958095) (lf 8117288053041151606810) (lf 1958095) (lf 1958095))) (node (node (lf 6420178585566483398790) (lf 113258623828046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460059301) (lf 1008919578443104310) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893165199) (lf 1130531062436134972) (lf 13893165199) (lf 13893165199)) (node (lf 1139548161054703836) (lf 855785095410679846) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7895918115861830975622) (lf 981880382318559260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 1135024767532449868) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043033) (lf 855787292689137676) (lf 136903762043033) (lf 136903762043033)) (lf 3375413)) (node (node (lf 51131384569869) (lf 1026907583170379806) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 1117018066544001114) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 6789140490831622602772) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391859))) (node (node (node (lf 1253521) (lf 927837189676056622) (lf 1253521) (lf 1253521)) (node (lf 8486285992611741450374) (lf 8043708253324154880046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646791) (lf 1022424878290599968) (lf 1646791) (lf 1646791)) (node (lf 811059) (lf 8117540254620284813338) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 126450682986503) (lf 10805715085) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 7896125300132025040954) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843401) (lf 5682263784414951669772) (lf 1843401) (lf 1843401)) (node (lf 3293449) (lf 7969876246530466807864) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 136351924568092) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091735) (lf 1117010369157185614) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224362949183415074970) (lf 6124994650483552600078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3350935)) (node (node (lf 88521357615255) (lf 927828390294700062) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015642808479) (lf 1022407284762116108) (lf 105015642808479) (lf 105015642808479)) (node (lf 57731273498665) (lf 7231952420594004721684) (lf 57731273498665) (lf 57731273498665)) (lf 95666571690012)))) (node (node (node (node (lf 1204359) (lf 16644087836) (lf 1204359) (lf 1204359)) (node (lf 88521290481808) (lf 1135026963468730398) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161584323) (lf 1022405086275698708) (lf 14161584323) (lf 14161584323)) (node (lf 2056429) (lf 7231817313704694988822) (lf 2056429) (lf 2056429))) (node (node (lf 7453250302387237781643) (lf 16912539700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416524453) (lf 138550947823668) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1022435873809694758) (lf 13893197963) (lf 13893197963)) (node (lf 7852564533) (lf 7969822190140798730272) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 138553095938138) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 1135024766324490298) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 6936669403027247153164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326231)) (node (node (lf 120409073901723) (lf 123159664312348) (lf 120409073901723) (lf 120409073901723)) (node (lf 136351858475160) (lf 1026940568519524436) (lf 136351858475160) (lf 136351858475160)) (node (lf 712783) (lf 855787292823355406) (lf 712783) (lf 712783)) (lf 3277145))) (node (node (node (lf 1220741) (lf 963857190602063902) (lf 1220741) (lf 1220741)) (node (lf 55528357437477) (lf 8412634126500250615852) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 1022424877619511318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315497005) (lf 8117414151631694954518) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401540) (lf 138550948438074) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550758563) (lf 138552827101236) (lf 12550758563) (lf 12550758563)) (node (lf 15906480325) (lf 138001461477432) (lf 15906480325) (lf 15906480325)) (node (lf 136904835801273) (lf 8560036937906308562980) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84023517438318590189256710) (lf 927828389891653660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 1008919579919499340) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 7231862344203410636812) (lf 972895731106496662) (lf 972895731106496662)) (lf 3309863)) (node (node (lf 33537051025421) (lf 6862963501421172195358) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911276699) (lf 1035951073959657558) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 7969687075554907602964) (lf 1876069) (lf 1876069)) (lf 3408231))) (node (node (node (lf 598041) (lf 94566926155820) (lf 598041) (lf 598041)) (node (lf 88858040197222780681601030) (lf 1008926174841880620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 1022438072027676698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 6936768489915630878746) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842271574514024582) (lf 981897977524863054) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390243469) (lf 136351656345654) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071970524325265550) (lf 1022425980218163268) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9335178535360133824700) (lf 8117396151526836600880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1253401) (lf 5637570588) (lf 1253401) (lf 1253401)) (node (lf 64324987297813) (lf 138553499156556) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008925627905540248) (lf 990896381022142476) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522869)) (node (node (lf 85837127663781805736230924) (lf 7600896314765679738910) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 138553767755876) (lf 4094074909) (lf 4094074909)) (node (lf 1612345848116297798) (lf 7305649324896429572116) (lf 1612345848116297798) (lf 1612345848116297798)) (lf 3252619))) (node (node (node (lf 1646745) (lf 123156980359214) (lf 1646745) (lf 1646745)) (node (lf 1384489) (lf 123156979941422) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 1130522264463933472) (lf 14564270277) (lf 14564270277)) (node (lf 2056437) (lf 6789140497428692369440) (lf 2056437) (lf 2056437))) (node (node (lf 1319057) (lf 981902375571374166) (lf 1319057) (lf 1319057)) (node (lf 26941189316623) (lf 7896134307331279798330) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 6789068428839538032652) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 8560280143281303289912) (lf 3260685) (lf 3260685))) (node (node (lf 12416393365) (lf 981896874993221660) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841239) (lf 1117012568180473934) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398294557) (lf 8117243010447808053262) (lf 51133398294557) (lf 51133398294557)) (lf 3547567)) (node (node (lf 105014166282391) (lf 8412643126002923978782) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015844126878) (lf 124807321583628) (lf 105015844126878) (lf 105015844126878)) (node (lf 16712016103) (lf 7231970434992514236436) (lf 16712016103) (lf 16712016103)) (lf 102263507337244))))) (node (node (node (node (node (lf 286731) (lf 8926167068) (lf 286731) (lf 286731)) (node (lf 105014031999119) (lf 123155906199582) (lf 105014031999119) (lf 105014031999119)) (node (lf 499761) (lf 1044959917515800588) (lf 499761) (lf 499761)) (node (lf 136904835899593) (lf 972881983049498644) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812045835) (lf 112159112134708) (lf 1812045835) (lf 1812045835)) (node (lf 3288670245) (lf 1008926174976098350) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1022420480512458788) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 6789149504627947126816) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 1035945570965700694) (lf 5570207763) (lf 5570207763)) (node (lf 97318524510351) (lf 1117005969768431674) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 8117234002149041668108) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 8117459208518689669180) (lf 3260687) (lf 3260687))) (node (node (lf 7969822190145161576596) (lf 981897974504865820) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651925142) (lf 138553499172942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766861) (lf 7231817309306648477710) (lf 139103053766861) (lf 139103053766861)) (lf 3375437))) (node (node (node (lf 1597579) (lf 774706006386376734) (lf 1597579) (lf 1597579)) (node (lf 123156108083344) (lf 1117018062517469214) (lf 123156108083344) (lf 123156108083344)) (node (lf 42336097181763) (lf 1130500273425743892) (lf 42336097181763) (lf 42336097181763)) (node (lf 1958091) (lf 855771900197208086) (lf 1958091) (lf 1958091))) (node (node (lf 42334217805837) (lf 927843786880041018) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 123159127375924) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 124807321878576) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 8117414157129253093408) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 16644833287) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 1135026965347778618) (lf 1450033) (lf 1450033)) (node (lf 5973401623) (lf 6493974566855176880140) (lf 5973401623) (lf 5973401623)) (lf 3522845)) (node (node (lf 981886983952621714) (lf 136354072313884) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414163272303001642) (lf 126458870415444) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 123709890961569) (lf 5903633724897170210836) (lf 123709890961569) (lf 123709890961569)) (lf 3490139))) (node (node (node (lf 319495) (lf 123155906617374) (lf 319495) (lf 319495)) (node (lf 88255274414894044227608580) (lf 8412643133699505373228) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 47834058006599) (lf 1022405086678351898) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484325) (lf 8117540252421261557782) (lf 16980484325) (lf 16980484325))) (node (node (lf 81604190059559036492267526) (lf 981896877879017548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 16644833332) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 1044959920468590648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1121531562716496056) (lf 7231952429390097743908) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 118208171548823) (lf 138549068546076) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 1026932871938080844) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 855780695619272716) (lf 1777753) (lf 1777753)) (lf 3359023)) (node (node (lf 51129505521685) (lf 8412490003615593103390) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227824150619963546) (lf 1117019165787209814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 6936696429023057936404) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391851))) (node (node (node (lf 1253511) (lf 1026915281966759980) (lf 1253511) (lf 1253511)) (node (lf 127005338443943) (lf 138553498894380) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 1130500274231050272) (lf 4899528773) (lf 4899528773)) (node (lf 15906709681) (lf 8117396139432208695322) (lf 15906709681) (lf 15906709681))) (node (node (lf 2214731789) (lf 138552290615374) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 1117012566569861174) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843407) (lf 1022438076188426328) (lf 1843407) (lf 1843407)) (node (lf 3514795) (lf 8117450194722365145136) (lf 3514795) (lf 3514795))) (node (node (lf 2214797333) (lf 16911859740) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 1026933971449708622) (lf 1499191) (lf 1499191)) (node (lf 6241869851) (lf 5682263785514463297550) (lf 6241869851) (lf 6241869851)) (lf 3522871)) (node (node (lf 18144022421519) (lf 7600977379558972555294) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150198956) (lf 1135033565236215908) (lf 138551150198956) (lf 138551150198956)) (node (lf 131407143297191) (lf 6789194534027151147028) (lf 131407143297191) (lf 131407143297191)) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 119855693643804) (lf 548899) (lf 548899)) (node (lf 855771900802154638) (lf 8043744273325080887326) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 466977) (lf 1022424877082640398) (lf 466977) (lf 466977)) (node (lf 9150634525732254580904) (lf 8117459186528457113620) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476770955) (lf 117656670355508) (lf 11476770955) (lf 11476770955)) (node (lf 7046832169) (lf 138555109523502) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1022435873675477028) (lf 6107553867) (lf 6107553867)) (node (lf 2056403) (lf 6789194540624220913696) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 123159933132890) (lf 12013707411) (lf 12013707411)) (node (lf 131404458762415) (lf 123157785247802) (lf 131404458762415) (lf 131404458762415)) (node (lf 981902380672499858) (lf 6789077436038792790028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3277077) (lf 990899682912469060) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 117653516222492) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 138555109785678) (lf 1515577) (lf 1515577)) (node (lf 138553499295962) (lf 6936696425724523053070) (lf 138553499295962) (lf 138553499295962)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 837756401169678366) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 94563637559340) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1022424877485293588) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056395) (lf 8117288050842128351254) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017453136398098436) (lf 963872583899070522) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745468587) (lf 15033073716) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 1022435874480783408) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781943) (lf 990896382364319776) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840614172431630340) (lf 136354743754852) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 138553499009082) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441748167) (lf 7231844329804901122060) (lf 119311441748167) (lf 119311441748167)) (lf 3178789)) (node (node (lf 18143888236565) (lf 16644833308) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 16913465428) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 8117243013746342936596) (lf 1859683) (lf 1859683)) (lf 3342687))) (node (node (node (lf 1368199) (lf 138549069389854) (lf 1368199) (lf 1368199)) (node (lf 774711505958748292) (lf 123156845723692) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768226848774) (lf 1130500273828397082) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16980484269) (lf 855771900465643546) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124955787) (lf 1035940073407561804) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390292645) (lf 1008908583326662710) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1130512370738184252) (lf 13893198023) (lf 13893198023)) (node (lf 2056379) (lf 7305793448880598712356) (lf 2056379) (lf 2056379))) (node (node (lf 118209782145171) (lf 1026915279751708700) (lf 118209782145171) (lf 118209782145171)) (node (lf 837769598262853778) (lf 8043744298613848326220) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136904298930391) (lf 6936804511016068513804) (lf 136904298930391) (lf 136904298930391)) (lf 3211569)) (node (node (lf 33537050976269) (lf 86867056164894) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124085) (lf 1035951074228093018) (lf 4094124085) (lf 4094124085)) (node (lf 130307497435301) (lf 8117288049742616723476) (lf 130307497435301) (lf 130307497435301)) (lf 3285391))) (node (node (node (lf 1253509) (lf 138550008913964) (lf 1253509) (lf 1253509)) (node (lf 127005875298467) (lf 123156979679278) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028805) (lf 1130506871300915232) (lf 7047028805) (lf 7047028805)) (node (lf 958563) (lf 990896381961666586) (lf 958563) (lf 958563))) (node (node (lf 10805715087) (lf 15033475156) (lf 10805715087) (lf 10805715087)) (node (lf 8707709976289488486564) (lf 1117019163639726134) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843405) (lf 6493893502061884063756) (lf 1843405) (lf 1843405)) (node (lf 3211529) (lf 882809992917844024) (lf 3211529) (lf 3211529))) (node (node (lf 5972959257) (lf 102260219002908) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091763) (lf 1008923978100293710) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020867820241098) (lf 8117234003248553295886) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3473723)) (node (node (lf 2080595991) (lf 1008918477320847390) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 1022399588180606988) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870067985174806694) (lf 8117360107336654782484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94566925828124)))) (node (node (node (node (lf 1335429) (lf 125353251864604) (lf 1335429) (lf 1335429)) (node (lf 10625473221738958618640) (lf 8412697169198452523038) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5570601027) (lf 1044959917650018318) (lf 5570601027) (lf 5570601027)) (node (lf 1630362445313294378) (lf 6789095455934860443670) (lf 1630362445313294378) (lf 1630362445313294378))) (node (node (lf 13624270987) (lf 125353251864628) (lf 13624270987) (lf 13624270987)) (node (lf 12416524455) (lf 963872580610506804) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1130506871703568422) (lf 13758980235) (lf 13758980235)) (node (lf 1728691) (lf 8560081971703559094304) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1035947769988956250) (lf 14161207443) (lf 14161207443)) (node (lf 105015105872015) (lf 8043744288718243676218) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132995510293) (lf 5903651734897633214476) (lf 51132995510293) (lf 51132995510293)) (lf 3227927)) (node (node (lf 120407194820755) (lf 16643686428) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297241) (lf 136353803845716) (lf 136901614297241) (lf 136901614297241)) (node (lf 745559) (lf 7305658328797149446158) (lf 745559) (lf 745559)) (lf 3178841))) (node (node (node (lf 303109) (lf 927828393717252126) (lf 303109) (lf 303109)) (node (lf 8338730055520019054755) (lf 8412535047308448284716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 1044959918052671508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 855787293360226326) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 1026922978548154426) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452195) (lf 981902372551442484) (lf 11745452195) (lf 11745452195)) (node (lf 13758980237) (lf 846777891659677752) (lf 13758980237) (lf 13758980237)) (node (lf 136905641238745) (lf 8560280130087163756576) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10000416900) (lf 138553901244518) (lf 10000416900) (lf 10000416900)) (node (lf 11879686313) (lf 927853679062138956) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415255) (lf 6493992581253686394892) (lf 135804250415255) (lf 135804250415255)) (lf 3309861)) (node (node (lf 15944730714125) (lf 138553766739996) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648939) (lf 1117012568717344854) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892579) (lf 6936669407425293664276) (lf 1892579) (lf 1892579)) (lf 3457381))) (node (node (node (lf 204817) (lf 94567060111404) (lf 204817) (lf 204817)) (node (lf 1026915284316102788) (lf 1008923975818592300) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023044291) (lf 124807321698330) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958063) (lf 8117306067439661121562) (lf 1958063) (lf 1958063))) (node (node (lf 7600770206283894702214) (lf 963883578881130574) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 1117005969499996214) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714383) (lf 124807724646468) (lf 16040714383) (lf 16040714383)) (node (lf 1139548161054703804) (lf 990896382766972966) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7896026202252887867526) (lf 123156979630108) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538930286613) (lf 1117012568046256204) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930377) (lf 7969840193544191967244) (lf 136904298930377) (lf 136904298930377)) (lf 3424565)) (node (node (lf 85837127663781805736280084) (lf 136350045470750) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 1135032465053483098) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074083391570215076) (lf 6936714443421567451156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424627))) (node (node (node (lf 1384593) (lf 95666437783598) (lf 1384593) (lf 1384593)) (node (lf 8486322021408760414342) (lf 1008919577906233390) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 1130511269347491872) (lf 14564270279) (lf 14564270279)) (node (lf 679987) (lf 8560280126788628873242) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 16644087892) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 8043699252721969889338) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843345) (lf 5903624713299868942348) (lf 1843345) (lf 1843345)) (node (lf 3178765) (lf 8117450199120411656248) (lf 3178765) (lf 3178765))) (node (node (lf 12416393367) (lf 138550947823644) (lf 12416393367) (lf 12416393367)) (node (lf 135802505339063) (lf 1135024767666667598) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126020317460381850) (lf 6936651389728249266190) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408193)) (node (node (lf 88521357615247) (lf 7896134291938117009438) (lf 88521357615247) (lf 88521357615247)) (node (lf 860289795624386718) (lf 1022408384273760268) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1621353596925313064) (lf 7969822183543728963604) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 8925904924)))) (node (node (node (node (lf 1335431) (lf 16644104220) (lf 1335431) (lf 1335431)) (node (lf 1008894837821472912) (lf 1026943870946803742) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624729795) (lf 1130491477332590612) (lf 13624729795) (lf 13624729795)) (node (lf 1941707) (lf 7305604289999667413014) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 100064484294710) (lf 1155085) (lf 1155085)) (node (lf 15637749925) (lf 123158993141812) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1044959919260631078) (lf 14698504387) (lf 14698504387)) (node (lf 7852433461) (lf 8117396142730743578656) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 125359359041636) (lf 1220629) (lf 1220629)) (node (lf 8781442908838841073806) (lf 1008926175781404730) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726246480931749908) (lf 855768600991186956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244315)) (node (node (lf 120409073868947) (lf 1026938369496236060) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116994424628641944) (lf 1035947767908483156) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 712735) (lf 8117414147233648443406) (lf 712735) (lf 712735)) (lf 3342681))) (node (node (node (lf 1351813) (lf 963857190736281630) (lf 1351813) (lf 1351813)) (node (lf 55528894308389) (lf 927836086876094508) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 1022425977131155478) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941733) (lf 882809990636142614) (lf 1941733) (lf 1941733))) (node (node (lf 1171471) (lf 138550948454458) (lf 1171471) (lf 1171471)) (node (lf 12550758539) (lf 123159932780596) (lf 12550758539) (lf 12550758539)) (node (lf 13758931085) (lf 1022424879901212728) (lf 13758931085) (lf 13758931085)) (node (lf 1121531563521933528) (lf 6789194542823244169252) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84023517546404981246148614) (lf 963857187447488540) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 1117005970976391244) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068054) (lf 8117306059743079727116) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3375405)) (node (node (lf 51129237069837) (lf 7600833264370896437278) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911211163) (lf 136354475982934) (lf 105015911211163) (lf 105015911211163)) (node (lf 59930430971941) (lf 8117261028144852451348) (lf 59930430971941) (lf 59930430971941)) (lf 3457383))) (node (node (node (lf 598057) (lf 94563637493767) (lf 598057) (lf 598057)) (node (lf 88859811084653856798556166) (lf 8412697176895033917484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1130524463084568602) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958121) (lf 855780696558796826) (lf 1958121) (lf 1958121))) (node (node (lf 1187857) (lf 123159127826510) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 1008923976489680950) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101190349) (lf 1022435875822960708) (lf 15101190349) (lf 15101190349)) (node (lf 3162371) (lf 8560118009296671146032) (lf 3162371) (lf 3162371))) (node (node (lf 1677910037) (lf 117653515960348) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 138555109769292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867454570648) (lf 8117450174931155845132) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3359031)) (node (node (lf 1302559) (lf 837756397747126302) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 136354878718054) (lf 4094009373) (lf 4094009373)) (node (lf 1612345848116297766) (lf 7969732111551181389844) (lf 1612345848116297766) (lf 1612345848116297766)) (lf 3449251))) (node (node (node (lf 1646761) (lf 1026916381478387758) (lf 1646761) (lf 1646761)) (node (lf 2751782949) (lf 8043744282121173909550) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 1022438072430329888) (lf 15638012101) (lf 15638012101)) (node (lf 2007267) (lf 6936714450018637217824) (lf 2007267) (lf 2007267))) (node (node (lf 1450129) (lf 123159664312325) (lf 1450129) (lf 1450129)) (node (lf 1360113478899417126) (lf 8043708259921224646714) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 6107603027) (lf 6936642381429482881036) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 990896384243367996) (lf 3293453) (lf 3293453))) (node (node (lf 14563877013) (lf 123158993141788) (lf 14563877013) (lf 14563877013)) (node (lf 100617327796375) (lf 1135026966689955918) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 5903651735997144842254) (lf 51133398229021) (lf 51133398229021)) (lf 3195205)) (node (node (lf 105014166282383) (lf 1117005967889383454) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015575691422) (lf 1022424876948422668) (lf 105015575691422) (lf 105015575691422)) (node (lf 15638257833) (lf 7969840197942238478356) (lf 15638257833) (lf 15638257833)) (lf 112159112134684))))) (node (node (node (node (node (lf 548875) (lf 5637373959) (lf 548875) (lf 548875)) (node (lf 720663361889681550) (lf 1026907583170641950) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 499745) (lf 1022405085873045518) (lf 499745) (lf 499745)) (node (lf 136904835899561) (lf 990896381559013396) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812062219) (lf 113258623778868) (lf 1812062219) (lf 1812062219)) (node (lf 3825541157) (lf 1026943872020545582) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 124807321780260) (lf 5302231115) (lf 5302231115)) (node (lf 2023635) (lf 6936723457217891975200) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 136353804247126) (lf 1812127763) (lf 1812127763)) (node (lf 105015240155303) (lf 1135020368277913658) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 5682272791614206427148) (lf 14430134419) (lf 14430134419)) (node (lf 3326223) (lf 8117540273311982485564) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 123159127375900) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1117018065738694734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139103322218701) (lf 8117261024846317568014) (lf 139103322218701) (lf 139103322218701)) (lf 3440973))) (node (node (node (lf 1335443) (lf 783713205641134110) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 138555109392414) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 846758100450377748) (lf 55530236715075) (lf 55530236715075)) (node (lf 1958059) (lf 7231844335302459260950) (lf 1958059) (lf 1958059))) (node (node (lf 80999653353768227677749252) (lf 102263507550266) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154485291) (lf 136353266909236) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153092) (lf 138001461411888) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16712130775) (lf 882809991307231264) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 16644833415) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719405) (lf 1026943872825851962) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 6789122472035066576908) (lf 48934106488855) (lf 48934106488855)) (lf 3178785)) (node (node (lf 981886983952621706) (lf 138553095569436) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1414163272303001626) (lf 16644833364) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101304993) (lf 6789077440436839301140) (lf 15101304993) (lf 15101304993)) (lf 3539291))) (node (node (node (lf 581639) (lf 1026907585385365534) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 1117005968828907564) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687948871) (lf 1130491477735243802) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676941) (lf 6493974574551758274586) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370651179753903570950) (lf 123158993608780) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651620) (lf 16913268788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 124807321976892) (lf 1695823) (lf 1695823)) (node (lf 1121530463204868280) (lf 8560118002699601379364) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 118209782161559) (lf 837764092583575580) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 1035940071327039564) (lf 12282388627) (lf 12282388627)) (node (lf 1549287205854838808) (lf 7231916387398939181068) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3408175)) (node (node (lf 33537319477261) (lf 8043564129339985739806) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224218816401005428890) (lf 1135033564296691798) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134705812644037) (lf 855771900062990356) (lf 134705812644037) (lf 134705812644037)) (lf 3457387))) (node (node (node (lf 1384583) (lf 1026915282100977708) (lf 1384583) (lf 1384583)) (node (lf 127005875314855) (lf 8486529189186280128556) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 1022418281220735008) (lf 5973286983) (lf 5973286983)) (node (lf 1941681) (lf 855787293628661786) (lf 1941681) (lf 1941681))) (node (node (lf 3288473613) (lf 138552290631758) (lf 3288473613) (lf 3288473613)) (node (lf 130304812884133) (lf 1026943872557416502) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101190289) (lf 1044959922616074328) (lf 15101190289) (lf 15101190289)) (node (lf 3547567) (lf 8117540266714912718896) (lf 3547567) (lf 3547567))) (node (node (lf 3825410069) (lf 981884780365135900) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 136353266958414) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765561280206010400794) (lf 5903624714399380570126) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3359035)) (node (node (lf 2214846487) (lf 918821191039942686) (lf 2214846487) (lf 2214846487)) (node (lf 16912982202) (lf 138555109965924) (lf 16912982202) (lf 16912982202)) (node (lf 135805189808295) (lf 6936768486617095995412) (lf 135805189808295) (lf 135805189808295)) (lf 16912523271)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 1008923974879068190) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 401441) (lf 1130511268139532302) (lf 401441) (lf 401441)) (node (lf 893003) (lf 8117540251321749930004) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 119855693643828) (lf 13624254603) (lf 13624254603)) (node (lf 7046897705) (lf 123157516566580) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 1022438072698765348) (lf 13893214411) (lf 13893214411)) (node (lf 2056371) (lf 6936768493214165762080) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 123159933149274) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 1026922976333430842) (lf 131403519221903) (lf 131403519221903)) (node (lf 51133264076869) (lf 6936651388628737638412) (lf 51133264076869) (lf 51133264076869)) (node (lf 3293461) (lf 990910678028746840) (lf 3293461) (lf 3293461))) (node (node (lf 50031738740763) (lf 119852807913500) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825655861) (lf 981902372551442516) (lf 3825655861) (lf 3825655861)) (node (lf 1135030266232520908) (lf 855771899660337166) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3473749))) (node (node (node (lf 1089541) (lf 918821194328277022) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 123156845461548) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1022425976996937748) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056363) (lf 6936804516513626652694) (lf 2056363) (lf 2056363))) (node (node (lf 112711552835723) (lf 981886982274367546) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234467) (lf 125351037141044) (lf 11611234467) (lf 11611234467)) (node (lf 12249124504285601103884) (lf 1130522265537675312) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577650871) (lf 1044939577892864032) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371656237060) (lf 138553767010404) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702701) (lf 1117018064396517434) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 7969714092754625363980) (lf 119311441748119) (lf 119311441748119)) (lf 3195173)) (node (node (lf 18143888236557) (lf 16913268764) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559987) (lf 1008926177660452950) (lf 105016045559987) (lf 105016045559987)) (node (lf 827491) (lf 5903651739295679725588) (lf 827491) (lf 827491)) (lf 3514795))) (node (node (node (lf 1630343) (lf 138549069406238) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 1026915279752036396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393167559) (lf 1130504671874973722) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906480301) (lf 7231844337501482516506) (lf 15906480301) (lf 15906480301))) (node (node (lf 113811198697611) (lf 136353133142092) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915728511147) (lf 1008918478931460150) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197967) (lf 1022438074309378108) (lf 13893197967) (lf 13893197967)) (node (lf 139104664395965) (lf 8560172045895129923620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 118209782210711) (lf 138550008184860) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638579237) (lf 1008923977966075980) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709622509721) (lf 855785093665849356) (lf 123709622509721) (lf 123709622509721)) (lf 3244337)) (node (node (lf 51129237020685) (lf 981871586225586206) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124077) (lf 136354476015706) (lf 4094124077) (lf 4094124077)) (node (lf 134705543946405) (lf 8560009907512451268628) (lf 134705543946405) (lf 134705543946405)) (lf 3482023))) (node (node (node (lf 1384581) (lf 95666437521454) (lf 1384581) (lf 1384581)) (node (lf 127005875364007) (lf 1008906383766503470) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 124807321747488) (lf 7047159881) (lf 7047159881)) (node (lf 958547) (lf 8117450182627737239578) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 15033491540) (lf 11879456911) (lf 11879456911)) (node (lf 8707655931444491223180) (lf 138555109589046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101173905) (lf 6936615359831718608908) (lf 15101173905) (lf 15101173905)) (node (lf 3227913) (lf 972881985465417784) (lf 3227913) (lf 3227913))) (node (node (lf 5973155865) (lf 981886979388424220) (lf 5973155865) (lf 5973155865)) (node (lf 101717107957911) (lf 8412679181188222074958) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020867820241050) (lf 5682272792713718054926) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3506491)) (node (node (lf 2080595983) (lf 1117004868377739294) (lf 2080595983) (lf 2080595983)) (node (lf 105015911309471) (lf 1022401787203895308) (lf 105015911309471) (lf 105015911309471)) (node (lf 1908841) (lf 6936804515414115024916) (lf 1908841) (lf 1908841)) (lf 94567060045852)))) (node (node (node (node (lf 1597573) (lf 125353386082332) (lf 1597573) (lf 1597573)) (node (lf 123705863954585) (lf 8486484145493424947230) (lf 123705863954585) (lf 123705863954585)) (node (lf 13356277955) (lf 1022399588717477908) (lf 13356277955) (lf 13356277955)) (node (lf 1958125) (lf 6936669408524805292054) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 16644087860) (lf 11476885643) (lf 11476885643)) (node (lf 15637749927) (lf 981886979388424244) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 124807321796646) (lf 13893198019) (lf 13893198019)) (node (lf 9224480056518695862450) (lf 6936804522011184791584) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 136354072666202) (lf 12013756563) (lf 12013756563)) (node (lf 131404458745999) (lf 1008923976758116410) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632900) (lf 6493947545257412608012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3277079)) (node (node (lf 102815008776331) (lf 16912121884) (lf 102815008776331) (lf 102815008776331)) (node (lf 101717040758936) (lf 138552827101268) (lf 101717040758936) (lf 101717040758936)) (node (lf 745551) (lf 6936804512115580141582) (lf 745551) (lf 745551)) (lf 3211609))) (node (node (node (lf 565253) (lf 86870344761374) (lf 565253) (lf 565253)) (node (lf 1351717) (lf 8043618180232095678508) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1022405086409916438) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693645) (lf 7305757412386998288406) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 136351925182522) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 123159664312372) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 1130506872911527992) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905641238713) (lf 6789149506826970382372) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10201768068) (lf 16913465477) (lf 10201768068) (lf 10201768068)) (node (lf 11879686289) (lf 7896134317226884448332) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 6789140486433576091660) (lf 118211661586583) (lf 118211661586583)) (lf 3211559)) (node (node (lf 33537051025429) (lf 16913465372) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399648923) (lf 1135026967226826838) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 855768601528057876) (lf 1859779) (lf 1859779)) (lf 3506533))) (node (node (node (lf 598033) (lf 918828890909671468) (lf 598033) (lf 598033)) (node (lf 1368103) (lf 8412679162496524402732) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1022424877887946778) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 8117315074638915878938) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 963883579015348302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460059277) (lf 1135020368009478198) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 124809066823768) (lf 113813078204559) (lf 113813078204559)) (node (lf 1139548161054572732) (lf 6936804530807277813808) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7896026205551489900678) (lf 136351119163420) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638464533) (lf 1135026966555738188) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930329) (lf 8117414146134136815628) (lf 136904298930329) (lf 136904298930329)) (lf 3473717)) (node (node (lf 85837127663781805736280076) (lf 1008906382692761630) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 1035953273654001764) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 855774099086278676) (lf 1892455) (lf 1892455)) (lf 3473779))) (node (node (node (lf 1646737) (lf 981880385204600878) (lf 1646737) (lf 1646737)) (node (lf 8486322024707362447494) (lf 1117005968963125294) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638012103) (lf 1022425977802244128) (lf 15638012103) (lf 15638012103)) (node (lf 1666395640378834994) (lf 6125057710773940551712) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1187981) (lf 16912523348) (lf 1187981) (lf 1187981)) (node (lf 1433647) (lf 1008918479199895610) (lf 1433647) (lf 1433647)) (node (lf 1008919579920498832) (lf 6051198665889813790732) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3195149) (lf 7969885253729721565240) (lf 3195149) (lf 3195149))) (node (node (lf 14563877015) (lf 112155823800348) (lf 14563877015) (lf 14563877015)) (node (lf 101717107859607) (lf 1008926177123582030) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 855766402102116366) (lf 1810525) (lf 1810525)) (lf 3473729)) (node (node (lf 105014166282395) (lf 8043708244528061857822) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015844192430) (lf 1022413881831981068) (lf 105015844192430) (lf 105015844192430)) (node (lf 15638257893) (lf 8117396136133673811988) (lf 15638257893) (lf 15638257893)) (lf 9060122652)))) (node (node (node (node (lf 1597575) (lf 16912523292) (lf 1597575) (lf 1597575)) (node (lf 123156108132504) (lf 1035951070201561118) (lf 123156108132504) (lf 123156108132504)) (node (lf 14161600707) (lf 1022407285298987028) (lf 14161600707) (lf 14161600707)) (node (lf 1941675) (lf 8117261029244364079126) (lf 1941675) (lf 1941675))) (node (node (lf 42333143932939) (lf 123157517230134) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416589993) (lf 138552155930676) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 1022418282294476848) (lf 14698504331) (lf 14698504331)) (node (lf 16980582645) (lf 8560118000500578123808) (lf 16980582645) (lf 16980582645))) (node (node (lf 29139004465171) (lf 125359359058020) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651726) (lf 8412697184591615311930) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400518164) (lf 7231817308207136849932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3375389)) (node (node (lf 120409073868939) (lf 138552827101212) (lf 120409073868939) (lf 120409073868939)) (node (lf 1116994424628641944) (lf 136354072313940) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 647199) (lf 990896381156360206) (lf 647199) (lf 647199)) (lf 3359067))) (node (node (node (lf 1613957) (lf 981871589111578654) (lf 1613957) (lf 1613957)) (node (lf 55528894341157) (lf 7896134299634698403884) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1022435872735952918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2072813) (lf 990896381693231126) (lf 2072813) (lf 2072813))) (node (node (lf 25840603766799) (lf 927853682350473292) (lf 25840603766799) (lf 25840603766799)) (node (lf 6862972516324592599178) (lf 136354072313908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906611405) (lf 1022425979412856888) (lf 15906611405) (lf 15906611405)) (node (lf 1121531563521933496) (lf 7231916400593078714404) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84023517546408279848181766) (lf 981871586225405980) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 1135020369485873228) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 6936723446222775697420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391789)) (node (node (lf 51131384569883) (lf 774706002963824670) (lf 51131384569883) (lf 51131384569883)) (node (lf 102816351084699) (lf 138553499238486) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 6051252713483388846100) (lf 57731139018789) (lf 57731139018789)) (lf 3539303))) (node (node (node (lf 79791760605869320014184452) (lf 963864887183458348) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88859811120682653817520134) (lf 1117012565898772524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489772093574) (lf 1022407286104293408) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040927409) (lf 8117360110635189665818) (lf 16040927409) (lf 16040927409))) (node (node (lf 1140973581) (lf 123159127842894) (lf 1140973581) (lf 1140973581)) (node (lf 103915728511117) (lf 8486466144289054965814) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695949) (lf 1022438074846249028) (lf 1695949) (lf 1695949)) (node (lf 3227907) (lf 8117414165925346115632) (lf 3227907) (lf 3227907))) (node (node (lf 2214797335) (lf 119852807651356) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337364) (lf 963883575726997582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117012018962432152) (lf 8117459182130410602508) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3408183)) (node (node (lf 18144022454295) (lf 8043618172535514284062) (lf 18144022454295) (lf 18144022454295)) (node (lf 33538661785629) (lf 138553901973606) (lf 33538661785629) (lf 33538661785629)) (node (lf 1612345298024710182) (lf 8560027921910960783380) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3187075))) (node (node (node (lf 7379454317793767374980) (lf 136351119876142) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288670247) (lf 1008923975952810030) (lf 3288670247) (lf 3288670247)) (node (lf 1777865) (lf 1130524463487221792) (lf 1777865) (lf 1777865)) (node (lf 2007251) (lf 855774099891585056) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 123159664697430) (lf 1204243) (lf 1204243)) (node (lf 1360113478899417102) (lf 1008919578711539770) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 5704933443) (lf 855765302456254476) (lf 5704933443) (lf 5704933443)) (node (lf 3162383) (lf 7969876248729490063420) (lf 3162383) (lf 3162383))) (node (node (lf 12416458905) (lf 136353132675100) (lf 12416458905) (lf 12416458905)) (node (lf 105015642742935) (lf 1026943874168029262) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995575837) (lf 6789095451536813932558) (lf 51132995575837) (lf 51132995575837)) (lf 3162439)) (node (node (lf 87421577519247) (lf 1135020366398865438) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094107697) (lf 1022425976460066828) (lf 4094107697) (lf 4094107697)) (node (lf 16712016101) (lf 8117414150532183326740) (lf 16712016101) (lf 16712016101)) (lf 112159246352412))))) (node (node (node (node (node (lf 286739) (lf 9060384796) (lf 286739) (lf 286739)) (node (lf 855771900802187414) (lf 136350045732894) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 3825606689) (lf 1130491476929937422) (lf 3825606689) (lf 3825606689)) (node (lf 16712016073) (lf 1044939577087557652) (lf 16712016073) (lf 16712016073))) (node (node (lf 9597722763) (lf 113258757996596) (lf 9597722763) (lf 9597722763)) (node (lf 7046766629) (lf 136354475655214) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1022424878559035428) (lf 6107537483) (lf 6107537483)) (node (lf 2023603) (lf 855775199403229216) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 138552827486294) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 963872580610719802) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 5903633720499123699724) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 891820491110137924) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 136353266909212) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 1135032464248176718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520908) (lf 6125039686479826386958) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3490125))) (node (node (node (lf 1597587) (lf 86870344499230) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 1008901985585709100) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 1022420479438716948) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859787) (lf 7305631311597431685142) (lf 1859787) (lf 1859787))) (node (node (lf 81000833945388945089052676) (lf 102263641767994) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959791659) (lf 138552290164788) (lf 3959791659) (lf 3959791659)) (node (lf 12249052438445024641036) (lf 1022424879364341808) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16712130743) (lf 891817190561988640) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 16913268869) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719377) (lf 1035951072080609338) (lf 3288719377) (lf 3288719377)) (node (lf 5839151175) (lf 6936696424625011425292) (lf 5839151175) (lf 5839151175)) (lf 3211553)) (node (node (lf 981886983751221386) (lf 125359358771228) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414163272302936090) (lf 16913268820) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15101272225) (lf 6936651393026784149524) (lf 15101272225) (lf 15101272225)) (lf 3277151))) (node (node (node (lf 1171591) (lf 1035914784640122910) (lf 1171591) (lf 1171591)) (node (lf 125905424130211) (lf 1135020367338389548) (lf 125905424130211) (lf 125905424130211)) (node (lf 98530627489893313900199942) (lf 1022407285701640218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 6789122479731647971354) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723237347941498886) (lf 123158993625164) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651596) (lf 136354743484468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214671) (lf 138001461510204) (lf 5302214671) (lf 5302214671)) (node (lf 2072827) (lf 855787294299750436) (lf 2072827) (lf 2072827))) (node (node (lf 100615985488019) (lf 981879282806915100) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 136353132740684) (lf 12550824099) (lf 12550824099)) (node (lf 1549287205720621080) (lf 8117360102938608271372) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3457327)) (node (node (lf 51129505521677) (lf 1008901984646184990) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227823600260169882) (lf 138555109851222) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644005) (lf 7231844334202947633172) (lf 134705812644005) (lf 134705812644005)) (lf 3506539))) (node (node (node (lf 1646727) (lf 1035922481221517356) (lf 1646727) (lf 1646727)) (node (lf 100617059360931) (lf 1117018063456993324) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028807) (lf 1130504672277626912) (lf 7047028807) (lf 7047028807)) (node (lf 1908913) (lf 7969840201240773361690) (lf 1908913) (lf 1908913))) (node (node (lf 3288604689) (lf 117656670355540) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 136354475720758) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695889) (lf 5534662810227242549260) (lf 1695889) (lf 1695889)) (node (lf 3383707) (lf 855787295641927736) (lf 3383707) (lf 3383707))) (node (node (lf 5972893717) (lf 123157516566556) (lf 5972893717) (lf 5972893717)) (node (lf 1396146674501828646) (lf 138552290213966) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 121510733439131) (lf 6051198666989325418510) (lf 121510733439131) (lf 121510733439131)) (lf 3391803)) (node (node (lf 2214846479) (lf 7896125284738862252062) (lf 2214846479) (lf 2214846479)) (node (lf 138551150198956) (lf 1130481581190922252) (lf 138551150198956) (lf 138551150198956)) (node (lf 9076870068535266394310) (lf 855780696156143636) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 86870344319004)))) (node (node (node (node (lf 1138821) (lf 15033475100) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 1135024764445442078) (lf 1318945) (lf 1318945)) (node (lf 1441184869865881632) (lf 1022435872199081998) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 811051) (lf 8560280123490093989908) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 15033475124) (lf 10403045515) (lf 10403045515)) (node (lf 11342766245) (lf 136351656099892) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1044959919126413348) (lf 13758980291) (lf 13758980291)) (node (lf 1859795) (lf 855780696961450016) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1026940570734198874) (lf 10403111059) (lf 10403111059)) (node (lf 96218744414351) (lf 1035930175722389562) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 855766401967898636) (lf 51133264076821) (lf 51133264076821)) (node (lf 3162391) (lf 8117459212916736180292) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 15033073692) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639465) (lf 123159664312404) (lf 3825639465) (lf 3825639465)) (node (lf 138553297944780) (lf 7231844330904412749838) (lf 138553297944780) (lf 138553297944780)) (lf 3490133))) (node (node (node (lf 106501) (lf 918821194462494750) (lf 106501) (lf 106501)) (node (lf 11476983971) (lf 1026915279751774252) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1022435872601735188) (lf 55531042086981) (lf 55531042086981)) (node (lf 1663147) (lf 855785094336938006) (lf 1663147) (lf 1663147))) (node (node (lf 112711552868493) (lf 123157785649210) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550774955) (lf 126450682986548) (lf 12550774955) (lf 12550774955)) (node (lf 13758980293) (lf 1022438073504071728) (lf 13758980293) (lf 13758980293)) (node (lf 136905775456473) (lf 8117450185926272122912) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83572884127876) (lf 138553767026788) (lf 83572884127876) (lf 83572884127876)) (node (lf 11879702697) (lf 1117019163908161594) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415303) (lf 8117288045344570212364) (lf 135804250415303) (lf 135804250415303)) (lf 3227941)) (node (node (lf 33537319477275) (lf 1035953265466703900) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559979) (lf 8412697199984778100822) (lf 105016045559979) (lf 105016045559979)) (node (lf 843875) (lf 6493947549655459119124) (lf 843875) (lf 843875)) (lf 3375461))) (node (node (node (lf 598023) (lf 783720902088310828) (lf 598023) (lf 598023)) (node (lf 1026913085091496068) (lf 136350985257004) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393151171) (lf 1022420479841370138) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958119) (lf 7969714100451206758426) (lf 1958119) (lf 1958119))) (node (node (lf 113811198828687) (lf 138552156397644) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390292621) (lf 8043708257722201391158) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1130524465366270012) (lf 16040714439) (lf 16040714439)) (node (lf 139104127525053) (lf 8560262117887677497380) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6715326495144419672198) (lf 927837185984806940) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 1117010369022967884) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043081) (lf 8117396131735627300876) (lf 136903762043081) (lf 136903762043081)) (lf 3309873)) (node (node (lf 51131384569877) (lf 123155905937438) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124061) (lf 138553499271258) (lf 4094124061) (lf 4094124061)) (node (lf 9003074085041039229124) (lf 6125057704176870785044) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359091))) (node (node (node (lf 1646725) (lf 837765197128482862) (lf 1646725) (lf 1646725)) (node (lf 6715398561535624495238) (lf 7896134300734210031662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 138001461280800) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 8117459189826991996954) (lf 811091) (lf 811091))) (node (node (lf 1187983) (lf 125353251864660) (lf 1187983) (lf 1187983)) (node (lf 8707709976289488486540) (lf 7600977394952135344186) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679505) (lf 8117206980551277395980) (lf 1679505) (lf 1679505)) (node (lf 3260681) (lf 990896383974932536) (lf 3260681) (lf 3260681))) (node (node (lf 10268893333) (lf 123157785034780) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 8486466157483194499150) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020867820175514) (lf 5903633721598635327502) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522875)) (node (node (lf 2080563215) (lf 1135019266887221278) (lf 2080563215) (lf 2080563215)) (node (lf 105015911243935) (lf 1022405085738827788) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273498697) (lf 855785094202720276) (lf 57731273498697) (lf 57731273498697)) (lf 95666437472284)))) (node (node (node (node (lf 1138823) (lf 126452897726492) (lf 1138823) (lf 1138823)) (node (lf 123705863954577) (lf 1117012564959248414) (lf 123705863954577) (lf 123705863954577)) (node (lf 13624713411) (lf 1022401787740766228) (lf 13624713411) (lf 13624713411)) (node (lf 1941731) (lf 855768601662275606) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 16912523316) (lf 13624369291) (lf 13624369291)) (node (lf 11879653541) (lf 123157785034804) (lf 11879653541) (lf 11879653541)) (node (lf 14698537163) (lf 1022424878693253158) (lf 14698537163) (lf 14698537163)) (node (lf 7852564565) (lf 855785095008026656) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 138553095921754) (lf 14161240211) (lf 14161240211)) (node (lf 7010555477762724118670) (lf 8412679170193105797178) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762089264516544363790356) (lf 6789095450437302304780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293463)) (node (node (lf 120407194820747) (lf 981902372551442460) (lf 120407194820747) (lf 120407194820747)) (node (lf 136351858475176) (lf 123159932780628) (lf 136351858475176) (lf 136351858475176)) (node (lf 745503) (lf 855785093800067086) (lf 745503) (lf 745503)) (lf 3227993))) (node (node (node (lf 1155205) (lf 86870478979102) (lf 1155205) (lf 1155205)) (node (lf 55528894275619) (lf 8412553061706957799468) (lf 55528894275619) (lf 55528894275619)) (node (lf 918844288368394372) (lf 1022407285433204758) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693613) (lf 7969840199041750106134) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891447050372) (lf 136351925198906) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452171) (lf 136353803845684) (lf 11745452171) (lf 11745452171)) (node (lf 14832738501) (lf 124807321944120) (lf 14832738501) (lf 14832738501)) (node (lf 136905641107641) (lf 7231871364596804927524) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237015) (lf 16913465479) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 8043708269816829296716) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108004270019068102) (lf 855774098549407756) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227943)) (node (node (lf 51129237069845) (lf 774706000816341022) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399583387) (lf 1026943874704900182) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859747) (lf 7231817312605183361044) (lf 1859747) (lf 1859747)) (lf 3359079))) (node (node (node (lf 335897) (lf 927836090164428844) (lf 335897) (lf 335897)) (node (lf 56628540203047) (lf 1135024765384966188) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 1022435873004388378) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 6789194537325686030362) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581174406) (lf 981897977390645326) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915728511141) (lf 123157516812342) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 124809335259228) (lf 131405532684431) (lf 131405532684431)) (node (lf 1139548160517701820) (lf 855785096081768496) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7896026205551422750854) (lf 138550142418972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538661720085) (lf 136354475901004) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570696) (lf 882809989965053964) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3506485)) (node (node (lf 85837127663780156267462668) (lf 1116992773749653534) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 136354744500324) (lf 4094074925) (lf 4094074925)) (node (lf 57731273252903) (lf 7231862348601457147924) (lf 57731273252903) (lf 57731273252903)) (lf 3539315))) (node (node (node (lf 1384601) (lf 123156980342830) (lf 1384601) (lf 1384601)) (node (lf 8486322024707295297670) (lf 1135020367472607278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646789) (lf 1022435873407041568) (lf 1646789) (lf 1646789)) (node (lf 2023669) (lf 6493992592248802672672) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 981902375437156438) (lf 11879587985) (lf 11879587985)) (node (lf 26941189349415) (lf 927843783457488954) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 8117540271112959230008) (lf 3244301) (lf 3244301))) (node (node (lf 10805780629) (lf 963882476215304220) (lf 10805780629) (lf 10805780629)) (node (lf 105015642841255) (lf 8412697195586731589710) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133398294605) (lf 7231799294908138962958) (lf 51133398294605) (lf 51133398294605)) (lf 3522881)) (node (node (lf 88521357582479) (lf 1008919576832491550) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015844192414) (lf 1022420478901846028) (lf 105015844192414) (lf 105015844192414)) (node (lf 136904835916005) (lf 855787293226008596) (lf 136904835916005) (lf 136904835916005)) (lf 100064618266652)))) (node (node (node (node (lf 1204363) (lf 16912539676) (lf 1204363) (lf 1204363)) (node (lf 123156108132496) (lf 136354475524126) (lf 123156108132496) (lf 123156108132496)) (node (lf 8338874188302428700867) (lf 1022408384810631188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 6789122477532624715798) (lf 1958115) (lf 1958115))) (node (node (lf 24740957921293) (lf 136351656747062) (lf 24740957921293) (lf 24740957921293)) (node (lf 15637815465) (lf 963883575726948404) (lf 15637815465) (lf 15637815465)) (node (lf 8043708269824413548682) (lf 1130504673351368752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712114405) (lf 855787294031314976) (lf 16712114405) (lf 16712114405))) (node (node (lf 29139004497941) (lf 16644833285) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 8486484160886587736122) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 7969687071156861091852) (lf 1761367) (lf 1761367)) (lf 3391773)) (node (node (lf 837756402512576650) (lf 123159932780572) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136351858360472) (lf 138553095569492) (lf 136351858360472) (lf 136351858360472)) (node (lf 1576309353374924830) (lf 8117450176030667472910) (lf 1576309353374924830) (lf 1576309353374924830)) (lf 3440987))) (node (node (node (lf 122887) (lf 981871589245796382) (lf 122887) (lf 122887)) (node (lf 88253503491431971867082756) (lf 8043708252224643252268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 1022438071759241238) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941709) (lf 8117450180428713984022) (lf 1941709) (lf 1941709))) (node (node (lf 43433863553039) (lf 112159112200268) (lf 43433863553039) (lf 43433863553039)) (node (lf 1417261) (lf 125359358771252) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 1022438074040942648) (lf 14832738445) (lf 14832738445)) (node (lf 1121531563521802424) (lf 6936804524210208047140) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118207768879251) (lf 123155905757212) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 963882476215369804) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270018969750) (lf 6789194529629104635916) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3440941)) (node (node (lf 18143888187405) (lf 8043555122140730982430) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 1117018066275565654) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 6493974571253223391252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309929))) (node (node (node (lf 1106053) (lf 981879285692973100) (lf 1106053) (lf 1106053)) (node (lf 100616656707747) (lf 1026943871886327852) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486466157489704943750) (lf 1022408385615937568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958065) (lf 6936804518712649908250) (lf 1958065) (lf 1958065))) (node (node (lf 2214731791) (lf 1026933973664432206) (lf 2214731791) (lf 2214731791)) (node (lf 130304812916909) (lf 1135024766056054838) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893214353) (lf 1044959921273897028) (lf 13893214353) (lf 13893214353)) (node (lf 3260675) (lf 972881984928546864) (lf 3260675) (lf 3260675))) (node (node (lf 3825410071) (lf 15032811548) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 981897974504915022) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454455960) (lf 8117540246923703418892) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3424567)) (node (node (lf 18144022454287) (lf 1008908581716049950) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021037) (lf 16913465568) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777095) (lf 6936723450620822208532) (lf 131407277777095) (lf 131407277777095)) (lf 3219847))) (node (node (node (lf 1138699) (lf 138550143131694) (lf 1138699) (lf 1138699)) (node (lf 3825541159) (lf 1117010367009701934) (lf 3825541159) (lf 3825541159)) (node (lf 1908937) (lf 1044959918857977888) (lf 1908937) (lf 1908937)) (node (lf 2007219) (lf 8117306070738196004896) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 123159664713814) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510375) (lf 8412643141396086767674) (lf 97318524510375) (lf 97318524510375)) (node (lf 5704933395) (lf 7231790286609372577804) (lf 5704933395) (lf 5704933395)) (node (lf 3211535) (lf 8117450201319434911804) (lf 3211535) (lf 3211535))) (node (node (lf 14563942553) (lf 138552155930652) (lf 14563942553) (lf 14563942553)) (node (lf 7010591510958326464662) (lf 1035951073422786638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977997) (lf 6936669404126758780942) (lf 123709890977997) (lf 123709890977997)) (lf 3211591)) (node (node (lf 105014032031895) (lf 963857187447930910) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094107681) (lf 1022435872064864268) (lf 4094107681) (lf 4094107681)) (node (lf 15638241481) (lf 8560136008302017871892) (lf 15638241481) (lf 15638241481)) (lf 113258623778844))))))
set_option maxRecDepth 524288 in
private def p27290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139c03e85511813116c26c4c078aaa2466279807c913332e42048ca48ebf1f6c3af401b97a61ae47f985f90c12226465a801b18e62464031815902fa05e40b983931fee3ffc13980290042009460486cb0b721b2427184dd0872161c0d386cb07c6301a604cff71ffe1b2c1f18cc706263022603cc071fde28c61ec83db146131ce7f984e701de03e40308bd30d7217e43048cb51fea30241b8868b0d023ff2604c68b0d0218b43108ff7063609cc01484590a6e3fea00dcbd30d723fcc2fc8609113216e465a862d1812246407a801b05d9246635c86c90d161a0403e8f610092246429e85931211318e34c8c1b8fb61f4c33a401b8d161a041278029003601f407c84e71fea11647c0853d1ff5302631686cb00c605f40b983931fee3ffc139822907ca0baa603c2f50d963fd418983f703b6302463c8c63180e31f46398c4518363f9c01f80850a1e11a406185470e021e5e3ec879698471f7437e4c09881a308c6568cb119523024287846901be151c10987970e531f643944fff8d161a0431686210d960c6c18c83f7019e3ff629d8ffb8d923f767fd8fdd17693fee2c98ff98b322dea7fbc6cb07ea3fd6652840d18dd3fce3338bd29fe33f243b54fe1805209c2668c7df0de93306660840b18f9332e0a68384992705fc633c0f700f92f4e65a86c90d02188433c86690d7a3fc414e80fb125e01f4499c9191252138c2ca88e4925f1b2448b892709c616544714899996a1a2434086210cf23fa45e9892f0bfa19a42e786bd053a03ec01e807d1ed6188434486810bd2013436589331176319c1e5889898cf334464985d7199524be65a862118ce24bc14e86090cd132d634086791943181c23e86ba925f2f4c496892f1fc1327e07c807c98cf2f4c7f486810cf21af4304860718ce32d4204840b19423fcc6354c6797a619e434086bd0c12181c20184050802327c6338ff381ee24b4497807c97a73fc42fe8bd29fe31a0433c86bb03021af2663cc6f080a331a7f7cca1081a31aa7f6c6f50fbe1c42488c911121e01f27f5c91b123a01f27f4c6cb07c93f9e07080e7180d3f9602383208e5f1f643974fe381de01f27f0c07d09e62f625e9c6c917a62f642718595170d3f7e0c0807c834b1a2c3408fde8347069400f81a29fbf152c29d4fdd8b2a2dca7edc32d0ca60c727ecc283047d3f5e1a4834709251dbe3b787790f493f5607b82209fa711f47e8c181053a3f3e07d807c9ea7062c2bd8f529f9b1de43b74fcb8ec23f263e687ba9f1f184c7c7876a9f8f0c9417e4fc588aa179a7e1cf9d0c6111162d784449f8303b40694fbf8c4e1a3c2b84fbd8c7a1b4a7d2c29d073d3c6623d807c9e2b1b2c78a83c51e320d1c1a48fa48ddf1bbc02e4f158d9618bc15c82bb1e291f163e286129f770fb410c4fb98c82125c7d44fb78b021b5433e856a9f431b2c349834706923e842b94fb586823e527d9c2b50c611e763f1879c9f63115410f4faf8ca23dba7d6c10f02ad3e3636583411f19156e365834107da0f022abc55700f2156a7c9c6cb1f253eae356814d071114fe32083e88a7314fc34285389f5319443184fa78932125401545dd8b5e17723e1c5b30caa115435485ea8f8316cc2db82708dcf1b9c3e086128f47184c17d87c30fc21d12371c6e30f453e9624e8fa09f47025c0cd8fa1893600aa249c493091e00aa7cfc02703413e762da85b700553cbe2c28f2e9f3719347b74f998b621a8432185d09f2f033c15a83ef06393e56356814d07053e4e0cc83988e931a4c2a046e58dca1d221fec3fd06cd3e4615482fa888b11142ee4f8f8f9a1f127c6c3ed077d3e2e19f83a29f131404356814d0a811e0e254879d0fc61e0a7c3c5a304151d1e3e687468ddf1f2c3774f85882a11627c1c03b051e08a41274f8186e20e527bfc0f7044502c601b82dd01613df63ef87269ef714042b6410d821a042c34a4135807204d210fc6ab043d3a4e7bd8e8b051a3a4a7bdc28905163a727bcc03902f201f27bbc5e108ea3d927bac5b30bc618c27b9c22904993dc675384671d593dbe36582af0c613db624686309ceb09f41418e749ecb012c7b24f6b80960a4c03e412f821205e40974f69855619347b3c4910c613d96139802908b53d8e0be82189ec3013423a807c9ebf0b8c7ab4f5d821204ba7adcf57016619341754f598762067a7abc03701611cb63ef872c9eab0a3c025822904e51df63ee877c9ea70ea4339c6730ac93d4611e83dd0dc13d3e36386430d421b4a7a6c47f00f93d2e37387650f9e0e8c30786749e931f4c3ed87689e8f041c0994f278d923c9a370c57d085e1a5c05185ad0b861ec437087858e7e1e14164861109553d1603885589e87196426c4f418326065c0154f1f8a021b2478f85730936116279fc7e30ec93cf60a6820c9e273c4c2b94f3b889e00aa164c63905913c862d686990c6e3c8279cc14d0a753cde103830904093cd62d885ce9e671c4c3ec87009e631ab434a4f2f8c921b5a796c2a7074d1dde37287769e5711e435d4f298d921404793c4970ad53c963648f1e8ecf1f843b342c981460b22791c33d07453c8611e85c29e3f125c1ccc5010ae50e5e1cc8077072d3c761a0834704e53c6e20a846f0d3e10ea78cc5710d260f1278bc3db0146075278ac5711e27141c284802a843f16cc32b826d0bd5087610e8071043d) (q (ReplayFast.packedGroup 6 0x19d422084f7198e149c383489986820abc1c483c7070207c47b147b190fe00b42fc89310bda00f4497892d0b5a225c3d888a104ae176c7e587428f6300f4497892d112e08f443580bf05e700dc01d87b111320f9417947b180d601a47dd40bf807a24bc49680bf126621ac01685ed1a721ec44508dcd112d34de6ea8e7d037e34da6e6c6370b5a1a641eb833b071a17041ad8d678f661f343aa47b19a7202fc4998653005a00f4497892d00d2003c02f801500361cfc19187b106820ad41f583c70c620c74266892701a613ac0cc849e8f6321ac01d88b9079a0f8c2068e7a8e7f21ac31b85ed0b5a225c34c83d70b821ec43ed873f058a0a8c15388b906820fac1f483be9a7302fc695c93310d600f449786fd1259331e2ec8527120e152c4934cb99e123c1c2928e3a986f0a9c1e68f8a926700dc01d832d05560bb205fc0bf112d1bb6450839504ae0e3475a40bf807a24bc496802d0bda21fc3768c1310d61a6401d8899017e0e2c204893298271a642d68637064a0a941eb85c1058a1ec43ed873e817f00dc01d82ed05e602fc15783c90eca22e43f1833d0ea20d6a499ce7708163aea44cc66700591f961928f7c8e870cec1c683668e0f14dc48346ed807a24bc4968897047a21ac01680370076199c17682f3055e0f922f8cf490ce917be3f18742817f00dc01d82ed05e60a8c15783c911720e8c19e8896805b01ac03480bf0cf61a0c35d802d085b169c111402d817e19ec34186bd0b6624c401e892f125a1f940358039006e00b401d806d085a323c62e8bf1183a321c2f885ef01c6058c0df805d0dd61f7c38386ed190a04a407f8f81186d10b605f861f0cd200f4497892d085a0cb443586fd847a225a376c03d125e32e4496442d913223d42d9893100da017c00982710dfa1f9421686ec913301a403682bf066d1bf62f8827b193510b66958039006e00b437e842d085e16f46018c7f1866058c0df88988dfb00e401b802d007a2fec6388c2b19be02040b181bf0bde24ca376c5b3126201a4007805f0dda10bc2de88cf1d96304a376c06d00be16cc009827100d2003c01e8c0b19be325c06a85d709a2336205fc03d125e24b447a88971fde1bb46ff86fd017d048e1818309078d02fe01e892f125a23d47f78f651bb21bb46ff88971ace21fc0918037007600f406e80bf1c0d048e036805f002609c4498801500de048c21788cf1bba331c26e8458824701b402f801304e221fc4988ff30fca01a401c8037002a00ec01e806f1bae3adc69c8dcd024a0be404084591d7a048c26283371d8a03126b3cf65126201b402f801304e200f4497892d11ea3fbc3768dff1ace225a44cc05d113202aa6ffcdff11413b167fa832d10fe01ac03481db0182088427188e29bff225c0358069103a086409283d91bfd381e4718d39085e381a6b3cd671bbb049440e4dd99eca24c46ec889711ea00f4497892d007200ec2f8823b1bba3b342888ecf0d6e0e3c7624ff78ca60ad41f583209d97137406a4d3180d201b419b4d2b806e00f406f80dd1a5616f469846fd8ca619a4196886b07ae1bf440e4d6780d200e4007805f0076359c66384d101a932e62178cb9119d373601d803d1d6e3b342eb8eca8ddb1bb47b289311fde228444b88f5007a24bc496803900be005401d806f103a04946e68dd7198e10bc22c8e0789ba233a6e6c81d112e00e401e83d91bfe212c1088dc70b7a37326ffc039007a37fc2de8e011fee37e26ffce071bfe3fde1f683e49feb00dc01d86690c4a0bb2376cf65112e00f4497892d00be004c03682710ca619a4652832d10d608f437688f48dfb00e401d812507d2374a376c03d125e24b401d89271d9213ac21788ce824700e401b802d007600f438086fd0fb21f7437686f300ba048c67a8dd7085e029a7f9c03b007a17bc2168ecc9ecb3d947f788a11bb219dc7f0864f0bce19f402f801500de115c493854b0d860dd429d4fef9bb2249c036806b06c619dc1ca86c30a96241c2718fe78b32238a7f0c64f0bd13df615282fa9bb337644718f6589c6249a6ecc599124e241c6e7c6a50a961aea663c039007637746ec85d71b9d24be2d8892e99831d9c1d1492f8d3e17f42e7401b925e006a65cc4eb124d32d63e687b2996305d41c24cad8fb21bb402e4ca982e601f2652c30504e131ce0a1853a98cf324c62686be8e1f1f743874c4d82fa319a3e8c7e10fa219d2394c2130e521c4a625cbd302521e54608c7df0e0d2f4e234854692670174052889999a21baa33cc0ff027118862c9859516d5128e5ba85991759006e5e985f90c1232d43648ff3003624cc2514587979e2d642bb8ba689471a0433c86bf180e2264365862100fa03bc27384a307ea161c1fc46218aa230422c3c68d0d161a047fd814d0a820e147f0845889471a0433c86bf180e2264345862d0c56188418d84a307e209cc0148c4d1ff611642a8854100fa07e40ff84ef0d92161c6608c4b0ac62f3a626c4e709b201f42a88f6489471a0433c86bf180e226431586210d960fdc1be84a309b231cc2278c1089471a0433c86bf180e1b2434586cb1ff615442a0807d08b23e1407a80f909de008c01385870352128c6608c4b03da158c50c4c4b989610246264c7982ea053a608c6c9181b2f3c2c98bbc8deb3df437a4be7834e0812251cbe7182230342518b5898e7) (ReplayFast.packedGroup 6 0xcc11f4431806a10c2219c035086502a601780a8814b00bc05240a7805e029a055c02f015504ee020813a8273010409c413d808204f2095c0310255030e01f80c2818f00fc06340c5807e031212dc04304b50976021825c84b3010c12c412d806204b2121c033048504a60188128889301142244447808a111a225c0450895176e2d785da8e7b1f8439e471f8fc21c7a378c7e30de11d6e3f1875a801b1f2c00647318f961cc237cc7cb0df11c0e3e587028ef31f2c3c046dd8fb21b7239bc7d90e6d1c4e3ec87128e131f6438447638ef21d8a3acc7790eb11c8e3bc87228f1f1eb43c747878f5a1e1a390c7ad0e411eae3e687c48ea71f6c3a9478b8fb61e2a3b8c7710f551e6e3b8879a8f531ea43df474f8f521d3a39cc7a90e711cce3d487328ef71f7c3bd46db8fba1b6a33ac7d70ce91f1e3ea86748de31f3c33a46138f92184a375c7c70c250176378805c8dd31bac02e46df8dd20172006c6df00191b7636e800c8b8316b42e045c38b5a170a7a8c6391ea1106e026841aa01f0134807500b808e402a63cc04918f13f060238fc09fc316cc7f0401b8d8e006a7edc2ab1fb53ef63638fbc816303cc0584f85809a3e127cbc6591f2d3eb60248fac9e5f1b1c79743998d920e627bdc6c91ef53dce1478f72825f00e40974f77852a3dda7aec0391eb93d7e0448f5e84df012c1374271809609c2139c04b04e509de025827688b7013422d445f809a117a22cc04d08b1115e026845688bb013422e4275809609d2126c03b04993c760258f1c8adf1b242b7456d8d9215b21e3c6cb078d15ce36485728ad71b242b545718d9215c236ac6c70da902de01b80b6816700dc05942338b6e08ca20fc5b5083d04ce01c813281ab011c06a40d9808e03622f5c5b30bd53d1e01c8f4682a301240a841538092054a0abc04902ad0556024815481af011c06b40d1808e0342069c04701a502d601b80b4817300dc05c4131807204c20a7c049029d17462d885d08bd316cc2f445e78b66179a125c03b0495094e01d8252849f00ec12742518076094221cc03d087110de01e8436887b00f421e443b807a10ea21fc03d087d0efe36583be87831b2c1e043c38d960f0a1e2c6cb0789174e2d885d28db31b1c36c46d78d8e1b5a369c6c70da51b4636386d0a027011c809492f8c7624ba499c64112653efe3648fbe8f83012c3e04f1b807a3c6a36dc6db001940860688091203f024c318441d88b616d420e8694a03b18a415d82b90d2a406e281850500554066314901880bf059c01a805ea033189c04c8f9ca02f405c74a84091d19405e205840d1da94056013801f093d404e07784cd2015404615580ef01ea0c6c7aa82eca01f132c20dc41b08b1403633d86830d75402e04980d2a013011c025831a982716cc1368c12a00f1a7c2d885d10d7a0a647654a0fa00e16642ce8a0ea00f27f42cd8b72a00b1a7c2fe86baa0070eec31842c58c6e08f4162500186820fb47d54fff979e3ff62cb8a209f8b1a9432885b30bf23f127a4cf491ff7013429c4ff58b6e18a412782ec97c716b42d78be29fe7102c7484ebb87263aea7f7cb830b322ef2658c6a7072632c436145cf8d3e3cac2e74fcb8816103469f81ad1cad3eee352853b0cfa1afa7b2c1430aa23d927beceaf0b7a39fa604c023093230227a4c6a50a723d2429d4f658d4a14e429d84711e93107422c46c58b2a2f3a361c6c30cee1b12791cd591c0a06fc7554b558932032c04c4b4982fe088a4cac99512fe2d242bc8b549da306ac0df8d209d9f05d40b986be9d9b1a1c33f8ecb8d761af40c083949d8b154429c4ebb872201f275bc6a70c120e4435e4eb59a5237140e68eaa9c77012402583889b1f363c71281e91c99381e2be842f1bb937fe7288e2b03d236425cfc017003206824cac9950afa15ec5cf4995932a15dc4d24ddd9c1239b40d98d5a9bb3288410889ac9b9b1a9c1c981410705355e2d782570bb534e633e852d0d7d34de2d98c128e831f343a04d2b8366310a663ce451b7e06cc6914c8385523e2a625c2a91e45304e2fc86a31fc124c616686309143138c24f48998fa6095419182fa8fa717e43ddc64f0cd11ede01c8037007634da3d9c039006e00f47008ea5037e355a3d8c7651a4e06cc7244765835606fc68c473f8cbe18c202fc511189500b602f803d125e24b4016893310d600ec44b823d07ae0fa4641402d80be00b42f6803d125e24b443f88970e7e21ac11e8c128e7f18a401b803b0ddb199c1764527807200dc179cc2917f206fc636405f807a24bc496805f1266194c01685f91262006c179889710d618dc2f685ad0d3237341eb85c111421ebc3d9873f0fc61f3419187650f6e1d542ed82550a4e0c6415182b51e4622e2293c3eb1172102419e835a85e734ac02f40bf83e63d8a02fc06d00be00b42fc801304e221fc05f89310bda00f4497892d00d200ec00d88970a4e304c43586ed0d4e0bcc44c88b907960f9476346ed912e01ac01d806d0dd90bce01e892f125a00b42f6887f112e304c179886a8e0f168c7bf4527805a17e4498887f112e01b402f801304e201ac3d8852711420e5412b838d1da1149e01e892f125a16b401685ed0bf224c400d887f112e08f443587b10d3201b402f801304e202fc03486a7113222e4154833d07960e8c3b587690f9a1f6c3dd87d30bb2))) (q (q (ReplayFast.packedGroup 6 0xc3c25084bb095e12e469482c121c63634268845708b2147c2ea85df04ba18c439c80910e2e034c0ed813ca1c7015402d82f9010243c412c50df88da3ab42348ea508ca3a9c20a846121d210e2063c0c71d5611a4752846108ca3a9c20a84df896e10da063c4651d4e01342348ea508da3ab4117805508c2438c7c284c509a2363487b84a10976137c6948f1901020a5414d829f1d0e39f474782f90582031c86f80a8a1ef119475384691d4a43d6230830e8f4f1c0c3d350e38aea150c2d490e2a1e7015402d82f90102096c878c0a919a21cd2871c4651d4e11b475684691d4a013411790f121e6438c78c50f388ca3a9c2688d8d08da3ab42f08e870bbe11a4752841508c203ec26f8e8f063e10e417c85f7150d43c62328ea708da3ab42ef846108d23a9420a85e11d0e175401e804d045e015402d845721e203bc07a80fb1b1a0c7c6948e8f01020be4539859d0b2a271c0618a8304120524380819700561cdc112825aa1e317ec78c422f845e3aa42348ea508ca3a9c20a8461086e08bc75490ef88d23a942328ea7082a11b475684610876137487450ed811202ca875c4150b8a13ac21c50e98bea11627f6c7330e1908be0bd81751c4608bc7f690e7898a01542308ead1ee211ac2688ea51b1a10540f78437094212ec25b8d291d6a020406280a721bf334437f50dd9b8a016402a84a1097634a475a80810252425c053422f845e43ac7524fed8302439a117c22f03023a5c230904721be3dc2117c18100e211842a6822f21d213d2187c415086d08be26e822e85ff3fb4053422fa1d63a942a6817b1b8a06040ba807100ee118425784b9097634a48738f710a5614bc20a8f850876437432785e9045e43b41c1830f04de0bfc74750ed845e018c03580770cfe1744876826f068a00ac158824aa1db01dc155824a861f08bc74b8e2318da31bc1c1869504de1734155830f1cfa36341058355058207bc4db50eb83023a5c23590df1d5943a674b90df08c23ab47b8846b089e10dc75250e79d2e437e33390de818f0204063407f80b201540f786790e2a1c0c062807f010234a4872c4bf01651c6e35c844388123a5a0c7c0ef008e016423084c5001e01fc0498091010e023c86e8d291c96168475581bb0ac61c6c7538f710886063c0ba807d21c70a8414f90e19d2e437e2048e8e8e37016423084570a3e14c40c7ce23020a07ac0c781390e261c6a86ec46118da31bc27a863f0c62196c32784591ee1436e04380e901a5436634886830709435e04580f50165435624b85729e77406c860853702923cea869c297049d434614c824ca19f0cec1c6835aa19b078c0ae8085020a1c0438981389e3300f478c50cb8b9210fa864c3f5019e0fda863c5010a7543162f88c4a810b021406250c3806200d40198dd69933338464c85d719c91ea6287812880bb1ccc02e45f380ba1ea42f950c1a03614ea85fc6930a7542f615482fc85b30b641264305861203b419b427586de0c1413a50b7855e42dc8434f318d960d0479850bb82f604d285cc2af078542de33f83c4a16b030467450938682424a859c349078942c607880b8a15f05c40aa50ad81d6035a855c65504d617aa854cc110e21429e32a8630a14b02240d050a3811e0682850c1e91b19427e34d838d06764276092835ca13703046c65099850e1bba838c63520e1425e37c870aa12b0cf41e583a4a1270fac15a83c6a123121c255508f824a146a38ec79d0e39423608b850b00460682845c69d0d75422680e83bea10f192c1ef86d2a10b09b41c45083821e0542840c64b0da541fe1a08694a0fb195435484550bcd170611e86990b8141ee34e86bea0f30aac177507785560c7283ac2ab0c6141ce11e835aa0e310bc2e1506f876a1a52836cfa70c6141ae80e83c4a0d3021c015416f82de053a833c25705f5419615d83c28eb30cfc1d246758eb219d213ac29304e93f0e0ce819b07763f0a831c17d073941860c383a4a0bf0ec40d142e585ca18c282ec171029d3cb61e68f2ca0b70ec41fb5059855e0efa82bc3c5056a0fea82ac08b1ead414e0be807c9ecb12447b250518d2a413e20c8436a09b1a6c60d504b80420d2a824c22d0495411e20a8456a08b16148125043852a09ba820c6430d421b422e7c6030b9d409e3219026a07f023c068503d8d3a3d4c24086bea077043c0b9814ea07306042af5037855e0f1281ac29d072940ce02e873904b140c618e831f056609ca817c179026140b615a83bea057023c06c4d398c6a34e2814c13b0e1e1b7a813c6a11e69409632486d09f83023c7e05023811e034a810c61b0da14046087819e8a2b16fc28a8ff58f1e1ed27ecc6490b061b427e3c4970b0215aa7dbc0ef01ad3e0632486d29ecb15fc2b54f5b852e094a7a9c69d0d793ce6013814e9e3f043c0a74f138a7214dc282814e9da314042b54d39885e16fa652c0bb1f8d313636d86de9813011c810432b86564042603c5b11fe91f8e0318f648fc3005c60447df89e2301a3eec4871ea51f6e3648f128fb300dc7ad45cf8b62173a3ebc6c91f6d1f560268f1e8dc318e437047cf8d5a3ce23e6c6851a711f2e0e18ed082471b2c091476583821d9233cc0410cf11f260258ca48f8b0a7462647bf80663f623d6c1731f011e0614c83948b7f16b42df41278062049a2ecc5af0bb109060198240847f) (ReplayFast.packedGroup 6 0x175c12d412d8bbe135c22c405b81c600bc02080ff0dd2304402d41298cc2196c318405b837e04a202bc101035604a2004c77b1822016c02b8129025a002411d8432861f11d42f0863f1eda116217fc511082210c2131c07b00f20e5212ec17d0445090623a845c847f193483a422f81e22d22112c6ad029a1d247d5418f8d56195c13685e8827b12cc2608630818f0a14019804102be1bba03fc3870d0e0dfa001c0031d1e03ec0018e8f00fe3a9423586671d5902a6468859511d101fe01e80031d1e08bc230807f053e3d8403e8ea700963a1c23080c71d5200740248e23045e10dc05485590abe1a9435c8e97009601241c58365070e2272054c0471b1a012471184db041613240f7883280ff00f40018e8f018e3aa411784611ee2013420a807d05220a5c14e8e871d2e43d425c843b044a174429785310d3e1a84711838706ca2bb2003c4d101a9000e23080031a52001c0548ea708c63a9425d80f5045e10dc00e807f1e3102a60018d29000e08bc01b80f51ec201fe1508442800f11847568f7108d63a9425d830e8007031c754822f08c231b4637809b000639f401d80071b8a01fc7568f7108d601347528415087610dc2e684a1096e12bc7558eb5044a14bc298852b0ad6388c34a90e7045a04f46c680a90056023c0c78e4b0ac6260a09ec05501020bfc09e42258ab2136c22b413d818e3aa402c851f0a62388c07f81ef027101fe0018e7d0076031c754822f08c20a6c03f8ea52196097400e843900f901fe0018e7d0536001c01d809b018e3aa411784631d4e3d840778d8d0e36118c7538dc5018e3aa411784610aba157c27685a11d6a01fa055c1150d2902a600f801901de134406a807d208e3e1432b82630a5e17a203fc0c71d52016428f85311c4603fc0f78129215219e2027c22d049d001e0018e7d018e3aa4117846118da31bc0038ea508d6118c7568ea7009e04c414d8025021a01462e3824e809f1abc297855c800f000c73e80c71d5208bc2308c6d18de04c4013843b086e17242e68f71021a14bc2ac84db208d000e00184191b89000e1bd8225013608bc230811b00063ad40038ea50f66013c03e801d09bd013e0638ea9045e11842d08050800f000c04d811b1d6a0dec11280c71d5208bc23084631d4e16840038d8d09a2013c7b080518c12157a027c01508b217e42af4007844a0dec001809b02363ad40038e87044e0b0402a8051009e016c04082f90b8a1efc120811d084a10ac36e86f70151001e0638ea9045e1184025829500fa00543d984631d4e178422d84590a3e14c426284d11c4601fc6c6400386f6089416080c71d5208bc02c805508c202ac0018007044e04f40528e870dee012c14a87091e32049c752835509da3a5c35c855e81570dec11282c1018e3aa41178461015608fc1aa8e9705421ae42af84ed1d4a0e6c78c44ed818e3aa428985a11d5508fe02c805500b608fc399870d0df6108e0938001800202921cdc05500b61184023801d1b1a10ec04085b9212d02ae08d837b044a0b041178461084602ac75384631d4a3c640248047003a388c6c6843701fe12dc86e413d80b201540018007027902ae112837b045e013416084231e323a94230807d002200540638ea900b2015402d80ab0e1604a4096800101fe04041aa80a51c46392c74b86f70a621ae41cd872f02a2116c1ba824103fa1754743842b21e63632055c05500b61be439880ab08560902211c05900b60a541508e871d2e089c1aa812d1fda08fa1bdcf711d5a11ac7528415058208d40638ea9045e118421d84370942191425b85d11d561a7c2ae855f0a3e14c426d8e2306f604d46e2437b80b2015402d81cd01fe02ac37b86fb0e261d3c09c832903b607bc17a8fb71b19089611a80c71d5208bc23082251d5a3dc42358ea5082a10ec21b864509da174434f855e844b10646e2837b1d4a03bc6c6808108c63a9c03982c1018e3aa4117805508c2089421580a90dee1bec379872f0e9e14cc00380ff0f7e388c1aa85311d2e1ae42ae422586f63a940778d8d01020b0402a8051009e016c112824121be1cac39780fd0db61bdc21180a8844b10646e2837b1d4a118c75380730582031c754822f00b6118411282271d0e178413882f50b8a090c1aa8e970d7213cc2af45c580aa016c396874b065114ce2318ea700aa0144027805b084a1b6c11282271d0e178413882f506511066117813486f70dec040841886f70dec0638ea9045e118421f843989da10e21bdc37b09da1c5a1bdc37b083303bc6c6437b88c216e421b84190052009c2e28073018e3aa41178c6d18de1ce471190df044e3a1c27985590abe14cc2fb869506f609ca86fc2c10136031c754822f00aa016c23082410e5e1bdc05281311d6a168421c5097814a090439986fa8e7304dc05d80c71d52118421b84170e2e105420c85a109ca3a9c755820b0ad613240f789f513e215dc4f14717818e3aa4117846108731c6c2af413d814a425c09440c780b2015402d846108da11942348ead1d4e3a9420a80c71c4604f407780f501f636346948e8f010243bc21c90df0b7217242628e7d0582148c0f780c50e021c4c3978139000e090212ec5c9087504f60638e2308d23a942328ea7082a01342368ead045e016402d846118da31bc78c829505360a8414f8e871cfa3a5c747822706ca)) (q (ReplayFast.packedGroup 6 0x41142da864b087a2b1c341861f0b6616dc66186bd09c619a427882d706660cb422c8c5304e232f45f085d7192142a608481329e57037437746f5835a1bd2563d0e321520bf41ef86830b6216dc2da867b0c961b4482286bd0b0210f45638135026601dc084824f081616c462e8c71188616f459689b103162f42563c5b10b6a10f464e840b05ae31746388f2b0b7a2b1a871d0a9081631fa37ac0e30106077405286f5042542a685482fd0b6216cc33d864b0da2438c305829f1939438e33d86830b421afa854c683207a11ec2408079215204d42058c191e56425c5584d5788ee355a86fc5b10b660a843058079073d43762d885b71961433e79f8750a197134422c50c98d061a3c29d50bd875218442b250a98b6216dc14d824e8a2b18d42178514a12f31c42888c769aaf16c42da843a998301a4039833501ea301a657c33f1aae0aa466087b89947334405247f18fe61fd403e47ef8fde1fc403e4c9586660a843344c8980723222640c06900d6088a293c17902690bf629382fc98cf319c60081bf1861319e0e181c717d1314e64085bd197516ee63d8cbf080e32ba293c64b18ce149c62982dd194610242068cb70b7631b2629cca118ce192c64a8f7118a532562938073066a301a629d0a918ce149c314864b217a314c64a8c6d081632da64ac18100fa0a7484b4c538a4e1a0c2d985b70cf6403435f82a11d7609c46298c951352254c12b8966a17b1a0c33d85bb16921afa293c06900d6088c29350a998ce192c196861f0c5216c41768f830631149e293880ea12f0a64176507f81ea13d2633cf7118ce3286341867b1941411e2cc89f6a087065c0c98f9c9fa716745b54f718d06187c313868f0092011c026854109b223fc2cc88dc98cf19ec32586d107be1a0c30f86290b6216cc2db8c6707f20fdc7e986bf1ee2093c196893305da12fc07a84f5016601f404385510fc13f4e2d885b706de0e44127832d0c3e18a4176831b006e03a475d4c678b6216dc7e98c6719630a641274c6798ce3f4c33d864b0da20f7c31482ed006e16ec6584fed881a3082658c0370d06187c33d84bf01ea13d475d80b30cd2432475380891d9e0812633cfd318ce19ec1e486830d2216cc2db829d0f92199c7658cb107e203ec7f6435b8d3216f41ad44a38c42128a7f6c38b0b623aec7f5888f101e21dc34c833d18961da43a9835d024a23aa7e9c67b0c961b441ef86830c5216c42db8f531ee2093c7e980370dd93dc633d86830d7e3d4c039829f16923272795cc6518ba0d5460c4c9d993a31942048c60993b102c2068c9c98cf19ec32586d107be1a0c36388af11623dc44ef8c671e563d4c81e86091fa719ec34186bf0c3e16cc7e98c07097e03d427a807d0166154406587e09fa71a0c2d985b70cf61f24196833507ea01f476790d89e5722c445786830c3e19ec79586bb1fa619a2795c8b10d061a3c34885b30cf6181c35c82a10f5a14ec20e8b150c3e189c3478f2b0b322c6c57e857304021362633c3df116222bc4b786830cf6192c6298f53207a32dc304840b081231b46338ca298a716ec636840d19460b745fc81ad037e314c0978c288b7716ec12e4fa1865a19a27b8c8b1115e25bc30f867b03b6084410e8c6d07f20fdc1968eb70cd2181c6308c0701ea3aec2048c649d4f0a841ca4c89821202247ce45bb80e603dc0788c06898f19ec36842fd8b662f6c1ef8b290b622f5c561892512420f2430f86270b56192c3638ea70bda19a4191833305ae03ec19687c1150e0aa4625876b0e8e0bf417d80bb0bae095c5738f7109b232245c085bb098e1eaa7b8c6830d1e1a442d9867b08e2107403e81450a7606041c24ea78b662f6c1ef8b2915860f2430f86290b6216d43258f711f42110475384750bb2182c22c87b906661d9c62584d106362a1a7d0c64b1f422e047f6859917753fb6341868f0a8214dc24081750abd3e8630f86270c5216c42d984e709b2199c23f84dd0c160a6c176808701653dc62d98bdb0c3e189c3348323065a2a1c625876b0e8e3f2485e85d90176110426484d917013db635086d89e57164c58a4ea7852a3a9a78cc6471e693a9e23a860a9d4b105421d4e87852609ca2f2c5e10bca1aea114c229049539f60798f5698df0d1c15c83be92af17ac82185e692ab174c14d8f3492a305ec7ae494f81d640fa39fc6650e7d2276024804704191f1e0cc871b0f651efe3a783c48f6706643a783c68e371a4c38d474f8c5e0ae415d87da8e9303dc5a44739885e1292399c29904a51bde69b87d305221bda398c69d210d1cbe2ea89528e5b1a9c1c145d58baa255a2e6c23d0b991cae34e8fbc8e3715cc24e8fa08e2f140429b470d88aa1aa429b46fb8d4e1bea384cf93033218bc1e346fb8d9641fa37cc14d0a7117562ea869d12a91bde07d83368de70d041df46dd8dce1cea359c7ab0f8d17de2a586be8bab14cc2c089510b2a138c4a745cda19e0cec33a45c9996a1e82252c5bf094a1e1c3da45c5887e11ec79545338c7a1b42297c29b04a514ae23d843e89db0e2c2a186be89bf0a9c1d144c1845209ba25dc687078912e60bf844381f2088221cc441083d10c6304802d00f910962d3821a88331acc3578694827f009400f813f21810e6e08981110d290e1e04380e91eae02cc86d80d1047f123432c823e86ff0d1c15c83c486f7) (ReplayFast.packedGroup 6 0x2e22aec47d0ab9433e1e590cea03f1a7c2e8430381da0354181901ea223178422c510f8a9614e23d4c10102ce06dc3d4510d851a05b4656510b81e6330a884c0ed207d441e312862f09b1441607a910389d643b2880c0f9044543fe07a84bf21d943e62d390f8a1fb185431282ea882f105c21b50fb8d4a150287cc0f916911d9614f87648bbf025c04a8630899f177c2678458a1ef194424690f18c7e18c2867c33d09ae433c1ae50ef8fb6066c0154c9f82e2327a872c69d2089434e33e86850d7d433629c86a50f9a14da84cc5b50b661a3c3418537210711c422c431f82ee086218bc31f0c4a0c5a7b6c6431ed9376e6ed850d1bad3fb61a0902c9e9b03ac8114f458046009c283819f0ae13c6633f838299cb0f4c1d24cc581e2330e0448f568f671a4c3d94cc18d0a32de33e86ba994726b42bc8ba6993705cc1b8814e99331bbc3cc8544991f158c4cb40ab822e02aa645c07700e6088a636c2d30c61315e03b8073043109661138258988304f40594c2d88fa01f2614c47300f9309e23884d108ad307e07a90e4982b06045e140838366020a607c47508b530161258f19049d105607880b2814f105423784368107020c053472982ba0774394813898070a8403e4bff85260e525fec61b09b12fe60f8908297ef03740624bf38bfa18ec3344bf1873605421b9c08701d202ca1b5c37306d61a525f5d0db07de016a5f0c29b1ec12f0e150839e975302243ec4b9b8022006403e434b845a0d2a5ccc00f002e01f20eaccd103a92d1603880750abd2d0e23e80f909e92c3e150860a961b022c046863084530a3c1144ac7840240fa557c175210524e649c859512792ab60748f56935f00dc078807c899b1334269863089af0f2c62544d589aa135c31849918a4a04e205ac0f50966023405a45c78b8e3e0a4b5c03302c20104236909891e3043c63c4805804603523cac0751e891e0e01080d08ef70a8414c85d08607024418180d48ecb03ec7a64727860e09c401080d48e3f00d423486ee8e1f1d9467881af19f51bd6350824e8003192c33d80010da5104e20981c5035e2fb21ffc3ff19891bb617582f101e602ca1ffc3ff196d16ae0478f9c8a8f037c86642438c520bc412182ee88671a0c34881fb03ee0e22211c0e9010e0342209cc4f035a2fda1acc0e3069f020c05242438b6216dc869405d80ba090a17fc0350066321a17ec2fd038206bc60b42fd984e06ac62741d59822108a02bc05717ee06fc61340578382015a02fc01700c202ca02dc08701a9015e0e28be8801b1c5409c400180020bf433d864b0b421b42004cc7103563152000d0f1158e437417e83df0d0619ec32582bf0da241142c0852700b61aec150800919820004617816b001a305c02b8be90dea30543d68c2880af0b747f6400d8d0619ec35d862921da1bb2000ccc102c6000400681bf03562ffc8768c56801b0a8415f800d18ae103465582dd17fe1bd461e87ad19a900360d190ed03b62ffc07182130e4e33546688201014a0204607400182c616c42da843d21ba0afc0068057190e2fc42888bd301c61e540df8cd10002017a081c1ab0202017a02bc00d057e040a006c5b10b6a10f416e8163198243b40ea851117a61e5460880570019040e0b182a10bda149c2d885b5087a040c2888bfb01c606fc66987ad19861bd462a81a30402076c60582130102328c39341038aea040a11dc7ab0ed60ea2081c16321ba149c2d885b5087a430c17f899112d620144ac8975131a0d6411d863502062fec2df87af19a63cfc3d690950dea30e2081c48702c611a45e9805f0f32040408186ef0aca038c3c142ff82c606fc1088bfb17a62fe43c987ad0e1e2fac291867883ab1034653400d881a3122004c6830cf61aec86e85270b6216d421e90c30b66317463b8c71183211a428881670a8e1e543cc877b069e00240ea88f1161e2d145cd8aaf084e062c11d8237023a003462186ef013a036c209400988d2059c28885470f321e5402f88071006201400480fd02023e743778c430112023c5f780dd180907562d885b5087a31c423485271832059c28885470f2a1dec608879921ba317415090c30792075462181b302022fbc09582dd0476318463687ad186a010437780db01c202cc0438c0483ab15d40c285b10b6a10f46388c5d0bda18a417f87b90e3e075404d86ec85ff059c23485db0bb2010c13d82ff0dde036c0508413a1da2fba1a7c5b10b6a10f463885750b5626445a18b99155a2c34219848703160d641a784130aca306c3cf405b958e0bf429385b10b6a19ec822843d21e2437486f805b18ba31dc63f8c71183216f42888ba880b72b1c87990df0c960bf429385b10b6a19ec822843d21ba187c2d985b709c632543348459073e0b74196815902e609c402d8c33183a30ac6168c1f0b7a175c5f0405b8d061a3c29b85b300b626bc0df8bff17fa2fcc2908bc2935f16c42d989931806322c66d8c990b7a26ba601c5b3198614448778c970a4a2f0e2eb8bc280b733946478c4119be300c64d84690a2209ec02d50f580e601c41cf50f380f201ec1cf50f18c9619ec87482fca1df30b42888cd8958f192c33d82fd158e43a62d286d0a1cf05c4871c1f90431330e60a8511187132f6614851119a532460bb813498a70e940e987210ed92b1e563866719392b1e2d8867b05fa)))) (q (q (ReplayFast.packedGroup 6 0x19a2908c0cf0415483e32082eca41b1a4c1a1849b0ae510d621a841ea417190417752098b5e1b9a903c593141948167f68c6f04e1480e2488ed08e4f0a44393447b88f6472403e51318b5e44c28c4cf8306350d0e1a19188a40310bc75751ff83323dea8fec54108e6106a833c2a5064a419a8fdc67f0da947e65ac857d135928b651691f792be0f5c4a447a38b5e095c3d14f3d87e23cf28fac59b175944b61f8912ca3d747ac59551df879e2caa1e6c3cd1655411e24891de8d571aac7f04fd39fa6166c8234fd39fa628328f9c5831da13da636486531ed147c610580cf23c947be10881871c9547a68f4859d0b2e2dd28f6c20b040e023c06a51eb87962b128f4ca110b2a27da7d9c6531f6544a632991289947328c5e751e788ea14e28f2c53b0a72140c22c51e380b608128f0c291066d0f361e68a62a3bf160c7ec91dd8cfa15aa8edc19d03363e728eccc4b151146c68d883c6a35f0edc31847d18ece0f2c19e91af0fa13aae6ce8e3d03c63aaa8ebc477087d42462179090a3ab10bc59251d387be1bca516c3db07b228b28e8c1871c9145662ef9158a39f072c689495788a6255a8e6c3df20b141d6325800120e9472e21b85d2875713ec1d551c9807a00ec2e94e1383de384a81cd0f32071471e24e80b6a38b052c2828118a38717d40c751c18ca60fea8dfc68306820fb48a081951c7606447ce51bd8d5a40728ddc2a5064a0b1a8dccb0d016d46de0518d55076235628dac6270d2946ce2368c98a3630abc1f451af8c1e19c41d150c78a961a9486351ad87d20f0a8d5c67d0ae1469e8d38eaaa35306cc69751a787623a8a66ac199228132f665e8cd48bcf1a8c2f351a58cfe1a1c3605187831645ea3cecf3f0f3a13ec0c59186a347012c02685eaa34318bc176517b89f645ea8cfcc9b0a7546762038eaaa33716bc60d410d821a04ca8ccc4970add465e1f89084874f0aa41d35195879e0aa48c9c18b1de246463b783a6a31f140434a50918aee42428c6c54d0305462e014843512a946261a2802aa30f159430883a6a30b196424b8630a30702240d34ef183163bc28c0c6ab04da0e1285ec79d1e7e42f28bfc1f50431456605581a68e3b3bc438e81d69de706ac73143ab9de21e7c3d28c1b1f9a183c1d54ef18aee45626f8cef11be23bca8bec4fb0af245ee2458564a2f3008c013819e9ecf18fc7b345c38aee170a8bbc6a91fc145d687a8f62a2e71d5c39081d6858f028c31c82c6a2e301dc0388336a2df37f46aa81bf1d4545b614e8336a2d7362c0f78e20a2d3043c64d5167839607347514ef19de6143c2898ef0a2cb36440f78e2aa2c707940f38d729be337c42868df29b47368c0f78d64a2c333a40f78d06a2bf06d47234aed95920e34576515d8e9e1c6c1e24e038a26380a8adc5af04ae1d722e1c697085e170c8acc4fb22a9455e7318e9b035a353a8aac4870ac9454e58680b28ddb07040e28cf885e31bb404482f08b931bc43d745c38b92170a8a7c0f30171453614e839c9cc339840db8dee9c8b45348a781c31c893fb61f58feca2a3255423d84369f3f008c7cf5057a0ae0f02791c07500f20862722d14f036e39126f3cee11bce143c76f4eb59e463ad40e181c719f9453e6d781b11b7d45367488deb035639728a5cdf51cc606cc6a74453809a114c0155149852609c28a3c0f51985451607b8218a10b1aac8424ef59c6214a477a4ef39dee37d42888ef2a2870124023820a828f051c01545d181de408a23dc95500f611ec12585d09dcb1d3c38d83c692ab174c4aa824a9dc73b946f585111dc545061a083ed078d1f7615a83ef078d184e24386130f563f343d087dca27f022405b513d86ce0bec3a38760a27705cc0a847bf83321efa89cc56d0ade142424e802aa26f141c24d856aa26b190415782eaa267448c1bf5131855208ea897c3d7064a0a9416242c98c6a16b411e82a507ba1b9c39d82c8a25b194c155832d0c820c647c182eaa25714043e746f3855e1bca44cc8991a6d44a615586410c61449e10f818f08ea115a7d7c641092e3eba892c5011ec9448e010802503411f5e36b861b0fad19ce15487ab0ed61e8433983aaa243169c361491989e22462830c33d07a6418226fc33d07a2137a218c607086141ae365906aa1131b2c8444fc38d963f0a80ec6cb20391076026841ca23f191488f511180e23d72886c46d22191ca60828728827f01ac09f50eb88e243aa603c617180d327e0248c9e932305844c84f4589363d12393c0ed0e4d32563208c9486f70a041bd4beb88ea4442267c475099d014614d805081d303a45f54b438b4e2d0a121c61704850d660d68358825b11d409650b787be42da855c6ab21550b6614b82d88cf3056c33c47c985221f22556c0871559130614784c0a01f05dc7ae4ea588de3a9202dc0e900b51866238900e8037186400d4f8588de3e127b9c03b1ee5446e32c80cf064144660df8deca0f30cb483c4ba1a23618cc5d28ba70d3a1b4c36891191682162431a8ba10bfa24bc80f80a705ae19a43288b610b3a16645018b8f0d4a3e2480351199fb244645cb511d87420f8288dca4b223644745b0511f8bea12dc79a511d974e18e45a0863717421a847ec8595172d446e525863909ba2d0288cc59509ba2d8288bc4810abd3f7e14e8fdea22b0a5c125475d8fa21d741b3511381ea) (q (ReplayFast.packedGroup 6 0x2b0c19d838d227a095c5ed80b5081e1dd43a0912f058e2f5c9188b56816b2a1c65283dd028e0fb45738bdf25262984561863d075e0a941c68325067644f412b8bdb0b661b2c3278631072e0bec1b480b51a7d0da66528a8707ba051c1f68ae717be26ac365819b25262984192839715860e3431e82a5067644f412b8bdb0b66193c17d8761035645c41b4813519f11d8672b8d1706d32c3405842fb87ba051c1f68ae7150e2b0c1c689ab252629841cb8325033606fc0d68e571b6245c409a4147a5262984543832507ba066c4d58147072e43d48a0916d04ba0aec72d8e8f1eae06b46a1414795862a1c2f7929314c20c941ee819b028e1d843ba82fb17763ed4573833b071a0da42078137041e081a17dc3dd124a248494c414797be2b0c4d58a870bde4a4c5308325054a0f740cd892512421d043a3912f058e0bec5eb8b5704aa1a84820911f23162f6c12b8ae7228201fc15d82b9028d329654383dd0336156c573837f0bde4a4c530832515860e5c1c68ed517be44547a78ebf047a2f5a2f7d29314c20f5c56143dd95862f7c9498a6107ba2b9c1cb838d0bde087450f819b0c7a26ac1088e471d2e31940c483fb075e2f343298fb31ece12745ab80b7014634922f7c3dd0336415c5ef867f1f790f7650f83dd0b2e2f321eec19b07ba1a3c313857287bb287c4d58211252629841ed821d0336424c5438325054a0f7485a8f6716ae0b1c39d91b70bde329484d51b78c7a2f7a84dcf6713564a4c3658631238e426a85ac6510b3a2e0284dd29314c21b2c3188f67092e2d5c5c080a321690f760cd892512421d3a0cdcac3236e2f344d5929314c20f740cd83b10332287c5d290a9024a4a421b0c75306c1066e8db8bcd13562484492819b033a3e740cc8a1f25262984365821d04220f6c74f83b717be18f4951849121ee3ecc2e88b8121362a1a951d1b7179a066450f89ab042208749498a6116ae44fc0518d28a543366474f81e31c654a7e6a68def037e3a5a8dbc5610b2a2e048db929d89ba16223d1c2a5064a1e8a8dbc9ab0b2a2e048db8579174946de4d5929314c213741ed89ab252629845ab913f236d4a6e051823d1a754a662c987c717994a5e24d841ea52b1a6c092835ea16704cc85490b2a5274a4c1ef8bdea52726ac56186cb174a049494a867f0d0e1a440869292a52b2b0c4d58ba5024a0abc1e290a9252726ac56182af07b24a4450f8f8d15ce0e5c1c68deca523076c108821d1b854a3e044802aa31f1b248c7528d846a41c277ec207011e082a6fdcdfb0a263bf2945c3bb0e9d41e63209078a51319a407d84f498e719f433b854d18e54786076830723c13d360f98f4c88e744ac7c484730fa94a1e2718b36a50b4a14500859313fd4a162cb859b17194a0e242925685df068c87682af05dd493e07990eca22f06142b8507d89f610bc2bb851a9f1719f433b85408be30cfc2f88f8a9fa3194c7b34fab892215ca386d07d0e1a445c9274c2d8cc618c2601c63f1f652cc60518d4c8e3b0494051871c965f023c8084b2788e6116a58fc08f033d2c0631d85fd17e640142e78fd10d791be623f8c02889b125c930431d96622c9c18e863d089a1a74597444d8da216042ca8b1e86870acc8c2431d964e138c5804225829a1ab432c80cf07e23cf410580f9044a099c130834321821be429d8095089a1a4c18e87c507050d0e0bf8c2c844b0fc41128fab2236113c15b8342a503008401281a6a4ff0204061527d8d2a02ac2b381a6873705540a786a5073549ee31e92798d3a1b4293bc6b70a5a1a52385c2dd221504ae385812aa4eb02dc05c913f229e42c400f807102623912939cd25039a37023c2c0a30c721e12938c071026149be31f87dd0d223f5c7d9524980f2088a8dfc65305560cb48df522d8ca60aac196924905dd46fe916831a992b0ccc64a4fb38d963eca8ddc3db2375459e0df9166a31719148c551858d9246127b3c6c91ecd04fe031813ea0e31a5c83850758d8e41d269cc629237d32c634b8d388b8318dc2e0422d845a32c2936c63f0cd10d9e19f8367190549ae23e84f4a4d31e7c3d28c1b1f9a183c1d44a9d953a15f44b15267933a15f45a852658c864722931c07109e949860678f42a4bf0aa41d1524f8d52493a92ec49724851d661e78758a4b70f3c1e589629f4319043298fa0a4b316448cc506d8ca241b2672c18b19c9495e2d6863505521eaa921c6c7248549561fa8208a4a701240a18918a313404c8c447d78b021f5a928c65306351d660c58758a2ab15ec8aa524f88aa15028c3c579230d40862b6856f0cfa4082926c2ab0635492e30d86230cd149261b9831a85b745e422c42cb85960b6c31852478d2608ca922c6a90a75490e32c9074a4833cfc625523f8316284291ed1dd0da10d7609283d306b948de00c9236a47704440ab52398c8219a22fac64f0be948de0318130a46b0a747bc50fd889e107a64ac29921fa32521b3c2570ed21d7c1b3523389f613e45d652318d42447c820522f804a067a913c1250de2489a915c5010ae648ac7bd51178286445a916c37305d948ae24885908beb18ec2fa522988fe13d2913c75106b947ce24891f2a44b066438d8708a447177c0d352218112105290fd01b0a7948762808f30a437177c0cf52198b5e1aca90bc63d0dad485679f87aea427079c6cc45f58bea) (ReplayFast.packedGroup 6 0x82c268853884d71154356834107da38ec7da9001029a06042298195032209aa2eec079030247922edc0f722d9156e23e89190abd11ee23e8fe288a70fb47da81790302115480082930d5a0d0471d814d078e176c8e282bb04d71ab41358453243d0d8622a900107da3ed414983410e12373413391d3026a11ec1b044e59c0a3c342888f0a88f711ec4d68ac51946162c0928e0486c3099c1f691d308aa0d046e68fb520022e9c149847a84cf11541a086ad07da38ec2ad869d237a34e436590011f6a0a4c6e6847b0e12095411481351e62450428181950a0a00ac133927b0b1243dc2ee818509ca0f241c585e50dc61a6c386872f150a2a0c5398a27024a45f411e83608e1b1c342ca898516fa2904092823d1ba91c3652c8bc90fca44bc372c73d0e891b8e55185951575156e1f484e588aa1ab41a083ed1c763ed40a6855b1f1a4224272867d0d6e14f22f2d00106820fb422a8fb51b9a0a4c384847b172e18f42f286438b2a4a745b045e58c8617947f646438dee48142f2d27907d117762fe8f988bb71f740a382708b8746c41e044e58322065422a900107da3ed414983b70572114c902447b829a1ab4887854b0f9e19f428186bb1ec213945f54455a0020fb47da82930dc6190c22a818500d601a4037900107da3ed414986ad068238ec2ed881d0fe2200c8e9869d08f61fac409880f047a18dc87285c30ff5176e1f68fb50d5a0d0471d9001052611540c285e51fda190c0a686e5210a01bc2a591f1041e1f3c34784f70cfa0054887845909b6110412a870d23a6176c31e86d11f6615d424185650f421e947e487230bba3c5c465470d92660fa2372c06904ba249c44791d30d3a11ec48d8861047a1eda1b0c3610f3d190e035900107da3ed414986ad068238ec384880b122e474c42f888d073e1a7423d890f121623a48728f51118511ee03580690026190c23d45e587da3ed480082930bca1b8e035839e8bcb0fb40a6801320023ed4149827100d21ab47e285f923da09742a58cb70f9d1156034801320020fb47da8293068205343ee8271040e09741038069001e083406a84550b4e14e22edc85110b200e41f687eb07b204946fb86e31e6221a43f5834107da1c2442f818509ee400412a814d0d5a0fa443090e5221e1aec42a85e50bda455443387a11f92176a371c3ed1f6a40040a685b11a723dcc431803d007221a442887eb10b204946158c1d0b7a30cc35c90c88db7181c304807c8cab19dc33e84aa8beb22dc45d88b1009a011c2a585f51156166445146338b0249ea306c5a10a6517d634e85a10da218545fe45ef8d3a40922f3c4a924c1146e89b8f41227113fe2fc85e689fb00ec5f044ad824a15f470244ab809201342a04489824a3592239c0b301721904586416f820e05ba222c04d18510ff619f8257088a1ee43de87670dca1d8c64183fd1f210f5632586d886bf43d412e42fb9dfe37f42888f04858f0cec34d838d0eb9076627d869b244d075e0928e0883a70e040ff8384816b06fc6a8408b97be075c5e6808b1fb2075c5e6808b09222f7c2c191dc81172f7c4d582fb0f1e1e1c05a8b291246247c5ab8ac3067a0f4c04583a30ed61da465a8753174a15f434d812506ba0d7c14281d30d422f5c31a842f046e32c428d851d08da13e427e84ff02da151464c879301421b6c24484aa83a702d45948ac3067a2e9434d89ab07a6022c1d187690ea604941af823506ba2d5c2be8bdf0c7a075c5e682fb0f1e1c841c68ae70816074c0c38a1f03b2146c28e84f90a8644ac5dd41d9884210bc163408b974a2f7c0ec80b516520aa454381d7179a0a8c31e8001230a2e04196865313562b0c1e9833d16ae1a6c092808b05da08d41af87550ea232d479f90710b32418484a8bd71776287c0c286690bea11fc239832b865613d2163c5d317ad07664d58b5714c2028c05a8b2907aa0a9c17d8721174a15f456184df024a1dac0ec8741081a0b1a254c47108b5129e36491b50ae5075e05a8b291356062c2c98bbb124a24842538bdb0d522b0c84a87690ebe16545c084550caa17ac12a874315ce165c0eb8a1e894f16bc05a8b291356062c561833d212a1da45d284fb2099075e22a90ab0caa1c3480d849901961362045c2fb0f0e1b8c05a8b29124a026c01b84a1135615f477884a7179a108421786c917ae16c40eb85910d42190c7a785d3095a0b8c25480b7090a008400f808b20da2e020ebc2fb0f0e026c4d5857d094e10bc5eb81d71eda2f7a0ebc2fb0f0e026c4d5857d094e10bc5eb84210dc602d45948ef1179a1c8425083c9095a12a42418485170217bc32382e31586174c092867d222e075a2f7d13f233112b6319863917be298435082e30ba5129e256860d094d0f762d985b10c150da67ec84910b0646aa17dc0b5165226ac1e78bdf05f619043ab876d15860cf426b8a870ca641d47d0847f06d22f5c82086a109622e9434d81250b120d7c24d823523950da63b680b516522f7c17d8ac309ae2a1c19e89ab00020da47b48ce517990da617d8ac30eda02d459484d7150e3e842f687b516ae32c45d242fb8eda298405a8b2909be2b0a0cdc29b0499051e1a382b9078d02d60cd80b521262b9c1ee8ac3071a0e5c1f7929314c2249449089ab24de2d5c8898b30816b0f749498a61150e0a9419285ef028e0fb45738bdf1356))) (q (q (ReplayFast.packedGroup 6 0x31540048bfb0366090c653817d0202304430f8627024e014c0b3815b01060d3c66d8c3909420afc23e85a7168614c426c85db019e3f5202cc00b19a231540048bfb0366090c653829d044e31c40be862900b20e54029816702b6020c1a78cdb1872128415f85a716860dd41b885db22363f52121c0e502060d3a02cc22718e2437464385ed00b205f462a800917f606cc161800b19a200c414e8fa5072a090c06e8c0b008e09f4000872284fb05f48f08433201a169c7ea4243850e0d3c11e85f280b3089c638817d18aa00245fd81b30202002c6088cd10b62015402c834f0486049c0818cc9194e1b8c14e86671f4a321c66f900d047a11142d3891a844f31540048bfb001633440b1835904860afc0818cc9194e0a7407d8667044d002662a827d00110b0e02182c310ce325a13ec0f50016304412e85a70b4a336c3d48cdc848704040058c11036a049c1ab90dd190d002607a8c550202002c6088c710012058c09390dd190e0d5c66487a1194e0a7433382dd044f0cdc3fd909307c108860be917e820716c42db82bf0582434464340bd83b6289c0ef8c3922d23152005c00b10ce0dbc669400b8016325c0818c3902b6090c01880430e22088437480db01fe089c17a80db0e221dfc23e847108fe336c66c8cdf132214942eb81db017a112c2ee8c0a8017325c0818c3902b6090c01880430e22088437480db0015096e14e87b680171c4408182211872325c39a877f044e11f4238847f19b6336466f852506f6175c0058448844f325c0818c3902b6090c01880430e22088437480ff0d061a4434485b30cf6089c66d90c9083a33644c881db19a6289c65380e714c1089e64b81031872056c121803100861c4411086e9151e060433c81db19a6289c65380e7084a31c2110cc390b6616d423081550442337c2338cd908b2116c268851f181607bc33c422185421ae41ee415588c21a0c34886890b6619ec66d8465219226aa081caeb02e6334c0818ca701f608845fd81551816080c18480d1003e053a110c6ff19a62cc40818ca7044201bc07d817315d645340248c970e6a16c42db82d9190e089c13d825b0db6337c2eb847119b1055637f8cd31662040c653822108c205cc575914d192e010c01880dd24fe076c0aa854f19b6059c594422181f60a740b980490f3e01f40ed81f9040600dc6388c0b17f62b0c93f41038c3e18a419188bb063603bc575817319a618a430f832311760c6c1018155029e007c5ab8c9704fa2cc4021874b023600c42d885b3044231c40b186e908c22a1c0818ba4844305cc5758cd30c52187c19188bb0636080c0a7801f01a60554341822096af1a0c06d80e701a631c4110c4d10442169c78948bb99a622ec06d80e501ce03845fd8c711816021c0fc80d09177325c13e8b3119a605cc57580430e96046c0188b571702040c374816302ce31c466d81f911760882081c32302e601242308a8719be0a8435c879f00fa07e40ff803b006e040c1944b8199a6325c02180310b6216cc5c086e908c22a1c5d2cb0f19bd2e060b9816321c631c25abc06900e601d464f87a09663334c0b98aeb192e0bd45988ca705f2302c101814f003e03bc0684b3199a60a743d64b2984861ba2575caeb06e2334a121c5b10b6e09ec13e8281190e329c66f86e305b2090c5fd4aeb86c61c4461c815b01fe04ec547c51f0b6616d4291852919b62c9c66c4a2783b6289c60580ed06122b1c62a81dd14c33d8c6384a2783b6078c638885382fa451213ac5b304ea334a161c0430082325c1ba8c388487332404d86170cf61b4c2028c7102fa03dc86e8fa50486321c161835710a610c2222c46b08ce03ec2228cd8870303dc1c08365187205c4530438181ee0e2c12a86830d2219ec5138667151e1af41c08cdf0b6616d457585d719b211c422c8ae789c6022a547cc8707161a0c33d817f02ee05c43608c2b21b20d5454742ff8086321c17f822720652b0e06f80e318162fec1018309010e036c0684a8788c211ac233853119b129868718cd2944f1b8c2008cc8943f02042d985b517ee1314264908319b126ae20e8cd8924f187c314804700960c82091c12307cd249630b80f90861248e2d985b7052209ca428c8510096187c31483ef1fca21463488850924303ac18f491f807216dc2da808f021200aa465c3b107c922ee2a581548e0f05fc38348b7852a09ca455c5a30d7d11b663a8c5f0bae31fa235c46b08da336a433c5b30b6e3a1a42ac45919b121463de87dc8ff71a0c33d8ecb072d1f9684b8c188f7b06440ca8f9c8e131c2465547b782fa0e523d0c40d18e103a626e80e88f3f05cc5cd8c9a8b83170490a84de8edb199c35e476197323d5a081c76d0ec210346538cab020630823afc75f0f2706fc0d68c168eeb187c30b866921be32722f2c5b10b6e1792391c6170e451db65f78c61058231723b1c29504e11d866238c4905822fb23afcd2b18311d760f882188eaf1a0c33d86be8a6316cc2da853108b51d160b882188e7b187c30b86688e4700b465080fb1d751c8634186910b6616dc1c187c921b11c36253858e8e1330842888ca68dc716c42db82d70bcb0a5c126438184320e040fc83848bbb131406b45ab821e16aa1eec47f07b9114e2a5908a86c31874312866884d70fb41b090011f6a0a4c0a686ad073e09ac0c0817d0bba) (ReplayFast.packedGroup 6 0x13402580490d5a1504349850107120fc422285970b3a2362222c8330b2a20fa219c04d0096011c32c8f43092e441c19083f10866138c42144338b2e138c486442d907a164c41c442583220d243ee441181de11c4268880508b10f7618384d50e4e178c1814381805e00fc795437b8d8e3fa21bacf29029a44ac0678f8686e325c434e897286b318d439c434f8b223eac2c542ff8ad6328a16cc68f0c4e15aa161c2dd07d10a1e00484211979041e01b85b70b6a041a13ec5b30b6a420a13ac20306120342126c411088d090e25f8372810703b4041423998b206ac61841d599c6070c617415582aa06c40d78ccc82ab31640e48c4e824f018c11140099aae0022080c0f9043103f6078817f043102c67998678814b02942908523187502966708529187902160b88bf880a7012408780fc8017306463d81cd17dd0026052800b18aa00244a88c2a801704043478627030a15c40058c0b014a337430b85b30b6a19ec2b1805318e211f43688085098a132442a408581be07b430f8627010a1c143b8859f0a3e089c26c8fdc80a702942d38052801704043478627008e0024615891f0ae231540528cdd00a6185c33d85a718e21b442b181e119a6002c61c82031431002e02980a50b4e31c402380091856247c62a810119ba06c4077847d00722a3c39480e7194e3f7c00540a5820233740048c2b024e007c0848c5502aa06ec0de8bfb1992149c05880a482ab336c080868f001230ac7a38c3902aa189c09381090ae2315466e86830a76323a0aac51f0a4a090a093c009026630aa080c053020216946384101801230ac0ea8c5512a209d4605812721fe2fec0808a1f0e021e5c7a3815483ab00246158f47047207840938c3903aa1c643cd815598722a3c66d81550a8908e62d08052824f00240938c2a84371a0c34782138092013429e4107808e41a2081c4bf0b21027e25f9112810f185c26340538c4e1a3c04f8cdd0ad6014c62a8563010e2fec0dd899e810f027c66e805318aa158c313868f0ad6002461580390d0616cc2db85b50206011c043802b020e30e45478bad0a8211c4865410380a631540048c2b0d06187c313868f1816084c26284d901ea089c28f8f471872040c29d854702f6086c6384213801230ac7a3805318aa302c0f6809f19ba158c313868f0ad61a0c2d985b518722a3c0818a0b029f14ec2a0847d08b1040e02980091856053c10240538c4e1a3c04f856b001230ac341861f04ea014c5fd8c89009201342558c3909b22a3c31088f880a7002461582751816037404f8cdd020603e407d8c71194e079c0e38a1f0dfe308c668872500a6084c0b48cba82070024615810302f611f43138617013e026c2618275181603740408cdd0c3e13d426284d90a6230e40f780c518461c9411c822318e108e60e3815d0425040e04f8cdd001230ac341868f19b609348078f4718e214ec0e38998813f040c66d824d001230ac341868f0d2219ec04f8561094e43fc5fd8275181608e403b8f5c84eb011c48f424d8a3e1484121c22719b108e62d985b5047242645b5845f0992336211cc0bb001230ac01c861f0c4e131426c8471044e432464f8c7103ce287c3d3859e844f16cc2da84a8813f040c66d800918561a0c34785b10b6e3d1c2c582431872055429d800117f6010454781610a8a23ec4cc8bb714a61e6404f86ef04f208e41268c868207002461586830d1e1a4433d817b12a2129c081910118e1040e0048c2b04862fec0bd847d0ab2147c4a88c55044e038c3948102848712fc2c44227835a162425f8bfa83ab04145478138829f05dc0788222824f0574081cf47187104060048c2b007207940f38c39181601242d540fd8b6e16d401b928e817f0a4418387c0814b03f46534009801202946384009801232ec2d985b7017e329c00480fd881232ea05fc381192e1f2466940bd81f21d12052c0090017102c65d40098016329c00487a080b318d4252405381ea03bc5fd8c0b020602040524009801203e402c400b801203ec005805318e201660be917f19a5014e00481bf03862fec87f8cdc801700240058c110b6216dc0298bfb006e022416c870b190e33241ab805918e2058c09380fd01fe3e740248c3880b3185c385867b21fe1b6414e817d1f4a0e543fa872280a7199c07d829d0012002c66886830c2e19ec02980bf1816020405282bf066e0164638817d1ec610b40fa82230d76249c874893512310166029800b19a202fc6058081014a0afc07d829d0bca321c19b82f50cce337c143805905863044018861f0c52058c09380ff18722a1c656870124fe09d405e8320817f014c02c866719be00240058c11008e43740478c87050e02fc638816303aa049c15f80fd01fe3e7461c806b1a6207f4543814f23c20bd41b182ff192d02fe0be81f32289014e02c80fb0012002c60886830d1e014c07180dd024e31c460580fd01fe05f40f9808f18723f5406981510b4e134429b405981f6002402c80e301ba31c405f8c0a80b303ec004800b19a2016405280811816334c041c309158d016686e8c870cce337c14382c3006208f402c8159030211ac2f94059a1ba321c07d829d0cce08f466f8287058600c42d88fa5201a10b463881630be6204c22240098016334462a800917f606cc1218ca70106199c02c8cde8107089c638800b19a2)) (q (ReplayFast.packedGroup 6 0x1684265818f89624a2203fc64f09fd00560c78015073a24cc016863f00fe233c435881d1ea2225a00ac18f002a1454872826789ba117a00ac18f0c7a49e400a88c5015316044618595089100560c7869d0c7a1b4c1e492790aea24cc225807f00d601a4008800f002a01b403780a9089a16041f09093088a0614133850b0df6002421788631126204c38e8910889b24cc225844d00fd02a60c7863d24f224cc225807f01521604226c80f123621847a8888e8153063c31e9279015211342c4818f0d4a1a74035854b08a63a9c35f444d91fa23dc2ca84e311a502a6499844b00fe164c42f890f10163d44446407f91ea02a4477893310b201fc44d818f11d6439445f8803014622240358037007601b411e838d072a34d2054c0a9031d0e7601e892f125908fe35185f90d75063e0c7839d126a1b1c46688690a2a000448a823f0b2a23821cec9350a4a01b40358895073e08f401c803b11e60f5c1ce8531116a20640928dd1089a0fac6ea4531857e447228ac649006e00f428a4525889624aa28ac4910b06130a1cec8f3007200ec28a8dd2831f24d4225892b031e01fc479842f00da01ac1ce803b007a113444a823d1d8501fe036806b00d201bc03f4515824a206227bc5810115131e020902886b70d6c790446b8b5a318a230cdc91a5a06cc727445b83d635ba22ace7906ae3a52226c895071a227a1bace4b2142388a191cdcb23523942162cf7d1d6509d667d8dc3035a36ca136c1691be5063e4998868816322cc22588b8815300f4497407f80fe09d4058832300fa02a40c788e90b26239a10fc5ad0dce1cec162418f819e0fc400a844d08b6063c136821e815302c403f80cf07e20c8c03e8b991736053479e820b08aa0dd4111407f84ea0c8c03e80a9064601f400a80b107e211ac0a6807f085a3e2422c818f08c22f0a235c275064601f4468859911cd09d605883f1064601f400a8275029a11ac21684c70abe118422c8f8908bf117c48544c7802a0fc40a6807f085a152c1cf44ad8d2e145222ac455034d01fe356838300fe1a4c13684a988b21502235c32300fa02c413a845507e22e645cd80cf1e7a11ac1ba81a688d709d4058832300fa033c1f8814d1902082a230c18f04da1ae403f445f8b2a236a216c6ad029a14ec8f28693232d09d6191807d04ea10b422f84dd0b3213ac46d445f8b322314224c4e3117910b646084eb11f909d6058832300fa005413a842d0892125c8e185e68893112c483844b1fcd10b622589070896164c48b4275864601f413a842d0892164c271890a8893138c47e442d84ea0c8c03e842d11ee16544694275864601f40588275002a116c226842d11a624044818485085e18d4499885d089248243d78f211115112615182a719aa22a2216c32300fa02c41f8859911be10bc4998857007600f4442823d1d9109d61f88015031e09b489380cf043f199c18b40b1864601f45cc8b9b0162087c13a84e3108109d641888350b3220e4420884b0b023dec0cf8599107221042c08827224a20b401c83eb095a1f9a10fc0b1064601f45cc8b9b043e09d4216845f224a11242ce88bc88bf16742cd88d288931674471859d04ea1ffc2be803d0b02112c7bd88df033e10bc1f58f0a885b02c4191807d043e138c13ac2750b3623f4794888f089210b426e88c48893125c2c1844b24862314407891b1ea22182216c4a10b21087e191807d043e23aa13ac59d11b5087e191807d043e1674468421f864601f4058859b11ce14047e388f481630c8c03e8b9b173202c410f842d0892165413a883088930c8c03e8b9b173202c42cb821e885b165c2164275864601f45cd8b99088a02c410f85971f6220d4423882909f609d42d78827067a306c3b4844888971a849324449867a33943f3421f843e22b4222c1a12125087e1d081a9107a202c10c91ee81630c8c03e8b9b0162111441e859b11ee242c48b86ad043e2452222c0b1064601f45cd8597085a2104356884b1092087e2a5869d233e1afa058cb9b064601f410f80b109ee0fac2cb8595105210b44188fb1106a211c2d78275104e0cf460d87691096137c921882084eb1a6c413421f8cfa0fac01d803d115a20f42cd859d11ee235c4858fb11226087c487863b0ba5087e10f8c9b11d21a5c10f868509ee0e7c446910f0fa211043dc85d9122e17b4229421f8d0a19f42fb8914816313dc33e83eb064601f45cc8b9b0c36120c3178623239202c41be81510a6a087c13a831b088a0cb4224444589ee0cb422242758c5e120c30d8037007609d41768449088b165c42288291042211c413844510691126456890f10be244c44688e9088b18dc153833d0d364862058d0130cfa0c8c03e861b23922e6c5cc83eb035211142cb80b11051111633e861b239200f4487883d0b3a235c24688e9118610bc22281ed03d635da058cb9b17320fac0d4832300fa0bd42cb85950b262104422883109b620b441a842f0162062c3f340b1807200dc01e8d831a3a38646db80dd016249fa222cd8303de3862219c04b00921a4c34283888643012c023862f0c460c82191c04b008e0124219844508920fc418b807f04162274191838b041e061422588d50b2623640cc880111460f3c20787730ece4254443444b8b32165447f88f9121218cc4824449889220ec2cc88328893166c2ce88d4888b) (ReplayFast.packedGroup 6 0xe451b8791129500e61128a5b14be439451c8a4d0072252a112d27b0b02297a01cc18b0b26295427d8865232a00e45148a330b2e16544e1822514851e463c883c9145e165c4e1826b14660cec1c6909f0b2a07643a88a430b5e1d6c532874304aa1f0a3c8ca2f0f2228cc135859713851e461ec812506760e340ec8c250a4e32ca3c6c071072906461a4819107811e2e08481a08f1337140e28cfc8f0f072c6924785814604942be8d0285a703d4169877f961a310220ac61b0c4612d458684148ef3191c80f47778d3a17e43e991a31ea61aec355c47d030201a228cc6a30bf21f4c609829f1d9513b63c487510d3604941ae84ed0a3119168c8917a8bf71b1c327863d0c61099613285fb0d550a7e14f82911fc10aee32286cb0c623e6c15d918b00551dce352854b20091dc6044819e8edf1e2c3c24767842a085c03e447b8d4a1c5a007c00f08f51d9600788508eb3003c3de455b801e156a36dc00f0db51d3e0078ee48a37003c28d474b801e4a2a112c00f04491cee0078b008e73003c8364735801e494a393c00f12ad1c96007915c8e47003c7a0471d801e489238dc00f24191c460078d388e0b003c3e34703801e1efa37fc00f12311bf60078c9e8df3003c87746ef801e3f7a375c00f0f651ba6007874e8dcf003c3b246e3801e410a370c00f0e351ace0078f3a8d1b003c8354689801e4302336c00f203519660078fc28c93003c80e4637801e301a310c00f2031184e0078eba8bef003c64945e5801e1f122eec00f0fbd175e0078fd68ba7003c78a45bd801e3e9a2d5c00f1f45124e00784928b3f003c3ed4571801e3daa2b1c00f1ec100ae007802a80fb003c03e455f8d961b240d145478d0e1afa29ec0630431127e04b849e8a6b003c3468349068e0abc83645318a961a94863871703fe11c43ea45258dea1b4a28ec00f08fa3f3a1eec6a524ed08a611484c0817f02fc1ee44998c8246fa231c64124590d7634d835c856f03bc15b424d88c60932036c49900d9096613d82588a2f140c87e4345868a471228ac1f3129d13fe0bc817b0d850d7619e835c89971a6c84e4481a33a3b82006c00f09020a7c649400583de056c07f8529000a0032225c00f23b63efa223c69d0db111160ef8d78881f1aa48d1439d809a012428090fa869b0cb455642299eaa17e47d08228863f17ec3dd42f9a026035c06984f50122194c87840c5801e1be2002c7030ef20314002844685ef03fc4c842b789a2034a133c00f0d0a1aec86982a120a5087e2cc859d1415033600791db231d02c604787e0815b03e418f40a985f23b4a04cc023004e069a003c0ef000d01be32682b1015a0bb2036c2b7019a0262035c51d0cda145a01ec00f007901a600780fb007b1d947ef86bc807718ec2fe901e80731d643b79154806f003c0248ca8805b06fc0d58d14802b1b4432583e080273a742068eda80231a64839400f873a02a400788eb04ce00b4225891b0d3201ac0348223101e005443b839d007200f42178f51024a21846e387310816433c457400f805a0e7431e92790b0215d439583c904ce112c00a806b00d201b4037800f10f61fbc43988750d323d44092884f20fa1cc43c4879d10dd003e016839d0c7a49e42c0869d04ce112c00a8039006e0044007803d0026202c48788e9024a1a642178f5119fe380442f8731034e22b41fa8db7219e1a9c0d6838b1156371a009c39d005a18f493c85750896121c00988ef100616b431a853110b21cc429288a48027121c016839d0c7a49e42c0872b0792128434e8267002a00e4009803d00da1a6c01d90871a621bdc13880b1024a0d34217821f1bc20bdc6f4434d802a34c4016844b10c60c9427f421f890e16b431a907d0f1e1baa058c267005a112c3f58813054a0c9431b821e807713ec133869b090e0e74016872b079218f493c869d08961b1c008800f00de0f840d384450076204c3fc85ad0c6a0aa419e86b28077004c036801504e213ec34d8487007200dc01d803d024a465405885ad0c6a10bc83e8db719fe375c6f0878d0f121e440d687ab0de21ddc17b834d081d0e76133802d0896005401c803d10fa2064045892b07b213ac46688f3085e15f47a8812510d238246fc83df0b020e7445a426784ce22521cec2a923262452133c267110613ac447426784ce00b431e9279073a2184271858110ae165442f439d805a1cac1e4863d24f20e7431a85ad002a1cc4436888f0fe622042c082a90c2622321cec02d0896224a133c02d089602a41ce8892815300b434e863d24f202a4462851504cd02a6016904501510e76016801500d601a4036806f0e560f241ce84cb064a1fbc37088728997005415f8d31006e00ec01e8ebd099634ca1cec02d0c7a49e41ce8015005a0c9443b84e30b0221c42ca8874873b0054436802d0e5601ac034806d00de1fc4152802d0c7a18dc2d68015057e34c43638037001e004c01e91bb01461cec6a28d4317ea1b9c2de84831a92196c31883af057900b600a8037007621fc49a802d073a18fc32088cf10d634c4192881d01461bf46994531890e028c31c82a50b5a0b2437588890f0e42420ebc42f03ad14960c5867289ff00e401b8893102623bc4648125014633da265c42f0146200a22fc69d0da511360928dca889315a40d344458c9e17e43e986a31a6e13fc16686bb1eea))))) (q (q (q (ReplayFast.packedGroup 6 0x1034430471b893a1c6a22dc80f08b6079441948a5a456162a451c55f015606840cf83b5231d227e04683989137225449f4897821e429244ac597133d14d634885348f97458c8b5426d841e1f2a0b1c16304d9203e0c2880e8893025c22446a38c7a1a8a10fc595043d18ae1ec909e8bf71ae460a44158c561052247c5b30bf510d6247843488f7152c23d46058532092a229c6a508a5092630282488a2f125428b489388fa01a2393c6a90e4d223e63e81e118b50f760f281e71af10e6e43e81a286db1adc2a883dd06da0e6a446c1b1035a3002445c1e103ce3612444c6fb07351e4e65f8c7b18621e4c646482d961a20b2443c31900b5221634f86050d79220e14d82329103382c73781b31ab921fe82780a70a8121a636383df10d2069a43ec6cb20dd21ee36583b50eb21a5243bd199201615ba416c82d1ead21d64f7857d1411219e1e88983091b16644cb4423a1b6108c1b98aad091a490a42fc85f0b2a164c5b8485f96f216645d9485790ea215c42f8dcb035e36ea42fc85f037a36b242bc87510ce070442b487590ea370c42f8dfc90eb219c75181ab1cd121ce43981af0392316a439cccf036231423bcd10b10690c8e19187cb0ef2344c0e68dac8ef306ec0db8cf2849309243bc48719ad633bc0d98d8490cb06dc432486f90de07840f28e1c90df39440f58e2a90db03bc81f4847830e062459142e585ca3aca202c98916ce15e45bd4403a1da0812073c4030809005600a83e481bf039c06f483b908e45940f2883a908f211c0f381e503863582423d161039a368a202c405202d1fbe42381ad035633e22e5c7ef0b9618c2435c347005521a600080aa90cf073c42f81b71c9120b632682d50c6100b60168cc68f971f2c19181b1038e33c2073c0e7105921960e681cf1a31218e32682ad05d9101620284011d15213e34e86d4907b210441e8ea28f8703cc01e41198d0e04620f1cd8f03c6077c0ee8d768e1f03b401e43238e1e0c8a222c84f0f8611146ff40a981523b82430c40b1dad217e0e181c9036236ca422c19f022e3c9a420c841108a35540d68e68909306f40e88d12908306bc0e488408d331a6442f81c7038633da016c849005a06b467b485f9a8e06fc6f5485d83ca385240cc94d07ae258a0c8cc6f0322206242cc2ad0b3d215e0da8e5090ab019c031855888db16cc6328c75186a317c236852906ca2b72428c479082d011602280411c4d213e3e18e1c9097159c2c547b185be24c2387c7cb1b7606b468142758e1e09d43d891cf1b5921260168dae908f345c0df8db08f270d54405475f8ebe2fbc3c98be903562fb2422c1c703623462420c1c51a4120f669781b91ca120ee68881bf1b5520e663d8c69037a310a054c0a91b391a6674886991b7d0b8616782e10c6120d641d8835107233cc0e88dca907720ec0e281c10392340a41dd16f0386071c67d4839839e459c69748359a4e459c6e142e59ce606ac70742d185a20b923d7c38d15a51a660e68d22845708ac12842e785ce31b2233c61b2341001623380048b7f1a642df92410f5d115622a8dbd1b820d446e14043808a010c01f8d92806b00c401a802f19fd204e020881283c7360c0f18e189067079c6b6481d875a1a52409c043007e35c2148c04b052201f222ac45506a60d5473d426d8fd609b2140c28110391ef602387bc86eb0dd440940df81be362406e8d2281c7203c41940df81c6037c67544038806405a419cd631b5a078c6d0483182b638c2237c04d08de01f2416c0e101ca33a20a9c10f02a50fce18983f29053191c34f8f34904f34b40dc8e4e9043010c01f8d8685030a041468e82903b3a2413f8e9c86af0d4c1ab8ec090334194015470f84ea071438741e99b1639240f48e208f6306d40dc8cf284eb1ec413a48139c2e392c0f18d8086eb0dd40ef81dd1ae9203e0f0845b901e07b422d480f9af607bc708480b939e08444af4805881610346f148038f2a2d22264c465000b132400247ff834e4a5c01545198a321bda39dc69f0e751dde34d908e8d471a8c3bb47fb89263e6a3fcc5a90feb05f407c80c48fe747f4344400f808e003a002c0dd00091fbe115824a8fd7059c0b5816d1b811f9e16682df09a91f86087913a8fbf17b425647db89f212b23e8c57d09591f262c090208f8f36d472581bf1a351f1621780108f8704dc6ff81dd03c636123e0c9990b26267a3dcc33d0f711efe0d981ad1b891ef6076807c831b063449f923f13bd06360c6896f03122c6a0c6c187031a267a3ddc5810b511ee619d8aca852b012c14a807c8f6f0cf427d818b217a13b23dac0ab0d2a412c0d347b39f0216223c4c78923ea28423c4c597240d1e0e49c85970b3a260a1e8c5930b2a260205ac0b51a523a7c0e58dc4816b02d40e0878886b70f441ad40118022359c79045c1937228d40c4894489bf1a948f386ba84df1e0c13744a587163d4a1adc33d0b82137c2f6876b0ed21b0c65a875307160d6a1d1c699067a18d4658842f0f5e129479f861107451eae2178dc6823f047c62647a992b2028c51547a797322e6c0d3478f80f601dc2ac406b8f6a1e3c03547a18622404c318479f8db61b0a3cecec71dce0d546fb47978ad2068205ac0b51bed1e4611886308073299c534803914bd089619e83cb074500e693d858114b600e42c98a548073293493d858114b6) (q (ReplayFast.packedGroup 6 0xf362cc8b9485b30b641e6867b0d22185c36c8629194633348f583c50eb21e2216cc2d9079917262d6833d0b923c822e9c69d0df516e60cc85d285830b0473d43cda42e30341e685d3033216e22e6c9ad0b770f6456243cd8b9a16ec1e685b9181a3bec7828bbd1fde46640ff85231c710ace1598fd08b9b2ef42cc8b83174e13748fc45bb981a16e428d82ad09023fba2dccbbd0b362882296c6db0d75147627784e900f9129603c926289130ab401544818d923ee2226c2350075103e26e84a286ef19047d443479c0a0c2e73581b31ab10be607782f883534764562418f83023e9206dc4811ddd01a632884d880071a94001868f095601a2066c8ed123a10bc46340698006036c03480010c4e1a3c348867b0d4a0f84066857282b7189c371839880d3036c00180870a9e000c30f867b0aa21a942c480691109036e001868f0d4a12ac2a780030aa21a940d480db1e52112c0ad861f0c2e063c94486b9124a327206dc0db194606a4001821d1bb231ea06dcca30352153c00186290d2219ec2a886a50a3e0c2c3a4815b007a1f0c63d8759078e036c4558c59187e2234394430b9946187c30b866921f21ae42dd42c7843a1e4a14fc6b9193906a62c880030a9e1544352818f8cf601a430f86170cd213bc21840038aa21a942a7800303521b24280818f0d3a463c31e927b053e17a438382c7068e0f8490e887d075a0d241d990351e4a1c7435e8c790cba0dd43188843093a1fca163c39d00d5063e0d480030aa2153c0c782c706160fa4199832d1f5e01ac3de88792176204442188ed11222374060821109110b1e2a7855100060f9c494806a831f06a400185510a9e0b1c0cc8f25031d06a620784a50006103c0d487490d4a1a742a8854f0bd20dda207cfff174e24a45e781a90a9e15440018ac50d3601ac1358ae914c613ec35283c9081e19447e2873b17c617345ec440f8b2a2e0a0d4c0030aa2153c207830b035201ac1f0440f800615442a7874907c20ccc19a806b0f7a2e6c5cc804917cd06a60248047002e006442181a908b50dde365834b06ee14b440e43e380d60fa20c7c5010d96153c8ff8f93073a1b8430d86230832063a14fc5510d4a0a7c327840f0a390dde365870e86db062c32242c9865e0cc403e42c7873a056e1f1806b86660cd403e40038d4a01ac163800302b618f434e836d0e81056e5d38003858e1404364806b0aa21a942a7844d0c7a1a747ec918f043a0db400183df10fa22241d6877b06ee056c7db837482b727dc4f5893f138e273c4e082c91435000e352806b058e113431e869d06da056c2dc8003042216744c245b9879201ac22682c70c7a1a9434e918f06720db42a8815b06ee277c49f89c724be000c3b4840b0ea60d7440542c9890a0b221bbc7d30ca619a4304800f1fb6218418b436d8d92194479285df1145056e352869d231e3f641fb83f906ee3adc32983e117e6013c24c400380d60b1c10e86a50d3a463c7ec86c92176153c74780031b8a10240188e970d720db47568e2307c249ac145804102b61edc06d85b90be5113603587a316b22b142c8821d217637644d6857d08991e8e163806b092213741f28c032176288410e8b83158a37644d68a89024a03047db8d648e83280c362c59d16c10b1e03582c7094b49ec245c58909ba47a2163cbcf1ffa01ae03586cb058e14040cc8f93073a1b8445c42c780d609ac2a882c7174e49ec2c484dd16c218f43e9927b0b120f7c4768ba1172e2b5c5258ba3110a122c32987a314f10b1e035826b0aa21a941e482c70c7a49ec1ef85890fa60e9426e84a516fe2b445ba8b7d154629042d784fb0d2e1732252c63d074a16544868ae1133e2aec52c8bc9110a18ac3298755094a2a0a163c06b0d8a09ac5748b83179e3f147cb84fb17ba2a242d78257058e2b12252c741225d0e962fe90068697082c1d8820480d71544352854f07ca1a7485d84a523e6463c1ce887f069601ac5b086a50d3a463c19c86c723e60d2c31e87d324f60f245858ba117462d0424283e10f6e18240278643073244a40c2913114f101ae8f983390aa20e7443f927b0aea1a942a783c90a8601ac43d83e10f6e17b435c8609009e190c1cc8185074a1dac65a8cb1134e2afc092880490f7150c2a786a523e60e742a8887f24f615d419c806b079225ec1f087b715361ae43048125009e190c1cc8185100b2014629406ba4f615d44b78af511762c941f087b7152e17b4092806b1961032632980c920ed1ede31e8f5306c208b483f82ec8c87127460f8466894b0f9493d84a50c862e5a252c3e524f615d4352869d0aa20f24252858909ba26145ba8afd0f6e2a8a252d27b0d4a162445e8595133e24344428653150621ec2528aba917f0e2c86748bd8b2a2c6a252c1250d36129486748bba3aa2bd243fc63d0ca2139c36d866886971a9401d892f069621fa45cc41924951c761ce871c916b425462987690ea6102c2654885a4da21ee27786da8ef7006c34f863b10f61dec44248b3804248ba43dc03b0d3e24bc82490508f6b195c8ac470f841608248a1852d029a21ec3da45e9808e1c3a254c5e909510c2e0bf8fd486030c041858630915f43e410543dd87ba4592456c1ed1b1922ae024814904061882454cff10bb10d2e0a4814d0695218678e83e0868f0d1c1f0483387323c9424e80d4901f) (ReplayFast.packedGroup 6 0x1cac11f83e113521f04000833d0d8e26644c784f90d36466c3b482250e0e0a8c7dc41d9935a0326064840f03b20324045858924f5076660680c981920664219863d071242dc1fe808b0d3a076428c849307de06a2249c49309da29f42cc8a7289db13b42cc8b4d15b6155c5dc44ed96722b442ab8b7e8927294c2cc8a408867202c064819924b23fba212c5fd007618143614389833218f43658651092e43540d4868f0c620ebc395808a86431d9421283ef180631bc1908492863b45241c441d987da1c442e984330dd506a60cc889d0e09032611881a901922c5404584ed24f6160c58d869d047e0c742d7872b07922c2c4588a970b7e2b2c3dc838d03b116fe35386bf072613bc29644ed9616022c34e927b0aea13e42768a968aaf46ec372906689db08fc18e85af0d3613b43538acb0f7219d431544ed95ea1aec80285ed164a22ec6588ff50eed032606481a90462022c93d858909da2eb42ca84dd16d513b6045869d047e1cac1e4927b0aea164c5cb8bcb0b5e48cc55d833d0d360cfc37885570d4e13b2064c1a901920ff62c1832ba4f6022a064c1a907fa022c39583e104621a7411f8bb9079e2e3c3638001156a1c7434d80c915b60e341b38a7d2252125c19540c9956a1a7411886a701921afc45f8a7c87fb06a41fe8441811610e61f0872a87fb06a4363823100020ff4894849701160cae329863d0d3a08fc064832b1f410ff600086c701161a7493d872b047e15d41e4843909f216fc1fe8651092e12043d882a306c22fcc2f684410b5a1a5c2f88acd07462a321fec5d914d62b0455183fd1519176627c833f0b322b422dfc4f90d4e3adc35f86bb200a0e4c2f686070b32176427386131fd603344638879112218d42df45d99546033c539443991da29e45558ba309ae16643b58b611f92194424b84810f620ac4156836117e6475c39487230bda159c21c85d8819f490427640c987e20cb47ed80c9019e48a47d0455795c2164c56d446b802a213a0d4c23123be022c5de8b2b174e13e40d48ae9158a0cfe19f869b0c563d2c3a841a996561a9c56283e5200a0cf45ec835b08d6298c3b4912d03510cae303832a88832a145728caf17a906a68f581a8869f0d3c2b64337866e00b6204802c88631fbc22042318462155a180c65300b50b3e27386510c820b3c1808431247108e611c8c7a8a8742ec1f2885689c30bf4634441987be42e21d4c3330f4d0b362c484dd0b2a2612118c2cd046249ec2c484dd0462128a180c2cf00d613748a742cf89ba017a166cc0d046308c436488550f2a1e3c16782cd0d3a1cac1b487df0a8649aa166c2cd13590b3e166878f0f2a1b2411888030dc626b4395927b0c7a411c2b488850ca213843d8855906020cda166c78f0f2a2154364823110060b3c1d482cd0d3a1cac3ef84190a87194486a84970d461ec428385e7066d1066401823110aa1e5416783a9059a0da493543e78f8e1efc69481ab19f90ea685d83a8859b16441a7868f2176197c16642e184121eb410242cd89221b247b386e9059a0f9c82a8274859b0b341708274859f1b2411888030dc60b3c395927b0c7a411c2b488850ca213843d8855922e20c060ba830124210b3e4a886e30f2a1b24118880310fe21f441a8779059e1e8c39f4231900608c42a1847d0ab205d410287c108fa15640bd84190646216425145438462200c2a1847d0ab2060435787ff24f60da47a985750bda17f43e88999131e25ec3ed89a68fa3200c118847d0ab21ffc1b486af02f606043e847ff91121ffc8cc8706911311f42ac817b0f2a21fc1d446af8d0a1abc925857287533efc1d4487f8b22202e26e8fee8fff164426e87068fbf1a3c341880a8fa340f42ac8175040a0dcc34cc02d1f961024220cdc11a4a06cc72343a986461e8c2b74231900608c41d4927b0833103c2c443a9935a25443ca847d0ab206042078ca30b1643b434c840d08123a6a118c543046226644c784f9135a49ec31e90470aea25ec442865117e619a43ef89a684631b8c0cb819303321b240c288550a8621fc34e872b24f618f482387d3079215d42b38569110a19445f986690c62475c2f686af08320a8c11883390ffe1104444888d09f20ea459287d115e90ea61d4876b1e7e3f2427685d9158122365a68b15156a0e8c5db488996162e8c45483a8910b1e54935487f9006066423e855903020f94073487d83320f9243dc08910d2330a430c4091fe50dae1b5820a8dc73dc4371485989ba0dca40ecaad04e9202e34886e3094d089e30f822709b11cb61a0872c900b1a1c35e471d8e3a2e3a3f9c67d0d0a1af23dece651bee06cc6a847b79a9637b40d98e5e8f471b2430d86230922454a3c9ce4903d638823bdc5230a42389a3b1c3791c951d666c581ed1c9118061c689d68bff18042ff807c882f11dc20b47418bf21d8a2e5c43f0b9600ea35ac6a70d7e19fc1c2416182c2059c0b68da4880f3bb475484071dbd1ac615b8023184d1a5635a86b10d290de60f58e22822304441bc815683bb077c0ee8d728e531b2424b885906ed1c760928ab48e0f26642cc898485f71c1c17d470f9a4e06ec724435386a60d446ed47079bf614342878df88df7380c78446e782c21b9a36cc0f50db2444a373c16d1c3d05760b4815d1c611b6682a813c8c8b1b9c361462981ea43b22f9c15f1c51))) (q (q (ReplayFast.packedGroup 6 0x5960b28e9882d3098c2b8416582ca05a46e440bf85ae02fc11946758112069c00c867285170a2c8d94673a5021a240a481a687b329b453c833b07b119c62a8854f00f919be2d987b48cd7016c92a4639829a183c103462b829a42fc7ca460f829a0fc48f1460ba06a1e043ec4603882631a22f8c7871b8117ae6d381bf1a19132e0d68d528583349c1608e8c86af36c40d78dc086a30d5c6ea83511bdd0f660929173099508c61ec8230889316cc2ef80ab24fa1c9c22487908bcf397c6f681ab1d2917666b481ab1afd155e09a8133217604fa03ac075249112160d98dfc874701cc3c643899bca35040d98e5886db06042ac433f871a2b62067c0cf04a908c61e78a98819f032411880cf081e0e2419f872b157a1654552433f819208c47978f4f019e103c1c485570bb20db41d1848516960cfc5ce43a3874612162ca848486db0db452e45d984621caa093c061024d172e0d98e0c8b9300ec16b8bf28acb194c83a8519896249ea276c64f0d4512165c28b651ea22cea23cc5210a5238da11ac69f0c0620a423c86c080d3011c0268068846309541189041019e03241c4855724f608d41b684850b2a2e145528f5109d62cea242c59516c90db62ca8a44846b410420784eb14ba08d45ce433f9ea22eba11acabd17a23d445a9423184aa033c064840f0712217c12a86cd0d9e03242c28575019e0f2420783890aae146411a8595067e13b41188593166908c62438593153e2dbc7a8823116da29bc2d88564867f164c51e4235846a0db411a85c9067e12142e58bb1156608c47a88a7b175e1d942b245cb8b3208d22e4c59914a108d659b8aa1147e2d7c5b48f5109f208d45bb4565925e105c7d94235925e00ec21082350ede1dda0d8d1570aca071c0d88d168acb159472345bf8b7e17240e181b11b6117267798df48b7f391c74d81b71b8115e62bc8df51d3606fc6a74579a4e6070c0e38cf88acb06ec692455787be1f5c398885e87ab0f5433f91cc8a57352c88c8e94895b42a441a446b864611361d88eb4881f16040cc9020846318e42d782a5046109561c4825484af095c19d838d22790eae275899484ab033c7ee819903520fbc1f683ab15722a045ca8adf0c561d443ad874304aa095c5e38d3717890eae2cc8aa711ca2d9c53b8ad50e4a1a6c27c833b071a18ac1f4915b0eaa1d445c58b890e8e1bc4320860f11310e9e0cc86e10e05033e06484e3019d09a61f08f2e8327125c31e923c82832af41c68ae2819f03240a080cf04d2064c2ca8b0283270e9c5838b130b0244dc8239021208210f45788193162e15f409981d715250e9e2cc8af715f6160489b9021208e410421e819315de2bfc099857d03ae2a42134c2690b26165457c426984d218cc58942698b3218cc57d42318dba46ea067c1410192033c1188269074e2dc45c98bb30316461c55b87a51f9a42521d3c0cf046209a42c983a38b322de2134d0e504d215d4295840f07462a7c2ca8ab287470f4c1d583a71696194c39583e1065a3e845f985ed07462eba1d3c3d309f60e9a1d5c69b067a2da459a818b0755103e20785990b262a82207c59907a614ac329872b07c2164c1968fa1166e2fcc2f683a316ed08c6067858104d244dc31e865309d6485c91e86d1204241041f0862f0cee0cb47d0900908fe18a428d845705da08c4122860a874f1a6c19e818b24d2461a134c69d08d5033e1d380cf04d21654256426994f6166453840cf89d60e9c0678575208209a42b285790afa0db62cc8b4a867f16645c64269867e2d8c5998b5f0c6a0f3c134433f8af215f459b40cf874e0f3c154852b019e0db42cc8bb316962acc19e84d70ed61da49418753081e2eba067c52b0552155c27c8593089a1a7455080cf067e1a9c567452b8a5615962cc85951719155e5b49193166914ae5af84ed8b262d72226cb7916ca464c59d43a7a08e0e9c2c0927b14ea166453f43a7889a18cc2c09021030a0e9c3b590410c7a48f424184ed0b322d3c9418bbe89db2cec92b8b8484d3062c243857b04d219ca256ca6f0b2629c2226c3c90fad09a63358268886708147a388568713138c06441538416054c10441418192138c06481411fb909a6337867124d215920a0c141089901662178058828305041348bc702820e24134c4eb0ca61b2421984ed16e62b7c5a88b95090a499c1348bc10b6217f44978bf31f420cbc27884170b9509a62d686350d2e10bc02c826914ad01667d085ed00b110ce275865307e21a9c219890916a22e5439d8bc115720f948968f5114ad10ce2cc8c130d4e194c4728b67167a1cec27c857d170e1a5c21784330bda181c29584ad08ba148478344338ca61a9c472873b170e3e8455385c9148d0506226814108662f1c1c4843389d613b45b98a8116a22e54242843289db166456a8b67079e13e419f8aa68927166459e41418282113658c8599160905060a08bc702820e262cc8b8a828313ac0a08389090a16645408b9508670f3c55c833d18961dac3b492570ea62f04207c44d25290e262cc8b5082832dcc53b8b67079e13e44728141171216bc55382a7867a1a6c862414184ca17e437f85dd0726050410a84ff030509a61538f8f186d08fe78085231c6908c632b82690bd5076629185211c81032606487c10192076411883890e0d08c6064896f03b208c44af808b0d3a) (ReplayFast.packedGroup 6 0x12409383a717be1e1c2c580d51069049e02d8f47019e050c0a6804901b62f7c3c380d5024e0cbc198879081ab03cc88583330f21016e06d80d507d20ccc067805b02c2085487c87650a71035602d90f9032a035406d805b01ee058410a80cf0eb614e4026866709e213ac271806b052242c40538a3122ee0bec38e91e50d5a0cfa0cac05b0b4a058206acc9100b7058406d819700b6065414783e906960cb419a84e301a90a3e0cb805b0332033c135816101b61d343ad828f09c613ac4ca8706851f065c02d8199051d016e067819704d6058406d874d0eb6081479b805b01da20cc19184310b1e13740a04197819e036c0b0874d07ca065c1e080db02c2065c1f280cf0e9a0a3c2809125249e16840c185390f9e13c402682c9024d0a3e0748160841b0cd41d4419787ca033c3a687b50a85058606780db17be17c43aa8fbb0e9215442a7878702c206642c58ca30982100420591a682c31e1c0b088350ef203cc876833324061e9a0b0c01b0d4a162c2c88501032e0e742b4815b0c7e150403582c90dee137422c8029057a1cfa093c3f50169036e067812701b6085410b81610a961e3430486c282c3036c067820d06f60f941f4826b055e118c8ff82e902c201240a48f4703e207dc0fc86210d3e051c0a085bd06ed0586174820d07ca033c23191ff07d20abc135812701b6190427582ed1922265487c864109c613ac10b82150a3e14e4278804d014e13f43b380350d5e3e8418f828f067e10444098d4f1bea3b6477b8ef901ca058414542e9819e0ba47a38463024e036c0f8820d07ca07e48ff826b09c605047308eee85d3033c09380db041a0fa417490f909c6085c29c84f109d601343b380b3063e11ba0b0c1611061083606d820d1e8e07c40fc87a308c606de6fb8e65036e3bea231c1270b4a036a1dfc2af20a90e261c481f5032a31bc1df868702310e2629c804d097508361068711024e036c067838903ea403c2d2871d0b4e13ac29c862b014e1c9a1c4c20d0e22036c64883890f6d083609380db019e0c0410685a709d6435c02f84ba841b033c093820d01b50c062759220841b085410b8463060208341fa86ad0b4e13c427584e300be42c432091e5063e1d9a231c4eb2162118c7d084f105291a660cc80e989d6163a06dc0e701d2232c1f28199024e13ac2c7899501b503a6067812701ce0f943dc80e90a9616a43bb869881d303a4067812701ce0f941f487b9055e09ac32084e3035a1ddc21882ed02823e4c925829b0e6906b60678f7b035903a6067812701ce0f943dc834b040e0fbc067826b01d2138c218814109e620ca3dcd0a90d53155c34387dd0d511ed63bb82748f5f182439a45438a8616a21e0c4eb0c5220d2180c4eb06e5049e0678bdf0d4a1ed4093800307ca1d5435f81f103f21eba093c7b5019e2f7c3dc81270d4a3eec35f81f103f219fc1e04127819e2f7c3da81270f720e9c651858b0be208bc38883010e391ee611887b500ea322c09380cf17be17c43dc814303e207e44d787bc8f732f7c06787b521f23eea1c4c40907111ed63da80e707ca232c0cc858b1946036a3dac0cf17be17c4452922b0b7e328c43047af8cfe170a180c4091db904f61b984dd060204f2074c0e906e51e8e11890b914611e46338878da19a158c361474da1521d323c3c8a510ad1dfe45283228dc702648a18efd041614e433984d108e21b8a3a6cf471e6e1aa67a3844f2176155c354853888c33e0436986d50b12186c1cc416582ca118239bc7370e991dde25f8c1f113e163a354c6a908211dbe33e868b0d0a1a3c086466f8cd2194427a44498c7a1b1c354864f0cde11223b2c04d0dfd1d6e2a58fba8eab000c7dd4751813211620d5cda90356386a36ec6ad0d8244ac29d868b0d1e1b723a3c84b0a751a0602385390a764794345868f019512ee25d86808e87081429c87e70605016e102885900b50d3619680010605016e1a6805a8e771cec0e281af1a091cee68381b91c2112b6256866c8e4f0bec19f471d9bda352c0e68ee88e2308c4518870f855e482a383c397028213066fa8e9b03823ba2190c3a319860abc876826301122ea4190860b0982050c69b8f488e0729cc2ca8a828ddb03d43bf468d819e19b442b8f470aae0814343903715591a0629d86c10d261a322f8c6a50aad14ae2d9864f0db9106e1cb81410a561bb42f843118d021aa420d84590c62008c013831124e203521abc3570382457a2f8c5f11d291bc60a084308dd705043db46e78732056c3d141bf9a7a377c0df8e848dcb14e429d86e38d521162370c6cb235d1b76356826b22b109ee73a8e8104f639da344c6270f45113e7a390a904090ab616a82e90c61064644e81910786113c88341198a72013434440cb889e032c26a82ad0231141629d85050d26177c91188690d120edc12982328d8319dc33e853a890b35542428e688d5f0e5c0a08df088df008c22c42499d4a0924237433f867e2ac2351c1410d3f452c34f81bb036e33e234fcd17039a36c20d6c5bf028306b40a04395829a050c1ca466d907a2104424870e835b16543d78aa4815f4a043d380af049500ce01880331b7905960b28d01035a36e20b2c1bf0356347a0b1c1630fd60592037c58f00de218c33641198cda1acc08c802a82d705ac37344cb9d42132c73345eb8bd63882315c6ad0c55)) (q (ReplayFast.packedGroup 6 0x12f42c74093819e004c00385f10d4a00d4049804701be1a7435d82a1072a14e429d868f0a02140c01680f30402023c02d81190ce60e8c15c927b025a1b1c367858909aa0c3c18c91ec81e7033c00980070d4a00d42f8809301be1a7435d82a1072a14e429d8503025a1404016868f0d26137c02383230d9e162407983e10fa61a02079c69d0d8e1a9432485190c61037e3bf820103fa010c75a4093819e001c2f886a5006a004c04980df0d8e1a7435d82a1072a14e429d820b0d1e1404281802d0762051c32584cf22b1037e00380cf0196053406780070196050c2f8803500260e8c1318ea701be164441a83e90c8219ba06fc007019e004c0658143012607fc1d18169062e037c0cc858b194602a426e870281bf001c06781ff0be200d406ac3e50169032e04980cf0be200d4021820b119620d2049c0cf0be21a9401a801305c20a8435d869d0efd001e01a8013019e0e5c879814d0d5a09ac29c853b0ede032c268842d23ca001c0478091012609d424783e48197022c2d480cf00260e5c0a685390d8244ac01a820509d6163c0538fbd00b60254895826b25021ab40a6853b0a0614e436083e10d9e0bb436e8299099e301204cc361241d00d600980cf006a022402d83970746330c876864d0196026425f85a881971a9404481fd04021b0429c853b02321aec345868f0a02140c94082b918de04b426a870b061e221a04cc0cf006a004c044805b072e0e8c04c90ed0d4a061404d838b21fe480c2e68ca30cea032c465870b0696050c0b4831701520f6453540cb806a004c067808900b60e8c87684b319860e5c35290ff240619d415786cb0132328c2e68ccd0e7e13741904099a1da330c352869d210247cc43d405b829a1ab4135912b00b500d601a8013019e032c1cb86a50132035455682e105421aec34e83e90f0d02662d484bf06e60b84150809881ab004c067803501960e8c1cb80d5008e0dcc37382430bde215c65182d506f608e409e40d5819e004c01a80cb072e1a9413183a30a3e082410282e10092050c1508293053a0a6437386bb0cfa1a744528433194614dc1728e4507ca09241f790c3059e1c0c20683271d6220846e581670515032e0a686ad0c720d1410285390a76041c0238aad06e61a2c32680ca8133114c3bb405ba5020462021c6a50e8d00d62938012805b1ecc41a4013819e016c174801304d600b41f08035008607d43158f950b4647ea021c0cf002609ac02d82e9005a09a401a913f07c21ab40a68557106a18f436985a10d8100d6067801304d600b41f086ad029a155c01a881d040900d6067805b05d2004c0a6826b005a0f8431e8042805b0ba4271805b00260ba4067802d0d5a155c1358127006a02640fa80d4813305348c68098806b1f5c2c080348133192c06f854904d6053404c84f30c1a1e9c7c5826508b1037e135814d0f761b7404c819681ab18ac7ca85a30cfe14ca016c0cf05d2004c3568557005a43e400980cf00b60ba4356814d0aae00b432586c121d100b60a68207040a183c1f88431231a011c06a854900d600b206ac0470a721bfc132841080270ba427180cf00b60ba40938013081e1f5c2c08191006b005432a87c90b0244dc3918c731da200d40f881f503e622bc36040358f92411c3dd85490c52156c035824508cd004e174805b019e004c01a81f10b4a169c360853280871b5c36985a30d8100d6067805b05d2004c10a8135024e06dc067805b05d2004c10b86c70b4e426427580b32162435c011808d0c9618c487486770cfa14dc23880d480270ba4067801300b603cc8548127220a16840a0857880270ba406780f300b616a4854812721fe106c00983b102824a7a009c2e909e216a402d80cf01e642a409390ff08361b3436785852132058c363851f01324a041f08449062210dc24f8539006a44a40248149028607fc0fe873504ee488c03582790086196c06f8407028246cc00940f3819e016c174812701e642ec2d081ac81e70ba402d85a90b0a033c84c812709e603cc7a386f1051e02e2079c2e909e6016c31e85a90b0a033c84c8127040e081436083730da603cc35486f081e714e41fa83e106263e840798499030613f2188c4490ea10ba602d80cf011618f406d42c3896218c215ec3570bcd0a3e31e86c7216e19ac3298b0d183d065e356814d0a7214ec23884590d26178c6654191881e05861f087d6828f0ec41f041278d4a152c83d40f39e8e42ec09a844f0aae14e403c83150621036e352869d08be000c35f40d58c9e116202dc0cf01b6016c024814301aa0584067812701aa016c7a3814d0092036c07981f103f206a42e181470d0e064416183b3032e06de2d286a2832f2d542d386b28323049c02d80f303f206a40fb81f101b603dc0678f47029a06443d183c3077e1baa079c0cf01aa016c0a1804901b603cc27883e281e7035402d8f4701b6065c0ff80b501e6440a0cbc0cf024e016c7a387b50d19049e02d812703f207c411883e501aa3d1c0cac5a5036d049e06a80cf00b6050c02480db024e05862a58644824f033c06d805b02923d1c06a83e5024e07fc05a80f3230644948764127819e036c02d8f4701aa0f94118814d0092179c13a80f30dce138c0a040d580b6033c0a1804901b603545ef86a500061f3429b86c308ea0f8a06ac0db019e016c0a18f7f1e8e) (ReplayFast.packedGroup 6 0x2c602980070006000442a844b07c900060298007000611f40b4875f02d60324000861f0c4e16cc2db85b50f123f4c0588855031d05ae0b4875f0b6616d4029800700062c9c30f862702d6128c3c484d904020bca0b5c053000e000c064861f0b6616d4029800700062c9c3138fd309b2011c081c19707c9024e4a8816a80a71a0c33d86bf0a4e1a0c33d86bf00a603e4003825c80a7001c00486830c4e1a3c08180930ad6002c0ca8053228e14ec0008ca3186230fc2888523171d024e0b4805702061a0c33d86bb0d7e328415081830126432484c84e7006d024e0008007012616cc003861f0c4e16dc2da87891fa602c4034818f8df20f820c1c6830cf61aec3338169031e015a0b4c007013d040e003875f013e001c93d802c813f040c000809e800f001c85d80070d0619ec29386be800f060c003800b0b4e060c003800b00121084313861709861a3c2b586830cf603e487486bf132a05a41108cd6800f168400341978c4e16dc2da819d0df1001e2d281830ebe015c341867b0d761afc65086670542138c279909904fa00dc052818f0002160400386830cf61aec2db85b10336417c1438c8514922e4411e8aa8831f1a0c33d86bb0d7e0a8431b83e88307060c85d818f030606948828196834b169c0c141978472189c347856b0a96185c93c8255132a087c26d8404831f16840c1c1830602063c2d4419583aa31da0c7d0ff03071a0c347867b0d761afc150818301e205f40c785630a6e09547b141838cf61a0c348868f094e060c07a84bf031e163a0c8c4e105fa310c0da8c18831f439400080b88307185c93c8fbf0d0619ec35d86bf08fe0a8407a84eb00be26547bc823882d7104c3018bef0372310a0b4c6270d1e15cc4ca8c59180206cc6184167802608620b1c10f0ee1057607a84bf08e5056e4398c7d188a06f4635414d8cba30b20a4c63f05850506146827f050a3ae209fc4b70b2104f66af85cb1ce100b67df802c825b18044e941078d9e14fa02bc05717de31a40e58c1881e70c741c1400b98ce002a06fc021002e007c158873881ab0fe475a40cfa3561b42065c5d91b1502fe7cc9027049600a421b40af90ca33ec0dd8db280b705ac0ae85f31d31010e2d986c9092e429a01ac4cb104e07140d78d1e805b328c11c4013819e004c016817d006a016c049854b08a6085c021814d1d4d016e06780350be2004c016817d00b6024c2a58217008605340fc81f11d4e373c33f85c304620f943de4093802600b4037c0f904b9016e0678013006a17c4016817d01e209742a58043029a07e40f88ea71b9e19fc2e1823107ca0652021c6a50a721b0429d804d09be099a01ac013005a05f4067835f17860e5c87990f5029a1ab42b891770b4e138c8f2402d819e001c016805b006a152c001884e806b016c0038035002617ec0c080cf031e0e5c1cf826b21760a6441a809907c100d60168013000e033c021854b072e43d40a684eb0069016e00385a1000e00b4067805b002640e4003405b80061caa021d03900061adc23090811f0244fa01ac373080500b600980070302033c01686a50a9617c400186b70d72153c3c38035106a022402190350f8639f4135839d0419010e044924b06c203d48a386291da2182c5d48c9504d602ba01ac0cf000e00b42a780130d6e152c35281810b161b24280839d02b600d414e85e9206a0e541b54035819e001c016854b0006004c35c85f10f0e162c0cc8035073a056c2c8818106c214747e8839107ea035201ac0cf005a17c4003854b000643fc3c3402d8026033c1cb826b07ca00b401a883510ae44145ef4035819e004c1cb86ad0aad00b600385a117bd001e00980cf000e0a741ca86c1005a00d4363829d072a14e423880fb072e1ab402184d123ca10b431e864f069a45b2021c29d072a0b8402d820a805b033c0098007053a0e54360802d006b1a9433386ba805b004c067802d0b520e5c89580e8805b033c0098007053a0e5429c804d0d8200b407680350d8e022c35284df0d7614ec30986630d1e1404281845f025a010c0478869074a47842824043840e3cdc3a18304806b00b40678013000e0a741ca8539009a00d45ef86a50be214ec3bf868b0d2614040478043023219cc41a82b907d20b7c05f402d819e004c003829d072a1b0401a82e1041604bc03786c700b61a9435d853b0d1e1404016814705be0d2c32e915880b70a741ca8539009a1b041cb90f321ea3e94356826b2256016c1f8813f0a764a0404a916d0c8214ac347873923c901be0098007053a033c1ca80cb17bd001e00980cf000e024c06f804701de01bc22982a1018a0e5476284d10fc619843e9406f81be024c2d480cf000e1a9401a80f30402023c0fe8119034a431c86486e318de01bc1f440f381be024c2d480cf0026001c2f8803504ea1d7c1bd83e507d209ac157806f0286080c75383c70cfe373a037c0470d4a1b0429c90c70a76373c2c7850300de12c409682d081bf024c0678013000e1a9406f869d0f76114c150839505c214e429d90c90a06133c079834b0e5503ce363863d22b1037e04985a9019e001c2f8803501be03cc0ff869901a903ce2d486a50d8214e40d290c70a76082c8648dcf0b1e140c26784bd0962400c8ac40df812616a40678013000e17c401a827504120b841f283e905320ebc23382ed0732)))) (q (q (q (ReplayFast.packedGroup 6 0xcb483a815d0b924624176423f867a0f4c09288b483c316041f0872b142d04360a28581034616140f0810d030e091c1088e4b1c9e08fc1fc85110ca641d40048e4c848f160414e410d96122a54108812516421b1c34e810d0d4a166c589410d96122bcc08690050b8a1eac58e423f8346392c6d683f90266138c329901520e907862c08145047e068c1f081e0847f10e459041458b0a165c11f81450566062c77887a51f9a42542718595139105162ca84e313b100ee0588581007602fe2718782807702c42c0858505160a7c01d89e90b3a4a1a01dc5810b0a06ac0a289cd137e3d445098a170bfa00ec21290050d86091c3538263017d05162c08585035618f416181250b3a138c51f80a31ea22ddc3508144858716742718aa0853f02c42c2829f0b2e0ace2ca84e313c50a7e2c085850356165c14f859509c627ea14fc5930b2a138c081877313e50a2e05885810516280414ec59d09c62d7a145c597047f165427189f083c308441e791d083570f7c0d541458b0a16040a2823f004a448c09981e0847f25548a880271f3e078667981e119e106ae899864b055e42dc178852500e60a5c17741899a4e453c7464145a1fe42dc88941438312062c4ed40db81b60592074c479047d036e291852103561dea058c28b0162036c4d284e3136a26242cc899d08f6431c23880e912e61dcc39a87af13661b0c4b183e506b632544a640e9a18e050c3828f93074e14c430d83e30fa5036e00980b18162138c4a1859d131102c606d8a2501b6138c05840db828a0a74074857f08f6431c23884f30052036c15d429d828a03a42bf850108f6431c2388f4709e6036c1fb83e5053a0aca0a2c4e3141d036e0a2858f01b640ec36186610cb60a7a15dd17900450ace2b9868904e9051630981450f3d036e3a787d501b60fec2fc8fa0855b2cec2ce89ec8053140427184f10d5a1c5c29d8459028a00a207ac21f01e90a7e2b490a904ee196414ed0ff01690a4e7db831503790a3e809845a8517158407442878b2e09f62ca89fc81bf06240c589e08003000406f415d800205720a6c001029909e600086ec829300040a4427780021b82135c0010e5109a6000869484cf00041a1425d80020aca124c0010db109160008480848700041bb42398002174a113c0012435086e000882c842f00041cd420d80022fc2105c00122a5080e00087b08403000417341d580020b420e0c0010ff506f600087a08377000416941b9800210520dbc001057506d60008c02835f000416541ad80020be20d2c001231d0436000810c833700047d94197800248720cac0010bbd06460009184831f00047b34183800244a20c0c0011f5d05ee000830282f3000426640ab800202aa0b5c0010e7d05a6000838682530004094415580023022085c0011edd01e600086308053099437f4023804600a424d859e804f04cc09a802700f1027e04f84a680f301e421b40b7a27e0dcc05b80b908b6007c038815081eb2da42cd89f481c7038c28881e281b700041f4801b01ea415c06d808704ea0e8c239410393e227e44dd8f51139103d631291c12359036e82b810b205e021a069cf47026a04cc8548071003e142486a80d308b503163c981e110b900de01b876303ca385a058c59d1715029605288ad1c9502960f081e71b01027e38d8572812716742cd8980810f19fc2a3405780020ab48dc4053824e036a01bc1e106f100b63208534801f169c25c4009895e105a003c67d04cd000600784eb000219ec29980088003001c7b88001000e013402486830d1e12ac2d080a51209001e003800f8002022a005c0fb08fa1bba003c00b0cce168407d80070b4a003c27892350c2e138c84c827d09d619ec36986270d1e3d1c2c787210fbe15cc0cb892308da0fdc1ff40078c2e19ec00786d30b4a001c30b867b001e1b4c27586830d1e1a4487f870c801f138c2d090990002003c2c0885e801f13ac313868f0b1e040c2b9400b8b4a00043ba4009800200242d88b5b17ca10bc5d5400780ae26d4000c00721f2002c10d804d00920004029400b800e43e480680070d0619ec3fa86be800f00dc341867b0eda00dc00380010d0619ec0c088931022001c0c0867b006e0a74005802d0c2e1b4c00786270d1e152c2b582271fb900b601b80070302002c30b867b0da61a0c2d089291125002e01b800700061a0c33d800b0cce1af423e84eb06d9002e01b800700061a0c33d800b10aa00b435586bc805b199c01b400b8016001c01b85530aaa185c93c800107c600242d8802c806f001c14f873c8007152c001400b8d0619ec005876d193a002e00385a1000611f41b640078eae001c0bc8f5d000e3d1c864817902620064341867b0d760314273800a800f00dc000898f000e002421086830cf61aec333840d0e1100de341867b0d7e000400485b1006e05cc27184eb219209f40528977133610bc4c5403780021a0c33d86bb19420a8427184f30dfe09f401b821b00a70294404402d902a201c21787fc80170004313868f0ae6219a003c00908421f92000c05321f2014c000800b0126002c0008053000e027c4a881551071002e029800102f611f400380030ab1000600386270d1e185c0008057032243fc22382ff199a31ec0e08c30800300040438053000e11f4001800106da002c07a802d1ebe004c0588ca3058d) (ReplayFast.packedGroup 6 0x67c0308063043218f403481a7040a48dc344832280d31604045801700c2160c00c804b00ca067c0318219003a019c21b8581008e01244978009019a078a032c0130009012e002801300c6018403280670096086c5cf806900be1d842c183df07a901a6002821b173e012c03180190262018410c806700d23ad210dc04b00c60064002813100c2086400b84191eae0f9a025c06300c2086431e86c7008e0124025872b07620ebc10d91c100f204b493d8017003a13ac2c088a0843749ec00c801d0472063c05885810a15063e03080630432011c024812d88b60022025c063003204c431e804b008e0124032839f025a3fdc1a083850cee063c1d886d2831f01840028063043201940c78431216e0cda0c7c06300c201940338761077e0f7c1e2412d80ca018c1cf8019000a04c403082190c7a1b1c02380492382063c22d812d08620af42df805f096a086a0c7c63d0d8e00140308017173e0eec1d8818f00f202cc2b484ac840b160406741a98fe615aa0d3c06100ce0da48cc84f4809b0aac19686532011001640f806300c2069c11181a9043207d43e4880d040a410440a804d002e0074023804900ce201c91b843b0d2e095c05987fd090e10bc2bb83591c7e38246ad8d9f000a3c3a12bc1a700c2018c2758222840b069c03080630b4a088a0d3c1a710361cac40f41a78542095c40f8019002e011c024881b24f620441028581034d095e0d4881f00c60184026806500ce0fbc1f683df0e5e1fdc3f687f1064a0a9412b826310350a860d48019002e3d643f4826b808e012422d41a9903e018c03082a1044600640d48017043222740d38581054d06a613587e903522034150806300c2088c271859510010a8613591430fd109ae40f80470092076c135837505420a9e93d881a8543076c5cf881f00c2019c034c5690b02160c03484f484d7018429e426380fe205a08ac11510d6067a11fc38d019108960f38d68832f496c0cb40018c821b24000826a832f08c44b9418d8c760e92064c1970192274c0c68ac909ee065e06489d30b2e2af20c6c59b0b3a2adc7948aa48193004c4b04059811e1f2a029c0530192166c4cc405381161a7402980590aea005436a405381161a7402981a506723f644bd86a500ae065c8438967129247dc4af838d0c7a0e943e289a680b3022c34e80531fb2015c395896f034a0ce44bd86a50792000c35d85ed12be0f8434d818d044a497c3088953200a01644d3418d8ed632d46589005134d014e44d808b0d3a1a9431e872b24f6014c00186bb05420634166899e831b000c3528501072a14ea0a4c277044d0026004808b1442190449f88430e5649ec2768731079215d450e89df139e16bc02b823f030a06340a4809f1419052627c8599054e27dc92e89c6813f1a7435280530006140429b87d5013e098a004c08b1442052400489c68293273c49f805709da28744e082a5064a095c4ea814914363d444f584dd208e47a20a4c6a70e5618f42fe90050b9e3d4c00183930ab1002616189df24f6084c0a48009125d052632982c313be0ad402b89cf0d96270449f8a1b1ea205244f542c39442022c1d084388193032449f42b3821e4172158cb4500061e52151c6a50d7e3c6c866429588fe0a52095c6410001031e07f80c706aa04aa123c5231de9084e31e819a816302c4054c54b0d4a091c6e7867d053a1b0c0be845309d6004c3e786c10a6e098c5ff903503f207c40fb8d37062e1f542d285d5132a02a2058c54b048e1b0c14e817d0d4a373c33e821309e2138c27986130ae234dc05840bf8a961a941238dcf0cfa084c05f81ac83070fec8e0831a817f152c1238dcf0d860a8c2a582470d8605f422984eb06c213c427184f30ae2060c69b8613017e004c4bf42a382fa19f407b90350f9e3d8a14fc9bd0b3a28ea123c2470c0e18242a5829f0d821bf40d6429f848e1a942a586bf0fea0a76123854b03590a2e2ba927b0755091e2a58182841b26742cc8988835b00ec2d441ab9d9e08320c4c3df1e5e06aa0c1c0491ff5015e02b82471405015e4c7828b00ae0ff45d3405783062c2c36284970ca206045a08a4b014606b453c81db03062c2c365821d04220f6c1928189174e18f402b8079075e34a20d6cba7131e004c50181ad0517165c5cb41ad8c7a060c585898f0026280c15a81910d89060e55583a1174e11045d3828b14f2022c7d0847f0d8e060c155832d0ca618f493c856517e616244c786430322004c7c181ad24990a2e5d383cb0116263c0098a030b362e3c31e88ed0d3a13b439586a500a62e8c001838b06ce1aec2ce8ad70c0e2d842738612834b1a940d242478026263a10fc21f166a25dc009859d13cd087e2718b4c842f203c87041b1881606c20f0c1d1039245820b9c2b1091105762d0803a824f423410b40f581ea087c2c9859713e5042e320810a821b060c8098fda817f006c35291e5016205cc36190cd0c3204a2058cf1308e2420c79c91e48077043401d80b10b0202fc27189831346049c246410d816200ec05f810d028b138c2ca8986821b0434093c4ed08a613c427187af1e91043627183d0817f004c01dc0b1007604342c080be821b16040a2810d13ba28040f089cd0d360cf450b84ed142a16bc0ae87690ea6306c1ae84f90716049c505415d8e56273431e86c7044a135c15189c50ca6)) (q (ReplayFast.packedGroup 6 0x28c09e85111b76061c59640a38b4e0c8a04ec01306461284791843f1446381c503409b8042192c93c8c91217616a404540398942083c01c8527215204d40998071003e02cc0d840398042192c36886d707be004c01c826d1166014410780d480a33e8402882a68073008432586d705ba083c2508629081a3912010c4a1004200e4206927480730084107809d0942026c0099041081615e4399811d023e475c051803903ae26da051c01301461e146ad842f13a1047e00989bd13964a6c502411d802615f40e181c7137a272c502823d19e902768548021041e149c0d8409b84220082020c013004f2d742ce89fe804300842be84a1004e010402b921707c2444c2d490bb00310106051857b0afa0a848109217028e0f841da84a1216249ec009857d22ea14cc07c8677057a0e0c19f8d4c804f00842be927b149d008609b809b0146008401380131e46410401c84a124f6324421f8e07149d009e0108137004e028c90b83b1094241040098f23087e087401c84e31e1610bc14f40278042004c0d181610439008609b80410042026c8548018804304dc04d84a10646009c00981370146026c01083231e8e111482081390071010609b80a30136004c04e8021064601047a38445137102768208137014600e4250801322f222cc1288e7f087a3abc162842b085e109c3338e910506028c04e80a1005e1ea4854885b046e372c08e811e8083410409b80a3007212840098e51030e01047a2843d027348044de41378942444c697801318ae410493d80f91922340c00982531a7608640be8d4f06aa032206bc0d70ca20552098c67f1009031e0af80c6824704dc123411b8abe089a082c02110e1019e024806681ff18b413140df83fa2cba06ec5a10575030e0dd8248801b021c33f8687001a1af2057c0c9014f0d443ce4073815e1212018cc5b0d8e00c2010c02100e6004c0b4842300631b2c3648847006101ce0108c5b002605a2010c013004224840108f47217621bc2d4800880ab134c0de826302f101062e0818b030e26fa018c0df14310086009832301d608640bf813d043a3d8c0ac8021010200c408281eb0a4604e438c879b0a8a119423488811bba1ac405382a30d82411451240319b5606cc6884021864603ac0b3832305b2056419181711c3a36ec690803101fe01cc09d87190f3605fc09e817d0d3e072c242804100aa0082039c32302fe04f40b885231c39015603b828904fe0a141468e5d1caa394c73985c700e5010602a85448043056419181711c3a36ec690803101fe04ec38a8215008205fc09e81cb090a00bc26391b30e3e11947398ddd110243ac80984d1056e3e1475280a7002a3edc010801f0cae04c2039c2d7209245c429981228063046c04d81b3006201cc1a3408181d607dc3a24073864607ec13740318236026c191803121f204f2018c1b30236026c191803105a601cc70e85230366046c04d832300620b4c0398e1d02fa0d8c3c08e5310e2037416786790e2a25ac11c8e7280e707e40394031802606cc04d811b0d3e0c8c16982df21ce3874438808101ba0b3c1b1821902fe04f4018870101860bd41fd403183660d9472a80dd007e0b3c1b1809b023600c4389910d0cf20bdc16642df8136046c07c8322859b0b3473942d980260872169c09b06150b3e16781db0236026c0d9826f864603ac1b18c5704323d8c0b8869f1c3a0d9472a8347062609ba167c11b013606cc43881db059e0b460f78e1c859f046c04d80bd06450b36440851f1eed01ce3d680731ec50ace0f882b2859738cc0f78d9885930c1c88442c783de365a161cf47217614ea029c05313590af60b8875c8577169401d42a7865a0aac907425f84be08ca11fc23f12d10a968b89144833b0a943c44067833a019a0e7c1cf0f950a6e33b8f18845b013c116829b0f1e4692130c26124990a9600987c0817f02fc59f89750026166c4f240bf968e02fc02b42a1931a0a840098a008543076c5ce805701624a12135c54b1325098e312861d01de0552081c1150206278a08ac9430012098c2c081151279098e93d8940822b2504058859312750016002811480030014000409f800a027a0d6c005035905ce002817284af001415d4029800a00a201dc00500750576002815c80470014011400b800a002a11cc0050fe9088e0028670843700143b34205800a17fa0f1c0050b710706002852c836f001416c41a7800a0b22035c00500d5063e00281c082cb00143fc4131800a06da003c005000d00b6002802c801b0014006403d800a00f2096c0050db5038e002874e819b001428d40a9800a1d2a03ec0050e4901a600286fe80cf001437c4065800a1ba2031c0050c25018600285f680bf00142f2404d800a1772025c0050bad012600285aa808f00142cf402b800a00aa00ec00500f90066191844d1069005e0f28d8c800b001400b8928800b005c002884d09c616744724005802e001412a80a9126d005e002806300c2006400b801d008e0124033804b00ca08640cf806900be03342c29237016610dc026882b0bea229c0718164809b00140308063043209ac41f8837105e062c27d9155232a1e944128fcd009a3cb441140cd8032012c00b8065033e063a02fc0190096005c032819f00c2018c10c8047009204b40029237064613ac02f4069800a0064025801700ca) (ReplayFast.packedGroup 6 0x3d8c0198029001500ce90b809b0a6619fc33b808508ae42a40a38383009200840198125043e02fc7024049822a08fc04640398b0200e200ad0470b02192c368867d1e4e49e400a81150b3a261a00ac5810c961b4433e8f2724f200841564011808e0054207801312ba2684024896506760e3400889470e62268a008c2a107ae004421784eb12f1012620780130242268a00ac013002a011c02489a3012f1a7408e40498c7a004c36390470b0218cc3eb803f12fa0f844c989b107921f2491e833d0c6a16b40c284830c46425411d84f30ed60aa41058cb50e5e4a341534015802625b400985810fae0dc400a404781ba4102012c12300a5007e00f859d050e2dea00fc27d1431003e012801f0156011a005c00b01ba3b440668f7b224a02c400781f103fe06b4428895100260e5c099826b1bde3bac2898eee801f13c42798ed10c4618bc30d91371e52140409b854d00d204ec09c8687063e053a005c0dd224a3dec09a8629218e04dc007895100160fdc82d80190fae26d2005cf7b026a04dc4a8800f0a9a152486391371da2025c0028f290a0213cc034813b009204f4005806b222a0f84057413d8c36492c18f8205161e085a09dc6230c5e04e49258295110504e63338291052e12a43438232826f44dc7948501248a420c29c4135856623c40d64133802608fa098c1eb03da35e2096c36f07e5046e08d83bb032a1e5c03c41278a5e3d6c33440d39922034a036c26700da011a091c2110011048693d869d0d4e168402f86be81df16a40db40d78d96404c077819b01ad047e04782b70a71047606e85328233004c512811901ba04742758118823b004c01089ec8233004c004410182fa035207ec05f0d8503c6009804081832a2c0608b8a81d30b446c240e1816242ba06ac0130201033e00186b7024d03260f78d9c818735a467681cd1b3501d60d18f4d011e2112025d0f900ea0abc1e2867f21020abc061804b03f20e2403a8013078a1a1c33f870f01e2032410a81c1136903261578075078a0d043438bdf226a063411640c380ea315c1bf80c3049e44d2061c2af00ea0f1438786cb0682012c32382eb2382030a03ac70f2442012c0fa84eb0439012e38780f1055e1b2c63790b920b21bcc159808924422ea41a4804b031e00ac27582430c9e1a4c343822f00ea322c08c845d086a013a063ce2d03de3652059c3dd03c21f2a051cda303ce07946b0409d832a1e5c0a4408d858e38ba02fc4e3035a169427981ad02fa086493d80b104aa04b4660805f0ad6219a00dc57524f6006c2718b67003615d493d80b1079901362788667034e1554361401b813a0234051809d0aa615542ba927b09d6006c925836109e601344ca80b3019a15ac2b88299248d006e2ba80a3013a169c27185530aaa49ec00d84eb016201ac0d384f30016199432f829102621fcc0bd80c70d4e074c2b68994818f15d40a983f5132a0fa40f140b3a49606a2051c57524f613ac05892670b3602ca04ec09d0d4e028c2ba927b09d602c42d484e309e613c48eb8063000e1b0c04386bf0bf21824120812d0dfa05dc4ca9267153a0a6c1c28df10ada232c7c180c6813b028c2ba927b09d602c404e86530b52138c27984f123ae001c14591370ad615b422b862f010a3d34807807f00be1b0c6f886090cce40c418d926711963d5454e80c786a603a202fc4f10b52059402f924a816721d408a409d8aea16a405184eb23ae13c4279809d0d861824333812d043605dc1fd80b2813b13cc278800709c615d493d84eb0162059402f924b0ad6027205fccb90a1a380a059c5751be210246f3409d813a124c10f40a389d624bc2ba927b013644dc4ca409d8aee3fe45da409b88ee10da046c55509e604b202ec0a504120452028c0f509c61e22020c03f12ba014c06480b10b26256a01fc963019249ec2c08052807349ec0644033804202fc2f784eb0115008600990410d8e1284010864b0dae49e41ef809b008205a416e82e3006600e491080f11e4645d407e8219016610fc0b8808d019e0a842bd81431b0a39747298e6d1b76398c7388e1d01c211a406340398066008432586d700820b5401c83df0942004c363862904f2188c06782a10af6050c72840338042192c36b804105c60b74363801302d2026c01c82bf094241042be80511b96364474880331cfe0484092803f01c20a0c02e91d71d5d0176217842900b901462be80210c961b5c02082dd013649e4250801320823c8c8ba80fd087e37c42048ee28083026c010864b0da21b5c1ef92790942004c820809d034645e4459843d011601042be80a318ae3c8c37a805100c20cb41fc84e480a3192c233923c8083004c010864b0dae0f7c04e88b301361b4402080508147008432586d10dae0f7c009809d1166026c028c05101a90106010864b0da219f400986d707be02740d18fc722f222cc93c801322ea3c8c62b867d0cee003c37e853b00a2115c1fc829b067e01040918e2e813b4104010864b24f2026c04e801306461284791843f043a1b5c1ef811d0146047c6ee40a3a082008432592790dae0f7c04d801306460874791809d023a028c08fc57b20420a82051d0410042192c93c86d707be026c0098323043a3c8c8ba869f013a047408280a3027a05b423480c917a62c441c78799030e0e04690411d894210fc2be8e071bba))) (q (q (ReplayFast.packedGroup 6 0x3c8c06a8171014e488408b8770814f002405c80bd1e4e029a05ec67d0d261a14280841d23020fda05cc0b9017a07bc6d381cd1a1902f66b481cd19d902e67828d551e0637f46cd84c91c71029e3728456812b00c4093821d09c6049c0558073006200e404b80d502e200247a682ca806300c401c812700e602ac04b855f0012016458f8169021202d2018c039024e01cc2af80ab0012025c018816302d21f2a018c0a7007202ac09380730062025c4598009012a17ac3e581e50172020c04b8e8d1a4e0394302812d058239ec0df827b07f20fdc17a836306521cdc12c40b980e602ac04b8039024e002404a87cb0106039a04ac073024e00c406f9011012a02e41fc83f706fa494205cc0ab007201cc04a8127034620d42b4855f02d502be0218834814f049c01c907907f100c605580970072049c03980091e8e0424018409982d6039a039c0af00e6026401c8055014d02be01c80dd014f01cc05780ab024e0024336885702b63d1c0b48118813f05c406a407380e6049c06e821c80e7049c10e809f014e136c1b980af0156049c03940a7824e02bc05590db00e700e40568072813f049c10e8127014e027c05040a7801202f407440a189d6019204fc12723323dec05c40998d9202ac093800900b600e404b827502d2032c0f380ab024e002406287591e8e05a413a4075868248ea011c1f300e900260118008811b0264060405b83b6034a02cd2131d3d01060538040808b011c7f6403b80260172012c169018a009413a4035897a002a012c921079205a4012866d011e04240d090131da242ec077402592420094047878b0ad2254401d8109033e21b415a8129011613fc7ae4025924205740128169079242ec02a808d006a01f42918058804b24841e48f4702d21cec0478109033e009468381c91a22254401d8d0f01060452012c1691e8e1cec0978024805f020c3874025838a3d1c0b4873b03a238ac4a88e290076023c08481a10ad200bc0cf805b10da174415b809f023e0ad40c884c5008a389c3bd8e25097a119410f824d025202843be80250dbd04563878a2c804b05a439d83c9022a0b2401282810282071468541159d26071468482891a15009604781a1033e3f040419109052e125c012830d022a092a093c0130155045e08b8f64823b05fc06a406f8b4e01ba011c11d004504860588050823b02c427180b8823307a40ee885c8193032471e4115835e080438740e9826203a2081c88b1ca207b46c840ab80ba014c27180b1015503d6021856e81e73a7c0ed8d992542077c78f8e6481e3116c1d880b2819b0334278845c81b7194c32082ab04f20a9a066c0cd03b2390a066c1d90a523c4200bc1ef002d000e0ed800280b30f3c02c401f87ee06d41fd40038006007a060c003103102fe0018b5a8173000c50740b7800616ea057c003032d02ae001820c814b000c576409f800604fa04cc0031461025e0018230811b000c452407980060d3a036c003119501ae0018ca280d3000c91540678006161a032c0031329017600189b480b3000c58c40558006162a024c0031589011e00183e88087000c2c8403f8006163201cc00307c900ce01980391e16143c70040398a22143470240338df63c32018c059033d00a6001858e804b31bc459402380062892010c55f0061005600180c08023000c5d5400f80062e2a006c00d0115000e010801300060042005c0550525000e014800b001e022c34e872b09da00547e981a50d4a000c38b83b50d7611d416d40158016022c276872b0c7a003c04f8fd2801f125c0c980390d9e0054007865104ed005600a819300721b340058033043a1b1c79290d50d0a06ac01180370011008e01c8033092e011c0c9803921aa005402490d30a4e330401986c71e4a1b3434281ab00461b3c005821d0b06009403283df007e01a402180b7181e036c55a404980661b1c0c980390d9e002c24b82b100ce01241fc806500b901a6019800b001101260c980390d9e160c24b924301720122033c19321aa42ec00580390562005401986c71e4a1b3434281ab043a160c01b811507ce000405c4047808e0f8202ec65100f1012624b806c808f490c1fc403381e2009624b863d0d8e194403c80290016009410e84dd001e084c0c082b90152019403390a904ee0ef4283872b0d8e01e47a786d323ae08ac33b8517083e115422883970fc203ca007c4970c7a1b1c32880790052095c01980150d3a1cac35383e1001e05ca019c03300731cac00a4033892e18f491e802900160fdc12b86c70ca201e410e83e103aa080c16a80010256026410b8567000a09a41cb402b8026014a014c0130043002c02940158016022a008c00b09160caa005c00b012e05142cb811880170374008800b09c600542d3853309e2315c37e86c101e9005690b85330cfa19dc275800b00520084161911307c211ac00a40218b5200a42a6806909e2138c275863d00160044363818900d60084086865307ee0a4c130402183460fe47db80a500ba00844f4402989c6002c00880f4802b49ec4d1400b80221f2431e84e30b0248f42e88047002a188c09390a9208e44dc2998039005216a40058aaf0056024c08a402ba226008441d821f0b32040a005c49d0c5e19fc005854d00d2099430c8f8b0296097c01540298f92138c2c085d109e613c489b86330b4e) (ReplayFast.packedGroup 6 0x410e8c5700be418a002c0230052157c000800f002a002c0458029001e0ec4046800107f6005c1dd80090016006400281830f9623c478f86c300e217e445b8cc32246097401040198052003c1d8808d002e0024000903b0f95005e0058029001e0ec48098001003e157c0b480af0052020c1d8812f01cd003e01490a9001e002c004808b0052157c0008019076e011c0838037002e23c4087903b013a1b0c31181288033002c004808b0052157c000801900064164016902b002e1a1c33f802900023b3c78f40198052157c0048001011a02d404481691eae01c4079400f8016002404580290abe003c00b816921523ad2007c029000205bc478903b1f5a0a8c019805680170574014800b12a206b2005c0290002008c365800f002613ac00d80b100123eb400580191d5644fc00ac00307f5002e00986cb02d20062000c029004e00740118fed0d96002c0468013000208740048015008621b426e84b109de13a402c806323d202a404c4015802a009c0118029001602340098001043a00240128835227e2ab490187cb155e06da013c00b008d0076000808a802b42a40144001800e002c02380290026448c00a8c5700021a9c00e83411fda0474080809f070a09c403f86a7070a178407e401582ba00a4009802b002a138c8154015802600a400e800b001200bc00a80272222330a017cf47002b004c014801d0016451c00c400180260054000402781e2005a012c0130012009400c8897002e028c1d8803a804b002c5568018802b0374013802f07d6002c0098009002a451c4368072802b009c01783eb0a2a002c66283b10026002405684e3002a0092017c01300120374017809f09c613ac7a68010805f004c005800909c6451c2e88eb51e8e005a015c00b008a009a012c08d0185002e007802b004a004c00e86f3005e315c7918007009644cc4298061013e002a017c013005200ac00e82af004a1bcc003802f216605740048073112e00ec051402b80460abc01290b3002600a4379821d001200bc05b804900ae04941128dc2804b0094007402980260002012c029004a067400980250052008c15782451fa500a601480250026000400e83b1010a04043964029804a1a9c00980270002001c1d881ad155e033c396402780260072012c023002602c410e80010be20ec402b8049024a048c6e2401d804a0002002c0050d96003400e8083005600248e083fb065a442c02987cb00e60084087863f02350086004804300e500760068c6f205a416488a91711eba00a400491091e3e4a82002c6cb001a0ee41de801d0012022c01388f12542023c07691092046001424a814d065e3b3200ec1990d0e19fc045802701f6007403d807700790076111819c801b008401180310682096c0068021004600c41a082b30692007400482cb000e428a00ec023004200c43438c6f201e03dc10a8029052e4454027801d046a003a018c02318de403c81690590bb60a9488a802980260102013c0870115009600381a28043003c0fa821d01ee0884010804d054900860fa821d000e448c8a2817f01ee439c110800b865a03f43a086b507f5001e06e8127226e002c27180090002315c7918f4d201e03e42d384eb0c521bf404d813708ae003c00d80fd00fe001c06680c90cce15ac317806d2416023417d80268023032402e80bf0afa0042005c00b053a003a005c1270016138c2e880008017002c0938009002e002c06e83dd08b613ac3148021016600a2010c06d08b5002e0938001155e06b2001c6410556036c196810d00164944114800e8003002400181eb03da00940108023001e02c4090807d00b6011c0008093023a027c08090d3006e15b42b98d61037206cc673402980360172001c003005200840048031006a006c01c4035804a03840104031804a315c79186fd004a315c01490630006002405280308007008406e8035004a03ac43b821902fe0204004853909a2000a01ac02501d621dc0284029804a3c8c62b86fd001200a40078021006a00e606e80e8806b006c010402980460d048498025005203ac85680d101220f1409580468063384c6be40298d96008a012c0090042009427586c900ca00a44474025804206b40108009004a00c408180351ef6028201ac009004a116c0108031020605d400d855c806303740104025804a42ec0d68020804b008401280dd02d20c8c2d4854b00b90096011816920260254012800b0c2a00c41e2810b008d00c60118095004a00241a08111075a03141fd83090e1e0232012c03100ea0f1a010c03500423d1c01c80bb004a01ac0b48055020a014a01cc02500aa0874004802500d6040a010c02523d20094004889509ba00fc0338020806b0094004821d00aa01ac437402580d215cc2848501004a05442b986850cfa3b3c0074025843a002422d8035043a002422d86c9015600e40124069843a01a4147800880d301e4011849d00d2125c84980d9012d01a60348156812f124400484a50886116c034815100f3044c03c403581c61b2480980f5006a15ba04ac2b501fd005e00b8d7503ce388a039c0191e8e03c201dc1cf07b900be1d886cb02d200ba007c03b00122b9c2ce800e806f190406b4031806e081c0044023824e00c410e8095024e0fe4039803101ba008c055811d012a403c080812722f2068c2af8039012e)) (q (ReplayFast.packedGroup 2 0xa400781f5000e0872004c029001e07d40118009043a00341dd80010306002c62b83b1056644cc13980c7014a17e489040118052003c0fa821d09c63d32006c0230052003c0fa800107f60ec4006832d0119003e000802905660b6406e84eb09c63d34007801300220022007c01300360324004400b80de) (ReplayFast.packedGroup 1 0x2ac00080130009000600380230052003c0fa800107f61b2c0014007811a001c0088008800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27290 : (runProg 6 (evenMask 217) (s27290,get4 s27290 0) p27290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  intro h32 h47 h63 h64 h78 h90 h96 h104 h106 h111 h120 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u59 := (R u64 (R u63 (R u47 Z3217 47) 63) 64)
  have u55 := (R u64 (R u63 (R u47 Z3219 47) 63) 64)
  have u31 := (R u64 (R u63 (R u47 Z3221 47) 63) 64)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have good : Claims4 f s27290 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4008 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z745,(R Z5013 u106 106),Z745,Z745⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6014,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u120 Z2705 120),(R Z7137 u31 31),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4258 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z980 4),(R Z5283 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z6358,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2935 121),Z7411,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4598,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1157,Z5537,Z1157,Z1157⟩,⟨(R u121 Z2121 121),Z6743,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3385,Z7749,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z592 68),(R Z4850 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1389,(R (R Z5735 u48 48) u60 60),Z1389,Z1389⟩,⟨Z2377,(R Z6923 u31 31),Z2377,Z2377⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4050,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z809 u96 96),(R (R Z5040 u48 48) u62 62),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1712,Z6122,Z1712,Z1712⟩,⟨(R u117 Z2743 117),Z7192,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z243,(R Z4362 u62 62),Z243,Z243⟩,⟨(R u68 Z1016 68),(R Z5365 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6456,Z1924,Z1924⟩,⟨(R u121 Z2977 121),Z7448,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z453,(R (R Z4662 u48 48) u60 60),Z453,Z453⟩,⟨Z1181,(R Z5563 u60 60),Z1181,Z1181⟩,⟨(R u47 Z2194 47),Z6775,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3456⟩,⟨⟨(R Z647 u78 78),(R Z4877 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1447,(R (R Z5768 u48 48) u106 106),Z1447,Z1447⟩,⟨(R u104 Z2491 104),Z7037,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4094 u48 48),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z887,(R Z5141 u48 48),Z887,Z887⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7274,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z301,Z4478,Z301,Z301⟩,⟨Z1088,(R (R Z5398 u48 48) u90 90),Z1088,Z1088⟩,⟨(R u104 Z1966 104),Z6520,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3102,(R Z7513 u31 31),Z3102,Z3102⟩⟩,⟨⟨Z525,(R (R Z4748 u60 60) u78 78),Z525,Z525⟩,⟨(R u121 Z1274 121),(R (R Z5665 u48 48) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2241 u111 111),Z6819,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3531⟩,⟨⟨Z664,(R Z4914 u48 48),Z664,Z664⟩,⟨Z1496,(R Z5805 u62 62),Z1496,Z1496⟩,⟨Z2582,Z7071,Z2582,Z2582⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4162 u48 48),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z948,(R (R Z5175 u48 48) u60 60),Z948,Z948⟩,⟨Z1818,Z6302,Z1818,Z1818⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z7344 u31 31),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4542 u60 60),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1118,(R Z5481 u48 48),Z1118,Z1118⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6634,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3333,(R Z7656 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4796 u60 60) u78 78) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1314,(R (R Z5710 u48 48) u106 106),Z1314,Z1314⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,Z3577⟩,⟨⟨(R u47 Z709 47),(R Z4977 u62 62),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5854 u60 60),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2649,Z7099,Z2649,Z2649⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4016 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z755 u111 111),(R (R Z5019 u62 62) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6056,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u120 Z2710 120),Z7148,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4274 u90 90) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z987 4),(R (R Z5296 u48 48) u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1881 53),Z6374,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 Z2939 121),Z7421,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4616 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1163,(R Z5543 u106 106),Z1163,Z1163⟩,⟨(R u121 Z2128 121),Z6752,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,(R Z7771 u31 31),Z3415,Z3415⟩⟩,⟨⟨Z603,(R (R Z4857 u62 62) u78 78),Z603,Z603⟩,⟨Z1393,(R Z5745 u62 62),Z1393,Z1393⟩,⟨(R (R Z2396 u78 78) u106 106),Z6934,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4066,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5067,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z6134 u31 31),Z1723,Z1723⟩,⟨(R u117 Z2748 117),Z7197,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,Z4386,Z251,Z251⟩,⟨(R u53 Z1038 53),(R (R Z5373 u90 90) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u40 40),Z6464,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z3039 121),(R Z7456 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z462,(R (R Z4668 u48 48) u62 62),Z462,Z462⟩,⟨(R Z1205 u56 56),(R (R Z5569 u48 48) u60 60),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u47 Z2207 47),(R Z6784 u31 31),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3471⟩,⟨⟨Z651,(R (R Z4884 u48 48) u78 78),Z651,Z651⟩,⟨(R Z1472 u61 61),(R (R Z5776 u60 60) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7046,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4110 u60 60),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z903,(R Z5148 u106 106),Z903,Z903⟩,⟨Z1789,Z6246,Z1789,Z1789⟩,⟨(R u117 Z2787 117),Z7297,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z315,Z4490,Z315,Z315⟩,⟨Z1101,(R (R (R Z5415 u60 60) u62 62) u90 90),Z1101,Z1101⟩,⟨(R u47 Z1995 47),Z6538,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7531 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z532,(R (R Z4761 u48 48) u78 78),Z532,Z532⟩,⟨(R u121 Z1280 121),(R (R Z5670 u62 62) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2273,Z6827,Z2273,Z2273⟩,Z3543⟩,⟨⟨Z668,(R Z4941 u90 90),Z668,Z668⟩,⟨Z1500,(R Z5817 u48 48),Z1500,Z1500⟩,⟨Z2602,Z7077,Z2602,Z2602⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4178 u60 60),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z956,(R Z5181 u62 62),Z956,Z956⟩,⟨(R u4 Z1833 4),Z6310,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u120 Z2907 120) u128 128),Z7358,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4558 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1122,(R (R Z5492 u48 48) u62 62),Z1122,Z1122⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6716,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3351,Z7693,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4810 u60 60) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1364 u31 31) u59 59),Z5717,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z2330,Z6891,Z2330,Z2330⟩,Z3593⟩,⟨⟨Z716,Z4994,Z716,Z716⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5958,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2661,Z7110,Z2661,Z2661⟩,(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4024 u48 48) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z761 32),(R Z5029 u48 48),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u1 Z1663 1),Z6088,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),Z7173,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4288 u48 48) u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1002 68),(R Z5329 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z6406,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2943 121),Z7430,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4628,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1169,(R (R Z5548 u60 60) u106 106),Z1169,Z1169⟩,⟨Z2151,Z6760,Z2151,Z2151⟩,⟨Z3424,Z7823,Z3424,Z3424⟩⟩,⟨⟨Z637,(R (R Z4862 u78 78) u106 106),Z637,Z637⟩,⟨Z1429,(R Z5755 u106 106),Z1429,Z1429⟩,⟨(R (R Z2400 u78 78) u106 106),Z6942,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4078,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z854 65),(R (R Z5086 u62 62) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,Z6154,Z1734,Z1734⟩,⟨(R u117 Z2752 117),Z7243,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4396 u48 48),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1059 117),(R (R (R Z5379 u60 60) u90 90) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z1952 104),Z6480,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3087,Z7479,Z3087,Z3087⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4702 u62 62),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u120 Z1218 120),(R Z5579 u62 62),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2224,Z6791,Z2224,Z2224⟩,Z3493⟩,⟨⟨Z656,(R (R Z4891 u60 60) u78 78),Z656,Z656⟩,⟨Z1476,Z5791,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7057,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4126 u90 90),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z915 u90 90),Z5157,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1803,Z6256,Z1803,Z1803⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7303,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z328,(R Z4514 u106 106),Z328,Z328⟩,⟨Z1107,(R Z5457 u48 48),Z1107,Z1107⟩,⟨(R u104 Z2010 104),Z6564,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3205 u128 128),(R Z7579 u31 31),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z541,(R Z4776 u78 78),Z541,Z541⟩,⟨Z1299,(R Z5678 u62 62),Z1299,Z1299⟩,⟨Z2278,(R Z6839 u31 31),Z2278,Z2278⟩,Z3563⟩,⟨⟨Z672,(R Z4946 u90 90),Z672,Z672⟩,⟨Z1505,(R Z5825 u60 60),Z1505,Z1505⟩,⟨Z2608,Z7084,Z2608,Z2608⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4210,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z966,Z5260,Z966,Z966⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6318,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u57 Z2927 57),Z7388,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4571 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1127,Z5523,Z1127,Z1127⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6732,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3357,Z7707,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4823 u60 60) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1373,(R Z5722 u60 60),Z1373,Z1373⟩,⟨Z2346,Z6904,Z2346,Z2346⟩,Z3613⟩,⟨⟨Z732,(R Z5002 u106 106),Z732,Z732⟩,⟨Z1596,Z5974,Z1596,Z1596⟩,⟨Z2670,Z7120,Z2670,Z2670⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4038 u60 60) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z5034 u62 62),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1694 65),Z6110,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2739 117),Z7180,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z225,(R (R Z4308 u62 62) u90 90),Z225,Z225⟩,⟨(R u68 Z1010 68),(R (R Z5338 u62 62) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z6430,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2955 57),Z7439,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R Z4644 u62 62),Z436,Z436⟩,⟨Z1177,(R Z5557 u62 62),Z1177,Z1177⟩,⟨Z2159,Z6769,Z2159,Z2159⟩,Z3430⟩,⟨⟨Z641,(R (R Z4869 u48 48) u78 78),Z641,Z641⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5762 u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z6992 u31 31),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4086,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z877,Z5132,Z877,Z877⟩,⟨Z1761,Z6202,Z1761,Z1761⟩,⟨(R u53 Z2763 53),Z7253,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4414 u62 62),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1067 117),(R (R Z5388 u62 62) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1962 104),(R Z6500 u31 31),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3098,Z7499,Z3098,Z3098⟩⟩,⟨⟨Z515,(R Z4740 u78 78),Z515,Z515⟩,⟨Z1235,(R Z5656 u48 48),Z1235,Z1235⟩,⟨(R Z2237 u111 111),Z6798,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3505⟩,⟨⟨Z660,Z4907,Z660,Z660⟩,⟨Z1485,(R Z5797 u48 48),Z1485,Z1485⟩,⟨Z2560,Z7063,Z2560,Z2560⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4150 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z938,(R Z5165 u48 48),Z938,Z938⟩,⟨Z1814,Z6278,Z1814,Z1814⟩,⟨(R u117 Z2848 117),Z7333,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z333,Z4524,Z333,Z333⟩,⟨Z1114,(R (R Z5470 u60 60) u106 106),Z1114,Z1114⟩,⟨(R Z2029 u111 111),Z6602,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3209,Z7639,Z3209,Z3209⟩⟩,⟨⟨Z546,(R (R (R Z4789 u78 78) u90 90) u106 106),Z546,Z546⟩,⟨Z1308,(R (R Z5691 u48 48) u62 62),Z1308,Z1308⟩,⟨(R Z2290 u106 106),(R Z6852 u31 31),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3570⟩,⟨⟨Z678,Z4968,Z678,Z678⟩,⟨(R u32 Z1512 32),(R (R Z5841 u48 48) u62 62),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R Z2634 u55 55) u59 59),Z7088,(R (R Z2634 u55 55) u59 59),(R (R Z2634 u55 55) u59 59)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4228 u48 48),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z970,(R (R Z5270 u48 48) u106 106),Z970,Z970⟩,⟨(R u68 Z1859 68),Z6332,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2931 121),Z7400,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4592,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1135,Z5533,Z1135,Z1135⟩,⟨(R u57 Z2086 57),Z6737,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,Z7728,Z3376,Z3376⟩⟩,⟨⟨(R u68 Z586 68),(R Z4841 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1379,(R Z5729 u60 60),Z1379,Z1379⟩,⟨Z2355,Z6913,Z2355,Z2355⟩,Z3620⟩,⟨⟨Z737,Z5006,Z737,Z737⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5994 u31 31),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u120 Z2697 120),Z7129,(R u120 Z2697 120),(R u120 Z2697 120)⟩,(R Z3994 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4010 u78 78) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z748,(R (R Z5014 u48 48) u106 106),Z748,Z748⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6022,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2706,(R Z7140 u31 31),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z180 1),(R Z4266 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z982 4),(R Z5285 u48 48),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z6362,Z1871,Z1871⟩,⟨(R u121 Z2936 121),Z7412,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4602,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1158,(R Z5539 u60 60),Z1158,Z1158⟩,⟨(R u121 Z2123 121),Z6744,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,Z7750,Z3386,Z3386⟩⟩,⟨⟨Z595,(R Z4851 u78 78),Z595,Z595⟩,⟨Z1390,(R (R Z5736 u48 48) u62 62),Z1390,Z1390⟩,⟨Z2382,Z6924,Z2382,Z2382⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4052,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z5044 u60 60),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1713,Z6124,Z1713,Z1713⟩,⟨(R u117 Z2744 117),(R Z7193 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z248,Z4380,Z248,Z248⟩,⟨Z1023,(R (R Z5366 u48 48) u90 90),Z1023,Z1023⟩,⟨Z1942,(R Z6458 u31 31),Z1942,Z1942⟩,⟨(R u121 Z3027 121),Z7449,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z456,(R (R Z4663 u48 48) u60 60),Z456,Z456⟩,⟨Z1182,(R Z5564 u62 62),Z1182,Z1182⟩,⟨(R u47 Z2196 47),Z6781,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3458⟩,⟨⟨(R Z648 u78 78),(R (R Z4880 u60 60) u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5769 u48 48) u106 106),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2493,Z7038,Z2493,Z2493⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4096 u48 48),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z890,Z5142,Z890,Z890⟩,⟨Z1770,Z6234,Z1770,Z1770⟩,⟨(R u117 Z2784 117),Z7283,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z302,Z4482,Z302,Z302⟩,⟨Z1093,(R (R (R Z5400 u48 48) u60 60) u90 90),Z1093,Z1093⟩,⟨Z1975,Z6526,Z1975,Z1975⟩,⟨(R Z3103 u128 128),Z7514,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z526,(R (R Z4749 u62 62) u78 78),Z526,Z526⟩,⟨(R u121 Z1276 121),(R Z5666 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z6820 u31 31),Z2242,Z2242⟩,Z3536⟩,⟨⟨Z665,Z4915,Z665,Z665⟩,⟨Z1497,(R Z5808 u60 60),Z1497,Z1497⟩,⟨Z2585,Z7072,Z2585,Z2585⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4166,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z950,(R (R Z5176 u48 48) u62 62),Z950,Z950⟩,⟨(R u4 Z1822 4),Z6304,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2898 120),Z7349,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4546 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1119,(R Z5485 u60 60),Z1119,Z1119⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6674,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3337,Z7663,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4797 u62 62) u78 78) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1341,(R Z5711 u106 106),Z1341,Z1341⟩,⟨(R u47 Z2299 47),Z6885,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3579⟩,⟨⟨Z710,Z4991,Z710,Z710⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5855 u62 62),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2658,Z7107,Z2658,Z2658⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4018 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z756 u111 111),Z5021,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6070,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2716,Z7154,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z207 65),(R Z4278 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z989 4),(R (R Z5310 u60 60) u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6382,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2940 121),Z7423,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4622 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1164,(R (R Z5544 u48 48) u106 106),Z1164,Z1164⟩,⟨(R Z2131 u106 106),Z6753,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3417,(R Z7772 u31 31),Z3417,Z3417⟩⟩,⟨⟨Z609,(R (R Z4859 u78 78) u106 106),Z609,Z609⟩,⟨Z1394,(R (R Z5750 u60 60) u62 62),Z1394,Z1394⟩,⟨(R (R Z2397 u78 78) u106 106),Z6936,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4068,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R Z5078 u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z6138,Z1724,Z1724⟩,⟨(R u117 Z2749 117),Z7198,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z254,Z4388,Z254,Z254⟩,⟨(R u117 Z1053 117),(R (R (R Z5375 u48 48) u90 90) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,Z6474,Z1949,Z1949⟩,⟨(R u121 Z3040 121),(R Z7457 u31 31),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z464,(R Z4682 u60 60),Z464,Z464⟩,⟨Z1211,(R (R Z5570 u48 48) u62 62),Z1211,Z1211⟩,⟨Z2217,Z6785,Z2217,Z2217⟩,Z3488⟩,⟨⟨Z653,(R (R (R Z4886 u48 48) u60 60) u78 78),Z653,Z653⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z5786 u60 60) u62 62) u106 106),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2507,Z7049,Z2507,Z2507⟩,Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4114 u62 62),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z911 u90 90),(R (R Z5150 u48 48) u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1790,Z6248,Z1790,Z1790⟩,⟨(R u117 Z2788 117),(R Z7298 u31 31),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z322,Z4494,Z322,Z322⟩,⟨Z1103,(R Z5424 u48 48),Z1103,Z1103⟩,⟨(R u104 Z2004 104),Z6544,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7539,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z535,(R Z4762 u78 78),Z535,Z535⟩,⟨(R Z1282 u90 90),Z5672,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2274,Z6829,Z2274,Z2274⟩,Z3546⟩,⟨⟨Z669,(R (R Z4942 u90 90) u106 106),Z669,Z669⟩,⟨(R u32 Z1501 32),(R Z5818 u48 48),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2605,Z7078,Z2605,Z2605⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4182 u62 62),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z958,(R (R Z5201 u48 48) u90 90),Z958,Z958⟩,⟨(R u4 Z1834 4),Z6312,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2916 57),(R Z7366 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4562 u48 48) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1124,(R Z5500 u60 60),Z1124,Z1124⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6719,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3352,(R Z7697 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4816 u78 78) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1368,(R Z5718 u48 48),Z1368,Z1368⟩,⟨(R Z2342 u111 111),Z6897,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3594⟩,⟨⟨(R u47 Z718 47),(R Z4995 u48 48),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1590,Z5962,Z1590,Z1590⟩,⟨Z2665,Z7114,Z2665,Z2665⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4026 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z780 u48 48),Z5030,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u1 Z1668 1),Z6094,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R u53 Z2736 53) u55 55) u61 61),Z7177,(R (R (R u53 Z2736 53) u55 55) u61 61),(R (R (R u53 Z2736 53) u55 55) u61 61)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4290 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1004 68),(R Z5331 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6412,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2944 121),Z7432,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4630,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1172,Z5551,Z1172,Z1172⟩,⟨Z2154,Z6764,Z2154,Z2154⟩,Z3425⟩,⟨⟨Z638,(R (R (R Z4865 u60 60) u78 78) u106 106),Z638,Z638⟩,⟨Z1430,(R (R Z5758 u60 60) u106 106),Z1430,Z1430⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6964,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4080,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z859,Z5096,Z859,Z859⟩,⟨Z1736,Z6162,Z1736,Z1736⟩,⟨Z2753,(R Z7248 u31 31),Z2753,Z2753⟩⟩,⟨⟨(R Z276 u78 78),Z4398,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1062 117),(R Z5382 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z1954 104),Z6493,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3092,Z7484,Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4704 u62 62),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u120 Z1221 120),(R Z5653 u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2225,Z6794,Z2225,Z2225⟩,Z3495⟩,⟨⟨Z657,(R (R Z4892 u62 62) u78 78),Z657,Z657⟩,⟨Z1478,(R Z5793 u60 60),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7058,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4128 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z916 u90 90),(R Z5158 u48 48),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1805,(R Z6258 u31 31),Z1805,Z1805⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7316,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z329,Z4518,Z329,Z329⟩,⟨Z1108,(R Z5461 u60 60),Z1108,Z1108⟩,⟨(R u104 Z2013 104),(R Z6570 u31 31),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3206 u128 128),(R Z7601 u31 31),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z543,(R (R Z4777 u48 48) u78 78),Z543,Z543⟩,⟨Z1300,(R Z5684 u60 60),Z1300,Z1300⟩,⟨Z2285,Z6843,Z2285,Z2285⟩,Z3566⟩,⟨⟨Z675,(R (R Z4949 u60 60) u90 90),Z675,Z675⟩,⟨Z1506,(R Z5826 u62 62),Z1506,Z1506⟩,⟨Z2611,Z7085,Z2611,Z2611⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4214 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z967,(R Z5261 u48 48),Z967,Z967⟩,⟨(R u68 Z1853 68),Z6320,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2928 57),Z7393,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4578 u60 60) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1128,Z5524,Z1128,Z1128⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6733,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3372,Z7708,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4824 u62 62) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1374,(R Z5723 u62 62),Z1374,Z1374⟩,⟨(R Z2347 u111 111),Z6907,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3615⟩,⟨⟨Z733,Z5003,Z733,Z733⟩,⟨(R Z1600 u96 96),Z5978,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7123,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,(R (R Z3986 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4040 u60 60) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z806 u78 78),(R Z5036 u48 48),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1698 65),Z6112,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2740 117),Z7181,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,(R Z4330 u106 106),Z228,Z228⟩,⟨(R u68 Z1012 68),(R (R Z5356 u48 48) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z6442,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2956 57),Z7440,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z440,(R Z4650 u48 48),Z440,Z440⟩,⟨Z1178,(R Z5559 u48 48),Z1178,Z1178⟩,⟨Z2161,(R Z6770 u31 31),Z2161,Z2161⟩,Z3445⟩,⟨⟨Z644,(R Z4870 u78 78),Z644,Z644⟩,⟨(R Z1444 u90 90),(R Z5763 u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u63 (R u47 Z2420 47) 63),Z6997,(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4088,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,(R Z5138 u106 106),Z879,Z879⟩,⟨(R Z1762 u106 106),Z6206,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7257 u31 31),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z281,(R Z4416 u62 62),Z281,Z281⟩,⟨(R u117 Z1069 117),(R (R Z5390 u48 48) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z1963 104),Z6502,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3099 u128 128),Z7501,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z517,(R Z4742 u78 78),Z517,Z517⟩,⟨(R u57 Z1239 57),(R Z5660 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u111 111),Z6802,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3527⟩,⟨⟨Z661,Z4910,Z661,Z661⟩,⟨Z1487,(R (R Z5799 u48 48) u60 60),Z1487,Z1487⟩,⟨Z2573,Z7064,Z2573,Z2573⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4151 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z940,Z5166,Z940,Z940⟩,⟨Z1815,Z6280,Z1815,Z1815⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z7334 u31 31),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z334,(R Z4526 u48 48),Z334,Z334⟩,⟨Z1115,(R Z5474 u48 48),Z1115,Z1115⟩,⟨(R u104 Z2058 104),Z6610,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3317,Z7641,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4790 u78 78) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1310,(R (R Z5705 u60 60) u62 62),Z1310,Z1310⟩,⟨(R Z2291 u106 106),Z6859,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3572⟩,⟨⟨Z705,(R Z4969 u106 106),Z705,Z705⟩,⟨(R u32 Z1514 32),(R (R Z5844 u48 48) u60 60),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R Z2635 u55 55) u59 59),Z7090,(R (R Z2635 u55 55) u59 59),(R (R Z2635 u55 55) u59 59)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4230,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z973 4),Z5277,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z6334,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2932 121),Z7401,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4593 u48 48),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R (R Z1151 u31 31) u55 55),Z5534,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u57 Z2089 57),Z6738,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,(R Z7737 u31 31),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4842 u48 48) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1381,(R Z5730 u62 62),Z1381,Z1381⟩,⟨Z2357,Z6917,Z2357,Z2357⟩,Z3633⟩,⟨⟨Z739,(R Z5009 u60 60),Z739,Z739⟩,⟨(R (R Z1604 u96 96) u127 127),Z5998,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u120 Z2699 120),Z7132,(R u120 Z2699 120),(R u120 Z2699 120)⟩,(R Z4002 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4011 u78 78) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z753 u111 111),(R Z5015 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6042,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2707,(R Z7141 u31 31),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z186 1),(R Z4270 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z984 4),(R Z5292 u48 48),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),(R Z6366 u31 31),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2937 121),Z7413,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4612 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1160,(R Z5540 u62 62),Z1160,Z1160⟩,⟨(R u121 Z2125 121),Z6748,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3390,Z7759,Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R Z4852 u48 48) u78 78),Z599,Z599⟩,⟨Z1391,(R Z5740 u60 60),Z1391,Z1391⟩,⟨Z2388,Z6928,Z2388,Z2388⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R Z5054 u60 60) u62 62),Z811,Z811⟩,⟨Z1715,Z6129,Z1715,Z1715⟩,⟨(R u117 Z2745 117),Z7194,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z249,(R Z4382 u106 106),Z249,Z249⟩,⟨(R u53 Z1027 53),(R (R Z5370 u60 60) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u40 40),(R Z6460 u31 31),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z3028 121),(R Z7453 u31 31),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z459,(R (R Z4664 u48 48) u60 60),Z459,Z459⟩,⟨(R u32 Z1184 32),(R Z5566 u48 48),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2198,Z6782,Z2198,Z2198⟩,Z3469⟩,⟨⟨(R Z649 u78 78),(R (R Z4881 u62 62) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z5771 u48 48) u60 60) u106 106),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u104 Z2495 104),Z7042,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4098,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z891,(R Z5145 u60 60),Z891,Z891⟩,⟨Z1782,Z6236,Z1782,Z1782⟩,⟨(R u117 Z2785 117),Z7295,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z303,(R Z4486 u48 48),Z303,Z303⟩,⟨Z1098,(R (R (R Z5401 u48 48) u62 62) u90 90),Z1098,Z1098⟩,⟨Z1977,(R Z6534 u31 31),Z1977,Z1977⟩,⟨(R Z3104 u128 128),Z7520,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z529,(R Z4754 u78 78),Z529,Z529⟩,⟨(R u121 Z1277 121),(R Z5667 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6821,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3538⟩,⟨⟨Z666,Z4929,Z666,Z666⟩,⟨Z1498,(R Z5809 u62 62),Z1498,Z1498⟩,⟨Z2600,(R Z7073 u31 31),Z2600,Z2600⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4168,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z952,Z5178,Z952,Z952⟩,⟨(R u4 Z1827 4),Z6306,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R Z7353 u31 31),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4548 u62 62),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1120,(R Z5488 u48 48),Z1120,Z1120⟩,⟨(R u104 Z2065 104),Z6682,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3339,Z7678,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z560 4),(R Z4805 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1349,(R (R Z5714 u60 60) u106 106),Z1349,Z1349⟩,⟨(R Z2320 u61 61),Z6886,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3589⟩,⟨⟨(R u47 Z712 47),(R Z4992 u106 106),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5860 u60 60) u62 62),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2659,Z7108,Z2659,Z2659⟩,(R Z3967 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4020 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z757 u111 111),(R Z5022 u48 48),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6072,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u53 Z2724 53),Z7163,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4282 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z990 4),(R (R Z5320 u48 48) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),Z6386,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2941 121),Z7424,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4624 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1165,(R Z5545 u106 106),Z1165,Z1165⟩,⟨Z2147,Z6754,Z2147,Z2147⟩,⟨Z3418,(R Z7787 u31 31),Z3418,Z3418⟩⟩,⟨⟨Z615,(R (R Z4860 u78 78) u106 106),Z615,Z615⟩,⟨(R u32 Z1395 32),(R Z5753 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2398 u78 78),(R Z6937 u31 31),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3712⟩⟩,⟨⟨⟨Z35,Z4074,Z35,Z35⟩,⟨(R u65 Z845 65),(R (R Z5081 u48 48) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z6142,Z1726,Z1726⟩,⟨(R u117 Z2750 117),Z7238,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z264,Z4390,Z264,Z264⟩,⟨(R u117 Z1056 117),(R (R Z5376 u90 90) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1950 u40 40),Z6476,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z3041 121),(R Z7459 u31 31),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z466,(R Z4686 u62 62),Z466,Z466⟩,⟨(R u120 Z1212 120),(R Z5574 u60 60),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2219,Z6788,Z2219,Z2219⟩,Z3489⟩,⟨⟨Z654,(R (R (R Z4887 u48 48) u62 62) u78 78),Z654,Z654⟩,⟨Z1474,(R Z5789 u48 48),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7053,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4116 u62 62),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z913,(R Z5151 u106 106),Z913,Z913⟩,⟨Z1796,Z6252,Z1796,Z1796⟩,⟨(R u117 Z2789 117),Z7299,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z323,(R Z4502 u60 60),Z323,Z323⟩,⟨Z1104,(R Z5447 u48 48),Z1104,Z1104⟩,⟨(R u104 Z2007 104),Z6554,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3203,Z7544,Z3203,Z3203⟩⟩,⟨⟨Z538,(R (R Z4766 u62 62) u78 78),Z538,Z538⟩,⟨Z1290,(R Z5673 u48 48),Z1290,Z1290⟩,⟨Z2275,(R Z6830 u31 31),Z2275,Z2275⟩,Z3547⟩,⟨⟨Z670,(R Z4944 u90 90),Z670,Z670⟩,⟨(R u32 Z1502 32),(R (R Z5820 u48 48) u60 60),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2606,Z7080,Z2606,Z2606⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4190 u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z961,(R Z5215 u48 48),Z961,Z961⟩,⟨(R u4 Z1838 4),(R Z6314 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2917 57),Z7373,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4564 u48 48) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1125,(R (R Z5506 u60 60) u62 62),Z1125,Z1125⟩,⟨(R u104 Z2071 104),Z6721,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3353,(R Z7700 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z566 4),(R Z4818 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1370,Z5719,Z1370,Z1370⟩,⟨(R Z2344 u111 111),Z6901,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3595⟩,⟨⟨(R u47 Z720 47),(R Z4999 u60 60),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1591,Z5966,Z1591,Z1591⟩,⟨Z2666,Z7118,Z2666,Z2666⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4028 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z791,Z5031,Z791,Z791⟩,⟨(R u65 Z1689 65),Z6102,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2737 117),Z7178,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4302 u60 60) u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1006 68),(R Z5332 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),(R Z6414 u31 31),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2945 121),Z7434,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4638 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1175,(R Z5552 u48 48),Z1175,Z1175⟩,⟨Z2157,Z6767,Z2157,Z2157⟩,Z3427⟩,⟨⟨Z639,(R (R (R Z4866 u62 62) u78 78) u106 106),Z639,Z639⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5759 u62 62) u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u63 (R u47 Z2415 47) 63),Z6982,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4082 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z864,Z5107,Z864,Z864⟩,⟨Z1744,Z6174,Z1744,Z1744⟩,⟨(R u53 Z2759 53),Z7250,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z277,(R Z4410 u60 60),Z277,Z277⟩,⟨(R u117 Z1064 117),(R (R Z5383 u48 48) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,Z6496,Z1959,Z1959⟩,⟨Z3093,Z7490,Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4722 u60 60) u62 62),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u120 Z1224 120),Z5654,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2230,Z6795,Z2230,Z2230⟩,Z3500⟩,⟨⟨Z658,(R (R (R Z4901 u60 60) u62 62) u78 78),Z658,Z658⟩,⟨Z1479,(R Z5794 u62 62),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7059 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4142,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z917,Z5159,Z917,Z917⟩,⟨Z1808,Z6262,Z1808,Z1808⟩,⟨(R u117 Z2844 117),Z7328,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z330,Z4520,Z330,Z330⟩,⟨Z1110,(R Z5462 u62 62),Z1110,Z1110⟩,⟨Z2016,(R Z6582 u31 31),Z2016,Z2016⟩,⟨(R Z3207 u128 128),Z7633,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z544,(R (R Z4781 u60 60) u78 78),Z544,Z544⟩,⟨Z1302,(R Z5685 u62 62),Z1302,Z1302⟩,⟨Z2287,Z6844,Z2287,Z2287⟩,Z3568⟩,⟨⟨Z676,(R Z4959 u48 48),Z676,Z676⟩,⟨Z1508,(R Z5838 u48 48),Z1508,Z1508⟩,⟨Z2613,(R Z7086 u31 31),Z2613,Z2613⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4222,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z968,(R Z5265 u60 60),Z968,Z968⟩,⟨(R u68 Z1854 68),Z6322,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),Z7398,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4582 u62 62) u106 106),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1129,(R Z5525 u48 48),Z1129,Z1129⟩,⟨(R u104 Z2078 104),Z6734,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3373,Z7713,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4839 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1375,(R Z5725 u48 48),Z1375,Z1375⟩,⟨Z2348,(R Z6908 u31 31),Z2348,Z2348⟩,Z3617⟩,⟨⟨Z734,Z5004,Z734,Z734⟩,⟨(R (R Z1601 u96 96) u127 127),Z5982,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u120 Z2693 120),Z7124,(R u120 Z2693 120),(R u120 Z2693 120)⟩,(R (R Z3988 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4042 u62 62) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z5037 u48 48),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),Z6114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2741 117),Z7184,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z237,(R Z4344 u48 48),Z237,Z237⟩,⟨(R u68 Z1013 68),(R (R Z5361 u62 62) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z6450,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2973 121),Z7442,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z446,(R Z4652 u48 48),Z446,Z446⟩,⟨Z1179,Z5560,Z1179,Z1179⟩,⟨Z2162,Z6771,Z2162,Z2162⟩,Z3451⟩,⟨⟨Z645,(R (R Z4874 u62 62) u78 78),Z645,Z645⟩,⟨(R Z1445 u96 96),(R (R Z5765 u60 60) u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u63 (R u47 Z2421 47) 63),(R Z7005 u31 31),(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4090,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,Z5139,Z882,Z882⟩,⟨(R Z1763 u106 106),Z6214,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7261 u31 31),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z289,Z4470,Z289,Z289⟩,⟨Z1070,(R (R Z5394 u60 60) u90 90),Z1070,Z1070⟩,⟨(R u104 Z1964 104),Z6506,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R Z3100 u128 128),Z7504,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z518,(R Z4743 u78 78),Z518,Z518⟩,⟨(R u57 Z1242 57),(R Z5661 u62 62),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z6808,Z2239,Z2239⟩,Z3528⟩,⟨⟨Z662,(R Z4911 u106 106),Z662,Z662⟩,⟨Z1490,(R (R Z5800 u48 48) u62 62),Z1490,Z1490⟩,⟨Z2576,Z7068,Z2576,Z2576⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4154,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z941,(R Z5169 u60 60),Z941,Z941⟩,⟨Z1816,Z6294,Z1816,Z1816⟩,⟨(R u120 Z2892 120),Z7339,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4528 u48 48),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1116,Z5476,Z1116,Z1116⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6614,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3321,Z7648,Z3321,Z3321⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4791 u78 78) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1311,(R Z5708 u106 106),Z1311,Z1311⟩,⟨(R Z2292 u106 106),Z6865,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3574⟩,⟨⟨Z706,Z4971,Z706,Z706⟩,⟨Z1517,(R (R Z5845 u48 48) u62 62),Z1517,Z1517⟩,⟨(R (R Z2639 u55 55) u59 59),Z7093,(R (R Z2639 u55 55) u59 59),(R (R Z2639 u55 55) u59 59)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4242 u60 60),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z976 4),(R Z5278 u48 48),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6336,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u121 Z2933 121),(R Z7402 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R Z4594 u48 48),Z387,Z387⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z5535 u48 48),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u57 Z2091 57),(R Z6739 u31 31),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3382,Z7743,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4846 u60 60) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1384,(R Z5732 u48 48),Z1384,Z1384⟩,⟨Z2366,Z6921,Z2366,Z2366⟩,Z3642⟩,⟨⟨Z742,(R Z5010 u62 62),Z742,Z742⟩,⟨(R u32 Z1617 32),Z6002,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u120 Z2703 120),Z7133,(R u120 Z2703 120),(R u120 Z2703 120)⟩,(R Z4004 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4012 u78 78) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z754 u111 111),(R (R Z5018 u60 60) u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1623 32),Z6044,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u120 Z2709 120),(R Z7143 u31 31),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4272 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z986 4),(R (R Z5295 u48 48) u60 60),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z6370,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2938 121),(R Z7414 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4614 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1161,(R Z5542 u106 106),Z1161,Z1161⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,(R Z7769 u31 31),Z3413,Z3413⟩⟩,⟨⟨Z602,(R (R Z4856 u60 60) u78 78),Z602,Z602⟩,⟨Z1392,(R Z5741 u62 62),Z1392,Z1392⟩,⟨(R Z2395 u106 106),Z6933,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z5066 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,Z6130,Z1718,Z1718⟩,⟨(R u117 Z2747 117),Z7195,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z250,(R Z4384 u106 106),Z250,Z250⟩,⟨(R u53 Z1032 53),(R (R Z5371 u62 62) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1946 u40 40),Z6462,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u121 Z3029 121),(R Z7454 u31 31),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z461,(R (R Z4666 u48 48) u62 62),Z461,Z461⟩,⟨(R u32 Z1190 32),(R Z5567 u48 48),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u47 Z2200 47),Z6783,(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3470⟩,⟨⟨(R Z650 u78 78),(R (R Z4883 u48 48) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R (R Z5772 u48 48) u62 62) u106 106),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u104 Z2498 104),Z7043,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4102,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z894,(R Z5146 u62 62),Z894,Z894⟩,⟨Z1787,Z6238,Z1787,Z1787⟩,⟨(R u117 Z2786 117),Z7296,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z304,(R Z4488 u48 48),Z304,Z304⟩,⟨Z1100,(R (R Z5405 u60 60) u90 90),Z1100,Z1100⟩,⟨(R u47 Z1992 47),(R Z6536 u31 31),(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7522 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z531,(R Z4760 u78 78),Z531,Z531⟩,⟨(R u121 Z1279 121),(R (R Z5669 u60 60) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6825,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3540⟩,⟨⟨Z667,(R Z4930 u48 48),Z667,Z667⟩,⟨Z1499,(R (R Z5814 u60 60) u62 62),Z1499,Z1499⟩,⟨Z2601,Z7074,Z2601,Z2601⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4170,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z954,(R Z5180 u60 60),Z954,Z954⟩,⟨(R u4 Z1828 4),Z6308,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7357,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4554 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1121,(R (R Z5491 u48 48) u60 60),Z1121,Z1121⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6714,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨Z3341,(R Z7688 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4806 u48 48) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z5715 u62 62) u106 106),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z2328,Z6887,Z2328,Z2328⟩,Z3591⟩,⟨⟨(R u47 Z714 47),Z4993,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5956,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2660,(R Z7109 u31 31),Z2660,Z2660⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4022 u48 48) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R Z5027 u62 62),Z758,Z758⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6082,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u53 Z2732 53),Z7168,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4286 u48 48) u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z999 68),(R (R Z5324 u60 60) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6394,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2942 121),(R Z7425 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4626,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1167,(R Z5546 u106 106),Z1167,Z1167⟩,⟨Z2149,(R Z6755 u31 31),Z2149,Z2149⟩,⟨Z3422,Z7799,Z3422,Z3422⟩⟩,⟨⟨Z621,(R (R (R Z4861 u48 48) u78 78) u106 106),Z621,Z621⟩,⟨(R u32 Z1405 32),(R (R Z5754 u48 48) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6938,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4076,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),(R Z5082 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z6150,Z1729,Z1729⟩,⟨(R u117 Z2751 117),(R Z7239 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z270,(R Z4394 u48 48),Z270,Z270⟩,⟨(R u117 Z1058 117),(R (R Z5377 u90 90) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1951 104),Z6478,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3086,Z7464,Z3086,Z3086⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4688 u62 62),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u120 Z1215 120),(R Z5578 u60 60),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2223,Z6789,Z2223,Z2223⟩,Z3491⟩,⟨⟨Z655,(R Z4889 u78 78),Z655,Z655⟩,⟨Z1475,Z5790,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7056,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4122,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z914 u90 90),(R (R Z5154 u60 60) u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1802,Z6254,Z1802,Z1802⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7302,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z327,(R Z4506 u62 62),Z327,Z327⟩,⟨Z1105,Z5456,Z1105,Z1105⟩,⟨(R u104 Z2009 104),Z6556,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3204,Z7559,Z3204,Z3204⟩⟩,⟨⟨Z540,(R Z4773 u78 78),Z540,Z540⟩,⟨Z1296,(R Z5677 u60 60),Z1296,Z1296⟩,⟨Z2276,Z6835,Z2276,Z2276⟩,Z3550⟩,⟨⟨Z671,(R (R Z4945 u48 48) u90 90),Z671,Z671⟩,⟨(R u32 Z1503 32),(R (R Z5821 u48 48) u62 62),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2607,Z7082,Z2607,Z2607⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4198,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z964,Z5259,Z964,Z964⟩,⟨(R u68 Z1848 68),(R Z6316 u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2926 57),Z7379,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4566 u106 106),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1126,Z5521,Z1126,Z1126⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6727,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3355,(R Z7701 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4819 u48 48) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1372,Z5720,Z1372,Z1372⟩,⟨(R Z2345 u111 111),Z6902,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3596⟩,⟨⟨(R u47 Z723 47),(R Z5000 u62 62),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1593,Z5970,Z1593,Z1593⟩,⟨Z2669,(R Z7119 u31 31),Z2669,Z2669⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4032 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z793,(R Z5033 u60 60),Z793,Z793⟩,⟨(R u65 Z1692 65),Z6106,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2738 117),(R Z7179 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4306 u62 62) u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1008 68),(R (R Z5333 u48 48) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1911 117),Z6418,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2954 57),(R Z7435 u31 31),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4642 u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1176,Z5553,Z1176,Z1176⟩,⟨Z2158,Z6768,Z2158,Z2158⟩,Z3428⟩,⟨⟨Z640,(R Z4868 u78 78),Z640,Z640⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5761 u48 48) u106 106),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u47 Z2417 47) 63),(R Z6983 u31 31),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4084 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z873,Z5109,Z873,Z873⟩,⟨(R Z1760 u106 106),Z6178,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2760 53),Z7252,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4412 u60 60),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1065 117),(R (R Z5387 u60 60) u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z1961 104),(R Z6498 u31 31),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3094,Z7493,Z3094,Z3094⟩⟩,⟨⟨Z493,(R (R Z4724 u60 60) u62 62),Z493,Z493⟩,⟨(R Z1229 u96 96),Z5655,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2236 u111 111),(R Z6797 u31 31),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3501⟩,⟨⟨Z659,(R Z4905 u90 90),Z659,Z659⟩,⟨Z1481,(R Z5796 u48 48),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7060,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4146,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z935,(R Z5163 u62 62),Z935,Z935⟩,⟨Z1813,Z6274,Z1813,Z1813⟩,⟨(R u117 Z2845 117),Z7332,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z332,Z4522,Z332,Z332⟩,⟨Z1113,(R (R Z5466 u48 48) u106 106),Z1113,Z1113⟩,⟨Z2022,(R Z6586 u31 31),Z2022,Z2022⟩,⟨(R Z3208 u128 128),(R Z7634 u31 31),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z545,(R (R Z4782 u62 62) u78 78),Z545,Z545⟩,⟨Z1305,(R (R Z5690 u48 48) u60 60),Z1305,Z1305⟩,⟨(R Z2289 u106 106),(R Z6848 u31 31),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3569⟩,⟨⟨Z677,(R Z4963 u60 60),Z677,Z677⟩,⟨(R u32 Z1511 32),(R (R Z5840 u48 48) u60 60),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2623,Z7087,Z2623,Z2623⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4226 u48 48),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z969,(R Z5266 u62 62),Z969,Z969⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6330,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u121 Z2930 121),Z7399,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4590,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1130,(R Z5532 u106 106),Z1130,Z1130⟩,⟨Z2083,Z6736,Z2083,Z2083⟩,⟨Z3375,Z7723,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z583 68),(R Z4840 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1378,Z5726,Z1378,Z1378⟩,⟨Z2353,Z6909,Z2353,Z2353⟩,Z3619⟩,⟨⟨Z736,(R Z5005 u48 48),Z736,Z736⟩,⟨(R (R Z1602 u96 96) u127 127),Z5990,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2694,(R Z7128 u31 31),Z2694,Z2694⟩,(R Z3992 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4044 u62 62) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z5039 u48 48) u60 60),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1706,Z6118,Z1706,Z1706⟩,⟨(R u117 Z2742 117),Z7191,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z242,(R Z4358 u60 60),Z242,Z242⟩,⟨(R u68 Z1015 68),(R Z5364 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1919,Z6452,Z1919,Z1919⟩,⟨(R u121 Z2974 121),(R Z7444 u31 31),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z452,(R (R Z4661 u48 48) u60 60),Z452,Z452⟩,⟨Z1180,Z5561,Z1180,Z1180⟩,⟨Z2189,Z6774,Z2189,Z2189⟩,Z3452⟩,⟨⟨(R Z646 u78 78),(R (R Z4876 u48 48) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5766 u62 62) u106 106),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R (R u47 Z2423 47) u48 48),Z7012,(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4092,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z885,Z5140,Z885,Z885⟩,⟨(R Z1764 u106 106),Z6218,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7268,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z291,(R Z4474 u106 106),Z291,Z291⟩,⟨Z1076,(R (R Z5397 u48 48) u90 90),Z1076,Z1076⟩,⟨(R u104 Z1965 104),Z6518,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z3101 u128 128),Z7512,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z523,(R (R Z4744 u48 48) u78 78),Z523,Z523⟩,⟨(R u57 Z1248 57),(R Z5663 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u111 111),Z6818,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3530⟩,⟨⟨Z663,Z4913,Z663,Z663⟩,⟨Z1495,(R Z5804 u60 60),Z1495,Z1495⟩,⟨Z2581,Z7070,Z2581,Z2581⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4158,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z945,(R Z5172 u48 48),Z945,Z945⟩,⟨Z1817,Z6298,Z1817,Z1817⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7343,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4530,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1117,(R Z5479 u62 62),Z1117,Z1117⟩,⟨(R u104 Z2060 104),Z6622,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z3323,(R Z7655 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4792 u48 48) u78 78) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,(R Z5709 u106 106),Z1313,Z1313⟩,⟨(R Z2294 u106 106),Z6874,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3575⟩,⟨⟨Z707,(R Z4972 u48 48),Z707,Z707⟩,⟨Z1535,(R (R (R Z5850 u48 48) u60 60) u62 62),Z1535,Z1535⟩,⟨Z2645,Z7097,Z2645,Z2645⟩,Z3868⟩⟩,⟨⟨⟨Z175,(R Z4246 u62 62),Z175,Z175⟩,⟨(R u4 Z978 4),(R Z5282 u60 60),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6342,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u121 Z2934 121),Z7407,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4596 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1156,Z5536,Z1156,Z1156⟩,⟨(R u57 Z2093 57),Z6740,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3384,Z7744,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4847 u62 62) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1388,(R Z5733 u48 48),Z1388,Z1388⟩,⟨Z2376,Z6922,Z2376,Z2376⟩,Z3644⟩,⟨⟨Z743,(R Z5012 u106 106),Z743,Z743⟩,⟨(R u32 Z1618 32),Z6010,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u120 Z2704 120),Z7135,(R u120 Z2704 120),(R u120 Z2704 120)⟩,(R Z4006 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27290 ok27290)
