import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s23855 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144027563506122757) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 918836584605384762) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843418129) (lf 2056248) (lf 62127843418129) (lf 62127843418129)) (lf 13577312605488510795824)) (node (node (lf 11476787339) (lf 1117004865827602460) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 9298122896727891165262) (lf 26941189316623) (lf 26941189316623)) (node (lf 136904298930377) (lf 5682272792713718054926) (lf 136904298930377) (lf 136904298930377)) (lf 14020088513050675347516)) (node (node (lf 1220755) (lf 8855274911780210950174) (lf 1220755) (lf 1220755)) (node (lf 68723570860077) (lf 9298185957018279116896) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 120956614574106) (lf 843875) (lf 843875)) (lf 3457325)) (node (node (lf 33537050976269) (lf 8855274919476792344620) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973286981) (lf 124804636540950) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 127558113624156) (lf 614443) (lf 614443)) (lf 3482023))) (node (node (node (lf 1597587) (lf 1135030260460388448) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 1135009369000984634) (lf 7046832169) (lf 7046832169)) (node (lf 14832787605) (lf 16845946950) (lf 14832787605) (lf 14832787605)) (lf 111830139851395718072385586)) (node (node (lf 1171471) (lf 1080981565829988380) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 9298239990318203011150) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 68725987057693) (lf 9529966606) (lf 68725987057693) (lf 68725987057693)) (lf 3416479)) (node (node (lf 2214797335) (lf 8412643126002923978782) (lf 2214797335) (lf 2214797335)) (node (lf 12685025441) (lf 9372026979807314968678) (lf 12685025441) (lf 12685025441)) (node (lf 1062977070778040484) (lf 127554087092256) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195205)) (node (node (lf 4228128799) (lf 1026915279752085548) (lf 4228128799) (lf 4228128799)) (node (lf 13758980291) (lf 1022425977399590938) (lf 13758980291) (lf 13758980291)) (lf 9224444023323630321834) (lf 3359103))) (node (node (node (lf 1171591) (lf 927828389891653660) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 8412643151291691417676) (lf 11745452195) (lf 11745452195)) (node (lf 119311441748119) (lf 5682263784414951669772) (lf 119311441748119) (lf 119311441748119)) (lf 7986798679)) (node (node (lf 1140973581) (lf 1080989262411497500) (lf 1140973581) (lf 1140973581)) (node (lf 16174686381) (lf 9371954913417183887446) (lf 16174686381) (lf 16174686381)) (node (lf 8523620383) (lf 9932570644) (lf 8523620383) (lf 8523620383)) (lf 3244303)) (node (node (lf 1269787) (lf 1080950779504443422) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1022438071088152588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 118759067680816) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277145)) (node (node (lf 87971601793166) (lf 837765194242801710) (lf 87971601793166) (lf 87971601793166)) (node (lf 121509793849485) (lf 1022438072430329888) (lf 121509793849485) (lf 121509793849485)) (lf 16980484325) (lf 117653515763719))) (node (node (node (lf 1253521) (lf 927837185984806940) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 9150611993433217990732) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691792317210438467608) (lf 7231862344203410636812) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 136905775456473)) (node (node (lf 1204243) (lf 8486276979910565527582) (lf 1204243) (lf 1204243)) (node (lf 1405189058262794264) (lf 1144037459110920282) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6510321697) (lf 108861718052886) (lf 6510321697) (lf 6510321697)) (lf 3162395)) (node (node (lf 18143888236565) (lf 9371981904228622581790) (lf 18143888236565) (lf 18143888236565)) (node (lf 127007486189767) (lf 1022405086275698708) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 127555966140476) (lf 132506789404873) (lf 132506789404873)) (lf 3514795)) (node (node (lf 2617548835) (lf 1008901980485795886) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 1022435873809694758) (lf 5302214727) (lf 5302214727)) (lf 8523735087) (lf 1144001175226662919)))) (node (node (node (node (lf 155659) (lf 117653784674311) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 9371873833230728282170) (lf 15503515811) (lf 15503515811)) (node (lf 101553901350691461298454544) (lf 15235252284) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507124990128)) (node (node (lf 7453250302387237781643) (lf 113255738097692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 1035941170838716494) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 51133398212635) (lf 5903651735997144842254) (lf 51133398212635) (lf 51133398212635)) (lf 139105000063196)) (node (node (lf 84023517438318590189256710) (lf 7600977379558972555294) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107373) (lf 9298194964217533874272) (lf 12685107373) (lf 12685107373)) (node (lf 1892579) (lf 792721500716531744) (lf 1892579) (lf 1892579)) (lf 3309873)) (node (node (lf 85837127663781805736280076) (lf 8265060173910305767468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047159881) (lf 1022438071759241238) (lf 7047159881) (lf 7047159881)) (lf 2056429) (lf 3408249))) (node (node (node (lf 172037) (lf 1035953267681312868) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 9298167921729048674362) (lf 15637749927) (lf 15637749927)) (node (lf 14832672917) (lf 1859664) (lf 14832672917) (lf 14832672917)) (lf 2056403)) (node (node (lf 81605370723245044590043142) (lf 123151745499164) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 62125695672337) (lf 1008923970718351446) (lf 62125695672337) (lf 62125695672337)) (node (lf 16980386013) (lf 120955809267726) (lf 16980386013) (lf 16980386013)) (lf 3211529)) (node (node (lf 3825410069) (lf 9298086841542593069086) (lf 3825410069) (lf 3825410069)) (node (lf 12617908384) (lf 9372063014101892137072) (lf 12617908384) (lf 12617908384)) (node (lf 57731273252903) (lf 120957285662756) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 34636696870927) (lf 1144008871808548908) (lf 34636696870927) (lf 34636696870927)) (node (lf 1679437) (lf 1130522264061280282) (lf 1679437) (lf 1679437)) (lf 7584194637) (lf 3473791))) (node (node (node (lf 204807) (lf 1026907583170199580) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 963882476483821644) (lf 12550758539) (lf 12550758539)) (node (lf 118211661586583) (lf 81373255860236) (lf 118211661586583) (lf 118211661586583)) (lf 2040055)) (node (node (lf 2214731789) (lf 1117019159478976540) (lf 2214731789) (lf 2214731789)) (node (lf 12684927125) (lf 9371981935014948159574) (lf 12684927125) (lf 12684927125)) (node (lf 8523571279) (lf 9932767252) (lf 8523571279) (lf 8523571279)) (lf 3178773)) (node (node (lf 50031738740763) (lf 8412724190796216795166) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758963909) (lf 1022401787338113038) (lf 13758963909) (lf 13758963909)) (node (lf 57731273498665) (lf 507960) (lf 57731273498665) (lf 57731273498665)) (lf 3391835)) (node (node (lf 53328528793629) (lf 8265060175009817395246) (lf 53328528793629) (lf 53328528793629)) (node (lf 130306960629901) (lf 16845635616) (lf 130306960629901) (lf 130306960629901)) (lf 16980484269) (lf 126452897726492))) (node (node (node (lf 1646745) (lf 1144009971319816220) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 9371981929517390020684) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564384969) (lf 9395699724) (lf 14564384969) (lf 14564384969)) (lf 136905708339416)) (node (node (lf 10134659219) (lf 9371720695450234617886) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 1117019159478976602) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800657) (lf 127553416003606) (lf 53332555800657) (lf 53332555800657)) (lf 3490077)) (node (node (lf 15944730714125) (lf 9298275992726942973982) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044291) (lf 1130511268542185492) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388457) (lf 15570108478) (lf 132506789388457) (lf 132506789388457)) (lf 3359079)) (node (node (lf 1351717) (lf 1116988373153300526) (lf 1351717) (lf 1351717)) (node (lf 113813011087502) (lf 1022425978875985968) (lf 113813011087502) (lf 113813011087502)) (lf 16175194319) (lf 1116988373152940039)))) (node (node (node (node (lf 1138821) (lf 1144031961552699397) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 8855401027962940342330) (lf 2751782949) (lf 2751782949)) (node (lf 1761491) (lf 2056254) (lf 1761491) (lf 1761491)) (lf 958563)) (node (node (lf 42334217805837) (lf 1080977167783411740) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221927) (lf 1144027563506221134) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332555817037) (lf 720654009865863182) (lf 53332555817037) (lf 53332555817037)) (lf 2089087)) (node (node (lf 10671562903) (lf 8486421095098641645598) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021037) (lf 9298276029010826690656) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280644) (lf 8560136014899087638560) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326265)) (node (node (lf 18144022454287) (lf 9371873825534146887724) (lf 18144022454287) (lf 18144022454287)) (node (lf 14564270277) (lf 1130491477735243802) (lf 14564270277) (lf 14564270277)) (lf 2056431) (lf 3219847))) (node (node (node (lf 1220741) (lf 1144039658738401380) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 9298239979323086733370) (lf 1400875) (lf 1400875)) (node (lf 120960373522580) (lf 15235481688) (lf 120960373522580) (lf 120960373522580)) (lf 8121131109)) (node (node (lf 113810124955787) (lf 139646433181724) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702701) (lf 1117010363385856086) (lf 11879702701) (lf 11879702701)) (node (lf 6510305359) (lf 6936669407425293664276) (lf 6510305359) (lf 6510305359)) (lf 3326217)) (node (node (lf 5973155865) (lf 8412679154799943008286) (lf 5973155865) (lf 5973155865)) (node (lf 13356277955) (lf 1022399588180606988) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 11140579366) (lf 135805726957799) (lf 135805726957799)) (lf 3178833)) (node (node (lf 2080563215) (lf 9371954890327439704108) (lf 2080563215) (lf 2080563215)) (node (lf 51132727140421) (lf 15234973722) (lf 51132727140421) (lf 51132727140421)) (lf 7315693613) (lf 126452897726469))) (node (node (node (lf 598033) (lf 1134993975837704220) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 1117004865827717196) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108004270019068054) (lf 8117261023746805940236) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16577781975)) (node (node (lf 5436088337) (lf 1144046255204073500) (lf 5436088337) (lf 5436088337)) (node (lf 12617810068) (lf 9298276023513268551766) (lf 12617810068) (lf 12617810068)) (node (lf 5839118367) (lf 693636810148102166) (lf 5839118367) (lf 5839118367)) (lf 3293461)) (node (node (lf 102815008776339) (lf 9298167906335885885470) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 124804099670030) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1044938474622795836) (lf 66527500738601) (lf 66527500738601)) (lf 3539291)) (node (node (lf 10625756950164750401552) (lf 9371873826633658515502) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1062970472097464460) (lf 1022425978070679588) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7584211047) (lf 963857187447488519))) (node (node (node (lf 1006739467) (lf 1080966172666970140) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 9372062994310682837068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136904298930391) (lf 9395748876) (lf 136904298930391) (lf 136904298930391)) (lf 1040507)) (node (node (lf 14161207443) (lf 8486285987109820284958) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 1135039055815114842) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890961569) (lf 87971265249306) (lf 123709890961569) (lf 123709890961569)) (lf 3277089)) (node (node (lf 51129237069837) (lf 7527055302971760164908) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466154191170060422) (lf 1022438071625023508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 13288210502) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359083)) (node (node (lf 15369281699) (lf 9298167915131978907694) (lf 15369281699) (lf 15369281699)) (node (lf 1071970524325265550) (lf 15235153968) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16040911023) (lf 1026932874152804428)))) (node (node (node (node (lf 1204363) (lf 138547525812314) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 1008908577555562554) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 1022435875957178438) (lf 14430134419) (lf 14430134419)) (lf 974899)) (node (node (lf 774698310208405636) (lf 117653784674332) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071953480082866342) (lf 9371954909019137376334) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 51133398229021) (lf 792711605111881742) (lf 51133398229021) (lf 51133398229021)) (lf 17114808566)) (node (node (lf 14429642899) (lf 9371864810638310735902) (lf 14429642899) (lf 14429642899)) (node (lf 34638576082975) (lf 9371981942711529554020) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307766132901) (lf 10738073632) (lf 130307766132901) (lf 130307766132901)) (lf 3506491)) (node (node (lf 34636831121431) (lf 9150548925446248644652) (lf 34636831121431) (lf 34636831121431)) (node (lf 5302231115) (lf 1022420479841370138) (lf 5302231115) (lf 5302231115)) (lf 1859755) (lf 3441021))) (node (node (node (lf 122887) (lf 774706000279355420) (lf 122887) (lf 122887)) (node (lf 3959775267) (lf 9372080998813587701818) (lf 3959775267) (lf 3959775267)) (node (lf 5973401623) (lf 16846127196) (lf 5973401623) (lf 5973401623)) (lf 8121147495)) (node (node (lf 7600770206283894702214) (lf 1117015860944044060) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686383) (lf 8486511197877514797142) (lf 16174686383) (lf 16174686383)) (node (lf 8523620439) (lf 8117288049742616723476) (lf 8523620439) (lf 8523620439)) (lf 3260685)) (node (node (lf 10805780629) (lf 9371909846634584522782) (lf 10805780629) (lf 10805780629)) (node (lf 8338874188302428700867) (lf 1022420478901846028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 107763951239216) (lf 128108608413863) (lf 128108608413863)) (lf 3342673)) (node (node (lf 88521357615247) (lf 9298276000423524368428) (lf 88521357615247) (lf 88521357615247)) (node (lf 100344827939109294114947140) (lf 1130506871300915232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175177957) (lf 86863432089607))) (node (node (node (lf 1187975) (lf 94564040146972) (lf 1187975) (lf 1187975)) (node (lf 90673421184014633310388236) (lf 9298167931624653324364) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1777753) (lf 720652911562194956) (lf 1777753) (lf 1777753)) (lf 66527500640313)) (node (node (lf 11879456911) (lf 7895981169550786134046) (lf 11879456911) (lf 11879456911)) (node (lf 2015382) (lf 1035951066443415642) (lf 2015382) (lf 2015382)) (node (lf 12913288357932333383710) (lf 96767089967126) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3227927)) (node (node (lf 102265185853586) (lf 9150611968144450551838) (lf 102265185853586) (lf 102265185853586)) (node (lf 98530627489893313900199942) (lf 1044959917650018318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 12617121852) (lf 136904835916005) (lf 136904835916005)) (lf 3244383)) (node (node (lf 15100813471) (lf 8855401021365870575662) (lf 15100813471) (lf 15100813471)) (node (lf 44535523139655) (lf 15235055652) (lf 44535523139655) (lf 44535523139655)) (lf 8523735143) (lf 1008893184392282119))) (node (node (node (lf 10403029131) (lf 112156226453532) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 8412679181188222074958) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 8560280119092047478796) (lf 16711950553) (lf 16711950553)) (lf 2089211)) (node (node (lf 10182728842672787832836) (lf 7600896314765679738910) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126003273486385306) (lf 1144052852273938522) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101296800) (lf 103364428267546) (lf 15101296800) (lf 15101296800)) (lf 3162407)) (node (node (lf 51129505521685) (lf 8412499018511429255212) (lf 51129505521685) (lf 51129505521685)) (node (lf 5436416071) (lf 1022401787874983958) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052578913616040) (lf 14764703824) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375473)) (node (node (lf 8412490009117514285188) (lf 9371981913024715604014) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62127843434513) (lf 124809065988152) (lf 62127843434513) (lf 62127843434513)) (lf 1974385) (lf 963883579015348302))))) (node (node (node (node (node (lf 155653) (lf 1144027563506122759) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 8265060181606887161914) (lf 15503532199) (lf 15503532199)) (node (lf 62128917192777) (lf 124807186874428) (lf 62128917192777) (lf 62128917192777)) (lf 132507124990184)) (node (node (lf 13624270987) (lf 1135019264605519900) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 9371909873022863589454) (lf 34637904994319) (lf 34637904994319)) (node (lf 136904298930329) (lf 5903633721598635327502) (lf 136904298930329) (lf 136904298930329)) (lf 14020088513050675216444)) (node (node (lf 1253525) (lf 9150422816960100646942) (lf 1253525) (lf 1253525)) (node (lf 68723570860061) (lf 9371972933313251541088) (lf 68723570860061) (lf 68723570860061)) (node (lf 811075) (lf 127553684439066) (lf 811075) (lf 811075)) (lf 3522861)) (node (node (lf 51129237020685) (lf 9150422824656682041388) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028805) (lf 1022425977131155478) (lf 7047028805) (lf 7047028805)) (lf 109412288176133264657432618) (lf 3539313))) (node (node (node (lf 1597603) (lf 1144037459110920197) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 1144016568389943354) (lf 7046897705) (lf 7046897705)) (node (lf 14832836805) (lf 124809065988176) (lf 14832836805) (lf 14832836805)) (lf 2056439)) (node (node (lf 81604190059559036492267526) (lf 1117010363385823260) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 9372026966613175435342) (lf 1450033) (lf 1450033)) (node (lf 68725718491165) (lf 108861181181966) (lf 68725718491165) (lf 68725718491165)) (lf 3514795)) (node (node (lf 3825410071) (lf 8486430102297896402974) (lf 3825410071) (lf 3825410071)) (node (lf 12617908384) (lf 9298276032309361573990) (lf 12617908384) (lf 12617908384)) (node (lf 1044961022799544484) (lf 96768029491236) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3227973)) (node (node (lf 17044242358287) (lf 1080958476085837868) (lf 17044242358287) (lf 17044242358287)) (node (lf 13758980235) (lf 124804905173018) (lf 13758980235) (lf 13758980235)) (lf 1941613) (lf 3383707))) (node (node (node (lf 1237127) (lf 963857187447488540) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 9150512914241415659596) (lf 12550791339) (lf 12550791339)) (node (lf 135804250415303) (lf 5903624713299868942348) (lf 135804250415303) (lf 135804250415303)) (lf 17114800375)) (node (node (lf 2214731791) (lf 1117018059967332380) (lf 2214731791) (lf 2214731791)) (node (lf 16174686377) (lf 8855464093750886432854) (lf 16174686377) (lf 16174686377)) (node (lf 6107619407) (lf 8117414150532183326740) (lf 6107619407) (lf 6107619407)) (lf 3260687)) (node (node (lf 32437673631771) (lf 1116979577060278302) (lf 32437673631771) (lf 32437673631771)) (node (lf 13490495683) (lf 1044959917515800588) (lf 13490495683) (lf 13490495683)) (node (lf 1908841) (lf 120958090969136) (lf 1908841) (lf 1908841)) (lf 3293529)) (node (node (lf 87971601760398) (lf 8412553062806469427246) (lf 87971601760398) (lf 87971601760398)) (node (lf 130306960629957) (lf 1130524463487221792) (lf 130306960629957) (lf 130306960629957)) (lf 15906676941) (lf 117656804573212))) (node (node (node (lf 1384593) (lf 963865983540641820) (lf 1384593) (lf 1384593)) (node (lf 103915728511141) (lf 9298185946023162839116) (lf 103915728511141) (lf 103915728511141)) (node (lf 12691900407449987498008) (lf 90169349013516) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 136905708339416)) (node (node (lf 1543675923) (lf 8855211861385427648542) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262794264) (lf 1080989262411497562) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6510288977) (lf 10066984982) (lf 6510288977) (lf 6510288977)) (lf 3195163)) (node (node (lf 18143888236557) (lf 9150666011339979096094) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023060679) (lf 1022407285298987028) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 13288128574) (lf 132506789404841) (lf 132506789404841)) (lf 3391845)) (node (node (lf 2886000675) (lf 1026916379263713326) (lf 2886000675) (lf 2886000675)) (node (lf 5302181903) (lf 1022438072832983078) (lf 5302181903) (lf 5302181903)) (lf 7449731119) (lf 963865983540641797)))) (node (node (node (node (lf 286731) (lf 1008923970718318597) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 963872580879171642) (lf 15503581351) (lf 15503581351)) (node (lf 101553901350691461164236816) (lf 16845865020) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507124957360)) (node (node (lf 42334217674763) (lf 1008919572671741980) (lf 42334217674763) (lf 42334217674763)) (node (lf 97318524510375) (lf 1080977167783510094) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107521051) (lf 693632412101591054) (lf 6107521051) (lf 6107521051)) (lf 139105000063164)) (node (node (lf 10256777027746147745798) (lf 7896125284738862252062) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091067) (lf 9371981940512506298464) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 96767761055776) (lf 1859779) (lf 1859779)) (lf 3178809)) (node (node (lf 85837127663781805736230924) (lf 8855355984270085161004) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13490512069) (lf 1044959918186889238) (lf 13490512069) (lf 13490512069)) (lf 1941707) (lf 3424633))) (node (node (node (lf 303109) (lf 1117018059967332357) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 9371954898024021098554) (lf 11879653541) (lf 11879653541)) (node (lf 120960776290500) (lf 2056272) (lf 120960776290500) (lf 120960776290500)) (lf 1859795)) (node (node (lf 81605370723245044522893318) (lf 131948912263196) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11215841098488869093392) (lf 1026938369496268886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16980353229) (lf 127552879132686) (lf 16980353229) (lf 16980353229)) (lf 3227913)) (node (node (lf 5972893717) (lf 9371873817837565493278) (lf 5972893717) (lf 5972893717)) (node (lf 1441952) (lf 9372081028500401651824) (lf 1441952) (lf 1441952)) (node (lf 108203214782563847118798918) (lf 96768163708966) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)) (node (node (lf 2080595983) (lf 8412724198492798189612) (lf 2080595983) (lf 2080595983)) (node (lf 51132727140427) (lf 1022438072027676698) (lf 51132727140427) (lf 51132727140427)) (lf 7584194605) (lf 3506559))) (node (node (node (lf 335879) (lf 1035914782559158300) (lf 335879) (lf 335879)) (node (lf 1417261) (lf 8265105227498765598796) (lf 1417261) (lf 1417261)) (node (lf 135804116066455) (lf 82472767504396) (lf 135804116066455) (lf 135804116066455)) (lf 17114783975)) (node (node (lf 3288473613) (lf 1144040757645852700) (lf 3288473613) (lf 3288473613)) (node (lf 1540260) (lf 9150666042126304673878) (lf 1540260) (lf 1540260)) (node (lf 6107553823) (lf 120956211920916) (lf 6107553823) (lf 6107553823)) (lf 3195157)) (node (node (lf 50031738707987) (lf 8486511167091189219358) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840344261) (lf 1130488178395004942) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 655416) (lf 66528037642343) (lf 66528037642343)) (lf 3440987)) (node (node (lf 10625473221738958618640) (lf 7896134300734210031662) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1062970472097464516) (lf 1022408385884373028) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 15906480301) (lf 136347495137287))) (node (node (node (lf 1646761) (lf 963872580610506780) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 9298239989218691383372) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885015) (lf 8117414146134136815628) (lf 16711885015) (lf 16711885015)) (lf 16712007896)) (node (node (lf 10403094675) (lf 7600842271570151194654) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1135033558256894042) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800609) (lf 6936696432321592819738) (lf 53332555800609) (lf 53332555800609)) (lf 3178785)) (node (node (lf 33537051025429) (lf 9372062969021915398174) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023109831) (lf 1022425976996937748) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803273) (lf 13153992772) (lf 136905372803273) (lf 136905372803273)) (lf 3408231)) (node (node (lf 55528357437477) (lf 1135002771931217966) (lf 55528357437477) (lf 55528357437477)) (node (lf 1071970524325265550) (lf 124806381568048) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16175194287) (lf 1116994970222804999)))) (node (node (node (node (lf 1204357) (lf 1144031961552699399) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 9150548933142830039098) (lf 3288670247) (lf 3288670247)) (node (lf 1728707) (lf 15235317828) (lf 1728707) (lf 1728707)) (lf 958547)) (node (node (lf 81000833945388945089052676) (lf 1117005965339246620) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 8855446074954330406990) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057755) (lf 720654011073822734) (lf 68725987057755) (lf 68725987057755)) (lf 14093884496544902529086)) (node (node (lf 118208171548823) (lf 8855355976573503766558) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548461) (lf 9372063005305799114848) (lf 1548461) (lf 1548461)) (node (lf 107598678076773038304280612) (lf 103364830920736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035)) (node (node (lf 34636831121435) (lf 963864884297777196) (lf 34636831121435) (lf 34636831121435)) (node (lf 15638012101) (lf 1022407285701640218) (lf 15638012101) (lf 15638012101)) (lf 1958091) (lf 3375485))) (node (node (node (lf 1351813) (lf 1117019159478976517) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 9372026955618059157562) (lf 3154485291) (lf 3154485291)) (node (lf 120960776175764) (lf 16846094424) (lf 120960776175764) (lf 120960776175764)) (lf 8389566565)) (node (node (lf 113811198697611) (lf 1026943867054456860) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030849709) (lf 1135024762163773526) (lf 132503030849709) (lf 132503030849709)) (node (lf 8523620443) (lf 8117261028144852451348) (lf 8523620443) (lf 8523620443)) (lf 3178765)) (node (node (lf 10268893333) (lf 8855401012569777553438) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 1022405085738827788) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 11811618864) (lf 131407277777095) (lf 131407277777095)) (lf 3211601)) (node (node (lf 4228112407) (lf 9371972904725949218860) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 16845586458) (lf 44535388872717) (lf 44535388872717)) (lf 8389501005) (lf 131950455947269))) (node (node (node (lf 598041) (lf 1144001175226662940) (lf 598041) (lf 598041)) (node (lf 33538393350157) (lf 1135019264605634636) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076770979996205891734) (lf 84671790792716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023655)) (node (node (lf 5436219409) (lf 1135043453861691420) (lf 5436219409) (lf 5436219409)) (node (lf 16577257623) (lf 9372062999808240975958) (lf 16577257623) (lf 16577257623)) (node (lf 8523538463) (lf 84672461881366) (lf 8523538463) (lf 8523538463)) (lf 3326229)) (node (node (lf 102815008776331) (lf 9371954882630858309662) (lf 102815008776331) (lf 102815008776331)) (node (lf 56630151028807) (lf 1022425976594284558) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 12616974396) (lf 66528037642313) (lf 66528037642313)) (lf 3178845)) (node (node (lf 10805829785) (lf 963865983809404974) (lf 10805829785) (lf 10805829785)) (node (lf 8707854107422429315212) (lf 124805576261668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523751535) (lf 86867458637829))) (node (node (node (lf 1812045835) (lf 1144016568389681180) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 9372081008709192351820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709622509721) (lf 107761535320076) (lf 123709622509721) (lf 123709622509721)) (lf 1007707)) (node (node (lf 14161240211) (lf 8855220868584682405918) (lf 14161240211) (lf 14161240211)) (node (lf 137451571470506) (lf 1144046255204073562) (lf 137451571470506) (lf 137451571470506)) (node (lf 15101296856) (lf 96767358402586) (lf 15101296856) (lf 15101296856)) (lf 3326241)) (node (node (lf 51131384569883) (lf 7895990184446622285868) (lf 51131384569883) (lf 51131384569883)) (node (lf 8486466157489772093574) (lf 1044959918052671508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8855486620552901755048) (lf 118760544075846) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457387)) (node (node (lf 11611218085) (lf 9371954891426951331886) (lf 11611218085) (lf 11611218085)) (node (lf 53331750412365) (lf 16845766704) (lf 53331750412365) (lf 53331750412365)) (lf 17114718415) (lf 1144026464464650316)))) (node (node (node (node (lf 1335435) (lf 139647037456474) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 1035930175722438714) (lf 3825541157) (lf 3825541157)) (node (lf 14832836819) (lf 1022438074980466758) (lf 14832836819) (lf 14832836819)) (lf 811091)) (node (node (lf 918813498284261508) (lf 1008923970718318620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 9371972923417646891086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 68725718605853) (lf 96766553096206) (lf 68725718605853) (lf 68725718605853)) (lf 17114808558)) (node (node (lf 14429708439) (lf 7896134291938117009438) (lf 14429708439) (lf 14429708439)) (node (lf 69823216705583) (lf 9372026978707803340900) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 118757993938976) (lf 128108474179749) (lf 128108474179749)) (lf 3522875)) (node (node (lf 2214846487) (lf 9298122878036193493036) (lf 2214846487) (lf 2214846487)) (node (lf 6107537483) (lf 1130506870898262042) (lf 6107537483) (lf 6107537483)) (lf 2056395) (lf 3473789))) (node (node (node (lf 188423) (lf 783713199668314140) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 7896134317226884448332) (lf 11745468587) (lf 11745468587)) (node (lf 48934106488855) (lf 15571116136) (lf 48934106488855) (lf 48934106488855)) (lf 8121147479)) (node (node (lf 7600842263877932630150) (lf 1135030259721961500) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686313) (lf 8855446079352376918102) (lf 11879686313) (lf 11879686313)) (node (lf 6510272543) (lf 87970862596116) (lf 6510272543) (lf 6510272543)) (lf 3326221)) (node (node (lf 14563877013) (lf 1008893184392773662) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 1022425976460066828) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 8560181059691454447664) (lf 131407143297191) (lf 131407143297191)) (lf 3178841)) (node (node (lf 88521357582479) (lf 9372062976718496792620) (lf 88521357582479) (lf 88521357582479)) (node (lf 100344827939109294114947084) (lf 1022425977802244128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980517101) (lf 113254932381701))) (node (node (node (lf 1253511) (lf 1008900880973791260) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 9371954907919625748556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526426882121) (lf 8117288045344570212364) (lf 66526426882121) (lf 66526426882121)) (lf 13872496543863466164312)) (node (node (lf 10805715085) (lf 774706003366477854) (lf 10805715085) (lf 10805715085)) (node (lf 16510140566) (lf 1080987063388209242) (lf 16510140566) (lf 16510140566)) (node (lf 1843297) (lf 10066788374) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 102265185853578) (lf 9371972897029367824414) (lf 102265185853578) (lf 102265185853578)) (node (lf 98531217785703672605851654) (lf 15234875406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 118759872987196) (lf 128108608659657) (lf 128108608659657)) (lf 3277151)) (node (node (lf 15100813465) (lf 9150548926545760272430) (lf 15100813465) (lf 15100813465)) (node (lf 5436465223) (lf 1022413883576811558) (lf 5436465223) (lf 5436465223)) (lf 7449927759) (lf 1008893187010068510))) (node (node (node (lf 11476770955) (lf 1008918473160097820) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 8486466157483194499150) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101272217) (lf 120955675049996) (lf 15101272217) (lf 15101272217)) (lf 2056379)) (node (node (lf 1243006692703223812) (lf 837756398149779486) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 137451504222362) (lf 8486529217773582450784) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101264032) (lf 10335272986) (lf 15101264032) (lf 15101264032)) (lf 3309863)) (node (node (lf 33537319477261) (lf 9150368781461153497132) (lf 33537319477261) (lf 33537319477261)) (node (lf 5973286983) (lf 1130488178931875862) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 15570108496) (lf 893003) (lf 893003)) (lf 3408241)) (node (node (lf 1368103) (lf 9372026949020989390894) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 124809334456376) (lf 53331750395977) (lf 53331750395977)) (lf 62129454063665) (lf 113258758094926))))) (node (node (node (node (node (lf 548869) (lf 1144027564110495822) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 7896134307331279798330) (lf 11745419427) (lf 11745419427)) (node (lf 101553310987325458780586000) (lf 1022438074309378108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1085498367919587504)) (node (node (lf 11476885643) (lf 1144026463994478620) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 1008919572671840334) (lf 34637770711055) (lf 34637770711055)) (node (lf 9150593986187843141784) (lf 675618013592076302) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14020088513050138345532)) (node (node (lf 1237015) (lf 9297996769550045495326) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 8855473106447699329120) (lf 68723570745373) (lf 68723570745373)) (node (lf 811043) (lf 6493992592248802672672) (lf 811043) (lf 811043)) (lf 3457327)) (node (node (lf 51131384569877) (lf 9297996777246626889772) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973352521) (lf 124804636737558) (lf 5973352521) (lf 5973352521)) (lf 1958125) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 1144037459110920199) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 8412724206189379584058) (lf 11342766245) (lf 11342766245)) (node (lf 14832836757) (lf 124809334456400) (lf 14832836757) (lf 14832836757)) (lf 2023651)) (node (node (lf 81605370651179753903570950) (lf 1135024762163740700) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688749) (lf 9372062995410194464846) (lf 62125695688749) (lf 62125695688749)) (node (lf 12839366271999406604316) (lf 9530114062) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3383707)) (node (node (lf 5972893719) (lf 8855364983772758523934) (lf 5972893719) (lf 5972893719)) (node (lf 1540272) (lf 9372063008604333998182) (lf 1540272) (lf 1540272)) (node (lf 1062975421309026468) (lf 103365099356196) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342661)) (node (node (lf 34636696870935) (lf 1116987273641672748) (lf 34636696870935) (lf 34636696870935)) (node (lf 13893198019) (lf 137999044706330) (lf 13893198019) (lf 13893198019)) (lf 7584194661) (lf 3408255))) (node (node (node (lf 1368199) (lf 86867458637852) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 9298086866831360507980) (lf 11745452171) (lf 11745452171)) (node (lf 119311441649815) (lf 6936642381429482881036) (lf 119311441649815) (lf 119311441649815)) (lf 16712130791)) (node (node (lf 3288473615) (lf 1144039658134208540) (lf 3288473615) (lf 3288473615)) (node (lf 16174686353) (lf 9371972927815693402198) (lf 16174686353) (lf 16174686353)) (node (lf 8523571287) (lf 103364025614356) (lf 8523571287) (lf 8523571287)) (lf 3293455)) (node (node (lf 50029859676187) (lf 1134993975838195742) (lf 50029859676187) (lf 50029859676187)) (node (lf 13758931139) (lf 15234859020) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243941) (lf 127555160834096) (lf 62129454243941) (lf 62129454243941)) (lf 3342681)) (node (node (lf 87421510402190) (lf 8855274920576303972398) (lf 87421510402190) (lf 87421510402190)) (node (lf 121509793800333) (lf 1044959918857977888) (lf 121509793800333) (lf 121509793800333)) (lf 15906676909) (lf 6040027141))) (node (node (node (lf 1646737) (lf 95663551791132) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 8855473095452583051340) (lf 97318390243469) (lf 97318390243469)) (node (lf 12691900407449987383320) (lf 792710505600253964) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 16712122600)) (node (node (lf 1812111379) (lf 9150359766565317345310) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1144039658134208602) (lf 1531963) (lf 1531963)) (node (lf 6510288929) (lf 118757322850326) (lf 6510288929) (lf 6510288929)) (lf 3244315)) (node (node (lf 33537319477275) (lf 9298239963929923944478) (lf 33537319477275) (lf 33537319477275)) (node (lf 118211393151171) (lf 124804502323220) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803301) (lf 14496235582) (lf 136905372803301) (lf 136905372803301)) (lf 3424613)) (node (node (lf 11208532131) (lf 1035923578652672046) (lf 11208532131) (lf 11208532131)) (node (lf 113813078204559) (lf 1044959919260631078) (lf 113813078204559) (lf 113813078204559)) (lf 16175194343) (lf 963865983540641799)))) (node (node (node (node (lf 548875) (lf 1008923970718318599) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 8265105217603160948794) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 124809334456382) (lf 1728595) (lf 1728595)) (lf 132506990739632)) (node (node (lf 24740957921293) (lf 1026933971449659420) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 1117005965339344974) (lf 97318524510351) (lf 97318524510351)) (node (lf 104576584816600607743361050) (lf 84671925010446) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 139104999932092)) (node (node (lf 10256777031044749778950) (lf 918821191442595870) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12685107373) (lf 9150666047623862812768) (lf 12685107373) (lf 12685107373)) (node (lf 1859747) (lf 10737877024) (lf 1859747) (lf 1859747)) (lf 3227961)) (node (node (lf 1302559) (lf 9298077842039919706156) (lf 1302559) (lf 1302559)) (node (lf 14564270279) (lf 16845553686) (lf 14564270279) (lf 14564270279)) (lf 1941675) (lf 3449251))) (node (node (node (lf 565253) (lf 1117018059967332359) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 9150611983537613340730) (lf 15637749925) (lf 15637749925)) (node (lf 120960776290452) (lf 1022438076188426328) (lf 120960776290452) (lf 120960776290452)) (lf 137455464104146)) (node (node (lf 113810124972175) (lf 136347495645212) (lf 113810124972175) (lf 113810124972175)) (node (lf 11216124826914795094032) (lf 1035945568885227606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138553499295948) (lf 82473304375316) (lf 138553499295948) (lf 138553499295948)) (lf 3260681)) (node (node (lf 3825475609) (lf 963857187716382750) (lf 3825475609) (lf 3825475609)) (node (lf 12617908384) (lf 9372081032898448162936) (lf 12617908384) (lf 12617908384)) (node (lf 108203214782563847118798886) (lf 11140530214) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663)) (node (node (lf 4228112411) (lf 9150593961442522431532) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921869) (lf 1130524463084568602) (lf 44535388921869) (lf 44535388921869)) (lf 8389501029) (lf 113258757996549))) (node (node (node (lf 598023) (lf 1080950779503951900) (lf 598023) (lf 598023)) (node (lf 26941055131685) (lf 9371909871923351961676) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108004270019068102) (lf 5903651734897633214476) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17114783959)) (node (node (lf 5435957261) (lf 1117024657037197340) (lf 5435957261) (lf 5435957261)) (node (lf 1540244) (lf 9298239994716249522262) (lf 1540244) (lf 1540244)) (node (lf 8523571231) (lf 127553281785876) (lf 8523571231) (lf 8523571231)) (lf 3227925)) (node (node (lf 85232590831888008332066826) (lf 8855446048566051340318) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369609413) (lf 1022407284896333838) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 14496235576) (lf 66527500754985) (lf 66527500754985)) (lf 3473755)) (node (node (lf 87046200935750735069642768) (lf 927837186790375470) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 990904631520952460) (lf 124805576065060) (lf 990904631520952460) (lf 990904631520952460)) (lf 9298240007367613317292) (lf 139646432673797))) (node (node (node (lf 7379454317793767374980) (lf 102260621656092) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 9372026965513663807564) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564384921) (lf 8560136003903971360780) (lf 14564384921) (lf 14564384921)) (lf 2056315)) (node (node (lf 14161191059) (lf 783713202621235230) (lf 14161191059) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 1144040757645852762) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555735073) (lf 720660606935629850) (lf 53332555735073) (lf 53332555735073)) (lf 3211553)) (node (node (lf 51129237069845) (lf 9372080983420424912926) (lf 51129237069845) (lf 51129237069845)) (node (lf 7896134315035445444742) (lf 124804502519828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803241) (lf 120959433146436) (lf 136905372803241) (lf 136905372803241)) (lf 3424615)) (node (node (lf 10773096719422698307588) (lf 1144009971320176686) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 130855776895118) (lf 1022438073504071728) (lf 130855776895118) (lf 130855776895118)) (lf 17114718439) (lf 112159112249420)))) (node (node (node (node (lf 1138823) (lf 123154362794074) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 9298122885732774887482) (lf 3825541159) (lf 3825541159)) (node (lf 1728659) (lf 16845930564) (lf 1728659) (lf 1728659)) (lf 958515)) (node (node (lf 81000834017446539126980612) (lf 1135020364117164060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 9150593980134220103758) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555816989) (lf 87970459942926) (lf 53332555816989) (lf 53332555816989)) (lf 140204511772910)) (node (node (lf 14429659287) (lf 9150503881753393463326) (lf 14429659287) (lf 14429659287)) (node (lf 2072765) (lf 9372081019704308629600) (lf 2072765) (lf 2072765)) (node (lf 107598678076771388835266596) (lf 10737926176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391803)) (node (node (lf 2214846491) (lf 8265105209906579554348) (lf 2214846491) (lf 2214846491)) (node (lf 15638143177) (lf 1022413882771505178) (lf 15638143177) (lf 15638143177)) (lf 1958059) (lf 3391869))) (node (node (node (lf 1613957) (lf 1117019159478976519) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 9298276008120105762874) (lf 3959791659) (lf 3959791659)) (node (lf 1761367) (lf 1044959922884509788) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 113811198828687) (lf 1035951066443415580) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702697) (lf 1144031961552732246) (lf 11879702697) (lf 11879702697)) (node (lf 6510305311) (lf 84672327663636) (lf 6510305311) (lf 6510305311)) (lf 3195149)) (node (node (lf 10805780631) (lf 9150548917749667250206) (lf 10805780631) (lf 10805780631)) (node (lf 13624729795) (lf 1022407284762116108) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 103365904662576) (lf 131407277777063) (lf 131407277777063)) (lf 3244369)) (node (node (lf 4228112399) (lf 9298239971626505338924) (lf 4228112399) (lf 4228112399)) (node (lf 51132727140365) (lf 1022413883174158368) (lf 51132727140365) (lf 51132727140365)) (lf 8389500973) (lf 136348368306183))) (node (node (node (lf 598057) (lf 927836086473162780) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 1144026463994593356) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108004270018969750) (lf 6493974566855176880140) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2023639)) (node (node (lf 9731956877) (lf 1144050653250650140) (lf 9731956877) (lf 9731956877)) (node (lf 1360022) (lf 9372081014206750490710) (lf 1360022) (lf 1360022)) (node (lf 8523472927) (lf 720658407912374294) (lf 8523472927) (lf 8523472927)) (lf 3162391)) (node (node (lf 837756402512576650) (lf 8486529181489698734110) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 56630687899719) (lf 124804099866638) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642281) (lf 107764756545596) (lf 66528037642281) (lf 66528037642281)) (lf 3244381)) (node (node (lf 10805829777) (lf 8265105211006091182126) (lf 10805829777) (lf 10805829777)) (node (lf 1062970472097415308) (lf 1022438072698765348) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7584211023) (lf 86867458637831))) (node (node (node (lf 1812062219) (lf 927853678659469340) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 963883575995449422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136903762043033) (lf 9395896332) (lf 136903762043033) (lf 136903762043033)) (lf 1007675)) (node (node (lf 945840594210685075) (lf 9150368773764572102686) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 137451571470490) (lf 1135043453861691482) (lf 137451571470490) (lf 137451571470490)) (node (lf 123709823844512) (lf 10335223834) (lf 123709823844512) (lf 123709823844512)) (lf 3195173)) (node (node (lf 18143888187405) (lf 783720899202629676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 15234924564) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 127556637229126) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539307)) (node (node (lf 125905692598437) (lf 8855473078959908634670) (lf 125905692598437) (lf 125905692598437)) (node (lf 62127843434573) (lf 124807857881144) (lf 62127843434573) (lf 62127843434573)) (lf 17114718383) (lf 963883575726948357)))) (node (node (node (node (lf 1597579) (lf 1117015861816655968) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1080966172667232314) (lf 7046766629) (lf 7046766629)) (node (lf 14564352197) (lf 1044959921408114758) (lf 14564352197) (lf 14564352197)) (lf 811059)) (node (node (lf 918828891447050372) (lf 1026938369496236060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071953480082866318) (lf 9371981930616901648462) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 68725987057741) (lf 9529917454) (lf 68725987057741) (lf 68725987057741)) (lf 140204511772910)) (node (node (lf 7895918115861830975622) (lf 927828390697353246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823216705567) (lf 9298276031209849946212) (lf 69823216705567) (lf 69823216705567)) (node (lf 130307497435301) (lf 8560280130087163756576) (lf 130307497435301) (lf 130307497435301)) (lf 3350935)) (node (node (lf 34636831121423) (lf 9371909854331165917228) (lf 34636831121423) (lf 34636831121423)) (node (lf 6107553867) (lf 124804905025562) (lf 6107553867) (lf 6107553867)) (lf 2056363) (lf 3506557))) (node (node (node (lf 319495) (lf 837756396002066460) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 927853679464792140) (lf 12550774955) (lf 12550774955)) (node (lf 5839052823) (lf 16846225512) (lf 5839052823) (lf 5839052823)) (lf 8523800679)) (node (node (lf 7600842271574581174406) (lf 1144037459110920220) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 132503030833321) (lf 9150593984532266614870) (lf 132503030833321) (lf 132503030833321)) (node (lf 8523620431) (lf 96766955749396) (lf 8523620431) (lf 8523620431)) (lf 3162383)) (node (node (lf 14563942553) (lf 1026907583170691102) (lf 14563942553) (lf 14563942553)) (node (lf 55530505183301) (lf 124803965648908) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 108863462883376) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211609)) (node (node (lf 87421577519247) (lf 9372080991117006307372) (lf 87421577519247) (lf 87421577519247)) (node (lf 100344827939107644646129676) (lf 124805307826208) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175177933) (lf 113258757996572))) (node (node (node (lf 1384583) (lf 1080958476085461020) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 8486529206778466173004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526426882073) (lf 8560009903114404757516) (lf 66526426882073) (lf 66526426882073)) (lf 13872496543863466164280)) (node (node (lf 11879456909) (lf 8264916051025648255006) (lf 11879456909) (lf 11879456909)) (node (lf 16510140566) (lf 1117015860944044122) (lf 16510140566) (lf 16510140566)) (node (lf 6510321753) (lf 103364159832086) (lf 6510321753) (lf 6510321753)) (lf 3293463)) (node (node (lf 102264984453258) (lf 8855473070163815612446) (lf 102264984453258) (lf 102264984453258)) (node (lf 113812943986883) (lf 16845488142) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108608659625) (lf 8560280145480326545468) (lf 128108608659625) (lf 128108608659625)) (lf 3318163)) (node (node (lf 15100813457) (lf 9298122879135705120814) (lf 15100813457) (lf 15100813457)) (node (lf 44535523106831) (lf 1022425978204897318) (lf 44535523106831) (lf 44535523106831)) (lf 7449927727) (lf 1035914782559158279))) (node (node (node (lf 13624254603) (lf 1026932871938015260) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994347) (lf 8855401038958056620110) (lf 34637904994347) (lf 34637904994347)) (node (lf 16711885001) (lf 127552744914956) (lf 16711885001) (lf 16711885001)) (lf 2072701)) (node (node (lf 1243008891927830532) (lf 8264979101420431556638) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1548349) (lf 8855464099248444571744) (lf 1548349) (lf 1548349)) (node (lf 123709823844512) (lf 10335420442) (lf 123709823844512) (lf 123709823844512)) (lf 3375405)) (node (node (lf 51129505521677) (lf 837764094731173932) (lf 51129505521677) (lf 51129505521677)) (node (lf 7047028807) (lf 1022405086409916438) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 120960775323736) (lf 909387) (lf 909387)) (lf 3441009)) (node (node (lf 10846892702916925472774) (lf 9372062977818008420398) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 62127843418185) (lf 127558583386168) (lf 62127843418185) (lf 62127843418185)) (lf 13577312605488510992464) (lf 1008919575289135182))))) (node (node (node (node (node (lf 155655) (lf 117653784674309) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 927843783860142138) (lf 127005338427555) (lf 127005338427555)) (node (lf 101553901283135817486237712) (lf 1130524465366270012) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1085498367919587504)) (node (node (lf 13624369291) (lf 963883575726948380) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1026933971449757774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6241869851) (lf 82472901722126) (lf 6241869851) (lf 6241869851)) (lf 114852565098911132447113276)) (node (node (lf 10256524826167014998022) (lf 9371783745845017919518) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1548475) (lf 9150621011627589025888) (lf 1548475) (lf 1548475)) (node (lf 1876195) (lf 91270202834976) (lf 1876195) (lf 1876195)) (lf 3244337)) (node (node (lf 51131384569869) (lf 9371783753541599313964) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047094345) (lf 1022435872735952918) (lf 7047094345) (lf 7047094345)) (lf 1941731) (lf 3252619))) (node (node (node (lf 106501) (lf 1144037459715145824) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 9150593969139103825978) (lf 11879653543) (lf 11879653543)) (node (lf 14564237461) (lf 127558583386192) (lf 14564237461) (lf 14564237461)) (lf 2023635)) (node (node (lf 81605370723237347941498886) (lf 1144031961552699420) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688745) (lf 9372081009808703979598) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101305037) (lf 118756785979406) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 2214797333) (lf 9150512888952648220702) (lf 2214797333) (lf 2214797333)) (node (lf 1540256) (lf 9372081023002843512934) (lf 1540256) (lf 1540256)) (node (lf 1892455) (lf 11006509092) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 2080595991) (lf 1135001672419590188) (lf 2080595991) (lf 2080595991)) (node (lf 13893197963) (lf 1022435873004388378) (lf 13893197963) (lf 13893197963)) (lf 8389533805) (lf 3441023))) (node (node (node (lf 1630343) (lf 1008893184392282140) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 9371873843126332932172) (lf 12550758563) (lf 12550758563)) (node (lf 135804250415255) (lf 8117234002149041668108) (lf 135804250415255) (lf 135804250415255)) (lf 16712130775)) (node (node (lf 5435957263) (lf 1080990361923141660) (lf 5435957263) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 9298194958719975735382) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619359) (lf 9932619796) (lf 6107619359) (lf 6107619359)) (lf 3326223)) (node (node (lf 50031738724379) (lf 1144001175227154462) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 16845471756) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 12616958008) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 1318945) (lf 918829987535618094) (lf 1318945) (lf 1318945)) (node (lf 130305886822541) (lf 15235022880) (lf 130305886822541) (lf 130305886822541)) (lf 16980484301) (lf 125353386082332))) (node (node (node (lf 1384601) (lf 1008901980485435420) (lf 1384601) (lf 1384601)) (node (lf 130304007577765) (lf 9150621000632472748108) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101272279) (lf 96766418878476) (lf 15101272279) (lf 15101272279)) (lf 16712122584)) (node (node (lf 1812127763) (lf 9297933719155262193694) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665770) (lf 1080990361923141722) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510223393) (lf 120956346138646) (lf 6510223393) (lf 6510223393)) (lf 3277083)) (node (node (lf 51129505521691) (lf 9372026940224896368670) (lf 51129505521691) (lf 51129505521691)) (node (lf 127007486173379) (lf 1022420479438716948) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789388489) (lf 14764703806) (lf 132506789388489) (lf 132506789388489)) (lf 3457381)) (node (node (lf 11476983971) (lf 1080959575597465646) (lf 11476983971) (lf 11476983971)) (node (lf 130855776895174) (lf 124806381371440) (lf 130855776895174) (lf 130855776895174)) (lf 17114734831) (lf 95666572050478)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923973335646294) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 8486466146488078221370) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 1859646) (lf 6107619411) (lf 6107619411)) (lf 974965)) (node (node (lf 42333143965709) (lf 1035941170838618140) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 1135020364117262414) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810525) (lf 6493974567954688507918) (lf 1810525) (lf 1810525)) (lf 1139548160517701820)) (node (node (lf 10256777031044682629126) (lf 8265060166213724373022) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980091067) (lf 9372026976508780085344) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 8117414157129253093408) (lf 57731139018789) (lf 57731139018789)) (lf 3309881)) (node (node (lf 18144022454295) (lf 927836087278747692) (lf 18144022454295) (lf 18144022454295)) (node (lf 15638012103) (lf 1022405086678351898) (lf 15638012103) (lf 15638012103)) (lf 1958115) (lf 3187075))) (node (node (node (lf 1155205) (lf 1144039658604183652) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 9371981919621785370682) (lf 15637815465) (lf 15637815465)) (node (lf 118761350267028) (lf 1044959922616074328) (lf 118761350267028) (lf 118761350267028)) (lf 8389599349)) (node (node (lf 113811198713999) (lf 138546787336220) (lf 113811198713999) (lf 113811198713999)) (node (lf 11216124826914660876304) (lf 1080981565830021206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6510305367) (lf 5903651739295679725588) (lf 6510305367) (lf 6510305367)) (lf 3293449)) (node (node (lf 5972959257) (lf 8265105202209998159902) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 1022398488668962828) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 103365233573926) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457357)) (node (node (lf 34636696838159) (lf 9298167914032467279916) (lf 34636696838159) (lf 34636696838159)) (node (lf 51132458688581) (lf 1044959918455324698) (lf 51132458688581) (lf 51132458688581)) (lf 7315693645) (lf 125353386082309))) (node (node (node (lf 204817) (lf 1116979577059786780) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 1008918473160212556) (lf 33538393350181) (lf 33538393350181)) (node (lf 972895731106496662) (lf 6936669403027247153164) (lf 972895731106496662) (lf 972895731106496662)) (lf 2089207)) (node (node (lf 3288604689) (lf 1135039055815114780) (lf 3288604689) (lf 3288604689)) (node (lf 1343636) (lf 9372026971011221946454) (lf 1343636) (lf 1343636)) (node (lf 8523538511) (lf 5903651740395191353366) (lf 8523538511) (lf 8523538511)) (lf 3277077)) (node (node (lf 85232590957989897410068490) (lf 9150593953745941037086) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412634141899923931268) (lf 1022413881966198798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 14764703800) (lf 66528037642341) (lf 66528037642341)) (lf 3490139)) (node (node (lf 10625756950164884619280) (lf 8855364992568851546158) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1062962225558880396) (lf 1022420480512458788) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1957999) (lf 139646432673799))) (node (node (node (lf 1138699) (lf 1008908577555300380) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 9298276018015710412876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709622509769) (lf 103363488743436) (lf 123709622509769) (lf 123709622509769)) (lf 1024123)) (node (node (lf 10403111059) (lf 8264925058224903012382) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124557991190806554) (lf 1117024657037197402) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287299617) (lf 8117288053041151606810) (lf 53332287299617) (lf 53332287299617)) (lf 3244321)) (node (node (lf 33537051025421) (lf 6862972516317008347180) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 1022435872601735188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 127556503011396) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457383)) (node (node (lf 11611185315) (lf 9150593962542034059310) (lf 11611185315) (lf 11611185315)) (node (lf 130855776862350) (lf 1044959919931719728) (lf 130855776862350) (lf 130855776862350)) (lf 16040911055) (lf 1008918475643289676)))) (node (node (node (node (lf 1204359) (lf 136347495645191) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 9371909862027747311674) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 124807857963078) (lf 14430134467) (lf 14430134467)) (lf 974947)) (node (node (lf 112709673787531) (lf 1144027563506122780) (lf 112709673787531) (lf 112709673787531)) (node (lf 792729753094504590) (lf 9298167932724164952142) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 68725718605901) (lf 91268994875406) (lf 68725718605901) (lf 68725718605901)) (lf 140204511772910)) (node (node (lf 10671546515) (lf 9298077834343338311710) (lf 10671546515) (lf 10671546515)) (node (lf 16980091053) (lf 9298194966416557129828) (lf 16980091053) (lf 16980091053)) (node (lf 130307766132933) (lf 1044923081460154400) (lf 130307766132933) (lf 130307766132933)) (lf 3473723)) (node (node (lf 18144022421519) (lf 8412679162496524402732) (lf 18144022421519) (lf 18144022421519)) (node (lf 1663051) (lf 124804904976410) (lf 1663051) (lf 1663051)) (lf 1859787) (lf 3416479))) (node (node (node (lf 1105927) (lf 1144050653250650119) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 9372062984415078187066) (lf 3959808043) (lf 3959808043)) (node (lf 5973401671) (lf 15235514460) (lf 5973401671) (lf 5973401671)) (lf 8523817079)) (node (node (lf 6420178585566483398790) (lf 1080987063388209180) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 8412724221582542372950) (lf 11879702673) (lf 11879702673)) (node (lf 6510272591) (lf 6936696429023057936404) (lf 6510272591) (lf 6510272591)) (lf 3244301)) (node (node (lf 14563877015) (lf 9298122870339612098590) (lf 14563877015) (lf 14563877015)) (node (lf 14161600707) (lf 124803965452300) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 11811668016) (lf 135805324288199) (lf 135805324288199)) (lf 3260753)) (node (node (lf 88521357615255) (lf 9372026947921477763116) (lf 88521357615255) (lf 88521357615255)) (node (lf 51132458639373) (lf 1022420480244023328) (lf 51132458639373) (lf 51132458639373)) (lf 7315497005) (lf 86863432089605))) (node (node (node (lf 79791760605869320014184452) (lf 963864884028997660) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 9150593979034708475980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1108003719927611542) (lf 6936696424625011425292) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2039929)) (node (node (lf 10805715087) (lf 1144052852273938460) (lf 10805715087) (lf 10805715087)) (node (lf 2015398) (lf 1026943867054456922) (lf 2015398) (lf 2015398)) (node (lf 12913153246644708950046) (lf 87970996813846) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3211543)) (node (node (lf 86871821664394) (lf 8855464062964560855070) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630687948871) (lf 1022435872199081998) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 108864268189756) (lf 132506789404901) (lf 132506789404901)) (lf 3342685)) (node (node (lf 123705863954577) (lf 8486466139891008454702) (lf 123705863954577) (lf 123705863954577)) (node (lf 1695823) (lf 1044959919126413348) (lf 1695823) (lf 1695823)) (lf 7584210991) (lf 1008893184392282117))) (node (node (node (lf 9597722763) (lf 963882476215304220) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 8265105228598277226574) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272265) (lf 118756651761676) (lf 15101272265) (lf 15101272265)) (lf 2072827)) (node (node (lf 1220629) (lf 9371729702649489375262) (lf 1220629) (lf 1220629)) (node (lf 1126003273486385306) (lf 1144050653250650202) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709823844512) (lf 8117414153830718210074) (lf 123709823844512) (lf 123709823844512)) (lf 3227941)) (node (node (lf 33537319477269) (lf 8264925065921484406828) (lf 33537319477269) (lf 33537319477269)) (node (lf 4899528773) (lf 16845537300) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579047833768) (lf 14496235600) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3285391)) (node (node (lf 15369347237) (lf 9298194936729743179822) (lf 15369347237) (lf 15369347237)) (node (lf 62128917192783) (lf 15234367544) (lf 62128917192783) (lf 62128917192783)) (lf 16040714415) (lf 963883575726948359)))) (node (node (node (node (lf 1335443) (lf 1117015861950873696) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 1116994970223067194) (lf 3825606697) (lf 3825606697)) (node (lf 14564352149) (lf 15235334214) (lf 14564352149) (lf 14564352149)) (lf 679987)) (node (node (lf 918828891648401540) (lf 1035945568885194780) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071953480082833550) (lf 9150666037728258162766) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53332555702301) (lf 103363622961166) (lf 53332555702301) (lf 53332555702301)) (lf 3195139)) (node (node (lf 1677910037) (lf 8265069173412979130398) (lf 1677910037) (lf 1677910037)) (node (lf 69823216607263) (lf 9372063007504822370404) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062977070778040516) (lf 120957017227296) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3547567)) (node (node (lf 2214846479) (lf 1008900880974168108) (lf 2214846479) (lf 2214846479)) (node (lf 13893214411) (lf 137999044558874) (lf 13893214411) (lf 13893214411)) (lf 1663147) (lf 3539325))) (node (node (node (lf 581639) (lf 918821190502694940) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 8265069198701746569292) (lf 11611234443) (lf 11611234443)) (node (lf 119311441748167) (lf 78074720927756) (lf 119311441748167) (lf 119311441748167)) (lf 8523800663)) (node (node (lf 1187857) (lf 1035953265466703900) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9298167937122211463254) (lf 11879686289) (lf 11879686289)) (node (lf 6510207007) (lf 990873288056438804) (lf 6510207007) (lf 6510207007)) (lf 3211535)) (node (node (lf 972865490711134356) (lf 1035914782559649822) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11953832472922519257092) (lf 1022435872064864268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 11811815472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993)) (node (node (lf 87971601793174) (lf 7896044228741662457902) (lf 87971601793174) (lf 87971601793174)) (node (lf 112713566560397) (lf 1022435873407041568) (lf 112713566560397) (lf 112713566560397)) (lf 16175177901) (lf 117653515763717))) (node (node (node (lf 1646727) (lf 1144008871808172060) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 8855464088253328293964) (lf 97318390292645) (lf 97318390292645)) (node (lf 12691900407449987498056) (lf 87970325725196) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 13872496543863466033208)) (node (node (lf 11879587985) (lf 8412490003615593103390) (lf 11879587985) (lf 11879587985)) (node (lf 171527639466008) (lf 1135030259721961562) (lf 171527639466008) (lf 171527639466008)) (node (lf 6510321745) (lf 10066837526) (lf 6510321745) (lf 6510321745)) (lf 3326231)) (node (node (lf 837756402512576650) (lf 9150620975343705309214) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 118211393167559) (lf 1022401787740766228) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 120958896275516) (lf 136905372803303) (lf 136905372803303)) (lf 3342687)) (node (node (lf 1008894837821472912) (lf 9371909855430677545006) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436465167) (lf 124805710479398) (lf 5436465167) (lf 5436465167)) (lf 8523735119) (lf 1144001175226662917))) (node (node (node (lf 10403045515) (lf 1035940071326973980) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 9150548944137946316878) (lf 34637904994343) (lf 34637904994343)) (node (lf 16711884953) (lf 81373390077966) (lf 16711884953) (lf 16711884953)) (lf 14020088513050675347548)) (node (node (lf 10268876947) (lf 8486340030305348829214) (lf 10268876947) (lf 10268876947)) (node (lf 33539064438813) (lf 9150612004428334268512) (lf 33539064438813) (lf 33539064438813)) (node (lf 827491) (lf 118757591285786) (lf 827491) (lf 827491)) (lf 3440941)) (node (node (lf 51131384602653) (lf 8264979109117012951084) (lf 51131384602653) (lf 51131384602653)) (node (lf 5436416069) (lf 1022407285433204758) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 127557845188696) (lf 811051) (lf 811051)) (lf 3457393)) (node (node (lf 11342766243) (lf 9372080992216517935150) (lf 11342766243) (lf 11342766243)) (node (lf 62128917192781) (lf 1859640) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992432) (lf 1026933973798649934))))))
set_option maxRecDepth 524288 in
private def p23855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b21b7c33506dd399e31286629ccb020c05c4b478a12082c5a34e638ce619c457c4ac78c7a18fc5634d3199420a046984e619982058467a46478c8e199a72fc64708d6199a4fbc5e10bb227da72ec411085d396e1c683910671390e2408e429cb305840ba8c509caf04dc3334e558bd2394e1cf83ec9ca3044416c46a58cde1a92701c2b91c05386611b8e189c9f192416b4e1986363862726c1d9065538662f086938cde1a4a6dfc6330b5a1a0633786808e031e043804ceb82d22e3a341c66f0d052d1e2af86450fdd206665d8c5f02d233c23ffc5e90c1118162af85e50c091a4e3408dbf0d251fce3898c5702d233aa389c16102ea313a352c6a50e2510fe21f862c8fe308445f247ef8bca14fa3f6c5eb057218123b3c6490cc91cfe3c0876682b7056c018802f006a19e4314859b079e1fc439f87f30fda12cc3f7473f805e00d439f47f188f210ba39fcc2b182a0ecc5a346f58bb214aa355c7870d56015a336c739039a1c74379447588120b6e70c805682b711d43ff87f10ada1644304815b10320b6c2a1866d0bf21cfc162806d027639320f6c0570dea07b2726c6330b5a13fc16782cd03d20bf428986811c971d943c687988e7f30ac3118e471792034432b8c33070a04bc27784090e6a1e1c39f846488eb188c3ff87f10ada164430482db0abe199c6158e4b08ea01b406c83df16b9392e61583d706e60f6c6104e49888a070a723ce230ccd391639d86d58f1e1b52721c48300d939060e68e2d9c5a1b6271fc73d0d971e443654e3d8dde0742362c7090eba1b1216dc0450086188c16d4e3b81c6042271cce39095e12c42598a829c7338e454c84c3158138e626284c914ed38de54284cf155138d655a84b7152138ce25c84bd14e920662c888190c111c1e38687069c4f2c543c2ce2715bd18863c687850c4138c63c3873e9c5f1bac35ec78f0d7938b63c386ee9c57385c57c8aa709862b5270bce2b1c2e2aca715c4c5099e2a3a40cc8191c53188c33348198fe215b433c881908f22c5433c8af90b36164425884af154e2b541f383ed08ea03646d5481988f22062712c7330d6b1e4435a48198fe215b43ff859b0b22389456f8819097a12e45478ab307da11d406c806c9c4b1ffc2598e2508ea389e2628abe9c4b20846e14e23827a037c036482f8086011416d47ff8b2215ac30147f18c4619920adc6230cce20bc0ad813d1791056e41786230cca15ac2b6815b1792166c2c8860918561fc406f806d1b56010461083eb16ba0f743ff482f82b620bc71186230cce11e42358ad7098a2ada711c4e7185538862598aaa906311fc333482f8c46199c23f867902b6188c332856b106220bc2c88dc30c111bd637a86a89c3f1194356c0570d5a1d0270cce190d5538761c2812f09de11942058e1b8e7e38663c387348fe330ac2cd8035005e0f3c60a8b4707661fc237bc7870ded056e31185650cc905660ad801902b1385e2648a809b870b14161806c8d2f08640f6464b8cf2192c2f686969b4b19dc6e147a18cea051c24c8da48e371c7c38d476f8f021dba349c7a10e2619c4349861905cd38566cf87929c2717fc15182989c23090c17d4e0f86ae14aa345c5bb0d1538361cf83ca9c170e4c03646e18f1e1b82704c6f11c0f1ab402b470d8f0e1c32702c22d0aed1d0e3a1870f8eba1c3a701c5eb0c111dce3b985828d2b179c34a47958c9a1a52350c6a10f2938061fa86008d4b1a943c986809bff02d41f64dfd869a0f2a3a3c7a30e8d37ee032806903bd360e1b58d829bf317a43014d898cf636226fbc24902a60bea6fac2a306450bd633d82f49be7104c20a80248ae319ec2b84df18cf61a7222ac65502360b72227c4550c4e113a6f7c3a7074a00926f6c6710cfe371c6f5c6710c7a1764349452f8a0214ba6f4c5090bde0dac32885409bcf08a41128520861716ec1854de58a121434106430b8cf60c2c34547718d4a1dc42c1474f8d0e160c3c987a30ee11a8e351874e8e931e5c3a44de3847a363a6f0c3a3074200926efc02102ad37762a2852c9bb7142c286802485f719ec17d472f8f021cba6ecc5ab07ea0e6404883ba9baf17fc6eac7950f2e1dea6e9cd850ef137462e98dcf8ce21a4a6e6cd15198e05d46384dcb816a090c14e4dc98caa046c16c4dc79b7e1e823b6c78d0ed937162c1874d0f021dca6e1c4a90d1137063a38dbf8f461e4a382c7810e091ab63bb86ac9b7b18b407882d89b770cc41b74535808a14d4148820c813300bc13480989b731b2c3c886ec9b6f195408e4d838ca6360a68bc389070a345a6dac1e503f136ce0238335073e0db26d8cbbb06f22ef26d7c38b079500060068001067d3416110821d1a0936b610f82de9b57011c1c7806c9b5334842fd8d189b4f00bc04c46f58f221bd26d2c2ed0c3e12326d1c6770b821a2a6d0c5f707e1367e3d187129b3b367457341ff83fe0b5a17bc67b047a0c2417b4d958cee365212ec5b704b936762598b2085e719ec185868b0b1a0bca6cdc11b08a1147e283851e9b331b643c386c09b2f1954316468d8cee1a326cac5c90d150d1e1a380249b2707dc6c8c507069a14926c7c67b05e536363d287158f2e1c5212ec09104b9362e33b868a9b13090c1794d878d7a1e3c398469b8cf21a6a6c2c7a30f41360e28485f1041615022b8c64f0d3915be2b7806b0ae1) (q (ReplayFast.packedGroup 6 0x18b2765c07701aa369c04d8d8d016e0e7c2fb8eca9ea71c243634db7826636dc3164f518be20a627a7c01b01ae06ec10280b69e9b055475c80b69e97038c07d43d58b0a164c1e743cd87aa162c1e64f4987920f042d0466d81a219b42024f47848e0be27a2c5c50a413d0e06886ef0e6a0734202818d07ae36327a0c17501f13cfe072816101f13ca61c985bd1e510fbe2dc857487d30fa41f74f3d8aee3cee03384849e7301842424373871e0dca79bc5850b260f42765c5cb1d953cd621e8ce49e6704f424243418a8a0d026ebc5a71bad3cc632786989e5f194c2f8820b0a7d3cb632c82e09e571214322862c883b10743164f298a2e0d3a793c6d902153c9607180f89e473b8c07c4f2181ca05a407c4f1f8d861d6a78ec07901353c6e04281569e3301c405280930d6a1afa779c0f91de6042278bc071014d3c1e78386c08dcb039c0a681090db21b92359c14d0dc21aca6c6c07701aa02e2173cd8d05cd375e6eb867e9e2b125c24d887a9e27065c0908f0901ce1b0436c81089c1700d47054b69805200b45b44f118966274a787cdf3085d3c3625c84c515ad3c2e06280c31a113c2603a80a4991f03440638c8e9e0f1b640834f058ca61502781c385184d2f8660c8be10a5230ba780c41708a11e1e1c587869c4309940fc4ab7958a388455b4eff803a369a77ec3051df716d43424d978cf6365a77cc23d05f1062e048818a9def036c04f40bd81ae02f277ac5ef04121502779c6cb0dad3bc62f785a09ddf01e40ab4eed80fe055a775c0d5013d3ba60d18c909dcf08747034ee58c5e1a0a771c6b90d9d0b7610582dc9c4b389404a4ee18b661a1276fc0ef02393b762e483171b153b6e0f485129db317bc328836b0a793b5e1ca85789dab0c1c1934ed38c92199a768c0df03bd3b3e18a8d8a9d9b08ec14e4ecb847616824c5c5b313153b266f785a088e311c43234ec7873e3a762f78e9c8c87190c34c4ec58b6a19fa761c3070d3616546c749f58bc227d2760c1f70a41262e2da898a9d7f092417c4ebd8a8614fa75dc1f70a493ae61218e9a9c1338240e54eb781b60f3a75ac06300ce077a759c065069d3ac6208842c9d5f0d9c0124ead8d961a9a755c23505d53aa62fb85a09d4f16b4319867e9d4b08f474d4ea3848e3a861248df29d3f01ec6d34e9d86d60f9a74dc3071b1d15662ac8e589d331c7c39a4e9788b2196a74acdc70d013a4e198836c9c2b1a0470a82e89d2310442154e8f831e337a746c35107cd1c9619f872500ad3a2e2e086888697170c1a5851e9d1301fc05b447d88fa199a743c6a10f113a161cc874e9d07129c2794e81894e13f273fc223042a1dca007c00f0d7d39f608586d50d3d39ee253834d1cf31044233842a9cef0e7c6fec5c3094e37f273ac5c31bf939ce03f80b89ce30e7c1f34e6f856e0ad403645f58bea1e52736c5f50d3539a62d9867e9cb3170c1a6851e9c7717046d24e1d9c2a0baa2e3c5c71b15383e2f987949b37171c25586888e9f19bc11b83030e9d1e8e64a8199190d1bee117857285770afc15d806c855f1aa437d82ae8f4316cc24e8dec8f2f16b43434791846e0bba3c7c22f0aed1e362f9869c8f17036405e43e98b260fa23c3c33106e11e060208e6c8eff0e6c3d0477781a238723bac6411c1d1dce2808e688ed319546cd476582f23962389c1770e251d8e01d8e3a8deb140437a469780561a5a175c67505d5144627f85108a5714042954341805a0d0219fc02d067d025601380948127009c049410b8076042a084c03b0211043e01d810e821b00ec08641078076041a07dc02901f5028e01c80a2814f00e405340a580720292055c039015502a601c80a883fb00f40fe40fd805203f207cc02901f10d6e01f835a86b300fc1ac452d8a0214b23b0c7970ec51cde3d187688d731ddc35c46c38eee1b0a395c7770e6d1ca63bb872a8e471e1c39146d98f0e1b62366c7870d991c7e3c387288e071c7c38146e98ec21ba23afc7810ee51d763c0877e8eaf1e343c547458f1a1d9238ec71d0ebd1ce638e87568e4b1c74392472d8e3a1d12390c71d0e711c2638e872c8df71d7438446f98eba1bea007c791001d1b8e3c887208d631e4437146af8f1e1be22c1c7750b05015e35880568d531abc02b46a78d52015a34fc6a700ad003e34f800e9bbb17442808ddc85cf19d417342ef8cea0bba174c67505d10bb633a82ec8cff19bc33f46878cde1a1a342c66f0d091236339848c8a2713fc289451589fe14521b7c04706dd39960208e649cb7142c72d47ef8a121fba731c5bd0ffd056e33b815a8d1719dc34546958cf21a523cac6790f2936de0218db68a6b089c29a409981ba02626f3c5071bcd36ee0238dba9b9717dc6e54db5844a36d2106c04504190dc6023837086db011c1b64373808e0dca34cc6790d311a7633c869c83f300cc0fc409d805e027204dc02f01350ce628583388177010405d45418a12150208ec043023902f602080bc816f010405b40b9808202e204fc02f013d148628385208a47141c291453f8a1214fa29ec5090a790d3e01a834e85f319ec17c45258a0e1492347c6770d1d1a2633b86889bcb19bc7314c63808a3792129c253049e318a736c0b70102020e04185a0866f0dc428583370c5910662cc8249048e18b420bc41708320092735c5990b2e02246ed4e698bb2) (ReplayFast.packedGroup 6 0x3906090818f1c820422387c70f0db93f8606083b307be3c627efc1b71dbd3f7603880c1014936e60718db89fb701dc06a809a9fb310f41ac4fd7845a36aa7eac4050e6a1cc439186bd067e00340524fd3801a024a008c011002a01b27e8c37907b6101279fc3b701250cce199834e8e4b00fc19787248e87049c79f407b80f601f42d040078052074437686ef0d961aac00380f885c711943a182e29f9f0f740524fcd83463c227d5c0291f553f2e0dd8eca9f9312a43464fc790823f1642284c910a53f0e06a8da69f83104422b4e25805e036c036472786fe031c1d980711c4a101a371c377065e0d6419f86e30e4d3efe31786809bf316e46fc402380460d9c1064fbd80ce01a429c85769f771aa47dcc70f05bd3b9e015812500760e247734fb78242039c0c78e41020d38fe09580f91c7e11827dac21b05bd3c4e08f80e3034e05b477940058e52381c0028358902f033c40b428d81020a3405d4db982f207346dc80f8988301d405147138e2631040b28c448ed710ec5c547618ec21daa061c0c31e253ece5d384ef17453ec60618b549f5f17ec5de4fad8c560cec2174a67823e038c08347f18a8a299a10bc2170fe22f5a7d5ce070d9e03e27d4c0d500ee02da5e5c4ab069d085e10e8217179507b60f081ec96cf22cc45c487d90fe151c43e4b2f965e2ce40ba8b66965f05dc5974059802a016404d4fa791822eba7d2cc2709de30ba7d1c07701752cbe0bd8b2e97b72f6c5f7821317c92f6e110821717b53e8627384e518453e7e5b784ef16d93e7636d81089f372ef40b08ba29f331d7c38b82ec9f2f230461d4f2d85022d62722c5fb17d938de0bc8b889183141c28488c09bef163c2cb83e717060f6c21b8a7516f2121c5c44ca78212232672284609183232446088bf8a96153c45f48b58e821192459c5070a1222d42a388b297ff2fec32c8c2c960b2bf457d854f16092bf62a3854b15f9231e61d8c310cb22ffa460c5070a12231c2a388c0993b02b41f64c7f98fe13bc2768c2c98ff30942758c22919b30c461484ef178d1ed601887b49193141c28488c3918623342a288c885d31e9438a82e8906f141c284805f00ba15ca3f4cc3502ce1fa240bc6ab1f311fae3488e391c6d1fa65d78c3502f205f45b98b430f6b03ac03c8dda8e7b174c31b8dce8a7713142598a0c8897282c25c8a18809300ec0248c86866f1ab423042e18d521c3c6d6404d8b0a163414e404b8b8a147a024c03f19462d745ad844b0092012c01e8c97007e328c0218b5d16b60b4c6de83370c5a327429c853b0412104c655836d0cb2329c20f82cf006637bc1f64049800e01241708103009a31fc39e87118d9603ea170c2e10f6a012c01e8c97007e328c0218b5d16b60b4c6de8ca1066e18b408e820b0412192c20987e9004a20dc18d8df70fd51b4618382f4809b01240268135026e325465384e508c90b86025803d192e00fc6518b5d16b6112c7cd404b807a325c01f8ca3071a012c7cb82e0809700fc651838f19560e3465380070092012c63f80fb0da21c3c7968c9c85c3327401f8ca3071e32ac1c68ca7007a325c024804d00962d745ad865905a60b843e5862d0e2210843968817195212542324f9b80860b4c3328539066d112e224844b0c593e6637781ce9f2f0b4c3334f9581ba369a7c9c65305b13e461238d8e8a4b1494116851e9ecf18c47b34f8f8b7a036c1e84f8d81ae3a227c5c4c510c93e26266883a9f0f07647c2c46709f5365e2088d9692df16b42a3896e9f0710bc1e2842c8dcf1b0c3734f81882218b2306cdc30c1718342c2860a9eff16f430147758a021dd22b8c5e70ae13df609a811c9b8337042464f7b8cfe3a1e743865a90cf12bc4334f798c9a1a627bbc52b0cb60d4422c844c8be717cc34d47378e6e1e4a7aec79b0eba17f23b4c8651eba219c3b484c510c51da620884670ed13dd61b5865108991da62628863099a1da441d4e3d8d5638f27b9c6491ec93dc62a7865a9edf0cec2884f6d8abe1d9a7b2c67b0c593d7e0fb8f5986260b2a3c4c7890a253d1e32a82d89d771e2432d4ea18b7636926c9c5570bca180a34ac64f0d29278e2f38794938f0c5434649c38a860a8c2ff49c18a8639624bdc6530c5925e60ec84f8857f09c413a82bf013525de7a38ea105f125d62e58d928c8f169c3238dbf0c660c14181867f09362704752897492df1ea439f87e78a2607a416546478c8e1f9c17e83050606270c4b781f705951f9e7ac85a70d0a1a04247849b09461f9a4b9cf5f0f51191e183864692e30d342e18525059210c2323cf590b4e191c247849b094625c434087e78c5e278c4e3834d0b86149401981f113c21f9c4f48479085610546f08f6492e3128c24d830512e2378c4bc497192e63a944b84973869a170c75d89748c8f3d642d386850cfe0c14317897b1bc625dc23c864712e613144ba4f6b83ee1714138497b9bc625ea3bdc7610ef53da62a785130f1219727b3c54f0a211e263b087889db71cfc76d47838e061e0a7b2c5c307953d8e25083030d093d862a285109ebf1d742ff4f598b4e3d7c7ac86849ebf169c17e8f5d09420c1433f8633059612cc4ba81f713c53d7625988649eb7192416c4f1189723c427acc4a1092621927abc34d08613b062e28ec09b3b36745824f55850a07f2778c37106da36cc77840f181e2))) (q (ReplayFast.packedGroup 6 0x43b612f82670b4143ae2df8e02a1d323e476c88fea1cf196c22c84f4a1cb167414e4df58ba237d2871c54b0de9438611982a520fd15060a3893a86d30da42a0507d8b4e19fa7b5c2b11ed5081e12082069ed708ec7b54ebb8a9e3aec7b343998cea08d41cc907ca1bf152c2954e638582398a042c08502b94376284856f187514f6329853ca1b701e47f450d986361cf2174c143063a0ba46e750d78b5616a44c450d5816a17dc6ff859f0539434e6da82d4a1a3071c1955097873a425a867c0b5038543362dc851ea197081416b50c98bb214ba863c4c5125d431618d90ba9c3b387434150c3846e0bb257dc54f15f5430611887169beb152c6fa85fea0c708ec1589062a17f089c163504f9b0a1bf2099c133209d42f62698aa8a17717846e747ef8ca61fba852d0a5215d42e6112820ca16b42d485c84d5099a2a1285ccae109962a6285bc1c3037e01fc05d50b592a624ec264891e812b01c40608094a167347c665817518f542c664f81b119b942be2de9080a15b0e7c1e750ab810a03ca854c18118991e0606b8780a14f155c797482f8c4a0bec0a9882f02a2376a20cc655083142967e183eaa1471b3439a50a193da082c576453d8bde14f284fc5430cd5270e0a481431161081e10389c2a13b170c1e7509b870e1aaa84cc3990ebd3a162d985e31d09425e2f1875ea12b01140238540a0f3174483c43bb87360eea849c1e5041914b62e8854b0c7214b2717ce2f039942462a586390cb9408e1fa9022a11f1a3c37e508d80f20572845c7351fa142262fb83e6a10f034472040f381e605723bdc77b0bf93af60a38946850f1c143ae82870bfe07ec75e50858286052445743ad875a1802841c39109e942061cf83d0a0ff02442db825a9987330c63581751a1d41f62db875ea0f706040c18d0e9c03175470050798a9617fa591c54f16453da62d28f68a0ef0e6c246507580f6026a6f1c2bf00f209d2188c3111bc541ce1cf8dfea0e33f0c1e7506f81ba027a836c58520d7164c1e550698bae17fa833c6450a7d0d1e2e1851f068e14826efc01d1bbd419602b872108090da60238369004937166e2848c9ce70a6414b85f71ce5418e1058f5085bb194c16e50618a962c62139c2731fb63b3282fc0430082070a82ec205052d416e29285770a3d379e6f3820ca0b30f341e880351bc1415e05a81c0868f07c41a34dff8bee37fa82ac39f0b7a39547e183d08b070e6c2c1875f0e361d343bf4edb80f202724b9c54f0c6216944b9873d05461ea476d8270a0a70b042df8608a0a3082c32982d6938717c414c89c30a7d02b605683e8a09f03a408e50478b5a18cc2894f998b7e08f41384e138cea3e624b9c5d30b4a1cf42a789728e2f17c4797820b0a86384a177c6710bc208dc18d875f0e2e1d34177861f09191c0e381879e9d2b3a546e7503b845e411a003c127000d0b8e09882e29e5714247954fd3819a3f4a392c3770e49001601f8004883319ec20c502b870a40ea80cc0c120553fee0d190189c83039c7204ff5818e3fea26cc07509b136e66318ff48a7713846dc444b8a76112a6dbc0e91b6d3cf61ca8f3ca06b0e2481a504d825203f27fec0c71ff93f3e0638fce9e83049c7a04f1981823c6278ac4931e293fce1168ff2802704040094f678b4a3d9a3bac5db0ee9364e2dc8d929deb194c77a4f1781823c5a710c22b1c413c2e0638f0a991f034c6474e7f8c7a39fa4c5c5a713151dce31e87728ec7047c3b146f58c7a1bd2822c0d520893f0e03b8fc2851b03641464049807201227d1c0d51f453a4e1c58e9282b716240ad4dbb871636ea6dac0331b69412e2fb80b505410d2e2b3834a88c715943b3445f88be014c2315049870a034c34f50479b8615da7f9c3931fe5411603b8d8d0bee02da821c1bd208217dc7445041837a39ca14ac245052a020a81fc3df036202a281ec58b07d940ee27183df080940e609886aaa06f16fc303503582621964232503381ba402a818c0d91d1140be6c38404a05b006c29a807aa0570edc78c4c4183223102814c5850b2a09c2042c087010a1682813c097004940962f4839f0b7a16821dcc5b30736125c1dc502387320ee2810cdd50c01407e3138666a037406c49c892b203b130c4a3501ba0362a0c2658ab4a03713442638a90a0333f340738f069e731af436a80a50012041a14fc0651e710a5e14f8595052d1a3e28085d10ee117062e0868ea02f08ec158804d04e540561588324a0270c1c166455f8abe19aa803d00707954046180886e9ec316947b0500f81ae39ca806c0db201701e46d350098b7a08bc70583ca847f08fc04450078b96369c1e64fd986fe0cbc1ed8fd89e4b047c7924fd39fa20f6c7e940f381e618b2802c3b50306400e03890029b23170c6c850038182024a7f1c32f1fc5135e26f848709ad400636d810a83c307840fe4fff871a01b27fec0751f9d2bf657e8d9c9ff706a47e74ff9807e38f2787c3a9080909de70386f1039909be137858d04ed004e00c80170026007c7874fb782c23eda7fbc13d1c493fd600f897b04193fce28d85749fe306e47654e2d9c5a073a7f7c1691fc93fb61c783709fd70f1404d4fe981b6026a78fc0db1b4d136606383df09be121c0528f1f09b13f9e06683b301253f9603980929b73049c0cd8db89fa71cd4399871f0d6a3f4c7f1c37906b1) (q (ReplayFast.packedGroup 6 0x141c58d85091642189433289ad0a8e30ea7ffc6250a0e14242b782290cce3cb61ca857297cb3cb45f24fd7919623542a588d09e370324093817503953aae7558cf102e2317a755c16702fa314a70cce19197605f46244e1982f2060c62f47279af236046a18d291ada31ec65483df0bf609443934e139a3e139c6bc4d7d9a3e35f42778d789a4f34fc693825118e92ca62c2903c96272d145ba8175178d2c462d9862f0a963d74734456b8ad615b40364b0d994a0f8c6b84b078c5e44da57fc5e9008e01041cf83ea95df0e341f3403380663f5a565cacb09722b762628ada95972aec2598aae957b010c0238456953f0244536400f801e029254ac5cb1c19295e0238ffe944f289c4a184c115ed289e25984b512d526b657789ad0bea12c454f8e0f095e2b2a4f7c2ff1d5526b62fa84b31651258e18a8fc88f570c1c16682f51b1e03ac78d45f58f5617d44b184cd15dd17d62fa8418929f0c0411a831b1173178417347ab9e622ca22fac5f516522bbc7c384c515951a9624b8e688beb1a44327869916511226189832488332b742448b11062a122458885f51626171c3458a57161a174c2d488b9073617d45898419144e19d43d586a3028e43dc24c894f0c3626b411a82ff0b0517d62f98a9509863de455e44898bea26b424488b885db1a94176448993de2c3424485b50832289c18082350f561a8c0a3849b0be62a541ce85d5091a186c30f8e1293df1a54244494f8f561a8c20c8a27091a132430d84cd152a0bbc4a78ecd13dd17d624488b922e2106451384ff0b5a18cc2f99165152a2af48ab85f513dd1a4e28485070ae90eee2d984970775122624485b314ae16b457f85b512ea26b2244c419144e43d42448b0d162610645138693063627bc8288b0722ce1064513831b13de17ac15c831d129e1e6c70c8231053a02d48b54e198bb2140420c8a27063627bc18e894f0cea45a43af469396261a4c2ef8a950bb22c1c2f089ef1b064582349cb130832289c1738237046a27bc4d686930f2636146f59063160d1a4e20c8a27046a44fc4d644899626386424489ac85cf1a4c8b6861505cd122620c8a27060208d42e985a7202a1ea43d287150d421a1434086110c2a441c176848915b9405620c8a27060208d42e985a722da0c6c80a89eea2db373c3078692a02b40543cd916d20a22c1a8b6c419144e0c744a785d30a02441c8b4c39722d237fc54a50158832289c18085a722cd38667af85a7162610645138aff0c6622e41818e1913de0c4c80a513f91721064513830322d91eae56e8419144e3cc458987ab063a253c262913ea28308d417f825c8f573cc45899141161a1eac6e8863f157a2b746e484cd129d45c67af8afea2df169c340516d9b7e1a1457f84a312ea295a8a0c69516262b7426284cd228145ae54a916989922b728b3c6851172126c56e481f845a07e240ec3070595106656e8e9b103e207476184191626131455e5165898617cc54a516380f200928b0cabd098a2b728afc2991cde045416a515d837e01fc0e1515b806600c41674e359c7238d28acc5470ee9455e2f1849b073a1d3a8aac5dd0a553dde31c8f76a2a70c1c0ac500f8372403a8a8c4bf1521453e2a785d7054a375a8a6c5470de9452e2f483e6a293034c066825a9f733ee436e51478bca3dfa8a2c36507cd0b8606982e0a28718fc4515141929e44fe6e48abca1eb0c0c45c509781ba3c7277ac36b21ea3a7477a81191bdd3a5611b90969c2b0c0c0a18e950c32385274ccfe31d323f4289ec54512bd377689e8ddc9d0b128c7424eaf8bde08241f683e701623aba864c03f007a432289ec27f1bad44ee3b7852aa27307ec16b51378c72169c2a58f7aa26b169c29687370cfd27462ea85d713a12c762a58545163944ce23c8666945f0f9c50dc38d06e1283e00c811c82bf03bc03f815e91ff28bc50788ff099a286a507ca0f145f3cc45174a0f943637242628a0ea2630c5c345512f827a01b41c683e8a25b3cdc21183d4a257006c00f815c83db08440f640a380e2028a894c26920653ab609580e51d593aa61218ea89c97411c7258ea6a24f0e041c283b8a24b329c0018336a24716f4304512181c63eaa88fc39b0ebd437628390dca0f705d483d502b818e40aa81fc0c7207d3fd603a8ff489b306ac26c4f6b86263daa864c63d219144762de90ac905f1664417511b8b763b3a4b7cdab00da01041f447518c6625ba138c2b104e1188685b80d9038515fe3a587510c421c6c2bf82eca23316f430190090c11445e115832ca0530b0418981f72052414a88ac0b51b413bce0718ef29c0316a470050f58ca243d2889ce4b0cfd4446198834ea21f174c2fe510d8b5226327b7c5431edd3b262f48ec8994f04946535103885610b41a49102a13316cc84c45af89fe16bc884510b858216fc3ff51098cea178411b875ea20f19d411a85ab0ebd0ff61fe8401066d44160a189409ee318c47b84a4187ee0ffc520506b8b7a0e541c8906b1efd440e081806c84e708ec139510188ce13ca138c23b04e13b3605a82b10bee3b3287fc4d31565415e0ec9056934f0c4c4d350fd8572393287dc4510ca236ea756cead01f543e62a587749eeb10442338f74a1ef051c83bc49920ed43d61b58456a1e717a47bf50f1998a32ec0b2817b196a3c7462450ef8b7a380a1b1c3630899) (ReplayFast.packedGroup 6 0x108c5b68b6f157b0f7453b4a8794f2108c312862b08992a1659d816916d529e62c785970a1217d251fcc130d8e2e8c0508ba107ba28fa53bc43709c63f7a51fcba10b2e304c2c783eb1746108c5d386250c56138c22684371fbd1b1e05080350a121b1c6dd8a3f00be0dd41c890631cd603840748a7909b6161c2cb83d10d1229dc61b817116622cec59f81a30876329a53cc62b0c4a114c2c3859707a21a2453b8c3702e2220c5988b3b167e10ec5594a7797422e8c5d5845f87ba117a51fc5970a0e161c285916c8def00d431585070a1601a4033805b00c204f4881834e8d8f165c2c780a107e2165c28385870a160e2c8b6406f8142304c2c785970a1201bc2fac3ed1b7501be002806e88bf117c522849b1479117e24c84a3151d01be2cb8c130b1e02841f58a870c4a18ac0378427085211342fa8a77075228fc37b8c130a0e142c1a7839303563ff436086c71c621c7422f8c2d090e137c6d28a8488bf141c284843709c6135c53c8a7b08be151c61a4a3f982e306460d84e31b4a28fa53bc62b0c4a11342cb858f01420fac53b8c1718322af46c3902a94ef1a5c37bcc23184a10dc2438a748d2f06ac0638ffd0d8e1c848158fd109be30b22fac62b0c4a11342cb858f01420fac5d38ba117462eac21b84df09e629da037cc130b2e163c05083eb150e036c283850b0bea2e0c1c8834f075230345d08ba316be2eac06384df06f206142028b990e6a1cc437b86bd00de3f3c0da8b9c80df01bc0058da70132092c1368b950d2e2e4a606cc37035605b45b68b6b018e137c1bc902f1ff92e0e315842c8beb18943158c1301b6123c21183c5089a027c76e84ad09b6307c6188bb116ea10dc0b585f4957b031c7848fcd031a04cc6fb4a87950e30a23fdc6670ff52a1e28483d71b760f7460f47fb8b1e141c2c385090ade45c430440058142304c2c785970a122af400283ed1b76464c3129113233e18ac2848c130b1e165c050807907da36ec22b8db101b6026c8068edd006a30348cb863f0d2214246098dbb170604f422c86250c56115c2cb858f0a0e385c2628e33150e1fec23c863322322a3475d8a8a981b163c2cb80a107da18943fc8a751502126c5b88c25171206c43b1891b0db645dc361869d181a281481f831b2029444e60985970a0e161c285911320c645b2719d0150c4a18ac2848dbb08ae38e43f5ce330fd5444e0508c130b1e165c28483ed1b76464c60984230a1236ec3158625089a3acc5c18feb1fbd420e31985ad22253fae61484e318613f7e6098423091e29dc8bc8599150217d418182fd1b1e28125c1cfdf086e10e45c14fdf983210f45c34eb3826a3f7a2fac58f0a0e161c2848a7914f62a042d686330d0e1e6c39f85110a8615142a386031cce17d2002cabd0142304c312858f0b2e18ac28483ed177a36ec06383df177600142118bbf119a113421b84fb14ed36c6283850b00f20f147598fea800b14246dd8bbb16c22ef45e08183030a137c5998bb7225246648cf8b7d087a420c2848dbb1b622eec5b0862b085a11e4002519f8086467a8ccc6250c5646643fe8457233f03bc0175195827a077a800c0db03bd391e06f8625045e45c4723805b2266077a002c50701c6047c285834f075240045de85070a121cac0028407041e15d47d74f838c56141c28583931f0537c63d58158957b304c2148c3701d618942c785970c5646543da8079008e2af40ae83e7232637c43fc87fb233b131480a519b836e077a8ccc6250b1e1fac8cbc69d202946562cb848f1826109c050858f0b0e14241f683d11b76464c6d28a3f09ba137c6114a3f947e1264542519387be0f8c60b4da59b4a28f42518963151d36962c384990936369452251918dce05328c7c43b1c81462e312862b0086011c2294ee781660a7245acee711692c16283850916093c560748dda91073c548c58882a31b161c344487d8a0e142443e44ed89da05f443d518b892a126452c48839e2a22ec248888290f322bc24e8878a313127c2508a5295672aa444c84a11565461e315842a806301040185185932a0244525516381ae077a017c50d0a1600bc8b15183844e0a3c63151818dde1c347dac1291f6945fe3658742a2fb098c1664ffb87be048c7fd4fff8c4a3ffc3324ebd8a8e15144d64dd58bfe37548b746fb8c4a141c28486fb0cc900c6018850d0a1601fc07580249387270c75e8852a2f745d442f51798b0e3692781cb030a8a2c3a294c529182d0e267818389070e308a781cf03185d14a6613852917bd45de0a881531bb545d68ba8a39060a21ca8bac30105fe235a008c0dd0022369a8b9c39522e133ae675817502c62d7a8b8c22f0d252f2e2cb85070b0e142c5e5916d87a20d3a7c1cf83069d45ae114820c99d733ac5b05015a02a40f48b49014a07b189481e51698b1e161c304503d85860ae481e51678a12142c2228370a2cb163c2c38602a0c3129c1a75015a0c240547ff8e4ea0c31d9c80ad01520c24372889d1130a2145862e885d5153939167228c34a2af08a4631513f8a0e142489bc06500c615ca830c50920c143d62578ae4a0c341842a7854516494186283850920c22c7a5f8c5fb17e1098e283850d04c607e611581f89f5f2f147d78bb4a0c718ac7a0c391085900260048f40a07b318c16b46fb8cce0e5437d5015a02a18947ff82d6a02b)))) (q (q (ReplayFast.packedGroup 6 0x3e0c63f82af182e306c1c2883700ba083c114822d0f6a2f745e88ba1007a00ac0b38e3c855f1ff4283850b18260e4c1a783a91f06001463f81c70c4a18ac15786f3106e2e8c8cf87b508a62e1421d84fd101d1bce1bd803f025e0174107822d045e1ed45ca8b930056205c19b818d086a10ec0998b78855f1ff41bd803f000a04bc283850b18260e4c1a783a91f0631fc379816702ca309460282c917aa00ac41b820f1c0e0cdc3788435055e073c0c68132906f141c28486930ae6195c2fc87768de705041bd803f000a04bc283850b18260e4c1a783a9006a142428686f3106e1a4c2b986570bf229dc02180e9204e382a41bc20f045a2e0c5e946f386f600fc002812f0a0e142c6098393069e0ea428488370bf2102c3bb87350e42195c71886f30aea3fcc23081cd041e10d421d818d0d5604cc0158b7e906f0dec01f812f0a0e14242b9856f041e08b432b84650e761d0471886bd1c0e3d0c41b802b16991ff6283850b18260e4c1a78f83000a31fc0e387fd0f6a2df45d34b83805638f25bec005185a059c0e384f5166b121c454483783223ff23fecc230082011c41b8aff16ae30641ee84fd0ff929de3bb8ba3182e463c5c244eb94ee2d0c59f8b41166a04bc275821d066d2d8e0978121170d2d3e2fd8b4f07ba2fa25adc03f007a2f72598cc27076a2d0a55ec3b5200529e6097812d17f129de0158027166928fe01c8005182614240c88895039a09e437586f10d7a3c241eb8dbb147e381c0158bd31ffa2f4251fc20f18c6085a44ac1911c5e3102449c0d11f612236014802b16c51fee5d78c271716421c3b5cc2f0ed630723decba7175e19645cb46f7885245f2053c3c51fb500160028bc7182618943de80a70dee0e4c3fd46f78f7a1bda053cc13014e22343de858f182618942cb862b0a0e142c253834f071611341f38c1f185230c41ed8a76911b1ef427987bb0ded029e60980a70f7b108c2138549006a163c2cb85870a12143428583d1111a119c3c383e716b6010403b8d8d0f7a0092446c0db027a14342858b5b008201dc01281df0f7b18ac0dd81b901e9029e60980a70f770e4c31287fa8def161c2c786031cce30ec7f586e5960a1062363c38b20c11a1e0dd8132814f163c2c380a6800b1a1c00246638cc62302343c50918260f5c6dd91928beb309c1ee8c1c880f047c779402f87ae12f485a4005800a304c0178407147e2eea203c0a11826163c2cb85090bea02842c785970a0e0fac44685970b1e02841f585071826101c1c986250a121b1c2ba883118260e4c28385090ae61ef4285834f0a86165c7058e251f1e2f2c24786868d8f02842c78599045e08a45f48bdd05360a0443044078142163c2cb8a7907d630742c785070b0e142444784071119029e3018e671f2d00be00280a11826163c2cb85070a120d440178bbd014e0fac613888f111a15148b288908d2f047c890445f890e10f437240a786a2029c06085070a160e4c1a780a10b1e165c22f40a78a0e142c1c9834f07520d44050858f0b2e029c0c68f1908bf0fac59e83c50dee1ef4712822f0452117c5f5828117bd029e1a880a10d2e1b1c053807108bd029e05083510d8e1a5c283850b07260d3c1d480a70d7e1ad4049845f8a0e142c1c9834f0b1e165c2cc83eb167a0f143de86f710c2117c71246c7872600d47234697872600d413c915717be0a047238bea8d0f420c44a402f805e165c1a8858f01420fac0028c13186e18942c7862b0846113434e8889233a221a157cc2d08762e22037c3010d0d00be1a88379000a304c157806f005d152631585070a163d041a7406f891e165c1a8858f01420fac60985070b0e1424285888d111e01bc1e8834f10ea0e4c1da8b43080f1514301889080df304c247859706a2163c05083eb06f2031c01c80db080e222434b8549091e124c03745498dee1ef41a48e25041e0ea43dd84050e6a1aac2a48b5f02522e5a2a4c4270a922e9a34bc875013e125c76e88948a930ea41a484051c4a1cd410786ab02622e5a203c0db0b2e0d442c780a107d61ef4247862b201a467c3da8f1d1dba22542168507111a18cc609848f0dee1ef4284888f0c4a163c2cb862b08b2115c44488870926190444584792232224c75d8890805f165c2c780a107d6031c01c85070a12142c5c78697233e2df4446888f0f7a1ed40178b6101c2047c3638391069e0ea47928fab0d9e083c2a4872b178a101c2fc85728d8f123c5c14697891e031c2cb85070b0e142c1e88b33069e01c41da809307221aec5df872109d21012157c59706a2163c05083eb055e1a5c24988888d2f123c2cb83510b1e02841f5806e88bf08a414d42af8b2e0d442c780a107d60abc22f889522f2222a22fc49711110abe1bc80c7080a1cc435e8ff5181d01be2c3868911290016609800500de2e3c3638bbd055e2f040b68b61084e117c1d48a3f0d2e2eea51fc0a114f1117e5de80a10b1e165c283850b069e01941c5809f07d62eec76e845e855f2ef406380390a0e142c2118429078a2efc7c18b61069e345c0958bc5005205ac0328bb7013e092c1368269176a34147d782ae8d8f2e3c5998ceb02e210a45e0406f800a304c03786c7085228fa543c8c7135a2a1661d8bf1185128fe60980a10d8e29e451f8a870b2e163c1f58a851826108c5988169167e2af459e4b319826) (q (ReplayFast.packedGroup 6 0x1b2c07f42bf80ba2fdc5e9918101f9085e02c916881ff017460980150846001460d8bf502f2413207ec0a7000a01740938c13002a108c213803703a1029e02c800501a2033c5f540358d9a161c60980150846109c2a4859707a2001402e8127072200d42c785090f0e459c21a83ed00ee376c07080f91c6e001402e81271e4d016660980150846109c2a485970b0e01641e840678a762e2a018c0c90e863b8c018405d982600542138b7480b314342838e211826005421382ce80af304c00a8423084e0164002401598261eec00a40098012024a018c1631fc9005e0b080fc802b304c00a8389000a141c2858a7900ba00c400b8c2f184e2d0c7d280d108520f145b9834f00520e2c60e803f066e1a9c3b586cb233e1d0c5d740179826005402e8031000a29e41c485070a1610a400b8bf917ee2cdc5b284ef01a20f14014834f07162fd401f83370d4e10ec3658b810e86467c5cb401798260054214801700ba00c43128669000a29e41c48067002a304c2148005014e308c5b78b3f01a236c402b86a722fe3eca053c015182610a400281c70cb2029c2778f9f167a0f146d88fdb1f363ecc44980fd81ca3eaa053c015182610a400280570832034444984a71fb62cf200bc6250cd2163c28385870a1200a44468b6f22fa1964303801680cf304c00a805d00621894334858f0a0e161c284803900ce196441688350c063af2033cb3f014e2d5a02bc015000a304c35380570d961cb481a8b6f167e1d0c6d88ba680bb01741108223043a2f9c37b8bcc80bb2ff410f821b17de1bdc5eb403180ba00140648c13002a0e2401880670852001c5b94067800a304c0ba842916e500c600a8005182600c4033817508522d92033cc13002a00c402e80050192009c312866914f20e240338ff917e900c602e80050c4a19a453c8c13002a0e2401880fd08522dba07ec0050192009c60985070a16196420c86c70852387c01f8b6a8063017400280c9004e18943348a79182600541c4817500ce00c432c87cb1c7900c60188c1880cf141c285838b069e129c5b3405d9f420012018c223000a05d40648027007e1a9c36580fc802f20cc75e882a802b005400281c70b2e161c1e88017006230b459f83b509fa13b2018c005002e034460985070a16161c00a859707a20d3c1c5839306ea152463f812f006211843a08e310dde017403380ff02fa05fc59d8b39007e0b2427540ff9682306c013803f1c0e088c5fd406781a2074202ec00501a2304c283850b0b0e165c1e8834f0726017c01a87e903a100c6002812f002e304c283850b0b0e00542cb83d1069e0e2c1c9837500be152463f80350a1210d401887e9186a30743b58b31026621fc0c683570cd900c62c3859707a218940188223166e19a45fd817d076a21f444040318b0e165c1e8805d18fe00c40138b370cb20b8a02ec03f18362cec02e817d0cd61f2a018c12f01a231fc70386a70e821ad4232803100ce31fc0e384fd1165017660d8b3b02fa0ed443e4031806210dc60d8b3b16a605f455e40179826141c2858587002a165c1e8834f07160e4c1ba800518fe308c59e8c27182e04bc01380c9007e005c21b8336802f088c5fb4015800a304c01a862b002a02fc06880cf112630945f5804100ee376c04c8c0302fe01742168c27008200d403b8ddb0c4a03fc00b866280bb3e0c11780ff1c15005631580150859016602c8bab02c22dc202cc16702f22d7a01bcc2502f22db200ac05d000a163c2cb80150062467c3da8047231601641f583a9057e00dc5ac876b0bea1fe201bc047233e2d8c1c48c7f042e114c01b87210e5a102c6118c17170a10ec2304037806e141c29485470a9a1ebc02b4529806e141c28488290f62154402b44538a0e14242a7854b1051085e023919f16c60e2463f82170e421cb42328c2316ae30641ee8404842f165c2c7804707d6011401b919f16c60e2463f85870a12085c3038bdb00ae1eb43d987b1169e14a210bd19f16c6141c2868e212252085c229805702fe00ac5e742bfa316011c02285070a121f243e387c317c214a43b585470a8a1dda15ec0431e290056609805d0712001463f80350c4a141c284850d0a1619a453c8015057e0af4460804301d22ebc012807716b2225451f82791c422fbc85c8be4857f001453c83890b1e141c2c3850d0bf2181c71082cb013209a403b906f07521a4c37987fc802b01746098005006a163c28385870a1a0afc2fc86071c420b2c04c8269002a41bc3f483a900ce1a4c0b38c250eee30b215fc005057e059c61b42bf800a29e4312805d0cd20e2463f8baf174e2e8c5d58b970f7a05fc11189ad173217ec1648b95172602640158077169200e43569034857b0af47d34017803200d42c785990a0e161c2868607002e02647108f9506920afa15ec8c10ff5005e00c80170b1e161c3038f9501ba0af403647fb800a304c2848b8b0ff6390421a87868ffb28fc5ac46f38c4a19a41c48005118217e43498a3f16aa2d5c5a886590eed1a4e5d38ba30f7a1dda229cc2d17aa22d45c440678f7a059c5ff405d982618941c9805d00ce20c4349405d8a0e142c6098393069e0ea47c1800518fe071c28487fd025e01740238dbb0f0e1ed41eb84f5086a0abc6128ba302ce2cd2157c385080a386c230405d800a1ff409785070a16304c1c9834f0752) (ReplayFast.packedGroup 6 0x13144ca487b90f642f449d487b899a431a2b9c4c50992221a2b5c3ff07e62242287c8b710f60fd4445411182221d9a12ac2550a1e237a088c3251b1616146d18111045e15ac2b98645212a2d022b5c3251dba04442b58b6580ca01ac1634b6399e633f42fd8d0293670bfc4d944bb96c6130425d84b515692d8e5b18947095e24e25b1c4b9096624b25afc1ad16b706cc6694b5989ce13946bb47fd89ce338a2b5cda3022219243b3847d1682010c2b5402b805a00ac0138c608fd738e43f5402f805e12cc260891c8fd71fac3fe8ae0936708d42db84ea88cb288c2578a16822319dc76986490ece0e5416c80431cae044443f84650b1e36f4235811c8ad70b5416e82290ae50446324847d0ece15ac19582d9058a0444055456b83a607542b549a1932e393a46fcf311366237c4d049979b6a0b3a46fc4cd096613144cb88de935708dc18d82ea932f26ac7c3899696af05dc62f47e782a20bd23a2c6310e8a1f9a5a0cb41064919ce3398dc496ab08b4167471b8e3618225a9cdff0b3e21f4102904a96a3150c0fd87728483082c1204b4f88d6119c20c49f58bb2174c4fa4a578caa194c3c346ad9106293c1d486ad0946295a1d6c5a90eba0eb43af43fd8262087c1fe4b4d81ce068c0a64b49833204321b3c3df015109062f78f0506ce02d415082450482009408b82dc96870c9411582ca93df051c4f74b418cca199c3cf8326967f04c47dd4b3d9caa3ea48574729828e126c3944b3b87361a9424b8dc0967307c46f34b37844a424a3f7c10d1b323f72101c2030ac61fba59ace5110fd105e32985ef212a37a41048977082e0e9c74e49778ca617bc84a8976966307540e9806c95d30a9483443a18ce6447a19cc3a106712af641a833894f33dcc4598d8e94ef125c77043bd8b660ef2537c5651bf10ef6013802d0736125c1de430d88f23b4a11ec5c5047a0c3417b81f712ea378a387c1a50246041c3878dac94af220c3e58ade857b456c15e4a51a2b645da2b5d15b0ad528fe8ad8a5693a3456c8af4977a2b63bd24b7d15b1d5d18368ad860c91a7456c89748c1a2b625ba45cd15b1d910da68ad8368905f456c4174347a2b60d1a45ad15b207522ce8ad8ea2912b456c4bb4893a2b63c0220bd15b082d22368ad8e6e8577456c15d4881a2b6390a43fd15b1b8521f68ad8dee906f456c6f04835a2b637ca419d15b1b5500968ad802480db456c036482d8cf60562415cc6f04a234923cbc6330f2d1e8e3d181af033a335a083c123020d20a61ef88288eef3acc20887769053137c0d884051b0e3f723b5c0eb0ed500260648008902f18bc8a747fd89b638d23fdc6731d291ed62f487b48ff319ec75447e9826a466a037c5b500dd1f2e24a9188805f1a4401747c9873e327210bc62f2269005e1bb801681670e9c0594211851e085a0f0c21103c11f1e32782d88f87174c4e840a38182028a3dec1b91f191eee16083091f311ed61cf90a48f6719bc84c47b18c623da23d7c02d0e491eb62d490228f3f456c1ca822f1c451dde0db8db68ed73ae40aa47438362047c071843d06b23e72396c72d1a2a06d464a472d8342067c650472986063872390cce7034632a238dc5850b160faa38cc4a31cd1197e097812d0cbd1bde73883e9208a3cda379c0771fd11b1e1eb802f216a12c44a346ad910622a2353c6551f011a8e6348c7d0cb231da2a4c54911a62bd424c8a6e8a931524251849711590d663618729014a00341ac4697804e030434f469380ca018c2bb46858c6e18f45744669899e1354496466381a60cda24fc70f0219127624e8b15093e235a24ec49d094622f22fac5ab04660a9412b4583998a05d46374021803a00840ae457b80fe05722a8c125021102ce12280b30111153638c871b0d461e7c246857b0d0902ae8ad806d045e1992005c2851eaa002c05545499102126c528453b8b7a17942b086028a53167c1e744fd881e1232276cd3518ce095469144eb8ce6160a232c5bb0c11114e0b48cf288170c6c205442d893a0ffc6bc440b846e22e2173c30105cd0e262e985fe86eb169c3424357834e320a1a7c62708610b8e6768ee919a90b6e6228cb702c632c215fc04d1c0509862d38dec842f036485f41ed871644420e8c22705a903fe20f862c81fb12cc43640a784c23a7a033c86b098a21b202ec4cd10d90166002833b230d015e21c80e7034e329a028c13903bd00de7d68004802b013c02880150211005e1978358802b1b6c3948358800b00146098015084630da002c00509c2005a01ace070db6299a004c6b50d96002200bc0591826005421184270a92165c2c383d1014e03fc01a8c2717de005c10f8bfc806b016401a8037044608845f34035982614241c3837d01fa305c3778047006a36ea01bc037014e01740038004806f03fc05385871826005421184270a92165c1e8800500ba049c01480590752015c01b8179233e0e1c5f68e4517120884205803b05b5005e02e8c13002a108c0028c3500ce05e401f8379000a017409380170d2e2ebc8cf8b8a80cf0174609801508460e440028c35183a459c03340ff814e161c60980150846109c2a4859707a2001402e812700520e442838509042e15bc89f857308d63ffc107822d0f0e2d6c15f80ff00ae05e48058bd517c6306c125837903d903fe002805d024e074400386ed06f2))) (q (ReplayFast.packedGroup 6 0x1ccc0b081791a011cce3998cf097ab172c5ea8423079d300e0b4816b18dd2f165e2850e980305d4629403198fa333469080311a052ebe6748cd90bf6338a57dcafb175d2ffe6528cfd0346338a48bc9170946245c24c894497fb10b4390c7211a012fee5f18b6302ce2fba5fcc6ad14b92fde68f8d5f02ca340252ecbd714ba343a216c851107e10b44234bf5803a286a291c2c90a45017e02f8cf119ae069468a419998ce31f42fd8c7480bf017c67d819919a5017e0c98e8e80b7017c02d848497e32fc465e4491908e2114248883e97e333342fd8cc897df35e46a185fb1b012fb643c8c3697d709a48374be987ee35e2171ce1905c52f9e65e85fb19990b8e1718d1e97cb2d8c5f1816119912f8e6d48d0a90f31ab443c4bdd873e39d2294c58d0a512f5e5eb8bdd18d6058c67b4be182e6061c6264bd782ca05fc5eb4917922e126c4864bc59482128458b4997932e0b5a521c5870b2e0f2a4a7c837129e2af2441cf910fce290a43cc88310f222a25dfcf9100491d965df8bc507ea247a389c379070e34ea171c7651966058c62342db8e260b6c17190a9195d01ae0358f3a97bf2c1c4a54bdd82fa059c6274bdb845e21ba5ebc17b18a11ab63e586ac94bb316c0b78cee918720fc1ff884684eb161c2cc8274917f22fc4618c6d02fe31e2461c17b02fa357245fcc5d1a22061c68e409ba00e026a43ac8c310ea22fc62181871971230e461817b02ee05fc62348c3998605e40be8c44917f061483d8c5a90eb315c83d8cb68ad7153c2a58a5c8a1f17e445f43f78bf2143c2b583f710e922fe45f88c297ab172c1e84bd394ce1b223c4c5a50c621e247b84b238ba6458255ecabd00492c762d385ab22192c5e58e8b23162d25561ca8e048ddb25543764bc5977e243a4aac0cf17891bb65e280d301963162004c0090dd90d5e5e989590a9625520c7c18f06ad2f4e2a7913c802b10f40738014874b0fa41d2837095f7033c57d4baf95f6034c5d74bd18d2e1af478b4bcf83da0cc47784045808a089c0364bcd993633cc0d18cd88f471e8c6508d15032e337a3f9c5f90fe6290652084188d731b3c35c8fee9797034469f486f808221ba0c8c04500d9063e0c78191033a0664640437d979635ec1be8d7097970e1c1bc8d7488bf069c22f4bc5978a03240688c64978b31540668d08978321f46d04bbf87fe0fdc48444a5890e12925decca5032e338a5ddc04101aa01b257dcf0b191e3262520c54b15f51fce3f9854f14812ed611582ce8b9b0e5424245178b4e18bc6ea429b8a2e1732041c24501060a6a5d7c0c519252eae023838b00d92e7609381ca8217038c0854b9999d2065c655470f81ce1c3a01ac03517312e3625c84af11612da60cd8407890a10d42034403871a111409b84848157188c16c403598562e7420186790c46166c2c884db09c621ec3f58c33031a0f9c1f68aef027a1094211804701ae06ec7998b77182a2da403680ab171a0dfc1078bf30076047c069803494cf1b545334403985619dc26d8403173a12b41d4843509c630cc2228423184230541ed86e2974f0b2c710826500363c7a22bc6290c460e541c7844c88072e8c31486231856136c22b8451173a273c51f81d108060bf419244038c52188c2288c2b09b62e744e7840318212e7626f8c38939f166c2c48677095a108c75b44039856137c314862308a2115c5ce8ba3086a16742c88589147e083c5d38c39171a302c807842500760c845ae829d16ee18245f980c707be0a0c4e78029023e038c2014b9d974637245ce4ba798722e345d98c0b0076039c1908bf3084610940698c01182a2da4091837f1cf92e8e3148623026a04f42284b9d8b3616445ce83ec974312d48a84b9d89b6458a5cccc2b09ce2f2235bc3dd1ffa3d4c00b43f3819a1a7c35586bd0d6e3f741f98092972f20b429a4b959a5a084c6994b93826e28fa5c7c22321352e2e08f8fb914cd290e75f80248807100c73e471385b605ec38947f3935a0ffc1fb8a4285c705ac0b78c4285b71fcc16d419199a233b40cb8c8a831f063c0d48193034a320a0c7c2e30322063c6424b8982c605846244357971206ac1ab4b89991206c4667474386f20f6c3a143b7876e2e2463d83b118e52e261d983b51ad90ede6b58c75076e35e2415c3df07b6328a276c21b043e348a129c4ed04a620aa229c45318cd2e1e2598898929f0d1401247558efa41e23a9cd1f030e317a399cd1f02da32ea391c54b1eed1716284897a86b708ec28385c50b410b9e11a82e6868316d44a7433f81d63bba0a6c32f0e3e1c8c1a0835a80030ec41bf80cd080a1cd439987230d6a000479f400d894a1d543a987230dc20cfc006814c970b16442cd83ea8d77006408b80b68a6b1a9c099451b8e121aea1c9c1e50a6a01141c9851b1b6a43b441b8332970703c47be4111862a04423fec7fd19ad2e060a3890096ff270c4834b7d9e6221ea5bcc69116de2246448899e96e7226c26288a896e3275426289e096df2dbc25984b913252dbe4d484af13392db657984af159d2dae80f842e815b02b44604a198a0226ca09fc1d3027d21be06c806c8a8345740ae41498292211c2a088fc829305244378145143105260a18149115121ee25d887b12a62b042638ae096cf035c5a0c0d90655237e021804505a922de022822900d900be26d802e9123) (q (ReplayFast.packedGroup 6 0x31a21c1cc1919790aae1cf8e64829b1cb401740cf819e046c0678baf000e10945f8811f01c6063421a87630e221b5a067c007019e111c208832b024f46544e7862c819f001c21284230822033c23581271fb62c345f185791db620b4025862d088619441f483ea824f001c2358baf084a11b4234843517e205348ca80d718c21b2a067c3830236001c093846b0706100c2128447088210d45868be30fe6318c0674127800e0e0c2128bf108d6108c20183a9086a06641ea87950d8a063433681b703762d8c15581268d8b0e0c223800708460f543ca8199084a2fc422087f316c605a45cb466d8cda2f8a1c1cbaf000e10d436286ed070512ae7e1900b03890e0e00383c508d6123c22c8435161a2f8c0cd8383083212ac4a88bff17bd0e0e5f1819b024200ec01a84e71d9634fc6bd8d6b15f608841c1802d1c0e1b6c3b1842517e11b165d7846b000e10d436286ed831a10945f886cb8ec61b1e36b86cb18ad1b160038baf08d211b4211842507aa1e540a6919501ae3184729802e829b2fc45f18c0116d103ce7b280f2824f05a461740cf86fa2fc40938029075219b41e28c05019e34fc6038d451a7a0344273814d2115033e1d480cf0d8a35ec6ba84e707b63a62362c3a9044217ec3928d708cdb0df45f88127005206643768c010d8e1b1469f8c0709ce19b2363cd7b1aea139c7e946c5844217ec3628d708af32f945f88579019e2f2a2bccbaf086a318c61943f787aa0fb21e5ce4907d102563f090c90fb9001e2fc80070a12141c542846b0add001e2fc8dc908d6001c1958411012a20b48ca86930ca218b204ac5f91b9211ac003832b072a15e48ca86930ca202541e586c6812b17e4003846b1b920cac8ca8eb51dae035c1ca857908222c347ab809510f2100c1f483f68d8f30d407f4095886a21e404a45799d163ad42bc43cb884e0f2c31186510d8e170c2b74b9798b63102003cdc9000e0cac586c0db2329222e61c8bc51879101e5d981ad1821001e2038dc9000e1dec5cb8b0c8d73058c5cb8c22800f11ac2038403088e372400391950d32035c1f4882b1082225c260888a800f11ac20384031b922fbc5f186ed09c2106442386b903422e5c00385551ad1101e5fd8dc9232a035c236846908d6454c2034c61836206cc6504407975e2c345b18407084e0f341db883f034606946504c4b98a6312c0d28c7097f72fbc0cc8be302fa2f8c5f784e11b922fec4234bff9db2192c0174bfb83362eba390cbdd0e411ae65fd8c63108d101e5f784070d722ffa085c6d502151c8676b87210add030e0618caa97fb383c0b1805f18811c861148de8812b02545cc8bfc812b0ea43908c6118f6350c04a8ca898c72f8c0ca8b6298c3332c3b18ce69153318444584cb1151318625a84bf1111316e62d8c5d917a13344544c5b896a130445846c7884e03fc3288c1a8923213c4288491160e212a017c6c7216a00bc4954491908a211c24884931b36214262cc62f1bad273e27889ce86cf031c1b34b4982422d22574c5ab15d11a5e01c86968cd313243344c57823e3d2a085c11f0215315609c9000850f175c1434c51824a4492627c31d1c2931360148eac9623174458843698ca20da2623c853108212f44234c459a6e06b46794c43979206540d08b9e9883211442984b3108d2e8685a802f17412fa643c816317d10026611850f18fa348466680091e3530d643c8c389827070c82f80ef00492e765ce8879187230dc07f4b9d8cee463407f43179b360c5c04f46c5807e38220e5c1cb1996304c6a7440797e21ae42038ce287ef35e45cc83f685570fa422281c48153031405486c50555072e5ce81cb025a32fa619c7630daa1bac5ce40958dae1b6c35a86c3012a0a940514c318236070a617cc2f1862225c2598888986312c425e88b0985f22f444584c9115130166b78c051a712d3603a8b4c8e270e7c83683e68cdb1c4c3364c079a7e2f9e1ed8d3c8d732fc45b1819917ce3c841da80cd0d712eb61cf900696f326c415289f28ef72fbc5f881830331144e3bd8512956f2de45b789b08ae72adc2b98889099e226255bc8a71162130c44b47f1956e3c3487a8b028ad715ac3f84a2f9ba2374c1c4455d83da15743c3450b8a1614242cb858f145d2e6e52d8a4f098a292a54acfdb152a3f0a5c3c5850b1a0a62530ca61117a2e344534a6196e62e345c343cb948603fc2c4859b07950bde17b8e9f05f50e9e1d3816502fe2eb21d3cc0702ce2e6a11fc3a7047d07d60fa8f4482c73aac68f8c7b02c634023f8c7f114c13076075815c98370e5482d856e961b2fbc0cc817116c51e3e1ca878e905720ac586417982f2307465d417982f2306a616c0c701a6326a613cbf117de05b45b14c25894e13e2611ce192165308664d81b51a6d307e06580cd1a7d160e2c18d12980330845f14b8990322e246008cb4977b312c0ba8cac97333404665816918f51fce7b2815887d7307c1f583570fe62ef21f5cb990eca35ea199c1ed06660faa003c37d000e2fc2610c19902ea2fc260fcd210fe6346260ec17f1989306e0c28d12982f305c1934c1982ea319a60bd12906552ef65de8d18982b31d40ba8cc8980b17ec6b54733980a1ccc66581671969304e8c08d28981f05840bb8cf897cf047c0948cda97cb2f8c5b18be502c22f9a606c4270799094e1298838980b) (ReplayFast.packedGroup 6 0x3b746cd8b9b156e024418a8c6e80432984043802081773034611402181761b4401040bb8042054c011805b14a2066420c829f10ba1fac713862f22de1e643ab80bb02f2308c2138bad045d05e622c84ad08363d9431a865b1ee2150c72c87f081773a9480540218042021e0cc82fd064d0086011829f00d6066405d87eb0042058c39984270276070451f87131fb5008605d86b910ba44ac01081410fd60f5c71380230832066422c817910b637fc05a8087182505e6317916f0f321d5c2d3823708160bb4411882515c21b1430f86191676347c6bc865b0cbe03442a9855520c902ee011841908b2123c256841b0fd60e7c05d885d1c4e169c58386b90a1637fc42d840b135e2c2c5d9897a817712b40cc80230fd60e7c212829f00d637fc60b80bb0a7a0b1c0bc4665a1e206045ab45938546372c5bc44bf998a344c0b08cf8840308047a8449d893a12fc76d8c6a888f2aa424d8abe82fb31bc0be8d5e8047190c011422f895a2e6c2238c2282f30e0c685416782f21c446af40ad99f2344c6078167198a10946af402388fe1d9c0cc858b045e0e5482f888d0fd602b472785390046286a2c5c199065515b601c8bd08a7b217442d82a5156d066609e81d503321a543f5853d0b9a0e542b688c08a7b17a41f583f715de18321fbc58b0b26180a0cccf3103320e5409e85cd03aa22dc72743a595262aec2618ada83331fac1f5853d03aa066403588d303721b420ccc7eb07d614f442e8a610cf6142c0ea813d139e0c841848665156e239c0dc900b07d206641c680911e562e6c1d2878707ed273e29e8a4105e914f63f583eb03aa1d9c03588d3037206ec05a8f33071a1ae4530885d0a7a0c845b18baf135e051c5b88aa9063610f46b1453d9e660e34035832516ca14f44e782d494cf16442cd83ec94833acc7ad46658c4e19924fdcf031615273e0f7820c938b10645208afc935f2b840a38a2a930b359c6738d4f1a861c3c680447d88fa22dc332497f842a087c69548e791ce3dca492c38f1f7a22da473c8b305f507d60f681f5175522ee4738b591175239e5ac8d1a8ad315a42b3806c919f01cc03a8c3e9187192431648bb89c63462445c12b01f121c66788c9503523452373cb4d0dce3f32437c951093624ea42ecacb161d216e5b889f29033038c65347918f221f763ee8305060625fa3eec9af05fe28a2362c6c5162907be0f782ca82fb05f468947c3a1a60b2a3c8c8bb2022216a3c7c30308151d9631d8ac0893b127452d475391fa254c4a888dd068223ba232c2650645112e22584648e4b189c215472186361e420bfc871119e0c0442e417b8ea605ec0bf8c7a8e2305e468f817719951bee1a08856829b239c18e89848013053400446ed9e721baa372ca670dd51b2e6be84dd09c2346a362cae1093622f235cc44b145519b6424884f0a8e212a328c33d210518862c585930c11148e37290dc80fb3f0c04e807d07d90f5622083d52155143e2568423223912fe52d809113610d5e2dd8688829b0d5c18e814c892316d411a82ec88ab0e54305442d87220f32093c4c1024d0fae020804707d10f2e46f887e86af240418d88f28397072c25a84bf1515072e4a084b1124907263cb85ad0ff61e6a0a6c31f1389049e2598940801328cc4b3831913f5001e00380090bf20c8437d85070a1217e45e390dd1852139c52040f3977a335a061c3eb1981002618a800881770e7c5ea4099874602ea018c4e7182900260038321029a11a4236800900622fac04c804116ce22347448879095a347c6bc8d671a02058c0c988c281330f5c21a84ad10f2347c6b38c7b195206747ee842d0d821ae436c8b4919cd00c60048007029a11ac236846906420ea404c804116ce2f6c15d888d1db239647e18e89006210940938bfc806300c452083570a1e072440c4099829a17e423580990e423b641cf8009000e0c8422c83e907da1cb42218591225a124407f91290e6502660048007029a11ac20884690642108c1cf83d70bf210d41f483ed0e5a3b1c22284430b0a1e3c82d87f306ae030a004c007029a11ac236846906420f2c0588bdb10de026476c822b001212b42bd88791b02072c52084270a4500260a6800708d211b419083cb17b63b64058809908d610441cf912d07ce111422181bf0012108c22080f2888f109c1db414d800e0c840a68beb088e2d9c020846908da223405d807f095a2fa2223c007029a2fac19084471ef21cb43b28d1918ea1154216817d1af111562128c15188d111e0038321186105362348007029a0104223878b08da2232223c007064205347bc8b6700820ea415182fd08d611b4446804517b61f0c7d180bb0c423964896807f088e14fc22a8425024d11560188bc5162e2904287845509ce20622bdce1309be138468c414d800e3de41908dc90299030e6748d210186340a22ac5a720420dd2004ce59075206340e1800901d60c1c2bd41cb984631ec6b38d1f019206840e54127888e03fc2358e591115033e0d58c90800f033c54285f9000e033c21185870a1211ac60d40cf800e1044235832b019e17e422a91950d2619440934455819e0e54195813d03aa22dc22a45799a6209fc1418c9688a7331c638816919f506be2298cbc834b15e40d781a50352321a0d7cc8d035e334a2bccca119be068c67d44418b12166c1e743eb82ea))))) (q (q (q (ReplayFast.packedGroup 6 0x129c41b87571cea439c2a78a9a85b708c416d830f898a133c54542ed93463d7c57142db8606169c20584c5099e41444e6425d9412130c5114231898a07262678a0682f313fc0e44151a1f21cdc7df40b1873619ca010cf310041023674d88b31ec9008e296827f20f10086530802105e60084368802104622b0412e81790d8a02c40a9815102822b8458a89b1060a16d41d48827031a2c3c1ba802309861e6c3c9839f0b261c04382875d0e8e13f42c0857d04b618042ff808d070e10142a18dff0e620d1c4f986bd160627ec7ee854f0bde0a2420c81fb20cd097601082f304622c540bc89b1060a00842568307093a1b42118c25d04620084058c7eb1caa02c457f83071f223a946c787e71f8600941a2852884bb08c488d823102f22adc25688790fd62e6c2f4809100fa31ea118c23105d90966063902f1e1108c616d802104ba0c3c6c486d102a6171c1878d8f04623e4433890d711220c44262880f13aa292c8c28835054a0e6c33d881d0b8a07a455c908f04b10c4686b830f1b1e08c40888419102a27845278835054a024433d881d0b8a07a456c82590f0641e216dc25d0622008212ec02102f2097455d8abf132a0c1422383750f361c0416d8eb913a90b6e55f8995060a2aec2fa81e91039097656580211d7200840bc882f04ba0bf476a8b43064a0754163425d9c4e18fc33d83071d36237c4598a790b8a0b6c20c422f9ab610e466e41799d4a008601086b8810b07a46c840218042446c0bc8419004202145608b0f135e2b8420783150b8e296c83b874d0e961c042d48315059607a41179141136108be18a8f5f1606153c3a241f38cea15fa042c021138e008418a82cd0b8e05e433b84210b8a021417f8edd112102160108315059607a420c808503e6224411787eb05da08d433a85d321ae09742628ab91432292a12ec5d3149e2b6412e85010a961bfc37e876d0ee214ac1cb8351222908be42e8b71063642ec82785f483e73d7c4e2856f1aa20c6c5b88ecd0fd5066620790f682f30444010408785821222010c0210d71016e31f8dbf0f361e643b787570a790086010819900b62afc0438b15099e0d5454b4087962a18fc41089f1063642ec3d4876f010e0bf43ee82cd03de3b4c1608f591ebe040c0808419064e07cc58081d500da05e4584820d22b20b5454b81bb0bd221f41f641798bca158481b408793e20c6c31f90bb0f4a1c544d5814715bd016e043835716162b04181819900b6106411785551606154c3cd876f0a020d547af8a991362176c3ba83990a8605e22aacdbf0f361dbc8ac8355153108be0438357161627cc2ee823700b6106428083030cea06641178b030b723d7c2a989b10f3616d43af83970aaa2a6457084eb173639541a690708aab1fec570422f8c5e2b043208dbf0a8e1e6c3cc876f0eae08bc8aa455388321b1477243578ca6021c5608827033200842af84190c5e26bc570840f16761fac5cd82d905ae0e7c1ab435585724352043c35503320ae4043435580b60d5229ec547045e45321aac35506362dc21aac4190c5e0c0c5b8840b068208dc2d985ad0e52267c527897515ad09062a585168333016c20c808503322b04411882514562c54587862f0b4e0c0c340879b0f321dbc3ae875704822c2c2a585d10a5a41e4170d0910a5617f432d821302620d5417042418a7a06643f58827048114f60cc8b1500b610643178a2b06062c3c2d386810f26367c4f98653046e175c33a8827135e430c30e877105ae0b643f5839706af045c4b7419983320bb656e8aba8333066402d8419010a0bb45068a2911fe169c2a5831705fa1f747af8489144a0a8c3a28754862f18bc8b7879b0f321dbc3ab826885db1e140cc805b0832021431785a706061a043cd87990ede1d743ab82ed1016203455c854b212214b483c86f5221e196c10a830b82620dec33142ed86060b6e31785a70d021e643ab879b0ede131456c82698a961bd4117c4370cb5066642e86b90f0a0c0c2d3840b20a2216a0bcce5914b5021e86a87ea80b7192401086668047130c54c40219e62298401080230d16008c02d80210332021c16d87eb084e109488e8bf8810f066402d8087045d008e01081990046016c2c582690fd617a42dd8179026e06fa134c2690fd6143c0b1426984d208be7e181c0817718bc7438ee4810b18dc3b2405b80420214345808500460a7c043900b0042016c0cc80bb02a2054c7c88025106a0c8c15c822f10ea04ec74d84850b3e396a117c29f00b612b4287894f080642da042c021004601ac0cc822f0cee0d5c2dd830b08360cac3f585e9057240f404280ef1b720b52117c307017505e62e686028177008c14f8087201605e40cc80bb00460a7c043900b02f200840cc8c23084e04ec1db848514b6280c52c898908aa0d0415c89c882f3008c14f80872016108c01084ad223a1faa043c02103320b04195402180422dcc45e40218046008414f8199010e0bf42e3822f05da05e452e8bd717c10bb60108023010e0bf411785c7053e066421282db1b2a027a117c0230042021c17e85c7053e01ac0cc8f1d045e19dc2e088751dae107c45f85c5138908be011829f0042021c17e85c71e3a06642128664810f008c010829f0332021c6cd822f015a10945c4829f062d08be0b181798d12172404f40878042008c14f8d9b1e3a) (q (ReplayFast.packedGroup 6 0xeea133c62f20f909862de83d084bf008401181d91da9012e1cd89b305fe012a12dc5ab054a08cc12d42098a9e1e22011c021004612a44bc41f3828e0e6c24c804b05dd01be187853c809718440f94023809617cc011806f147228542628a2080df012c2f9806e83ef31ec6af8181199501be010804b004601ba0bccf37079a1e1c73840b18c4e10ba037c06f03b2415c867905f225603bc43e8dfe80df01bc0ec8c2480df0c34130823702f20764104806f04d2051c0fb8b2b15aa2c9c53985d70b52103c2808499016107de4fb8ac70636051c11b8dcf0f4a1d2438a89ef0e420bac30f82fd21ee0c8c1658a6b131a07dc12f826712e6298a134caf915e22bac3428a53063616a42a58a2f05460a941ab426193fe277426289ea84132b4459684c515e9008e02585f300450726317865a8047012c011802100df076427d83eb08ee11ec43f832a8047008c0258021061a01bc5198a370c5e169c0108a23093619fc3cd876f142e18ec0bc88ff0ba2152c58384370a5501be0378a11098a2872037c5d302f223fc18881c9137e284c505862f0a96126c130806f1bad07260ec905f03920bf4182820904d218bc83e84c50e32123c4be82cd03de28047af8f59064604042e58e2120b109a650f898309363d7c7538a2c841318f43cd87990ede1d5c2628a1f0c5e09a20e4c63d062e131450f405b88b213ea011c04b00b60adc011405b804205e4025402380420764181831100b6008c5698acf1592277c55a862f0ba2152c11b849b0a2e1ca4037c27f042d008e1818023164226b457986410c5e126c20781471dca2cec3cc8a6d0eae39dc2538b1b09ea3af474b40238606008c4fc89fd13da1744320854b0c5e126c8b78b070f3610dc89d40238b4e0c0c11b82090c5e18ec8b7879b0f321e4c3b7875d0eae1d1c6cf82e100de1dfc0118a691cee129c0e48b1885c32bb42a583451be908262eb82370b4e0c0c57b8b250936103c0a3806f0a0219041ba854d218613ac3cd861514e21dbc73b8b1f0a8a377202dc9f500b608244ec8aaf05c226b2104c3030b4e102c4ed87e30fca275c4e986470c5e152c24d879b0f32145c10b8b070ede1d743ab821306161bd202dc303098a08244d68ae713ce18bc02d834105d908262d3840b04110c460ec82dba0be415c86780ef16a5082631f89e5062e27a20e4c54f21cd05e632981d920be0b5c16c8209022e21f44b7408783f6393a037c3030936103c0a3854d05d5012e02586950096008487e8e2b0042012c16d806f010e288c50b84c31411021e04384c50939021e0e48a0a80df0c0c04383110936051c03789df15062b4c2f1839d0c5e05e456281f31d0a0d1c52641f38c36185c30e81f309190d1e317849b1b262b24280874f0b6a267416086211bf901be261849b06062a9431783470f2e01bc54d902913210d1e0ec840f028e1e4c3a39077184a291a188c08715ee18bc40d8a91156a0764188848f09462954740906b08f621fc30691230c42150c2f2906d1cea2bb419d8ae50eea16b43b0851086232bdc55a8a9113da178c11b83031dca1e6c380831115ca07644f6823720520cac4d482a312f241fc2538a5486231dbc40d84ff22b21ecc5768a550bca194c29d8b352245021e04384c9098a29fc4e582e18c5e08dc18d8728810f0b8426789d30682021c4c942e18606273418d8341131e0c4c6a942db8042012c0ec8ed30656120c24083ca84bb371c77242318a861d9a0a8c6372175012e798802105b605441188acf15aa285c408881315062b24591830304722b4c55a849b028e11e42d3839d0a020dd43cd87930e7e1cbc3ae91070e8e2674246840d0c26012c52684a708560cec1a68f611589012e1fa87ad0bfa0cec2a1854500962b1211cc5010cde169c317854b0c7245bc28b879b0f321dbc3ae87570a5a14ac2fe90910cb6084c1a983f907b204c4354875f0df208dc11c81fc8463385c0a882db0042097429482310a7a0c0c18885d909920b8455843118b4e18f42ec8a7f0fee1fd453a862f0a96126c8b78517160e085c3cd879904261dbc3ae87570a560c2e887830b21210b862d3862f0a9645bc15ac79b0eba1dbc31e852b07b6443a12ec5290a7a0c0c2d3840b056a111a118caad099229ea0a8c231062208c416d8021068e0974181830d05c212242d384c302a22bda244c4c315d90b862d38b23153a200c4008aa50c8218bc2a585170d021e6c3cc876f0eba1d5c170852c8463385c16d82b7061e08c418184c5099e18fc546831715110ade1868020856b19240ec832b11be0ad415b88810ccd0b6e01082db1bca12245678ad5142e2a0c55a85a70baa0c0c24d8147073a0c345698ee50f361e4c3ae8747091a186c3fd875f2182277a244ce17091214f655784c914f912262448529941612762648a048913169c181840b20a2111e4e584c913a50b6e16d802086af269c19142db85b6385c188caa709862be216dc30d05b6097416d8311068f2a8c2618af286230c0c29385a70622130c40d8af70ca60b6416b862f022e082485086810f361e64397875d068e123c2518a55106e39d4572854f0e8a0d165748344868f0d1c5728f5f1352376457489c114a90d1e2d3854f0e8a205c1a2c31313510c462d3830303b220145528a910ca60b6416b863b0c5e103c0a38b3b022e08243408a470f32) (ReplayFast.packedGroup 6 0x157c23e461b88f213ea30bc87d228a00922b3c5b91bf2155c3ff856711690e861d0879a8c2b0c6c88486171ba1184e0a28b808903051424045078eae141a308ce890f4511f6334847c81e703cc0d98dcc828f05140a38904800b00143c0430b800a0c2a053c005014d0d5e0028356811b0014046460f800a230a1eac00507a9180e00290748bc700143f945dd800a2f3a07fc00501fd020e00280828bb700145c14393800a0e4a29ac0050a69172600286a68b8f00147f845c1800a1dda2d4c0050ff1168600288b88b3300148164295800a0a522cbc0052049164e0028f6480f7001403d458f800a3f2a2c5c0051f0103c600280f08b0f00147654581800a3bc220ec005083915fe00285a08afb00143164579899a15522b5c5a7221d04fe0028d968227044c081813e8abf406c26684c9098a246a01ec03d12c1155626489288647046419145538f361dbc84f8087810e1dca2a6c8ab098a22821e7c3cf0659012e0a3804a8a1b0c0c182898287eb0fd44a141938326259a173c2e70a19151657984c7159d0ba61818c4f0c1e18541744523828a4214510409d9db60272241c5d90a8e3dda1d3c3a710861314422418f9f22120a04ecfdb013a027c0c7801900c20472207c93912da25ac4a38919081e18bc1f98b3a8a1b2b542638af888fb29d4269891c880328d417f89b884272c1c21b850a807b18bc83e87990eae1e6c3ae85a7160e085c5889079212200f4109840108f90e76368830702a60e72285c63905791426488854b0a0f19547bb44c391e20c6c47f447d82620bb21fac4c512690b46168896c87e705145bf43cf874e229c26388b0874f13342698898865b211442184c510a50b9e26690fe85a325142628936857b174486f426b80fe3d320f0c6af03c1098e18982cc84ab2f9421f8beb171107be31b9142833f18dc32e419392320fd449540cf8326067c0678cec833f06540cf8c8a832f027c2e28692830309ac83741618242065a044c83108f901661da805880df0c4c0f7403980720fca02cc0cd105100de2da82e68003060c000400580b200dc002833b1485016603780050b1e161c02c80890c0615140b04089874e02220b0c3a721ba0e9c28485070ad6297c75e8a648113163c28385870a1245cc15e406f806e30da02cc059006f022401b858702c201bc6c584ad0b0e001419d85970a0e2e9c1e7416181120c84037c16100de00dc1d388c7119a10620b0c06f011200dc1d386250b1e165c31591710d3a0e3c22683e70fd501be2128161030201bc044917d064209520b0c1610111060603780890a0e1434710832105a1022601b83a70c4a163c28385870a121534303869d150a40544d68d9d18762c14259854715c501be01b808902c2163c2c3860300dd05861d384c2811300dc2c785870c1201be1d385231852139c5e34037806e1094037858f006e13c41d38587011245cc301816103023e5a0b0c3a722e613c42c785870c060e9c0b08f96811301bc2c7803709e2161c3048b13011101be01b842500de141c28682631c420b42131c06f006e13c4196406f806e10940378263059d01be01b854d150a163c2c386090c4a1a7480a84670a1601ba2a6c3a70b1e141c2c38509057b18242b74089874e141c284856f1f2d00de2cc84fb0aaa157c2a98037011206dc6c7815881130af431285970b3202242a6918305ad157e31282d88aab154c27d8507174e15322a9c4fb064215361d3858f0a0e161c28486090ade2a1a2a2c3b1185109d610f8b3e84ab09d40028507181230ec5a2825517b1065e0cb81ce874f1d9c1d38545000a0cec2c3854d084a1a245218bec8a9b0e9c2c785070b0e14245aa82cf1e5a45f4304454588f20e9a29ec91b099224b21d3c6250ccd05ce1d38bc3172205cc5dc453b85b20b2c16a8653217114e63e185b90f860b2c16c82d50ca62ce20bac2ff060a24120b0cbc716ea05840ba8bb122522d12156c2d9055a0b52294c4ed1f75144e67f8ce51aca35343878d408a233f0c5c244f5869210ba156c65321260b3a145cf290c15089e16285950b1a15a4301420d843e0ab438382de83cf1674113828b03ce171410644bf893e36b20cec97f1729064e438819d032632321e1c0df058d0a6e1e1829a83032cbc5998bb703022d820bec2d51f2608320bdc17b02f912060a38902887f12fc240843f19750fbe30583ef0c11127624e8902898745cc01b44a98d5a2e6224ec1471285125688e8429215d12364378489892a12844a244839106054c012442b88223f0451f845083ef10ac6bb418789c6352a061c4890906030c8948d46830b07dc24e8187030a3122206c48d081a05cc0c28cb4893b31bc0c18cc4891b33e4662816d1abd030e0618d0c891334340bb8cc0890739846864481981e05ac67844479ab231d40b78cfc887f059465a442b8bf635fa206cccb1a0205ac6af43f996ee2ecc0b08bc887d715e469b8d2b050a326a1eccd3d193634e435b8cf287a317a4594860886af03741ab439d977e05721abc0a720e90d4e29c916a868f1044218434587660aba191c44f008e224a188c3cd20da2a54729430f80763142185c443087d0bbe49285390d2502668568099079d0bb61c2833685d72f4c62b40a781ba029c7a442e195a612cc55842b78b4a144a13fc4a1092a2be203ec5e91f86395403e42698122))) (q (ReplayFast.packedGroup 6 0x33cc69f8135183e05a404d818d03ae06ec0248c9b07be3c247f086c11a721aac1078baa81373cc41e7407f80023364021845909f634fc5f9809b0b8203bc75981b702ae319c08280d700fe410482187bd02aa185c1218f4f1ce5041626d8c9b07be041204dc1090002336422c84fb17e605e463381cd0a6a026c0dd8c9a839b33cc69f838509b6195c65e41798002336422c84fb1a7e0e145f9858f193633cc0d584db07be01d461681788213000466c845909f634fc1c284db17e604242c78c9b185a0f7c0ab8cf300ea06ac0bcc0a50d8238c42308177826234ca0b5ccbd005204ac699816b1a6a09b427686aa82af03bc03c81b702ad04260008cd908b213ec5f98109037614d40d7814f81de3bb2084cc671a7e136c64d83df013604160828c211fb9041665e812b070a014e02986c08137000466c845909f634fc1ef838509b62fcc29a85c1031a10a46798d3907660962000c0011a7d013e21284f88003000402740939fce10a469c4001800213e421284fa809f000468580d10242196c26d8cbd009e0e0c02dc6e50399013e65e80011a16034426d804f1a823edc00084f900b6129c7ed405b800233cc68580d10242196c26d8c9b07be016c37681cc80b7000427c805b087a34f41c684351a16041426d8bf302ee34d404981c305e2026c1848eda81370f246ef85808127008c0ac405b8002342c06881210cb6136c7168762809f016c000c4db1a7e000467980e7009e13c46a081a708720e14653404f809e13ca029ce3108c1007600e83350135013e0bc8cbd0272350c0008cf301ce34fc26d81a7090e024c63380db03ea34f41c68a3f00a6013c21a814f02123f6a0a7c105029d04261c68db300ee109c04d405381b634fc1eb83df193601dc7ed8fc31f4608ec1008dbb06de401a027c1a701ce135c3ac875b0db21cac361810900a6013c7e6840519360ea47ed41f5834e039c1bc83db087a135c3ac875b0db21cac1ac81091936013c7878fda82f3350c279811f000233cc073816d01f21b4c39c86c90dc234fc26d813d034e121c78984a501262d3421a843d07520ec46338c9b1a7a3bac69c80db175615740fa40019a7e000469c8179193630b4145829b06b632f427987431a7a119c749435b851600041ad8d3885370a2c0008d39053632f41adc42709e50a6e1458d431a7e05e464d80011a722fcc08f80e30cfa319c86d83bf078e0fb41f484f30b2a0e2c19883dc851705e464d80011a7234fc26d84f10852350465e81b108720e1440c41799a7e136c5f981b90b8e1ef4807807f18ce0f5c3b58c1f197a047c07181791a7a0de414d828b1a850a6e1da8183080a428c07c428b9a7e05e469e837903721ef403f876b197a038c26d84f11a8210f4653821d836634da0bcc1b90f7a035c03f876b197a038c08f8bf30b8e319c60f900f0bee197c0008d391a7e00ec26d833107ca05e40f68e3b06b618ec27881591a8216a421c82ed05160a6c28e8d45043a348a31dcc1f1a7e350c2799101030604f451f80f9041e15743678e07070e35120bccc67094e350c880818302f20f3a000c673197a047c69f866909b62fcc344869d0b8e319c60f80011a8613c431d8d408d3b34fc3398cbd0d1219a41bf84db185a101439a86cd18ad1a261eb900f0d0b0f7c64d467d83063c8c80246739a7e19a41bf84db0cc6326c61681b107be3f52334c3a90766199686d8c668cc703ac0dc8eec8127307c0b88073076a1acc049465f97e6009c2c38c668cb7068469b465781ca38fa326c12d1a65053e64d8bcd19b234dc67980e71a66041c36d86c30dae1ac403a8d43090e053c69f84d906360d9a323c0eb0c8301e48068ea502b918ee21c82ae805f2e84017462b8d3a11f223dc1dd03b601b21abc01d1f29060623d847710fd029e1ab80a70301095e2da84730e06095a312c65505ad187e32b8b4f1da5186e74686f484831744120460d8c1a3cc4526460d8c1a242c2668a488c1b183426d825f10ed18365248a4b096612c452685f31475177616685350f8d0c7e25784b914a90c6618c831f10e517162e2876910d117167bc886510c6219c43285c510c61514263883a8b8b1514432883b0b8a21a4326878d099621822e2c5451f1221922b3cbb30b9115162a28f8710c515167c58f3110d1143621082cc8803143420044738b6a1a02237c62d0a8a259a207c8ab11a2133442641ef83de229c31d88d487f30e141bc837f1a8234f469c8a57083905e6325817887e739dc253839f0dee0fb45948daf0b2216542ee906c87bb119c2c042619f0e008a06ec4a7073e0984253839f0b7a17a457f87ff1efe0374804847b03b63a021acc0c707ba0d621e8c46f08e621fa17bc4fb08ce0272131c62f1ef509564e1887307e6288a101c39507ee2bba04ecf310139065e15c8e0304162e1a079d00b05ed027604e84fb0c36129c212841b01e63b541e7867d02b2103c1fc8b890c4a0954131819681e711ec23b887f01e60f4423e40f388f611dc43f86210c1a11f42b387ff2296162407980630b8a15d2079c06d0c3e080c5fa409d89f611ec253842508ee18ac76f81591d4a027407983ce8c57033c02f811d00322d0430fc62b016d1846308805e8a8b187c2a2462d8c3e189631289328c572234195462589a613144a0461f899a134c557455f9a2a066c66f447da036) (q (ReplayFast.packedGroup 6 0x11c4a88e6d12a601c446e8847009623f418180850086123477d809388d6154a042ce6d12a618f401c804712a2012c47e88470606106418b848d125e085c32a913880e30c4c1588329059a315402880d7202d012e752804b083219ec80985351eb5012e023895100963ae4477404b908e237418280390b4e18bc340879b0e02438402585f5010a243a023cf3112a619dc49d84c500e100e64a680390d2a254a01cc0391cbe1a4443d4039807225348988ea511fa211c4a88303008e10644a8862f108e12343414047908e3a9447e8951060610643cd873f1ebe3d644a481e90b5a411c20585430a8e011c47740718b9224ba025c67b060e0b3429a87c2808f3cbc4a54039929a00e447e813f008724bc262893a80830b3c01fc66702b603fa01cc69100720b943a985eb0fb6056449d84c5125e42d432a82d905ae01f40598119040a185a01ccd9b11ba243c2db884705fe1a4449d8499009607cc2ef85d911de247c4a58d8310f500b632a8717041617c4103824506d2046416e40278042211a005c02118a9000600090d11a1600b410e8cd880034344685802d19b201046a081250076002c0008047197a31540288c67017e34fc0138385007234d469982c90a5100e6000800b21a2342c0238cbd18aa319c17e803902de37c467940398002002c8688d0b008e32f462a8c6700a2035c64d80710082350469f8385004e00b466c8125108e00fc01c84e91a8634cc0ce822303ca351402186bf0d6a024a04dc0f70599011e8688d0b005a33640718d330d8e041a021c0711f9e028c69e827906a501068688d0b005a33640058001027a01046a18d3303be34fc06b80db1936319c2128cbd01c6041c36d86c307be3f72020c04109be34fa020cd3f091e4344685813d001600040ef884701b6319c1da8183121e303465e403f84de094a005c00b01350056464810c801700b466c800b031a00546a0813d007e33cc07380431936010406b8a3f00da34fc69e8391087a34e47ec87090dbe043a021c03f005a02840e2403f802a350409e802d19b2002c00081b9193634fc1ef803f197a10946a1842701de137c69c802106fe10d423480590dc6319c69e80471c4900fe0dc8c9b1a7e0f7c61680151a8200b466c800b031a047c07187431a7a011c1c68ff718ce3c1c7ee401580022fcc69f84e3007d002e0058d41002a342c272800117e600fe2e48020802b34cc0058d410262083c0c6802d19b210e424f82de8017002c0008bf3002a32f421280ff1a86110c69f84df0041005604d802d19b234cc107818d1715002e0c68d3d0016005467990d11a1634cc0168cd901ce032436d86c3007e319c379809f193500fe6998d3d21a2342c00a8cf3005a33640918043007e350a021c07302e2117a01fc01519e6009c6998d3d21a2342c0168cd901ce032436d8123183e00fc10780431c0d03260168cd9031a041a00ac00b1a7a34cc00a8cd90246026c66c818d21b606e46338c9b07c610f43f7404386f60ddc6a084231a71002e0058015805a0caa005c09b1a6633640918d3d041e063400a8c9b1a6e10f41f1810d0dba1b6c37c86c3001634ac114804306b234fa04fcffd1a7d00566998cd9024600546a18d3d031a06e4679843d021a1b7c38e8d3f031a2f9c26b40159a7a00fc699820f031a00546338027013e342c0168cd9024634fc60f83791c0e032436d8cf301ce041a064cd33005a3364091820f031a06e464d80c10d2e0f8c79c409f802a319c1d48d33041e04b469f80c9004e34f401f837917ce139c8324015875234f469983c51a7e34e400a80f91a15005669e832f1a6606340168cd902462f9c04f8c2d0372005467940f9825a034404fc20f0f5d010e6a283871a7d00b669f802d197a34cc09480f919e600a409a8043000204240ef818d0376012464d8c2d07be3c24360870d171e351404f806d1c1620cc1ca83d91a7a10dc6a04109805a32f469981291a6e03e467980290002019406b80db03aa1a1464d88cf18ce06bc0d48f19108e21041d483b307fe0fec69c884d00721ffc2f484ed0a3a0cca07cceb317e6172203fc1bb0a6900b66998bf3005a350c21284211a8214d42be81310376326c69b8d33064a0b2469184ed05a60b7c695870b050a0782016cbf30b8233cc00083250a6a0c542438dc91e6200845308ab3097209fa000c07f000205dc6a0400180fe00043268d0a8003076423380f9188a00b46a18cf3090e000466c81331e6232f44a3816d074d03e60848d0b00fe000466c8bf30b8232f40958d4108ce03e2084c64d00fd03e60008cd91d66026e8688d0a80ff00b427c807f1a82119c69f800119b200b46a18eb319e6121c07c8cbd02da039404d818d0376326c616807507be04168c880a481f300b46a1807f1a82000466c8eb319e6121c69f84db17e61a1c0998049193630b4610825f00ea0f7c05280ff0d820b4c1fc819d0f8a1aaa077c3a9076a199204fc22d1f6a348a03fc45909e600b60168d4109e20caa016c00119b22fcc22c84fb1a7e0e1403f8435086e3acc69e8cf3013e14d4343818d085210840248c9b185a34e42be83df1e1200b41698d330d82067481c409f800233647598cf31a7e0e1426d8bf3197a04ac07280ef18ce036c2c78049193630b41ef81ab1e12096436083a90d9a027c0b580f881df00a40008cd91d66) (ReplayFast.packedGroup 6 0x3541f64061812e01a40308e590b860d3429280c90aee004423f8b6a8193447474f8596812f0d342e190ad1f86396404b838f07d1025e1a685c3215a36440f8852500da025c0ab860f0b8642b403e80c88023170c1a6852504120d2c88e810300221ffa104c34d17ba10946c885c3215a040c72c82091da61a4a104cfc300660fa2007c5050a06003a038c4f12329009e0138f7900e1009e62e802702ab372401c4151896622b2043c4c910b1011e15e804711420b7402388a1010e05540a8830d1cc60aec44d415182aa011c4508087114a21ac45190ef0b8a0c6c0a887a71ebe0c4c44e85ad0ea21d1444f8543228d055642b886b114a0c040848047114243bc043c8a5008e2284435860d02aa227427f863304ea17141398857060211cc3cd876f04122d1c44f8231010d082645182090bb2414444f4273808e228430682750b8a0acc2df85eb062609ca13ac155113a18cc02388a110d60c6c1a088570b7e0b0413a88a30c0a0c3444f87a1113509d62d9886b0682215c18d8155113a18cc0a88f590f521e940f4873f0b5e1a8428a83af1cd1055602388a102aa17842ec85c5214e227a0aac047114221ac0aa85650aae228c44f82750b8a0d04814885684eb14041048f6b10ad08263178037060211cc016879b07320d5444341558b7205543f685c482ab0d047608856808f08242e2886b008e055437d88a48413082413a88a284133ae415b889b041221ac2e9804702aa229442b8037060200b428b81d905460caa178c57320e60f3a16ecea10d22298215ecf31114d08262a1854b1e5e227a0ebc1d70ae5055613a88a306263d7c44e85a50412153c0aa4275856e0c3444d4209808e22942d385d30d221efc3e088a303de153c7ac856b0bfe07a406982090f620e1413a4047856e258c02342bb897a221a15bc69109b6298201bc31d006d0ad62a7851685370fcc23e428b882a15f2093c27b024e2b6a13dc4b3099a00e2137c41b1da509b620b887a84b304cc16642578caa15f2129c4db15962db2121c2d705aa195409942278b921832046c301046a095a044c54f0c62174c31b82cb03d2082427182b680970c14239403f9c9e1924044402d9e62214c1d38f3110a60234426804b10a2089c121884b0ba600fc41c85b50f361d74129802d0b89094e121884b00962144798808d109a00fc41c82270f361d7457485431db23f1a121cf3110a6023442685d30096214401f88390b6a089c3cc87570f361d743b787b70f7218f4121884f0c5e42442a5850b20f2072473f81310bfa0aa41bd843709c60cda121c24308d63cc4429804b10a2154c11342439e620cb2046c2530a86012c42882271e62214c12185c50bc20234425863d0f361dbc12c852f03f6393c3368df91f8d09660258851044e1e4c7988853048617142f0803f107216d41198671011a212c2808771072e0d441f0914b1081094e7988853011a212c0258851044e1e6c3b7877303f61bd431e87990eae393c42781c9086e1894421408d8ca63cc442982430b8a00fc41c804b10a20d04046883c8487090c4258f31172e3f1c7ba83ce8487012c42882270f361dbc798885304770ae4701860b16a22e1a01fc03f0b8a08ec875884c84773cc442985d3009621442d3803f0b8a08ec113879b0eba1c5c42582430a86152c3b3884e8487012c42882270f361d7479888530ba600fc2e2823b0b4e1c5c42582b10ede1dcc0fd82b5053217dc420403f9d4a20f40258851044e1e4c6cf8d850f363cc4429831b007e21342d3861521761864390848b108900fe79888530096214411387931b0a3a9441e831b02a2213c3248313007e0b32025c9630095089e11380391e62214c2598844844f3cc4113884d108a090c41f80dd1f8d090e79888530d4a1324319862f10822124537884e844f089c4248ea7091e090c4258253109e11e42794253908a125c41f848f0c663cc44298fc706221bdc19d83511ec21d848714243908a125c41f8f3110a63f1c76383a6847319148994227861a213c3178845044e1a944208e77107d089e7988fc48303237c0c0421d91be11ea021c8df0085082e46f82f6840f237c1e8409d91be02720c7c8df031d081646f839c8403237c11341fd91be2cc2046c8df011907d646f856883e7237c55e41e391be253a0f0c8df1781075e46f8b52839b237c7fb41af91be1e7a0d4c8df13a1067646f88d2832b237c459417991be22520bbc8df111905ae46f82ba82d3237c43e416591be20da0abc8df1069009646f802480db237c03640a18c5e169c33f87990eae1e6c3ae876f0a0217442a58217160e18e483c909102ae02842fe8131072e41243af86af04f6078c0fe41579d1a0af20aac7450ef904b67ae8fbe821f008401c410d8bce15fa084c5b508161712083c4d509962be207ccd15032a33ea07bc541037d03be208842308a103262e1905a817f113c20890fb1d2102ce06b80df0bd2018c03283ef06d61c6a051c76f0eae3dda050c21f044617fa04fccfd1ab2111c0b28ef71a31021606b8050808f011c038c02100973cc45cb40478cee1722021c6770b76168201cc04b11fa211c0238951060600e42d3804311de102c4a980710c96252a038c039008623bc2eb8847008e254402588fd0606169c3ec87d70816254c321864f08321e3411c891e8087010c828894a8087)))) (q (q (ReplayFast.packedGroup 6 0x331408f837f1aaa016c02480030846059a00ac00d002e012468980d509b6002c66e8003198a047c014803b04ee1a7c2c180150daa3f0c3b18ea5086a008a006c00d0093002c66e80490366354a024c01703b200b400b8d5909e204f426d800b19ba000c662811f005200ec605840d030a036c2e390db201a327c1d4824b018e1d0c1ef8d57071a28fc0b5820f000241940548387050235841148d2e802f000c662800b19ba005c0c682ea802f35640058cdd002e344c0cd84e70071005e0818d59001633740018cc501c6047c64f90b107be00e42738d13027a400463780631fb900560018c0b0b0e160a006c0491a25000e6ac8017084a003464f80c7000633e40058cdd034600546af848709be13641ef86910dce043c12f829b0d1a245a006c017084a357c26f800319f2121c0058cdd034e039c00a8c0b084e35541bf83b1001a05c412f858718dd005e6ad84e31ab60e140058cdd0006015c67c4003802e357c00180150272002c26f804f00b208bc279892f03be035c85840598006013c19f8c6f002e357c075800b19ba109c6aa837f00b2327c06b826a809f005c6af84df01d6000c00a800b19ba00840dc84f3193e109c6aa837f00b219046374017802a10946ad804f01da1094005822f000604e402781df01ae327c2148d5518aa31bc0058cdd084a356c0928016809f002c66e8003084a356c09284291aaa198c253822f193e436c63780178182138c1ef8344802b302c2e440039a26005c0058cdd1a26066c6058003002a00e42138425083e1a346af804f015a00840bd80eb00f20c2c356815d0672063a027c027002b013c001c4fb001608bc6ad8cdd1a26066c09080390042000c2148d5507020052001cd131ab6002c66e819b024200ec7488d5901a20e14230873b0e821b542a880030132381a029c12f01a20aba024c1a11aa5002e0058326802f13842728d5f084a356a005cc0b1ab2012400583df00fe327a005cc0b009214d460580490b8233e40058d5b1ab20e142718017086a06340dd8c9f018e3c243608e3108c204c46a340498016356c6ac8cc50256014c64f80c707be01240c681b719f2039478480638d821b3407d40499ab2014c64f800b1ab6138c02480ef007101266ac8053193e0f7c005804909e5014e0318cc51816163c03a8c0319f101260058d5b198a04ac0148d5909c6005c21a8c0b0092327c063809b18de014c0538d470b0a0bb41578223042a0ea46b08d2f0b323fa2029cd53036a356c662812b070a138c000828300a60d9a04dcd59193e002c6ad8cc5070a138c00b80ef025610d40298fdc80c7002c00b84351ab635641c284e3198a018c32b8cf880c706dc016806300eb06dc3de8d8902bd018e0778c9e802f002c6ad80170266331409580291efa3acc67c8d59070a026c0248c9f00ea06ac06383df014a1b0403186aa8137005c0998cc51d6633e46058f31079e163c60140179d66002c6ad81bb002e038404d40ed89c60082070c4db19f233140728d5b193e06346ac80c707be3c2436086cd05ea008c44540179aa606ec64f8eb30016356c60580e91e620bd400b8d5f084215f41698d2f050a038426d802303ae1512070c00b1ab6026e010807389c6356200bc4dd03b20082005c00b03b2002c2788d5f002e3acc67c8d5909b6302c7be813301c210340398d55083a193c1e74073890e0dfc1d8800d035a354a00bc4670017002c08d8b0d1ab2026c662810519f2300c6378073001611146ab843507b603b46aa80170a363f9a076c0ed0846357a082c0ed1abe31bc00584451aae10d43f480d71ab220ac64f80ef1fba1b0438f8fe308463552077c1b51aa503b6637809b198a002c08d8445030600b48ca88a901ae0fa204dc00b023603b2005c1351d6633e4077811d031a06ec7988c9f0136331421384251aaa357c0058c6f02e240641eb87ea8017026c66284251abe002c26f8d5881df03bc12c410381ae4652077ceb319f203bc637807301d2331460180e1031a06ec3f38c9f0182009c02384b7095e0412077c1171619018e6a38215043e088c10d80991a5e34d46b08d2500c6355204ccd470436026469240ed981614d206ac0d11ab103260b2909c8133351c6058215043e088c6978d351ac20e4c04bc101059901a628c881e80c70b340d78d5b01be08ac605813901d203ac076803319ba33e46dc8d571ab20a3c21d8c9f034a1ada030c0631c5201840088069094e440406440698cf215bc034406380c219e4008809700c611a4235846708da15bc0368c3d138a02640e380d5000e26b46ce854715c612cc58d40d5a22e0b2a04cc46708d211b40368bc91b923ad2031c0970b12018c1c6878706e23bfc85640638b120e7c5c290891f86018c04c40c98b12129c0648e0c812f162404b84a71c1a119c064d0810f0e144204bc0610cf21644008809708d61f2443d4097a26e19e4034cc3d006a2712031c42321010186030801100c601942c8858902b615d4162860680c3018403e849480c301843148011085e0d24879862316aa199c2ba40618b2216240348097071a01843c383710c0e0d5c88e409780d2188c2c4844500fa415407790ac80d319dc5c287b51f86129c28740618f0e3fb477f911c80230d34008807d2239004672c8011069a0184314842f072a16442e18525073e15dc23f806d215a) (q (ReplayFast.packedGroup 6 0x32c26d820704bd032e01182c300a20b1403180551daa1a5406580d3172606f41f480ce81a7308c07580f68197014488d80550046018c171813b079610b40e084f910f2000a02ac2c100a240cc7e181c1058a0b0474f906f1b4e0e8c2de805500c6014403e84f9005d015633c810c8047018c02884f70d961a5415c82c500aa0c1c06580d31b92008a069c03902b21844621853481973ac412f887a80c7037c88d869500c6136c065850f019f03843f540cb81aa018e88d80d3019e032c01c810f095a104403180e109ea0f2a070c46d08d20f2a06fc0df05823f0c81980510381037e160805100fa446c34a80cf005e13ec105820705a1035602888ba81a7014421284fb019e034c01c8dc9021d034e02880d1884a22ea067c18d019e0ae481880cb02b20bcc2b884ad1caa00ba067c051019e032c0c6805105720b1405b878b003600640408043095a310c2cb40cb80a2031e0c084fa8183030454584af14f9030625b84b1155d02fe17382d0815b27b425789de80f701ec8098159015a0c4c206407b868e01ec05ac4db04bd01ee2188415082618a41a3834f00f608141898185211a103203dc021016a0f348368f1f00f6170c4cb40b59dee0edc3068699063d02b64e38433015a3ad46fd81cd079a06141838159095102b605a843308ce271c1a780bf1dee0edc3068917015a131c2688a550f1a28f205ac43308ce0d3c05a80bf862241b431540b59dee2e6475982d8815b183426984c5121902ae00c801f0caa0c8a054c0d3019631d204cc92d0152026417340a992c621ea04cc3cf125a2ad404c846f0ba6169c1748a0b01560c1475280a881572ad404c846f00160f3c2e9892d0b4e0ba41838a0a8133201c404847d07ae21ec2f480ab20a60374028809b015201f430686211556452c0f680988157027427c40a9815202ac26684d3132502ae4d484c7133902a647488db098a2362053c0a9014e22ac2e980611b3602ac09f8691074e25e453040ab915e1a4442c886d060200dc084802d1b920bc2053c0a700c24152053c8890d2a22c403084cf113244046174061814e0184054cf311161018603080a7094e009c79884b1112d018625380a7004e17cc5c688a7082225dc03085c8814f129c0138691098200b46e48a60814b1564008409b83b6077402881f50c15026630585430c6616c426d85f900020edc247820b1c963b1484184f103d207ac128824f049a1e6c19e8d2718ee31a43809149026211d203fc5c90045010603f8f6d008101fe0ad84630c9243ac76980ff134101060208b371c9d0106324804080a713bc029407584da00ba037c6790bb90126024817e80c711b408940598cf60a2a02bc32500ab0c9c028cf3100ae037c02a805100b1015e03a83210016015415181d300de01fc16a82d91e8e3d6c16581fb0c4e194c01081e7166e0ae4158828f0522018c200804900ae026447f854b0a5a1db43be8389097216ac2d3899a81330c0c17f84b9133501fe1908f911d723a9474d8b4305960f0c10081f880df01d419081d100fe01bc6d18d950f8501fe7c88d8902f901be03a8055004e0c8403f809900de14ea04cc1d10642037c29c82c680ff01d4190800b056245ec7a384b9008d01d602a807500fe046c530407f826a015476840638642368c1158db50542018a03ac1350642002c02a80df03be1fa4368807f1dba372403a802080ff0c8416680df00aa04d40ef811b0642002c06f80550fd21b4403f80750f2101fe07480df00aa04d40ef87e903760c840b58dc9059601bc13287eb02d208fc012834306ba07ca03acb6f05fe112a039c1af09e5018e1908edd0d160f0a02ac321059a01540ed81d901be0b2c121822b03222cdc0f284770ca614ec29a81330c520d8a02dc49d0902050c50f405986420b3202ac32100b2015421482cc80ab07641908d8900b20564158850d1e62015401681db02ee11dc15c842f0596090c6da8211034a14d4099858908ae147a02ac1db02ee01541908d8905620ae40ec82a300b2123c2538ef70016056423b804900ae2c7402d854307121de46c28063061a1002031c5d318b21cf40a682ff02ea1334510405b8cd61004351816f19fe33d432c8d0280b3076c0bb847709e5015e8ba8987060626f202ac3211f910126024830305fe26d2024c981060a28c201dc6370636097485d400380063f0c189803a803b0cc400e403b80063f0c77c803b0092372403787c7004614ec26d804f816a1faa024c0ab0b0d00ee0018fc31fb6172c01d85871f5241146c6859d02e60ac41388135053208945dd83491c1900ee7e181bb08ca0b2a006c523001900a623380be8007000c68040178c26441450e40039732058c61c8c7b02de000c03f8321130900561ca88b6801b051c4a2400b801a356c039800d001608bc00a800d1ab6002c66e8003198a047c230810b0e7500560068d5b070a3562006c00b19ba000c662811f002e136c0248d1301aa003402d801500aa003400b80491a26035426d800b19ba000c662811f0b0610fc6ac81cf0dd61bc435e86d50e561d8c21a80291fb6425c64f800107be40fc15384088053136c1d4840507ae3cc412f847c802b005c0248d1301aa136c0058cdd0006331408f80290076005464f8d59009e1aac3778160802b00546ac804f801a005c0248d1301aa136c0058cdd0006) (ReplayFast.packedGroup 6 0x182c317854308e61e643ab81c90cba116422e84fb041a3bdc0544037806e01fe045800e806f033400780cb006e01741a08f31086a01fc2074037801e01741a080cd1e6210d42e98037005a01fe2b981d905b61712007cf31019a003c4688435011a0f3a007c0cd061a0174798885f046a048406684db0cea235400785c501a2414408288d50c5e11cc3cc87570f361dbc3c9843503de17e42da87cf0f9a3f5c46581c90cba1dd42e882410a5a1a3c22e845b042a01fc15483ab20c90346798885f020a048446a862f08e61e643ab800f0b8a10d40f785f90f9e1f348288fd71196072432e8241042e117422d821505523eea066cf31171a009a065c4c510b102360ec84fb03023932033c04101a10176046802700ba076427d8f3110e60234013846700cd0176798802d00ba21ca046c0fd1e6221ca045c4c50211003e15285ab0466092c2eb87cd024204143e788730cde0ad431782410a2e023446284731196150c0f4879b0e021c143ae825b0c0203343298d910a4222142c28e010196022c29f82870c3a07ec18c8491051222c40a5800e81b7372412f40d3860e015a068c4c51159030645180c104be0b842f980d314fd03060608f3115a502663488098818324d42668ab080b7016c4d640b5860600b2056c941092e244a053c4a1014e046a050c11905b101d603a8f3100722e5c08f80a117ee034421f40a18072001c45d40759e6200bc0288001015a236c15288ed0bee041c5cb8039023e1f543e9802f0222397c03a80a100b502b67988b970626041c0058ea5060623ea032c4b5161d000e0018065027202b40ee8484815b11e4212800301b6109c1e686491739007608d8c38800702d42788003084e0764016801d079a0edc79880ac803b000c05a81d9005a109c278801d018236344158887098e222200ec38d003a0dc41b68311152a299c59485ef0c05030654a83e8816b000c7988a6080ef03041d240719e6211ba001c05700e207642128071007e3d6c038800300ee191c010842702720144164848500d61734606838d033a0edc393882b094203b203bc071007e0714001c071037606e405a84250042000c189811309563032038c07122a604cc02880771a02000c6a78d7919ce32a46168ffa80ef4654038813300ee069408e842720da1a6c14d407780e2109c03b8fdb023a04ac0718b5a80ef0aac1e68077200d04ae67d817118e1008e0118b98824b13ec09180510002104432a87ab0b920b5c2268159176630ac17780170bf630f2091c4db1f0e097a053c0270926029a05bcea720fa2b0a026c04d016d02fe02680be824301348bd400d809a003208fc04d091101260268048823b013448b411b809a21e208bc04d0a91044e02687ca822301346f2410f809a2a02086c04d1251042e0268968821301344574107809a2512082c04d11ad040e026890481ff01344b240fb809a2b3207cc04d154103de0268b2a81df013457840ed809a2912075c0f9034206b467840e9809a3e1425640e780660f9a072c04d0959038e0b88c4a8047008c65a818318a501364b1804c81bf1924137857c81a712c455840cf953e26da065c2330e020eb412d40c58cce19ac7b7872480e713e4310807307ed02660c684d3099a026205bc0b7020e2a3c2bc8aa6816f25142aa896c815b2214269860c80b7016c798896a80b7016c20c8691144d016e3d5890312c625a4016830300160c4c798896b0ba6258c4b485a712c6240c4b4802d060625ac20588f511ca41444af8501046a250c0ac805b098a13242758bb3126a249c48a82571e8e0e7c2fb844907cd027e2539100811306cc0d08cd680ff169c0964061809a0184256407580ea24fa026c6770b9201fc348804d004221ea026c07f0972013403f86770b920c5488d8da309662abc0448aaa80ff258c798807f004e0bcc4588677095e1724023407f92c601fc79886770b9221ea03fc09f05e619dc03f409fa236027c79886771dba26a425785c91339027e05b824b012202b418a809e815b0bcc79880ad1465027e1d483ff013e3b6c63a40b79e62366c52a89631b3619dc52d84af044d0136088804d1e6223544b1815108310136179811112c6106476e8ecf0b0a013405b82ff134a031425989ba818b3b74088804d12c610647678585016e0bfc4d28795095e266205bca1f096612bc51b8795142502b617f804d862a002a021c123097d00fe08d8f3103b206ec028803f052e00841f580ac807f076408d80211e6200fc0dd8051008601340008b5d050602b2026c04303b2015c08d8315036e1b440108f3105a6045c01f81bb00a215f4000804d059e07941128b3703fa02dc3f5404d884202b4530844b05060c6c13f8ca88087076479882d30376014402690cb018a15f4065804302ad032e08d85f70fd503162c890e4816f17bc0b4836107e100fe79881d5007e076408d81b7037601440ea818d0002352467d8ca10fd6087c06283d71e121b0438682df02623594035819c815b3c4405640838b3e092412381f2810315ec27c803880c7126c01640558e5200b2021c24501060a5414e402382e205b4624401b830e353200cc0cb00c60ae416280cf004640c405b878b0006006c00c8081167a010c43c4023819e1a54065802305860b1402a813b147e0fa4017405580aa018c0288c22819f060401140cb8046))) (q (q (ReplayFast.packedGroup 6 0x16403c83c11f8601c400885ef07d901c603984a700e201da03ccd9103e20d342e183d50192110420a80f101e901ce6c881f100f23d5c20a807280f336440f8810100e7059473a405980b2167c73a801312ea0d3472c848f009201cc6c8800b8592002a039c6350a8601ac05884590cc202ec4d640599b2207c4038834d00b20e7c0b2810100e60d3a02cc6270c4601c41a68e591b22170c2bf853100b20b244b880b1094e198479e4059802625d4024800a8027004c32483071b2207c4009855900e239644ba80a506e601640f1834d02ca164c2e1817900f20f4c039c4a700ed004e33d80711cb2170c009855b00e614dc6d985330b2606542bf4073860e025c2e18d91069a01c40f88013060e19ec0b2808303c615fc17c85ed02a611ba009cd9103e23964116834d0aee25541c780130192020c0f1807905f501c673d85c90cf23724032406b80e203fc6e4806a80e303bc03584cb099a03e470780f680d701ac79880f680d703ec26280ee80cf17cc03b404f8112042a003c05100ae031c003404580ae001c195403196b633ea00cc0d70d763df2003cf310032001c25d806a8033001c018801914c100c60288045062601ac01880610af500c602881c3042206fc894915d031a0c1c60e80c300621ff465d8d07042a2e2a022c007062601ac0288045117606f48948137006a15ec0308425176a037c14f84030b9a0df401880c300ce20ac62f8cbb192a348413c8129044615b2022c06b00a2011409b88ba808b01440e0807100a2070406c806b000e013c0228e4f090a22ea027c0510382001c027831316c901c60358051079601c414682fb000e006400740718bd2080c45d406b800e0084028803900d303ac0398068800f0144003806b1b9203ac01c40079b9201c406a800700c901c602880190582038403086ca80d70144038806b007201ce0a7872c80e30144034815480d7036c0134003800604f46e4801503be01ac23580b31ef200ba035c0150006372409e81df01ae3de4003806b088a0fa4415805515261304551406b9e8e000a032c12715e601944b34003800601ac809800e80d701ec00a80731e660e34038806b03aa00fc03f87eb073e422400182ac80ff015c189869b095644b203dc003002a01cc799839101ca01ea039c071007e3d6a038cb7d002b014427881d9002a119c23b8003001e0874039807102b22d54613407383b20054278807308ce003c028860b08ee08742b18f3100fd01c623381d900e1008e0da8c8c802b119c79881d9079e3a940ee80f30006014479881d903ba13c409e80231d660b5400a860b0ef611ba047c4db04c1023604084f300a218843058455043a00b4798856308ce01fa044c089061a250c4b5802d09360064880820b0136182c31089590a863a9c264879b00aa1dbc2f48f750c36257a044c089061a25aa044c30d07e900a64a18089020e16cc0148055011a442c46d802d060a0c1c005408d91f618bc88588db06021a043cd876f011a3cc44a3408d868223b40cb823b127d00a6014892d1e62133c4a340298112041c2d98943075200a47ba89e30c5e44042088947127e123c04785d90cfe24f43cd87990a8e1dbc283402981120ea40468029011f026c074408d811224f44f18947128618dc083862f09fe01544f183a9128e177c01680290e3203a43cd87930e7e1ecc6c28dcf00a20004305827d0a8623b482390eb049a236a044c107121a0374044820b09f1022604480512246129c836408981120144891408980aa17ac2f280bd1b7620aa006c00d00590136798804d128213244b3404d9e6201342d385d507ae119c26d84350112064c48c8947092e00b46bb8c2b01161e6c397875d07720eec89385fd0c020cec04785430546088472e830f0a6a2eba044c4db0c3e3cc4004804d87ae0132014c4671d6200b408e8c390a6a00a203ac0550112407403a408b86ea3a9c77e830312b623a411e8906811301d4267805480eb14f449c40559e6224ac03a8055007101d603a8f31125501d603a891b098a247203ac0751cbe0024086408788e2002203ac08708ce01d448d4087810e3a0c4844087821a0104493862f00ea246c20889e31256247431b86a50f361e643c9876f0eae361432a87ab11f243144759051124611341a886370822043431785270bb2120c2958dbb1242150c8664075886a1a5423e405589662472004c13f0b9200240168159002e2eca004c0090822016c317813f0caa174c2d3802d00aa23ec3c7830311da45bc828879b0f32028c49f4055805a12cc0448038801304fc2a18009010e23ec26490e88013150c02d8075128200244ae85011d7a17644ab8ec11cb2238c4c580ad122608d418083a11dc900264a0805b0c5e04fc3488f2f11e6002411b805480eb04fc016815900ea0226233812480eb09ec03a408780b6152c09f890080ff13c4001807b0f0e452c23e40698112157a023c60b00d21822007c00f008d019e00c82c680bb283c05c4037801e011c6e4825502b2159a007c00f0626015a007c05d001e00dc020807f010e0d0418085b50b8a43bc03387a50d421a0477d862f022d019e01b807f001e017404383410b8a0ae403380cd099e4144726888f005a0c746f5408780ce003c043885480cf003c06580cd006e037403f85f9001e18fc02e83410602171415c80670002) (ReplayFast.packedGroup 6 0x43c53d80c10942085a008c001175e07dc21c8042801f036c002400b80ae002c183800e801704fc7bc80370022009c260800a80230044002400b9b92001a004c02b19c210e46b9400582b2001400580071e621b4412a85c9013100160038031000a001c0118cfa800b002c29a82cd001617241898009001614d4028800503ba076c7be85db00ba0b3c1698019003e17dc023829916c6167c073400b880e001a004c0eb000d001600285c916f9001633c859b0b2219ec002803502922e9443d802f086a0f5c53383e7088a2ea400a8b9100a60ea4072801c800b001c002800b1d6a00243118679006a05245bd81b110f62d2c5d180d70855002602b800b000a001c1898003034a02142c38009001e018475840098012001a002c67b000e0bec708858d0b2a004c00281a4802b04d48b1401380be06fc003400d916e016c8b5400b80be001a004cb5f08a5001e7988009001a004c3f0802d002e24642518025000e0104000800b004218bc04686a504161e74024807d038e0054374854312b6392c10c802911d23bdc0488305031602a463b81890ca23132014c013004a00240068017005a0104010808d041601f44ad89190946001c02485431c9607a427f862f00160e6c2d9807100d601ec48385cf0e9e23da012c025001a00b400980171232128c3ef800909b610d4026805508e23dd401e8020804b00340168013002e2464251808b0f261d1c49c89470736066427e890702821b4200bc02d002e00340098009004a251c24d808b0f361cfc03a8e7712b6129c37b831106761e1c7b3823912d5009600b8009094e00b4009800d1cf6251c4ad849b01161e6c39f8e7906763d9c72f896a8027003401480130012021c03a4013801200942538013220200e2009c02d001a00240128e77127a18cc019804b1b7e0c0c0094039898a00240128e770052003449886330072018c04440398012009473b893100671e6c39f800d0c66002401284a70052169c01c8033004100e63cd873f1ece0cec188403388f20312012c009004a00e2015c4371e690096004802b091e00a400682670f361e4c3b78d85004a0274028800100661314109893f20a2013a019c00900560034012809d00a2000400a80290066136c3e8892d0076150c0fb85fb0cb2352a012c637005200ac247800d04ce1e4c6c28dd10f321d5c3cd876f0012119c2088f75001a18bc2e98655004a1c8c06984c280670024015848f0052174c006890d0066008431784c504ce18343cd879908223dd43b787570a11013e47682a521b2004a01dc62f0d4a1e6c39783bd0f321d5c3ae84c5092e18dc2d38389221e098c1fe819e80730c340104033861a0022015c009010200542794029801202340038009007201242a18067009e168c039805900fe00a40068041004218dc31780010016136c247820b098a19fc131802d00f20f9c0ed81dd0f361e64054835103da20cc019872f0ede1d5c015820f00ca1bd40cf80951222238409882ed04d100e600480410016132402a40178012129c046401391f63a9446d40099e6200244a380091e6200e42578939006a1722004c7ab001209ec47d4009807200340048013005a128425988ed0076102c0478942802702d40064009801a02d4004804100721a4403680170976195400982d7219601ba00bc039001a36fc13d8943127a3b947af801680db4144036406f8f361dbc0fd86910bb218f42978351005e07840b4829300dd00268288039001a169c004802d1ec612e4259893f012624b2004c00d0d22002443d408f8b4e0102037c5f707ce17dc1a8835f0a5e07ec0d4406d84f624fa012c5f701561954226845106be0d9408a817700da00941228ee680db05dc82e81ff015e01b2006c00d0f56040a006c00d00de1954208858b0bc62eca037cf31017d0036172800c8053001c02c806e801700a4005404d8bf20132046c08d001500262fc8008810f17e404340898bf202da023c0470015020e15f800a80ff442c00540418082002a03ec09b0015001e003800a80f743ac005407980fa002a03bc5f905dd01ce310800a80e31eec005406fa246002a035d0530015019e3ff800a80cb158c005405b8ac2002a02cc5e90015013e2dc800a8093182c005401983760062010c04f00b5005e26d80a680271954050400b8092005c0098f31098e2b3c03284670016071c27d400b80d60ea40248f3100b2002c00b801311a20514010879d0dd2019c0c48ea5019d01ae7988049002e004c2638acf00ca027c53640659e62005c0c6806480430124798802080cf3cc4009801700ce012426384b5159e2c3c233830d0249019e00b818d081e3de400740599e6201ac02c830300cd0166798805900cf0124468405980b201ac18280491d4a3b0c4db4059802e0bf4024818d00de28ca024c017099a004a00bcf310092005c26d805901b6234202cc0491b9215340248123002d01267988967002601ac00b830d098a0024499400b802601ac6df8a7700150086009806b0936234200bc0171b9200e400b80651c1e072a00bc013002e00e42578932802f019c1298020801729b40058b1a8027004c7988017027e287200bcaf305ca17246e4882d128222ac18e8017173d004e79888ab01a62bcc009808f0c59004e1298ada802307647c2800e801736444ba80130092002c009897500e6)) (q (ReplayFast.packedGroup 2 0x136c06d8069000d0006183800300a2003c0008005031a00fc0e981d505aa0034289801b002208a441980090086138c671401180220122006c307000a06e402881d303aa004c041803f05aa0124895800c80270c1c0018ed3000a06e401f82d503f60b643298dc9031a003c028801b002201dc1f4882b0012) (ReplayFast.packedGroup 0 0x16015c00080450002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23855 : (runProg 6 (evenMask 217) (s23855,get4 s23855 0) p23855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h47 h64 h78 h90 h91 h95 h96 h104 h106 h109 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u96 (R u91 (R u90 Z1421 90) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s23855 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4549,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R Z5524 u109 109),Z950,Z950⟩,⟨Z2046,(R (R (R Z6532 u64 64) u92 92) u128 128),Z2046,Z2046⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z213 65),(R Z4846 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,Z5723,Z1135,Z1135⟩,⟨Z2285,Z6901,Z2285,Z2285⟩,(R Z3180 u64 64)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4975,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1509,Z5841,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7394 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩,⟨⟨Z669,Z5111,Z669,Z669⟩,⟨(R u4 Z1833 4),(R Z6190 u92 92),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R (R Z7851 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z5564 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2169 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z2929 57)⟩,⟨⟨Z281,(R Z4872 u78 78),Z281,Z281⟩,⟨(R Z1181 u95 95),Z5748,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2364,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2364,Z2364⟩,Z3331⟩,⟨⟨(R u4 Z551 4),Z5006,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1646 96),Z5865,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2608 u122 122),(R (R Z7488 u64 64) u128 128),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3633⟩,⟨⟨(R u47 Z715 47),(R Z5166 u109 109),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u117 Z1903 117),Z6266,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2752 117),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4740 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z5657,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2219,Z6732,Z2219,Z2219⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z335 4),(R Z4890 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),Z5801,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u47 Z2411 47),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3385⟩,⟨⟨Z599,(R Z5032 u109 109),Z599,Z599⟩,⟨Z1735,Z6014,Z1735,Z1735⟩,⟨Z2665,(R (R Z7681 u64 64) u128 128),Z2665,Z2665⟩,Z3729⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R Z5227 u109 109),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨Z1959,Z6334,Z1959,Z1959⟩,(R u117 Z2784 117),(R Z4015 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4773 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,Z5695,Z1105,Z1105⟩,⟨(R Z2264 u42 42),Z6798,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3086⟩,⟨⟨Z387,Z4916,Z387,Z387⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5822 u109 109),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u47 Z2458 47),(R (R Z7277 u64 64) u128 128),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3441⟩,⟨⟨Z653,Z5050,Z653,Z653⟩,⟨Z1797,Z6110,Z1797,Z1797⟩,⟨Z2698,(R (R Z7768 u64 64) u128 128),Z2698,Z2698⟩,Z3763⟩,⟨⟨(R u1 Z814 1),(R Z5285 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u47 Z1988 47),Z6430,(R u47 Z1988 47),(R u47 Z1988 47)⟩,(R u53 Z2821 53),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4591 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),Z5541,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2055,(R (R Z6566 u64 64) u128 128),Z2055,Z2055⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z225,(R (R Z4851 u78 78) u109 109),Z225,Z225⟩,⟨Z1152,(R Z5727 u109 109),Z1152,Z1152⟩,⟨Z2304,Z6917,Z2304,Z2304⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z515,Z4991,Z515,Z515⟩,⟨(R u96 Z1528 96),Z5845,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7428 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩,⟨⟨Z676,Z5131,Z676,Z676⟩,⟨(R u4 Z1838 4),Z6218,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2739 117),Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4676,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z5570,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2180 106),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z2940 121)⟩,⟨⟨Z306,(R (R Z4876 u78 78) u109 109),Z306,Z306⟩,⟨Z1198,(R Z5789 u109 109),Z1198,Z1198⟩,⟨(R u106 Z2386 106),(R (R Z7033 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3352⟩,⟨⟨(R u4 Z560 4),Z5010,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5870,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2623,(R (R Z7563 u64 64) u128 128),Z2623,Z2623⟩,Z3645⟩,⟨⟨Z719,(R Z5171 u109 109),Z719,Z719⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,(R u53 Z2756 53),Z3884⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4745 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z5672 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2230,(R (R Z6747 u64 64) u128 128),Z2230,Z2230⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u4 Z345 4),(R Z4895 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1331 90),Z5810,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u47 Z2415 47),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3412⟩,⟨⟨Z615,Z5036,Z615,Z615⟩,⟨(R u106 Z1749 106),Z6038,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2670,(R (R (R (R Z7704 u64 64) u92 92) u95 95) u128 128),Z2670,Z2670⟩,Z3735⟩,⟨⟨Z762,Z5251,Z762,Z762⟩,⟨Z1970,(R (R Z6348 u64 64) u128 128),Z1970,Z1970⟩,(R u117 Z2788 117),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4783 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,Z5701,Z1116,Z1116⟩,⟨(R u106 Z2270 106),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u65 Z415 65),Z4920,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1470,(R Z5829 u109 109),Z1470,Z1470⟩,⟨Z2465,(R (R Z7292 u64 64) u128 128),Z2465,Z2465⟩,Z3456⟩,⟨⟨Z657,Z5054,Z657,Z657⟩,⟨Z1805,Z6140,Z1805,Z1805⟩,⟨Z2705,(R (R (R Z7796 u64 64) u95 95) u128 128),Z2705,Z2705⟩,Z3784⟩,⟨⟨Z864,(R Z5289 u109 109),Z864,Z864⟩,⟨(R (R Z2025 u104 104) u111 111),Z6466,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u117 Z2835 117),Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z5555,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2916 57)⟩,⟨⟨Z248,(R Z4855 u78 78),Z248,Z248⟩,⟨Z1162,(R Z5731 u109 109),Z1162,Z1162⟩,⟨Z2350,(R Z6937 u95 95),Z2350,Z2350⟩,Z3211⟩,⟨⟨(R u91 Z525 91),Z4997,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1535,Z5850,Z1535,Z1535⟩,⟨Z2581,Z7451,Z2581,Z2581⟩,Z3587⟩,⟨⟨Z707,Z5147,Z707,Z707⟩,⟨(R u68 Z1859 68),Z6236,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2743 117),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4692,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,Z5582,Z1023,Z1023⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z6686 u64 64) u128 128),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u57 Z2948 57)⟩,⟨⟨Z322,(R (R Z4882 u78 78) u109 109),Z322,Z322⟩,⟨(R u96 Z1210 96),(R Z5793 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u47 Z2403 47),Z7058,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3359⟩,⟨⟨(R u4 Z566 4),Z5023,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2644,Z2644⟩,Z3689⟩,⟨⟨(R u47 Z723 47),Z5177,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1935,(R (R Z6290 u64 64) u128 128),Z1935,Z1935⟩,(R u53 Z2760 53),Z3954⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4749 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,(R Z5684 u109 109),Z1088,Z1088⟩,⟨(R Z2238 u111 111),Z6775,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z352 4),(R Z4900 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z5814,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R u47 Z2419 47),(R Z7179 u95 95),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3418⟩,⟨⟨Z637,Z5040,Z637,Z637⟩,⟨Z1765,(R Z6058 u92 92),Z1765,Z1765⟩,⟨Z2681,(R Z7739 u95 95),Z2681,Z2681⟩,Z3741⟩,⟨⟨(R Z784 u32 32),Z5267,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1974 u104 104),Z6374,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u53 Z2807 53),Z4087⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4822 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,Z5706,Z1124,Z1124⟩,⟨Z2274,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2274,Z2274⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z428 65),Z4932,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1481,(R Z5833 u109 109),Z1481,Z1481⟩,⟨Z2493,(R (R Z7306 u64 64) u128 128),Z2493,Z2493⟩,Z3472⟩,⟨⟨Z661,Z5061,Z661,Z661⟩,⟨Z1815,Z6154,Z1815,Z1815⟩,⟨Z2714,(R (R (R Z7822 u64 64) u104 104) u128 128),Z2714,Z2714⟩,Z3801⟩,⟨⟨(R u90 Z899 90),Z5296,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2029 u111 111),(R (R Z6490 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u117 Z2845 117),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4644 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z5559 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2125 121),Z6634,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z275 u78 78),(R (R Z4868 u78 78) u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1177 u95 95),Z5737,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2357,(R Z6976 u104 104),Z2357,Z2357⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨(R u91 Z535 91),Z5001,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1567,Z5856,Z1567,Z1567⟩,⟨Z2599,(R (R (R Z7478 u64 64) u104 104) u128 128),Z2599,Z2599⟩,Z3595⟩,⟨⟨Z711,Z5162,Z711,Z711⟩,⟨(R u53 Z1874 53),Z6254,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2748 117),Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4733 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),Z5586,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u47 Z2196 47),(R (R Z6700 u64 64) u128 128),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 Z3001 57)⟩,⟨⟨Z329,(R Z4886 u78 78),Z329,Z329⟩,⟨(R u96 Z1217 96),Z5797,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u47 Z2407 47),Z7078,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3376⟩,⟨⟨(R u68 Z583 68),Z5028,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1706,Z5990,Z1706,Z1706⟩,⟨Z2649,(R (R Z7666 u64 64) u128 128),Z2649,Z2649⟩,Z3696⟩,⟨⟨Z733,Z5190,Z733,Z733⟩,⟨Z1945,Z6312,Z1945,Z1945⟩,(R u117 Z2780 117),(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4760 u78 78) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1099,Z5691,Z1099,Z1099⟩,⟨Z2242,(R Z6787 u104 104),Z2242,Z2242⟩,Z3072⟩,⟨⟨(R u68 Z366 68),Z4912,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95),(R Z5818 u109 109),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95)⟩,⟨(R u47 Z2425 47),(R (R Z7237 u64 64) u128 128),(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3425⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5044,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1787,Z6094,Z1787,Z1787⟩,⟨Z2694,(R (R (R Z7758 u64 64) u104 104) u128 128),Z2694,Z2694⟩,Z3753⟩,⟨⟨(R u96 Z794 96),Z5281,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1978,(R (R Z6398 u64 64) u128 128),Z1978,Z1978⟩,(R u53 Z2817 53),Z4095⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4841 u78 78) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,Z5719,Z1129,Z1129⟩,⟨(R u106 Z2280 106),Z6879,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z462 u42 42),Z4968,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1498 u89 89),(R Z5837 u109 109),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R Z7361 u64 64) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3498⟩,⟨⟨Z665,Z5067,Z665,Z665⟩,⟨(R u4 Z1825 4),Z6170,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2718,(R (R (R Z7839 u64 64) u104 104) u128 128),Z2718,Z2718⟩,Z3826⟩,⟨⟨Z913,Z5306,Z913,Z913⟩,⟨Z2040,(R Z6514 u92 92),Z2040,Z2040⟩,Z2859,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z952 91),Z5525,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2047,(R Z6546 u104 104),Z2047,Z2047⟩,(R (R Z2906 u104 104) u128 128)⟩,⟨⟨(R u65 Z214 65),(R Z4847 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,Z5724,Z1137,Z1137⟩,⟨Z2287,Z6902,Z2287,Z2287⟩,(R Z3181 u64 64)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4976,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1510,Z5842,Z1510,Z1510⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7397 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3534⟩,⟨⟨Z670,Z5112,Z670,Z670⟩,⟨(R u4 Z1834 4),Z6206,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2736 53),Z3832⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4669,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z5565 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2173 106),(R Z6654 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2935 121)⟩,⟨⟨Z302,(R Z4873 u78 78),Z302,Z302⟩,⟨Z1182,Z5749,Z1182,Z1182⟩,⟨Z2368,(R (R Z7021 u64 64) u128 128),Z2368,Z2368⟩,Z3337⟩,⟨⟨(R u4 Z554 4),Z5007,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),Z5866,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R Z2610 u122 122),(R (R Z7511 u64 64) u128 128),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3635⟩,⟨⟨Z716,(R Z5168 u109 109),Z716,Z716⟩,⟨(R u117 Z1907 117),(R Z6270 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2753,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4742 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z5660,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2223,Z6733,Z2223,Z2223⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z339 4),(R Z4891 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),Z5803,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u47 Z2412 47),Z7133,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3386⟩,⟨⟨Z602,(R Z5033 u109 109),Z602,Z602⟩,⟨(R u106 Z1740 106),Z6022,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2666,(R (R Z7684 u64 64) u128 128),Z2666,Z2666⟩,Z3730⟩,⟨⟨(R (R Z756 u95 95) u111 111),Z5229,(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z1967,Z6336,Z1967,Z1967⟩,(R u117 Z2785 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4775 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1113,Z5696,Z1113,Z1113⟩,⟨(R Z2265 u42 42),(R (R Z6805 u64 64) u128 128),(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4917,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5824 u109 109),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u47 Z2459 47),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3443⟩,⟨⟨Z654,Z5051,Z654,Z654⟩,⟨Z1799,Z6114,Z1799,Z1799⟩,⟨Z2699,(R (R (R Z7781 u64 64) u95 95) u128 128),Z2699,Z2699⟩,Z3776⟩,⟨⟨(R u1 Z823 1),(R Z5286 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u47 Z1995 47),Z6434,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u53 Z2822 53),Z4217⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4593,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R Z5551 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2056,(R (R Z6568 u64 64) u128 128),Z2056,Z2056⟩,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨Z238,(R Z4852 u78 78),Z238,Z238⟩,⟨Z1156,(R Z5728 u109 109),Z1156,Z1156⟩,⟨(R u47 Z2310 47),(R Z6923 u95 95),(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z517 u27 27),Z4993,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1530 96),Z5846,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7433 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3581⟩,⟨⟨Z678,Z5134,Z678,Z678⟩,⟨(R u68 Z1848 68),Z6226,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2740 117),Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4681,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z5571,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R (R Z6672 u64 64) u104 104) u128 128),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u121 Z2942 121)⟩,⟨⟨Z307,(R (R Z4879 u78 78) u109 109),Z307,Z307⟩,⟨(R Z1203 u32 32),(R Z5790 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2391 106),(R (R Z7036 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3353⟩,⟨⟨(R u4 Z561 4),Z5011,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z5871,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨Z2634,(R (R Z7577 u64 64) u128 128),Z2634,Z2634⟩,Z3647⟩,⟨⟨(R u47 Z720 47),Z5172,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1926,Z6278,Z1926,Z1926⟩,(R u53 Z2757 53),Z3885⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4746 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1076,Z5673,Z1076,Z1076⟩,⟨Z2235,(R (R Z6763 u64 64) u128 128),Z2235,Z2235⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z346 4),(R Z4897 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z5811,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩,⟨(R u47 Z2416 47),(R (R Z7169 u64 64) u128 128),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3413⟩,⟨⟨Z618,Z5037,Z618,Z618⟩,⟨Z1750,Z6040,Z1750,Z1750⟩,⟨Z2671,(R (R (R (R Z7722 u64 64) u92 92) u104 104) u128 128),Z2671,Z2671⟩,Z3737⟩,⟨⟨(R Z779 u32 32),Z5259,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1971 u104 104),Z6350,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u117 Z2789 117),(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4817 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,Z5703,Z1118,Z1118⟩,⟨(R u106 Z2271 106),Z6844,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4926,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1471,(R Z5830 u109 109),Z1471,Z1471⟩,⟨Z2467,Z7297,Z2467,Z2467⟩,Z3469⟩,⟨⟨Z658,Z5055,Z658,Z658⟩,⟨Z1808,Z6142,Z1808,Z1808⟩,⟨Z2709,(R (R (R Z7807 u64 64) u104 104) u128 128),Z2709,Z2709⟩,Z3786⟩,⟨⟨Z877,(R Z5290 u109 109),Z877,Z877⟩,⟨(R Z2026 u104 104),(R Z6470 u104 104),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u117 Z2836 117),Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z5556,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6626 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2917 57)⟩,⟨⟨Z250,(R Z4856 u78 78),Z250,Z250⟩,⟨Z1167,Z5734,Z1167,Z1167⟩,⟨Z2351,(R Z6940 u104 104),Z2351,Z2351⟩,(R Z3233 u64 64)⟩,⟨⟨Z526,Z4998,Z526,Z526⟩,⟨(R u96 (R u90 Z1537 90) 96),Z5851,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2582,(R (R Z7452 u64 64) u128 128),Z2582,Z2582⟩,Z3589⟩,⟨⟨Z708,(R Z5157 u109 109),Z708,Z708⟩,⟨(R u68 Z1860 68),Z6238,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2744 117),Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4697,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z5583,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z6688 u64 64) u128 128),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u57 Z2951 57)⟩,⟨⟨Z323,(R Z4883 u78 78),Z323,Z323⟩,⟨Z1212,(R Z5794 u109 109),Z1212,Z1212⟩,⟨(R u47 Z2404 47),Z7064,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3372⟩,⟨⟨(R u68 Z574 68),Z5025,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1692 65),Z5970,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R (R (R Z7642 u64 64) u92 92) u128 128),Z2645,Z2645⟩,Z3690⟩,⟨⟨(R u47 Z724 47),Z5182,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1937,(R (R Z6292 u64 64) u128 128),Z1937,Z1937⟩,(R u53 Z2761 53),Z3958⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4750 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1090,(R Z5685 u109 109),Z1090,Z1090⟩,⟨Z2239,(R (R Z6778 u64 64) u128 128),Z2239,Z2239⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z353 4),(R Z4901 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1387 91),Z5815,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2420 47),(R (R Z7187 u64 64) u128 128),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3420⟩,⟨⟨Z639,Z5041,Z639,Z639⟩,⟨Z1771,Z6074,Z1771,Z1771⟩,⟨Z2683,(R (R (R Z7740 u64 64) u95 95) u128 128),Z2683,Z2683⟩,Z3742⟩,⟨⟨(R u96 Z790 96),(R Z5277 u109 109),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1975,(R Z6378 u104 104),Z1975,Z1975⟩,(R u53 Z2808 53),(R Z4089 u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4825 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,Z5707,Z1126,Z1126⟩,⟨Z2275,(R (R Z6862 u64 64) u128 128),Z2275,Z2275⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z431 65),Z4933,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1495 u89 89) u95 95),(R Z5834 u109 109),(R (R Z1495 u89 89) u95 95),(R (R Z1495 u89 89) u95 95)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z7342 u64 64) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3475⟩,⟨⟨Z662,Z5064,Z662,Z662⟩,⟨Z1816,Z6162,Z1816,Z1816⟩,⟨Z2715,(R (R Z7826 u64 64) u128 128),Z2715,Z2715⟩,Z3806⟩,⟨⟨(R u90 Z901 90),Z5297,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2032,(R (R Z6492 u64 64) u128 128),Z2032,Z2032⟩,(R u117 Z2846 117),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4648 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z5561 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2163 106),Z6638,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z276 u78 78),(R Z4869 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,Z5742,Z1178,Z1178⟩,⟨Z2358,(R (R Z6981 u64 64) u128 128),Z2358,Z2358⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨(R u91 Z538 91),Z5003,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1568,Z5859,Z1568,Z1568⟩,⟨Z2602,(R (R Z7482 u64 64) u128 128),Z2602,Z2602⟩,Z3596⟩,⟨⟨(R u47 Z712 47),Z5163,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u53 Z1879 53),Z6256,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2749 117),Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4734 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),Z5654,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2198,(R (R Z6710 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z3002 57)⟩,⟨⟨Z330,(R Z4887 u78 78),Z330,Z330⟩,⟨(R u96 Z1219 96),Z5798,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u47 Z2408 47),(R (R Z7081 u64 64) u128 128),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3380⟩,⟨⟨(R u68 Z587 68),(R Z5029 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨Z2658,Z7671,Z2658,Z2658⟩,Z3725⟩,⟨⟨Z736,Z5191,Z736,Z736⟩,⟨Z1948,Z6322,Z1948,Z1948⟩,(R u117 Z2781 117),(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4761 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,Z5692,Z1100,Z1100⟩,⟨Z2250,Z6789,Z2250,Z2250⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z371 68),(R Z4913 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),(R Z5819 u109 109),(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,⟨Z2454,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2454,Z2454⟩,Z3427⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5046,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1788,(R (R Z6098 u64 64) u128 128),Z1788,Z1788⟩,⟨Z2695,(R (R Z7762 u64 64) u128 128),Z2695,Z2695⟩,Z3754⟩,⟨⟨(R u96 Z803 96),Z5282,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u47 Z1982 47),Z6402,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u53 Z2818 53),Z4096⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4842 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1130,Z5720,Z1130,Z1130⟩,⟨(R u106 Z2281 106),(R (R Z6880 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4971 u109 109),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R (R Z1499 u89 89) u95 95),Z5838,(R (R Z1499 u89 89) u95 95),(R (R Z1499 u89 89) u95 95)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z7369 u64 64) u95 95) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3505⟩,⟨⟨Z666,Z5070,Z666,Z666⟩,⟨(R u4 Z1827 4),Z6172,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3827⟩,⟨⟨Z917,Z5309,Z917,Z917⟩,⟨Z2041,(R Z6518 u92 92),Z2041,Z2041⟩,Z2878,(R Z4524 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4552,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z954 91),Z5533,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2052,Z6554,Z2052,Z2052⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z218 65),(R Z4848 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R Z5725 u109 109),Z1146,Z1146⟩,⟨Z2293,(R Z6908 u95 95),Z2293,Z2293⟩,(R Z3182 u64 64)⟩,⟨⟨Z493,Z4977,Z493,Z493⟩,⟨Z1520,Z5843,Z1520,Z1520⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7399,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3540⟩,⟨⟨Z671,Z5113,Z671,Z671⟩,⟨(R u4 Z1836 4),(R Z6210 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2737 117),Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4671,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z5566,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2175 106),(R Z6658 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z2936 121)⟩,⟨⟨Z303,(R Z4874 u78 78),Z303,Z303⟩,⟨Z1186,Z5751,Z1186,Z1186⟩,⟨(R Z2370 u42 42),(R (R (R Z7026 u64 64) u104 104) u128 128),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3341⟩,⟨⟨(R u4 Z555 4),Z5008,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z5867,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨(R Z2611 u122 122),(R (R Z7530 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3641⟩,⟨⟨Z717,(R Z5169 u109 109),Z717,Z717⟩,⟨(R u117 Z1909 117),(R Z6272 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2754 53),Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4743 u78 78) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z5661,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2224,Z6738,Z2224,Z2224⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z340 4),(R Z4893 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),Z5806,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u47 Z2413 47),(R (R Z7136 u64 64) u128 128),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3388⟩,⟨⟨Z603,(R Z5034 u109 109),Z603,Z603⟩,⟨(R u106 Z1743 106),(R (R Z6026 u64 64) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2667,(R (R Z7687 u64 64) u128 128),Z2667,Z2667⟩,Z3732⟩,⟨⟨(R (R Z757 u95 95) u111 111),Z5231,(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1968,Z6342,Z1968,Z1968⟩,(R u117 Z2786 117),(R (R Z4017 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4776 u78 78) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,Z5698,Z1114,Z1114⟩,⟨(R Z2268 u42 42),(R Z6823 u104 104),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4918,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5827 u109 109),Z1447,Z1447⟩,⟨(R u47 Z2461 47),(R (R Z7286 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3445⟩,⟨⟨Z655,Z5052,Z655,Z655⟩,⟨Z1802,(R Z6126 u92 92),Z1802,Z1802⟩,⟨Z2703,(R (R (R Z7790 u64 64) u95 95) u128 128),Z2703,Z2703⟩,Z3778⟩,⟨⟨(R u65 Z840 65),(R Z5287 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2016,Z6442,Z2016,Z2016⟩,(R u117 Z2833 117),Z4219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4595,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,Z5552,Z966,Z966⟩,⟨Z2083,(R Z6586 u95 95),Z2083,Z2083⟩,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z242,(R Z4853 u78 78),Z242,Z242⟩,⟨Z1158,(R Z5729 u109 109),Z1158,Z1158⟩,⟨Z2320,(R (R Z6931 u64 64) u128 128),Z2320,Z2320⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z518 u27 27),(R Z4994 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u90 Z1531 90),Z5847,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7443 u64 64) u92 92) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3583⟩,⟨⟨Z705,Z5136,Z705,Z705⟩,⟨(R u68 Z1853 68),(R (R Z6232 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2741 117),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4683,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z5574,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6674,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z316,(R (R Z4880 u78 78) u109 109),Z316,Z316⟩,⟨(R Z1207 u32 32),(R Z5791 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z7052 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3355⟩,⟨⟨(R u4 Z563 4),(R Z5021 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z5872,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2635,(R (R (R Z7587 u64 64) u92 92) u128 128),Z2635,Z2635⟩,Z3651⟩,⟨⟨(R u47 Z721 47),Z5175,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1928,Z6280,Z1928,Z1928⟩,(R u53 Z2758 53),Z3930⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4747 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1077,Z5679,Z1077,Z1077⟩,⟨(R Z2236 u111 111),Z6764,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z347 4),(R Z4898 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z5812,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩,⟨(R u47 Z2417 47),(R (R Z7172 u64 64) u128 128),(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3415⟩,⟨⟨Z621,Z5038,Z621,Z621⟩,⟨(R u106 Z1755 106),Z6046,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2675,(R (R (R Z7726 u64 64) u92 92) u128 128),Z2675,Z2675⟩,Z3738⟩,⟨⟨Z780,(R Z5260 u109 109),Z780,Z780⟩,⟨(R Z1972 u104 104),(R Z6358 u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2805,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4818 u78 78) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,Z5704,Z1119,Z1119⟩,⟨(R u106 Z2272 106),Z6846,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3105⟩,⟨⟨(R u65 Z422 65),(R Z4929 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1472,(R Z5831 u109 109),Z1472,Z1472⟩,⟨Z2469,(R Z7298 u95 95),Z2469,Z2469⟩,Z3470⟩,⟨⟨Z659,Z5056,Z659,Z659⟩,⟨Z1813,(R Z6146 u104 104),Z1813,Z1813⟩,⟨Z2710,(R (R Z7814 u64 64) u128 128),Z2710,Z2710⟩,Z3787⟩,⟨⟨(R Z885 u26 26),(R Z5291 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6478,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u117 Z2843 117),(R Z4482 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4624 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z5557,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6628 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2918 57)⟩,⟨⟨Z251,(R Z4857 u78 78),Z251,Z251⟩,⟨Z1174,Z5735,Z1174,Z1174⟩,⟨Z2352,(R (R Z6945 u64 64) u128 128),Z2352,Z2352⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u91 Z529 91),Z4999,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5852,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2585,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2585,Z2585⟩,Z3591⟩,⟨⟨(R u47 Z709 47),Z5158,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u68 Z1864 68),Z6246,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2745 117),Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4699,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z5584,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2189,Z6694,Z2189,Z2189⟩,Z2999⟩,⟨⟨Z327,(R Z4884 u78 78),Z327,Z327⟩,⟨(R u96 Z1213 96),(R Z5795 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u47 Z2405 47),(R (R Z7067 u64 64) u128 128),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3373⟩,⟨⟨(R u68 Z577 68),Z5026,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1698 65),Z5974,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R (R Z7651 u64 64) u128 128),Z2646,Z2646⟩,Z3691⟩,⟨⟨(R u47 Z725 47),Z5188,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1939,Z6302,Z1939,Z1939⟩,(R u53 Z2762 53),Z3963⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4757 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R Z5686 u109 109),Z1093,Z1093⟩,⟨(R Z2240 u111 111),Z6781,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z361 68),(R Z4902 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95),Z5816,(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95)⟩,⟨(R u47 Z2421 47),(R Z7193 u95 95),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3422⟩,⟨⟨(R Z646 u78 78),Z5042,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1773,(R Z6078 u104 104),Z1773,Z1773⟩,⟨Z2684,(R (R Z7747 u64 64) u128 128),Z2684,Z2684⟩,Z3745⟩,⟨⟨(R u96 Z792 96),Z5278,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1976 u104 104),Z6386,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u53 Z2809 53),(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4838 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R Z5717 u109 109),Z1127,Z1127⟩,⟨Z2278,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2278,Z2278⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z436 u89 89),Z4934,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1496 u89 89) u95 95),(R Z5835 u109 109),(R (R Z1496 u89 89) u95 95),(R (R Z1496 u89 89) u95 95)⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R (R Z7352 u64 64) u92 92) u128 128),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3489⟩,⟨⟨Z663,(R Z5065 u109 109),Z663,Z663⟩,⟨Z1818,(R (R Z6166 u64 64) u128 128),Z1818,Z1818⟩,⟨Z2716,(R (R Z7832 u64 64) u128 128),Z2716,Z2716⟩,Z3809⟩,⟨⟨Z903,Z5303,Z903,Z903⟩,⟨Z2033,(R Z6506 u92 92),Z2033,Z2033⟩,(R u117 Z2847 117),Z4517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4662,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5562 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2164 106),Z6646,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z279 u78 78),(R Z4870 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1179 u95 95),Z5746,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2362,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2362,Z2362⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨Z541,(R Z5004 u109 109),Z541,Z541⟩,⟨Z1569,Z5860,Z1569,Z1569⟩,⟨Z2605,Z7484,Z2605,Z2605⟩,Z3613⟩,⟨⟨Z713,Z5164,Z713,Z713⟩,⟨(R u53 Z1885 53),(R Z6258 u95 95),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2750 117),Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4737 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5655 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u47 Z2207 47),(R (R Z6712 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 Z3010 57)⟩,⟨⟨Z332,(R Z4888 u78 78),Z332,Z332⟩,⟨Z1221,Z5799,Z1221,Z1221⟩,⟨(R u47 Z2409 47),(R (R Z7117 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3382⟩,⟨⟨(R u68 Z590 68),(R Z5030 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1724,(R Z6006 u104 104),Z1724,Z1724⟩,⟨Z2660,(R (R Z7672 u64 64) u128 128),Z2660,Z2660⟩,Z3726⟩,⟨⟨Z742,Z5192,Z742,Z742⟩,⟨Z1949,(R Z6326 u104 104),Z1949,Z1949⟩,(R u117 Z2782 117),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4764 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,Z5693,Z1101,Z1101⟩,⟨Z2252,Z6791,Z2252,Z2252⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z372 68),Z4914,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u95 95),(R Z5820 u109 109),(R (R u91 (R Z1393 u89 89) 91) u95 95),(R (R u91 (R Z1393 u89 89) 91) u95 95)⟩,⟨(R u47 Z2455 47),(R (R Z7256 u64 64) u128 128),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3428⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5047,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1792,(R (R Z6100 u64 64) u128 128),Z1792,Z1792⟩,⟨Z2696,Z7764,Z2696,Z2696⟩,Z3756⟩,⟨⟨(R u96 Z804 96),Z5283,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1984,Z6422,Z1984,Z1984⟩,(R u53 Z2819 53),Z4103⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4843 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1131,Z5721,Z1131,Z1131⟩,⟨(R u106 Z2282 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3158⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4972,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨Z1500,Z5839,Z1500,Z1500⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R (R Z7387 u64 64) u104 104) u128 128),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3527⟩,⟨⟨Z667,(R Z5107 u109 109),Z667,Z667⟩,⟨(R u4 Z1828 4),Z6174,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R (R Z7845 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3828⟩,⟨⟨(R Z938 u27 27),Z5311,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2042,(R Z6526 u92 92),Z2042,Z2042⟩,(R Z2880 u64 64),Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4589 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,(R Z5534 u109 109),Z956,Z956⟩,⟨Z2053,Z6556,Z2053,Z2053⟩,(R Z2908 u104 104)⟩,⟨⟨(R u65 Z219 65),(R Z4850 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R Z5726 u109 109),Z1151,Z1151⟩,⟨(R u47 Z2299 47),(R (R Z6916 u64 64) u128 128),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3183⟩,⟨⟨(R Z514 u27 27),Z4978,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5844,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7422 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3547⟩,⟨⟨Z672,Z5114,Z672,Z672⟩,⟨(R u4 Z1837 4),Z6214,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2738 117),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4672,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z5569,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2177 106),(R Z6666 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z2937 121)⟩,⟨⟨Z304,(R Z4875 u78 78),Z304,Z304⟩,⟨Z1189,Z5752,Z1189,Z1189⟩,⟨(R u106 Z2385 106),(R (R Z7030 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3351⟩,⟨⟨(R u4 Z557 4),Z5009,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z5868,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨Z2613,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u47 Z718 47),(R Z5170 u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u117 Z1913 117),Z6274,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2755 53),Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4744 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5662,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2225,Z6744,Z2225,Z2225⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z341 4),(R Z4894 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1231,Z5809,Z1231,Z1231⟩,⟨(R u47 Z2414 47),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3390⟩,⟨⟨Z609,(R Z5035 u109 109),Z609,Z609⟩,⟨Z1744,(R (R Z6028 u64 64) u128 128),Z1744,Z1744⟩,⟨Z2668,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2668,Z2668⟩,Z3733⟩,⟨⟨Z758,(R Z5250 u109 109),Z758,Z758⟩,⟨Z1969,(R (R Z6346 u64 64) u128 128),Z1969,Z1969⟩,(R u117 Z2787 117),(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4777 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1115,Z5699,Z1115,Z1115⟩,⟨(R u106 Z2269 106),(R (R Z6828 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4919,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1469,(R Z5828 u109 109),Z1469,Z1469⟩,⟨(R u47 Z2463 47),(R (R Z7289 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3446⟩,⟨⟨Z656,Z5053,Z656,Z656⟩,⟨Z1803,Z6130,Z1803,Z1803⟩,⟨Z2704,(R (R (R Z7793 u64 64) u95 95) u128 128),Z2704,Z2704⟩,Z3780⟩,⟨⟨(R u65 Z849 65),(R Z5288 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6450 u92 92),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u117 Z2834 117),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z5554,Z970,Z970⟩,⟨(R u57 Z2095 57),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2914 57)⟩,⟨⟨Z243,(R Z4854 u78 78),Z243,Z243⟩,⟨Z1161,(R Z5730 u109 109),Z1161,Z1161⟩,⟨Z2348,Z6934,Z2348,Z2348⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z519 u27 27),Z4995,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u90 Z1533 90),Z5849,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2576,Z7449,Z2576,Z2576⟩,Z3586⟩,⟨⟨Z706,(R Z5140 u109 109),Z706,Z706⟩,⟨(R u68 Z1854 68),Z6234,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2742 117),Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4690,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z5580,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6682,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u57 Z2947 57)⟩,⟨⟨Z317,(R (R Z4881 u78 78) u109 109),Z317,Z317⟩,⟨(R Z1208 u32 32),(R Z5792 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z2402 47),Z7053,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3357⟩,⟨⟨(R u4 Z564 4),Z5022,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R (R Z7596 u64 64) u128 128),Z2639,Z2639⟩,Z3675⟩,⟨⟨Z722,Z5176,Z722,Z722⟩,⟨Z1929,Z6286,Z1929,Z1929⟩,(R u53 Z2759 53),Z3950⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4748 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R Z5680 u109 109),Z1087,Z1087⟩,⟨(R Z2237 u111 111),Z6769,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u4 Z351 4),(R Z4899 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z5813,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩,⟨(R u47 Z2418 47),Z7173,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3417⟩,⟨⟨Z625,Z5039,Z625,Z625⟩,⟨Z1761,Z6054,Z1761,Z1761⟩,⟨Z2677,(R (R (R Z7729 u64 64) u92 92) u128 128),Z2677,Z2677⟩,Z3739⟩,⟨⟨(R Z783 u32 32),Z5264,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1973 u104 104),Z6362,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2806,(R Z4047 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4819 u78 78),Z175,Z175⟩,⟨Z1123,Z5705,Z1123,Z1123⟩,⟨Z2273,(R (R Z6847 u64 64) u128 128),Z2273,Z2273⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z424 65),Z4930,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1473,(R Z5832 u109 109),Z1473,Z1473⟩,⟨Z2472,Z7303,Z2472,Z2472⟩,Z3471⟩,⟨⟨Z660,Z5059,Z660,Z660⟩,⟨Z1814,Z6150,Z1814,Z1814⟩,⟨Z2713,(R (R Z7817 u64 64) u128 128),Z2713,Z2713⟩,Z3789⟩,⟨⟨(R u90 Z895 90),Z5295,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6486,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u117 Z2844 117),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4639 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z5558,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2123 121),(R Z6630 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2920 57)⟩,⟨⟨Z258,(R Z4858 u78 78),Z258,Z258⟩,⟨(R Z1176 u95 95),Z5736,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2356,(R (R Z6970 u64 64) u128 128),Z2356,Z2356⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u91 Z531 91),Z5000,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u96 Z1541 96),Z5855,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2598,(R Z7477 u104 104),Z2598,Z2598⟩,Z3594⟩,⟨⟨Z710,Z5159,Z710,Z710⟩,⟨Z1871,(R Z6250 u92 92),Z1871,Z1871⟩,(R u117 Z2747 117),Z3875⟩⟩,⟨⟨⟨Z88,Z4727,Z88,Z88⟩,⟨(R u53 Z1038 53),Z5585,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z2194 47),(R (R Z6698 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 Z3000 57)⟩,⟨⟨Z328,(R Z4885 u78 78),Z328,Z328⟩,⟨(R u96 Z1216 96),Z5796,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z2406 47),Z7072,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3375⟩,⟨⟨(R u68 Z581 68),Z5027,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1700 65),(R Z5986 u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2647,Z2647⟩,Z3692⟩,⟨⟨Z732,Z5189,Z732,Z732⟩,⟨Z1942,Z6310,Z1942,Z1942⟩,(R u53 Z2763 53),(R Z3973 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4759 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,Z5690,Z1098,Z1098⟩,⟨(R Z2241 u111 111),Z6783,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3052⟩,⟨⟨(R u68 Z365 68),(R Z4903 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95),(R Z5817 u109 109),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95)⟩,⟨(R u47 Z2423 47),(R (R Z7201 u64 64) u128 128),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3424⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5043,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1782,Z6082,Z1782,Z1782⟩,⟨Z2693,(R (R Z7753 u64 64) u128 128),Z2693,Z2693⟩,Z3749⟩,⟨⟨Z793,Z5280,Z793,Z793⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,(R u53 Z2810 53),Z4093⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4840 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,Z5718,Z1128,Z1128⟩,⟨(R u106 Z2279 106),(R (R Z6877 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z440,Z4936,Z440,Z440⟩,⟨(R Z1497 u95 95),(R Z5836 u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7358,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3491⟩,⟨⟨Z664,Z5066,Z664,Z664⟩,⟨(R u4 Z1822 4),(R (R Z6168 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2717,(R (R (R Z7836 u64 64) u104 104) u128 128),Z2717,Z2717⟩,Z3823⟩,⟨⟨(R u90 Z908 90),Z5305,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2038,(R (R Z6510 u92 92) u104 104),Z2038,Z2038⟩,(R u117 Z2848 117),Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4664,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z5563 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2166 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z280 u78 78),(R Z4871 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1180 u95 95),Z5747,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2363,(R (R Z7000 u64 64) u128 128),Z2363,Z2363⟩,Z3319⟩,⟨⟨(R u4 Z548 4),Z5005,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1573,Z5861,Z1573,Z1573⟩,⟨(R Z2607 u122 122),(R (R Z7485 u64 64) u128 128),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3620⟩,⟨⟨(R u47 Z714 47),(R Z5165 u109 109),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u117 Z1900 117),(R Z6260 u95 95),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2751 117),Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4739 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),Z5656,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2217,(R (R Z6730 u64 64) u128 128),Z2217,Z2217⟩,(R u57 Z3011 57)⟩,⟨⟨Z334,(R Z4889 u78 78),Z334,Z334⟩,⟨(R u96 Z1222 96),Z5800,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z2410 47),(R Z7124 u92 92),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3384⟩,⟨⟨(R Z595 u92 92),(R Z5031 u109 109),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1734 u42 42),Z6010,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R (R (R Z7677 u64 64) u104 104) u128 128),Z2661,Z2661⟩,Z3727⟩,⟨⟨(R (R Z754 u95 95) u111 111),Z5226,(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨Z1957,Z6330,Z1957,Z1957⟩,(R u117 Z2783 117),(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4767 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,Z5694,Z1103,Z1103⟩,⟨(R Z2263 u42 42),(R (R Z6792 u64 64) u128 128),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z377 68),Z4915,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R Z5821 u109 109),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R u47 Z2456 47),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3430⟩,⟨⟨(R Z651 u109 109),Z5048,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1796,Z6106,Z1796,Z1796⟩,⟨Z2697,(R (R Z7765 u64 64) u128 128),Z2697,Z2697⟩,Z3757⟩,⟨⟨(R Z806 u78 78),Z5284,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u47 Z1986 47),(R Z6426 u104 104),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u53 Z2820 53),Z4117⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4844 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,Z5722,Z1134,Z1134⟩,⟨(R u106 Z2284 106),(R (R Z6900 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u106 Z470 106),Z4974,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1508,Z5840,Z1508,Z1508⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7391 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩,⟨⟨Z668,Z5108,Z668,Z668⟩,⟨(R u4 Z1831 4),Z6178,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R (R Z7848 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3829⟩,⟨⟨(R u91 Z945 91),Z5312,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z2044,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2044,Z2044⟩,(R Z2881 u64 64),Z4532⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23855 ok23855)
