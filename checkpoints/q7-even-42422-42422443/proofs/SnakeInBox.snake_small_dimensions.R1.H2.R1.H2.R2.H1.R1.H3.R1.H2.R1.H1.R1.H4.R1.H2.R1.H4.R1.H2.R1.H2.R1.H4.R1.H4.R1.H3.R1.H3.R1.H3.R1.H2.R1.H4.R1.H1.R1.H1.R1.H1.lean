import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139104127525053) (lf 1022424878559035428) (lf 90117)) (node (lf 2214830097) (lf 1135001673023848492) (lf 6493974574551758274586) (lf 2214830097)) (node (lf 33539064504349) (lf 8043591158634331406380) (lf 33539064504349) (lf 33539064504349)) (node (lf 12765696388745191374922) (lf 8486511192379956658252) (lf 12765696388745191374922) (lf 12765696388745191374922))) (node (node (lf 1138699) (lf 3227927) (lf 1022438075651555408) (lf 1138699)) (node (lf 15637749925) (lf 138547391594580) (lf 8117423164328507850784) (lf 15637749925)) (node (lf 1597507) (lf 8265060175009817395246) (lf 1597507) (lf 1597507)) (node (lf 6510321753) (lf 1144037459110920276) (lf 6510321753) (lf 6510321753))) (node (node (lf 7674638256168252850316) (lf 3211591) (lf 7010609501709550452748) (lf 7674638256168252850316)) (node (lf 105015240155279) (lf 1144052852877934716) (lf 7010609525898806263864) (lf 105015240155279)) (node (lf 14698520779) (lf 8265123228703135580212) (lf 14698520779) (lf 14698520779)) (node (lf 136355079848104) (lf 9371981940512506298464) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 14563877013) (lf 3539315) (lf 7305631310497920057364) (lf 14563877013)) (node (lf 828761849185206420) (lf 112157702848540) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008921229322158224) (lf 9371864826031473524794) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584161841) (lf 1022408384810631188) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1138823) (lf 8523751521) (lf 1022418282294476848) (lf 1138823)) (node (lf 29140078370853) (lf 1144009971924451374) (lf 8560081968405024210970) (lf 29140078370853)) (node (lf 139100906021037) (lf 918828889500385324) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555816989) (lf 963883575726997582) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 42333143932939) (lf 3277089) (lf 6936642381429482881036) (lf 42333143932939)) (node (lf 11745452171) (lf 1117012563281772634) (lf 8560081973902582349860) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 8043744282121173909550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 981902374027870294) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 14161240211) (lf 3375445) (lf 6493920524759159963662) (lf 14161240211)) (node (lf 7583703087) (lf 837765192095219740) (lf 8117540274411494113342) (lf 7583703087)) (node (lf 121509793849485) (lf 9150620987438333214772) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 1144052852273938532) (lf 1941675) (lf 1941675))) (node (node (lf 120409073868939) (lf 3539327) (lf 7674638249566820237332) (lf 120409073868939)) (node (lf 105015777091751) (lf 123151745450012) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133264076869) (lf 9371909862027747311674) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056371) (lf 1022407285433204758) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1351813) (lf 3260675) (lf 1022424879901212728) (lf 1351813)) (node (lf 56628540153895) (lf 1135007170581987382) (lf 6125057710773940551712) (lf 56628540153895)) (node (lf 69823216705583) (lf 981879284283686956) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718491165) (lf 9150593980134220103758) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 9961448974183116652550) (lf 3506477) (lf 7010456379322219577356) (lf 9961448974183116652550)) (node (lf 97318390292645) (lf 1144037459715145824) (lf 7674701309857208188966) (lf 97318390292645)) (node (lf 8486430125394151096454) (lf 1144009971320356910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 9298194958719975735382) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 98966046916740) (lf 3473755) (lf 6936768483318561112078) (lf 98966046916740)) (node (lf 3691405331) (lf 98961684070428) (lf 3691405331) (lf 3691405331)) (node (lf 44535523106831) (lf 9371864823832450269238) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 720652912837263372) (lf 7315693645) (lf 7315693645))) (node (node (lf 51129505521677) (lf 5637373959) (lf 8117504222524730900500) (lf 51129505521677)) (node (lf 136901614297241) (lf 1035947767908483100) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564384979) (lf 1116994970223247418) (lf 14564384979) (lf 14564384979)) (node (lf 8121147479) (lf 1022408385213284378) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 79791760605869320014184452) (lf 3260685) (lf 1022424880303865918) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 112159246647372) (lf 8560081971703559094304) (lf 2751782949)) (node (lf 4228325425) (lf 8264952088618760306734) (lf 4228325425) (lf 4228325425)) (node (lf 17114603727) (lf 1035945568885194836) (lf 17114603727) (lf 17114603727))) (node (node (lf 2214731789) (lf 3277113) (lf 6493992581253686394892) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 136348368306288) (lf 8560136023695180660784) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 8043708256622689763380) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498697) (lf 1135026961187111002) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1677910037) (lf 3211625) (lf 6493947549655459119124) (lf 1677910037)) (node (lf 33538661720085) (lf 1144014369366392860) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434569) (lf 9150593966940080570422) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 1022405085873045518) (lf 8523735119) (lf 8523735119))) (node (node (lf 12819112079) (lf 138547525812252) (lf 7010555464011580047382) (lf 12819112079)) (node (lf 94905178124557991190806554) (lf 1135033558256893980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048106303450790821912) (lf 112157702914124) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712007896) (lf 1022418281220735008) (lf 16712007896) (lf 16712007896))))) (node (node (node (node (lf 548871) (lf 1139548160517701820) (lf 1022438072698765348) (lf 548871)) (node (lf 123156108083344) (lf 918829990421299246) (lf 7305631313796454940698) (lf 123156108083344)) (node (lf 68723570860061) (lf 6863008545114027376684) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696388194831515674) (lf 9371954907919625748556) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 5033271307) (lf 3162395) (lf 1044959922616074328) (lf 5033271307)) (node (lf 3154485291) (lf 139647037456468) (lf 8560172043696106668064) (lf 3154485291)) (node (lf 13624713411) (lf 7896134300734210031662) (lf 13624713411) (lf 13624713411)) (node (lf 6510321697) (lf 138546787418196) (lf 6510321697) (lf 6510321697))) (node (node (lf 5570207763) (lf 3375437) (lf 8117414146134136815628) (lf 5570207763)) (node (lf 105015105872015) (lf 837764092583575580) (lf 7969849224932702535736) (lf 105015105872015)) (node (lf 13893197963) (lf 9371927873127721943092) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 9298276029010826690656) (lf 892971) (lf 892971))) (node (node (lf 1269787) (lf 3219847) (lf 8560009907512451268628) (lf 1269787)) (node (lf 31339772796967) (lf 113255335444508) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107603027) (lf 9150512904345811009594) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 1022418280415428628) (lf 958563) (lf 958563)))) (node (node (node (lf 1597579) (lf 8389599329) (lf 1130506872374657072) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 1008905281637974068) (lf 7010609509406131847194) (lf 88253503491431971867082756)) (node (lf 138551150198956) (lf 927836088755142700) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725718605901) (lf 1144027563506171982) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 81000833945388945089052676) (lf 3195173) (lf 7969660049559096819724) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 123154228609120) (lf 8117423166527531106340) (lf 26941055131685)) (node (lf 112163408068740) (lf 9371909855430677545006) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859683) (lf 1008923970986836054) (lf 1859683) (lf 1859683))) (node (node (lf 46732801122323) (lf 3539285) (lf 6124994650483552600078) (lf 46732801122323)) (node (lf 97318524526761) (lf 963865983540641820) (lf 8560226107782356140102) (lf 97318524526761)) (node (lf 121510062301325) (lf 1135006070466281524) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 9298276032309361573990) (lf 1859787) (lf 1859787))) (node (node (lf 33537319477275) (lf 95666437472284) (lf 7674674278363839266836) (lf 33537319477275)) (node (lf 855785096552530086) (lf 136347495596060) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 51132995510293) (lf 9371927876426256826426) (lf 51132995510293) (lf 51132995510293)) (node (lf 137454121795762) (lf 1022418280549646358) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 319495) (lf 3449251) (lf 1022438074040942648) (lf 319495)) (node (lf 88859811120682653817520134) (lf 1008908580038639674) (lf 7674584212968361459744) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 9150593961442522431532) (lf 140200551866551) (lf 140200551866551)) (node (lf 123160135155916) (lf 1117005965339426894) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 96216999387275) (lf 3522863) (lf 8117261023746805940236) (lf 96216999387275)) (node (lf 103915460059277) (lf 7517011975) (lf 6936804530807277813808) (lf 103915460059277)) (node (lf 1646665) (lf 819754093865517108) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1144031961552912470) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10256777027746147745798) (lf 3514795) (lf 7010609502809062080526) (lf 10256777027746147745798)) (node (lf 12148170899) (lf 1035926877187244060) (lf 12148170899) (lf 12148170899)) (node (lf 114912858300559) (lf 1035927976699134006) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315497005) (lf 1022413881831981068) (lf 7315497005) (lf 7315497005))) (node (node (lf 51131384569877) (lf 119855693643804) (lf 5903651740395191353366) (lf 51131384569877)) (node (lf 1116994424628740264) (lf 123152013983772) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14430134471) (lf 9372080998813587701818) (lf 14430134471) (lf 14430134471)) (node (lf 8523800631) (lf 1130506870898262042) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1646727) (lf 3244303) (lf 1022438074443595838) (lf 1646727)) (node (lf 3288670245) (lf 1144026464464650316) (lf 7674674284960909033504) (lf 3288670245)) (node (lf 516145) (lf 6863008546213539004462) (lf 516145) (lf 516145)) (node (lf 17114554583) (lf 1144031961552699476) (lf 17114554583) (lf 17114554583))) (node (node (lf 5436088337) (lf 3440955) (lf 7010510422517748121612) (lf 5436088337)) (node (lf 1433647) (lf 139646433361925) (lf 7969849220534656024624) (lf 1433647)) (node (lf 14564270277) (lf 963869282075836468) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 1135026961187209306) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214797333) (lf 3457387) (lf 7231817312605183361044) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 1008908577555300380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418129) (lf 1116992771199893558) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 1022418280012775438) (lf 16040911055) (lf 16040911055))) (node (node (lf 12819062935) (lf 783720902088310828) (lf 8560081966206000955414) (lf 12819062935)) (node (lf 103916399583387) (lf 139646433361948) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509721) (lf 8265105227498765598796) (lf 123709622509721) (lf 123709622509721)) (node (lf 136904768684216) (lf 1022424878290599968) (lf 136904768684216) (lf 136904768684216))))) (node (node (node (node (lf 286739) (lf 140204511707326) (lf 1022420480646676518) (lf 286739)) (node (lf 11208532131) (lf 1008901983103090734) (lf 8560009910810986151962) (lf 11208532131)) (node (lf 4094009373) (lf 8264979109117012951084) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 9150621000632472748108) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 10403029131) (lf 3391773) (lf 7010402336126691033100) (lf 10403029131)) (node (lf 3959808043) (lf 117656804786262) (lf 8117504229121800667168) (lf 3959808043)) (node (lf 14161633475) (lf 927837188266770478) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 1144040757645852756) (lf 6510223393) (lf 6510223393))) (node (node (lf 10134659219) (lf 3359055) (lf 7305793435686459179020) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 981879282806915100) (lf 7305766440476973973564) (lf 8781442908838841073806)) (node (lf 51132727140365) (lf 9150593965840568942644) (lf 51132727140365) (lf 51132727140365)) (node (lf 811083) (lf 1117019159478976612) (lf 811083) (lf 811083))) (node (node (lf 10404224881745549475850) (lf 3473789) (lf 7674584206371291693076) (lf 10404224881745549475850)) (node (lf 31339772698647) (lf 113256409186332) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 102261292957754) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1022424877485293588) (lf 974931) (lf 974931)))) (node (node (node (lf 7158066364012550996100) (lf 1024097) (lf 1022431476434206768) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 1144013269854748677) (lf 7674701303260138422298) (lf 99517413531813)) (node (lf 4228341815) (lf 1008900880974118956) (lf 4228341815) (lf 4228341815)) (node (lf 68725987057749) (lf 9150548944137946316878) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 112711552868493) (lf 3162407) (lf 6493929530858903093260) (lf 112711552868493)) (node (lf 33538393350157) (lf 123154228707424) (lf 7010555472807673069606) (lf 33538393350157)) (node (lf 56630687948871) (lf 8486511175887282241582) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 9298167937122211463254) (lf 1892579) (lf 1892579))) (node (node (lf 46732801187861) (lf 3178841) (lf 7010456380421731205134) (lf 46732801187861)) (node (lf 797232803100295312) (lf 1035923578652311580) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8707854109071898132676) (lf 837769591886659638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 1144050653250650224) (lf 1663147) (lf 1663147))) (node (node (lf 51129237069845) (lf 100064484048924) (lf 8117414150532183326740) (lf 51129237069845)) (node (lf 855784546461073558) (lf 1008923970718318620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726246480931749908) (lf 9150593969139103825978) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 1022425977131155478) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1368199) (lf 3178761) (lf 1022424880169648188) (lf 1368199)) (node (lf 127005875298467) (lf 1144016568994218042) (lf 6789194540624220913696) (lf 127005875298467)) (node (lf 12819292335) (lf 1144008871808630828) (lf 12819292335) (lf 12819292335)) (node (lf 138553499295948) (lf 1135020364117442638) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 113811198697611) (lf 3473717) (lf 6493974566855176880140) (lf 113811198697611)) (node (lf 103915728511117) (lf 139646903238756) (lf 8117396151526836600880) (lf 103915728511117)) (node (lf 7047028807) (lf 8264979113515059462196) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 8486511200076538052698) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 118207768879251) (lf 3506533) (lf 8117504219226196017166) (lf 118207768879251)) (node (lf 12550824099) (lf 1144013269854748700) (lf 12550824099) (lf 12550824099)) (node (lf 14027448463) (lf 963870383332311094) (lf 14027448463) (lf 14027448463)) (node (lf 1957999) (lf 1022424876948422668) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663780156267462668) (lf 9060515868) (lf 6493974572352735019030) (lf 85837127663780156267462668)) (node (lf 1116994424494424216) (lf 1135030259721961500) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287348821) (lf 8265069198701746569292) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 1022431474957811738) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1646725) (lf 3178773) (lf 1022435875822960708) (lf 1646725)) (node (lf 7046832169) (lf 117656670355540) (lf 7674692299359418548256) (lf 7046832169)) (node (lf 499769) (lf 9371765740242601426990) (lf 499769) (lf 499769)) (node (lf 2089179) (lf 119854284357716) (lf 2089179) (lf 2089179))) (node (node (lf 11879456911) (lf 3350935) (lf 7231916387398939181068) (lf 11879456911)) (node (lf 25841409253391) (lf 1135043454465704056) (lf 7969876242132420296752) (lf 25841409253391)) (node (lf 15638143177) (lf 98963563380788) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205353373736) (lf 1035951066443448416) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5972959257) (lf 3441009) (lf 8117261028144852451348) (lf 5972959257)) (node (lf 103915996995749) (lf 1144016568389681180) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553901350691461164236816) (lf 1116992771199991862) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040714415) (lf 1022431474152505358) (lf 16040714415) (lf 16040714415))) (node (node (lf 1564827) (lf 918828890909671468) (lf 8117414151631694954518) (lf 1564827)) (node (lf 9224218816401005428890) (lf 6715398563727063498796) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 9371909871923351961676) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007675) (lf 1022438072430329888) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1138821) (lf 1040509) (lf 1022431475763118118) (lf 1138821)) (node (lf 12013854883) (lf 95666572230702) (lf 7010555466210603302938) (lf 12013854883)) (node (lf 68723570810909) (lf 918828887621337132) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 1144026463994773580) (lf 1810525) (lf 1810525))) (node (node (lf 11476885643) (lf 3522845) (lf 6051198665889813790732) (lf 11476885643)) (node (lf 12550774955) (lf 1008926172358901850) (lf 6789194542823244169252) (lf 12550774955)) (node (lf 55531042021443) (lf 1008901980485746734) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101272273) (lf 1135043453861691476) (lf 15101272273) (lf 15101272273))) (node (node (lf 10403111059) (lf 3178833) (lf 8560226075896518934540) (lf 10403111059)) (node (lf 1450033) (lf 1135001672419213340) (lf 8117504244514963456060) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 98963563511860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958125) (lf 138546787516516) (lf 1958125) (lf 1958125))) (node (node (lf 12550627467) (lf 3408255) (lf 6789194534027151147028) (lf 12550627467)) (node (lf 93696104730989123407855654) (lf 1135020364117164060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569875) (lf 8265105217603160948794) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 1022438071625023508) (lf 679987) (lf 679987)))) (node (node (node (lf 303109) (lf 925793) (lf 1044959919931719728) (lf 303109)) (node (lf 810742502000967812) (lf 1008906381015384118) (lf 8117504225823265783834) (lf 810742502000967812)) (node (lf 8523341879) (lf 8043744281021662281772) (lf 8523341879) (lf 8523341879)) (node (lf 68725987057693) (lf 9150566958536455831630) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 918828891447050372) (lf 3309863) (lf 6125012663782550487052) (lf 918828891447050372)) (node (lf 90673421238059478307651620) (lf 1135030260460388448) (lf 6936804525309719674918) (lf 90673421238059478307651620)) (node (lf 98531217821735768226848774) (lf 9371954891426951331886) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 1117010363385938006) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 83418980840616371656237060) (lf 3342681) (lf 7674566188674247294990) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 1144009971319816220) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 9371783759039157452854) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 1022395190134030348) (lf 8389533805) (lf 8389533805))) (node (node (lf 18143888187405) (lf 112159112134684) (lf 8117423157731438084116) (lf 18143888187405)) (node (lf 8120639541) (lf 1135024762163740700) (lf 8120639541) (lf 8120639541)) (node (lf 48934106488855) (lf 1116994970223149114) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 1044959918186889238) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 335889) (lf 3293449) (lf 1022435875286089788) (lf 335889)) (node (lf 8486322021408760414342) (lf 981896877879017548) (lf 7305703374689027883040) (lf 8486322021408760414342)) (node (lf 1144019321196298414) (lf 1144008871808729132) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843419) (lf 9372081009808703979598) (lf 1843419) (lf 1843419))) (node (node (lf 1140973581) (lf 3424567) (lf 7674566187574735667212) (lf 1140973581)) (node (lf 130303739076749) (lf 1135033558861054054) (lf 7305757426680649449520) (lf 130303739076749)) (node (lf 5973352521) (lf 8486421107193269551156) (lf 5973352521) (lf 5973352521)) (node (lf 1071983720075411622) (lf 9371954915616207143002) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 118209782145171) (lf 3424615) (lf 7969669061156398088212) (lf 118209782145171)) (node (lf 29140480991253) (lf 981884780365135900) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781587041621250719886) (lf 981884781841825846) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 1022438071088152588) (lf 7584210991) (lf 7584210991))) (node (node (lf 1319067) (lf 9060614172) (lf 8560009908611962896406) (lf 1319067)) (node (lf 94905178124558541550665770) (lf 138546787418140) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769429) (lf 981896874993287244) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121032761) (lf 1044959918455324698) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1384601) (lf 3293461) (lf 1022435875957178438) (lf 1384601)) (node (lf 12416524455) (lf 126450682986503) (lf 7231979448788838760480) (lf 12416524455)) (node (lf 3825606689) (lf 9371783754641110941742) (lf 3825606689) (lf 3825606689)) (node (lf 2089167) (lf 1035951066443415636) (lf 2089167) (lf 2089167))) (node (node (lf 14026940557) (lf 3227973) (lf 8560081960708442816524) (lf 14026940557)) (node (lf 105015240155307) (lf 1144050653854679160) (lf 7969930285327948841008) (lf 105015240155307)) (node (lf 6107553867) (lf 8265105214304626065460) (lf 6107553867) (lf 6107553867)) (node (lf 136355080093864) (lf 1144037459110953056) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 12416393367) (lf 3391859) (lf 6493974571253223391252) (lf 12416393367)) (node (lf 101716973625493) (lf 981896874993221660) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229322191048) (lf 9372080996614564446262) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856716849) (lf 1022399588717477908) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1564815) (lf 94566926286892) (lf 8117504223624242528278) (lf 1564815)) (node (lf 4094124077) (lf 8264925065921484406828) (lf 4094124077) (lf 4094124077)) (node (lf 1117012018962432152) (lf 9150566957436944203852) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056379) (lf 1022413883442593828) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 155653) (lf 139105000063196) (lf 1022425978070679588) (lf 155653)) (node (lf 53328528777233) (lf 1144008872278605868) (lf 6789122479731647971354) (lf 53328528777233)) (node (lf 68723570860085) (lf 8264952087519248678956) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696388745191374874) (lf 1008918474234003532) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 1006739467) (lf 3277079) (lf 1130524466708447312) (lf 1006739467)) (node (lf 12416589993) (lf 139646433132549) (lf 8560145022098342395936) (lf 12416589993)) (node (lf 4765294659) (lf 918829989012013102) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800609) (lf 126450683117652) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1204243) (lf 3260743) (lf 7231970430594467725324) (lf 1204243)) (node (lf 131404458762415) (lf 783720896249823260) (lf 7674692312553558081592) (lf 131404458762415)) (node (lf 13758980235) (lf 8486484157588052852788) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 1117015860944175200) (lf 893027) (lf 893027))) (node (node (lf 12416458905) (lf 3252619) (lf 7674566191972782178324) (lf 12416458905)) (node (lf 846776247694688404) (lf 1117004865827602460) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008921229187940496) (lf 927843783457488954) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129454063665) (lf 792714904921833492) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1204359) (lf 1040497) (lf 846773493613166640) (lf 1204359)) (node (lf 55528357437477) (lf 819754097153851444) (lf 6936804518712649908250) (lf 55528357437477)) (node (lf 139100905971885) (lf 9371864818334892130348) (lf 139100905971885) (lf 139100905971885)) (node (lf 51133398294605) (lf 981897974504915022) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 42333143965709) (lf 3359011) (lf 7010429357724455305228) (lf 42333143965709)) (node (lf 12550758563) (lf 1135026961791287386) (lf 6936804524210208047140) (lf 12550758563)) (node (lf 97926681115943860034904068) (lf 8265105211006091182126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890896033) (lf 9150566962934502342742) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 7010429358823966933006) (lf 7748434236364146507923)) (node (lf 3288702993) (lf 918829986595848220) (lf 8560280146579838173246) (lf 3288702993)) (node (lf 121510062301381) (lf 9298194940028278063156) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 1117019159479058534) (lf 1958115) (lf 1958115))) (node (node (lf 981886983751221386) (lf 119855693643783) (lf 8117360107336654782484) (lf 981886983751221386)) (node (lf 105015777091735) (lf 6711574556) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133264076821) (lf 8265123232001670463546) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 1022408384944848918) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1613957) (lf 3293443) (lf 1022425979412856888) (lf 1613957)) (node (lf 56628540203047) (lf 1144014369836744758) (lf 6493992592248802672672) (lf 56628540203047)) (node (lf 69823216672815) (lf 9371927868729675431980) (lf 69823216672815) (lf 69823216672815)) (node (lf 139103322218715) (lf 9298167932724164952142) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 9961593089371192508422) (lf 3522861) (lf 7305604284502109274124) (lf 9961593089371192508422)) (node (lf 103915728511147) (lf 126452763508836) (lf 7969849215037097885734) (lf 103915728511147)) (node (lf 8486466154191170060422) (lf 9372062977818008420398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 9371981935014948159574) (lf 1892455) (lf 1892455))) (node (node (lf 98966248267908) (lf 3490139) (lf 7010555459613533536270) (lf 98966248267908)) (node (lf 12282405043) (lf 981883680853491740) (lf 12282405043) (lf 12282405043)) (node (lf 12322920481182758551622) (lf 8265069186607118663734) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315693613) (lf 1022405085738827788) (lf 7315693613) (lf 7315693613))) (node (node (lf 51131384602653) (lf 9060384796) (lf 8560226080294565445652) (lf 51131384602653)) (node (lf 136901614280873) (lf 119854284357660) (lf 136901614280873) (lf 136901614280873)) (node (lf 14564384967) (lf 1135009369001164858) (lf 14564384967) (lf 14564384967)) (node (lf 8121147447) (lf 1022413882771505178) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1187975) (lf 3326221) (lf 1022425979815510078) (lf 1187975)) (node (lf 3288670247) (lf 1117004866700378188) (lf 6936804522011184791584) (lf 3288670247)) (node (lf 4228325409) (lf 8486313017503677579310) (lf 4228325409) (lf 4228325409)) (node (lf 1843407) (lf 117655261069396) (lf 1843407) (lf 1843407))) (node (node (lf 3288473613) (lf 3309881) (lf 7010501415318493364236) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 136348502524016) (lf 7231979457584931782704) (lf 8707709976289488486540)) (node (lf 14564270279) (lf 8265069185507607035956) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 1144034160576069722) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214797335) (lf 3309929) (lf 6789095454835348815892) (lf 2214797335)) (node (lf 64324987297813) (lf 918836583665713180) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192783) (lf 9298167919530025418806) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735087) (lf 1022407284896333838) (lf 8523735087) (lf 8523735087))) (node (node (lf 1319055) (lf 139646903238684) (lf 7231916392896497319958) (lf 1319055)) (node (lf 105016045559987) (lf 1144040757645852700) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048137830297584074776) (lf 1117004865827668044) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712007864) (lf 1022420480244023328) (lf 16712007864) (lf 16712007864))))) (node (node (node (node (lf 155659) (lf 2089087) (lf 1044959919126413348) (lf 155659)) (node (lf 2617548835) (lf 95666437783598) (lf 7674566195271317061658) (lf 2617548835)) (node (lf 4094074925) (lf 8264961094718503436332) (lf 4094074925) (lf 4094074925)) (node (lf 14832853203) (lf 1117004865827799116) (lf 14832853203) (lf 14832853203))) (node (node (lf 1812062219) (lf 3244315) (lf 1044959922884509788) (lf 1812062219)) (node (lf 3020251171) (lf 117656804687958) (lf 7674737335355692335136) (lf 3020251171)) (node (lf 14161584323) (lf 8043708253324154880046) (lf 14161584323) (lf 14161584323)) (node (lf 6510288977) (lf 139646433263700) (lf 6510288977) (lf 6510288977))) (node (node (lf 1812127763) (lf 3440973) (lf 7674701295563557027852) (lf 1812127763)) (node (lf 131403384938639) (lf 918828887084204060) (lf 8117423177522647384120) (lf 131403384938639)) (node (lf 1679437) (lf 1008905279289163828) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 9372063005305799114848) (lf 909411) (lf 909411))) (node (node (lf 50031738724379) (lf 3375485) (lf 6493992585651732906004) (lf 50031738724379)) (node (lf 34638441930791) (lf 963883575726948380) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933443) (lf 9298086856935755857978) (lf 5704933443) (lf 5704933443)) (node (lf 958547) (lf 846758100450377748) (lf 958547) (lf 958547)))) (node (node (node (lf 1335443) (lf 1024121) (lf 1022421580829409328) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 98964972896308) (lf 7674692296060883664922) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 9371873825534146887724) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 51133398229021) (lf 8043744299713359953998) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 81000834017446539126980612) (lf 3227941) (lf 8117234002149041668108) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 123154362826848) (lf 7969876235535350530084) (lf 24741897609229)) (node (lf 112163609419908) (lf 8265123225404600696878) (lf 112163609419908) (lf 112163609419908)) (node (lf 827491) (lf 8486511197877514797142) (lf 827491) (lf 827491))) (node (node (lf 29139004497941) (lf 3424599) (lf 6493929531958414721038) (lf 29139004497941)) (node (lf 97318524526737) (lf 981880382318559260) (lf 8117540284307098763344) (lf 97318524526737)) (node (lf 130306155323533) (lf 1144013269855240244) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 9372063008604333998182) (lf 1859755) (lf 1859755))) (node (node (lf 51129505521691) (lf 95666571690012) (lf 7010609506107596963860) (lf 51129505521691)) (node (lf 855785096552530070) (lf 138546787287068) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 102762974726248130400632900) (lf 1008908577824047162) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131109) (lf 1022420479572934678) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 581639) (lf 3514795) (lf 1044959920468590648) (lf 581639)) (node (lf 88859811120685952419553286) (lf 1008908580172857402) (lf 6494001599448057430048) (lf 88859811120685952419553286)) (node (lf 12819325103) (lf 9298167914032467279916) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295962) (lf 1144027563506303054) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 11745239183) (lf 3309873) (lf 8559982881516640485388) (lf 11745239183)) (node (lf 103915728511141) (lf 9060614244) (lf 7010591507102250238000) (lf 103915728511141)) (node (lf 4899528773) (lf 8264961099116549947444) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 9372062999808240975958) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 84023517546404981246148614) (lf 3375461) (lf 8117414147233648443406) (lf 84023517546404981246148614)) (node (lf 12550856883) (lf 98963563118620) (lf 12550856883) (lf 12550856883)) (node (lf 14027448519) (lf 100063075008566) (lf 14027448519) (lf 14027448519)) (node (lf 16980484301) (lf 1022418279878557708) (lf 16980484301) (lf 16980484301))) (node (node (lf 51131384569869) (lf 123154228576284) (lf 6493947550754970746902) (lf 51131384569869)) (node (lf 1116994424628740248) (lf 1035951066443415580) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14430036119) (lf 927853679062138956) (lf 14430036119) (lf 14430036119)) (node (lf 7986798679) (lf 1022421579353014298) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1187973) (lf 3260687) (lf 1044959920871243838) (lf 1187973)) (node (lf 3825541157) (lf 1144026463994478599) (lf 8117396142730743578656) (lf 3825541157)) (node (lf 516129) (lf 7527091332868290822190) (lf 516129) (lf 516129)) (node (lf 1794263) (lf 1008926169741606996) (lf 1794263) (lf 1794263))) (node (node (lf 5436219409) (lf 3473723) (lf 6789194529629104635916) (lf 5436219409)) (node (lf 34637904994343) (lf 139646903238768) (lf 8117423173124600873008) (lf 34637904994343)) (node (lf 15638012101) (lf 981883680853753908) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227529) (lf 1144034160576168026) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3825410069) (lf 3506539) (lf 7305604288900155785236) (lf 3825410069)) (node (lf 93091568025198314593222676) (lf 102262098051100) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553310987325458780586000) (lf 1144014369366769718) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 1022420479036063758) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269911) (lf 783720902222528556) (lf 6936804516513626652694) (lf 1269911)) (node (lf 9224227824150620029098) (lf 1135043453861691420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 8486466156383682871372) (lf 136903762043081) (lf 136903762043081)) (node (lf 1024123) (lf 1022425977802244128) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 548883) (lf 8523849849) (lf 1022421580158320678) (lf 548883)) (node (lf 11476967587) (lf 95666437914670) (lf 7010510430214329516058) (lf 11476967587)) (node (lf 8389107757) (lf 837764096207568940) (lf 8389107757) (lf 8389107757)) (node (lf 14698569883) (lf 9371981929517390020684) (lf 14698569883) (lf 14698569883))) (node (node (lf 11476770955) (lf 3440925) (lf 8117206980551277395980) (lf 11476770955)) (node (lf 3959775243) (lf 1117010363385823237) (lf 8560226086891635212320) (lf 3959775243)) (node (lf 8338874188302428700867) (lf 9371873826633658515502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 136347495825492) (lf 15101305049) (lf 15101305049))) (node (node (lf 10403094675) (lf 3408207) (lf 8117450174931155845132) (lf 10403094675)) (node (lf 8781505959783715651726) (lf 1008900880973791260) (lf 7674701321951836094524) (lf 8781505959783715651726)) (node (lf 51132458639373) (lf 9298167918430513791028) (lf 51132458639373) (lf 51132458639373)) (node (lf 811051) (lf 1135033558256894052) (lf 811051) (lf 811051))) (node (node (lf 10404368996933625331722) (lf 3506557) (lf 8117306064141126238228) (lf 10404368996933625331722)) (node (lf 34638307581975) (lf 1035941170838618140) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 1035930175722389562) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1022425976996937748) (lf 974899) (lf 974899)))) (node (node (node (lf 1089541) (lf 8121098337) (lf 1022435874480783408) (lf 1089541)) (node (lf 6641602578041397330052) (lf 1144013270325116980) (lf 7969849208440028119066) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 94565516869676) (lf 4228341807) (lf 4228341807)) (node (lf 53332555767837) (lf 9371909873022863589454) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 774698310208405636) (lf 3211559) (lf 7010438364923710062604) (lf 774698310208405636)) (node (lf 33538124849165) (lf 123154362925152) (lf 7674638259462424887334) (lf 33538124849165)) (node (lf 98530627489893313900199942) (lf 1008901981559586862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 9371954913417183887446) (lf 1859779) (lf 1859779))) (node (node (lf 83417800140907063963435012) (lf 3211609) (lf 8117261024846317568014) (lf 83417800140907063963435012)) (node (lf 97318457409680) (lf 95665028186140) (lf 97318457409680) (lf 97318457409680)) (node (lf 8117504253868195217548) (lf 8264979114614571089974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023323630321834) (lf 1144052852273938544) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 33537051025421) (lf 100064618266652) (lf 7305766418486741418004) (lf 33537051025421)) (node (lf 1515577) (lf 117654455762972) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 9298167921729048674362) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 1022431474689376278) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1630343) (lf 3211529) (lf 1022425979681292348) (lf 1630343)) (node (lf 127005875364007) (lf 927853682350473292) (lf 6936768493214165762080) (lf 127005875364007)) (node (lf 140200551833775) (lf 9371981911925203976236) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101288663) (lf 1144027563506401358) (lf 15101288663) (lf 15101288663))) (node (node (lf 13892968591) (lf 3506485) (lf 6789122472035066576908) (lf 13892968591)) (node (lf 130304812916909) (lf 139647037456484) (lf 8560118009296671146032) (lf 130304812916909)) (node (lf 5436416069) (lf 837768494254080052) (lf 5436416069) (lf 5436416069)) (node (lf 1071984270166999238) (lf 1008926170815397978) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 12282175639) (lf 3539301) (lf 5903633724897170210836) (lf 12282175639)) (node (lf 12550824083) (lf 837769590141796380) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967695) (lf 9150548930943806783542) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211047) (lf 1022425976460066828) (lf 7584211047) (lf 7584211047))) (node (node (lf 85837127663781805736230924) (lf 126452763508764) (lf 6789122477532624715798) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 1144037459110920220) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 927853680941187148) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440295481) (lf 1022435873004388378) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1253521) (lf 3195157) (lf 1022438074846249028) (lf 1253521)) (node (lf 7046897705) (lf 123154228576340) (lf 7969840204539308245024) (lf 7046897705)) (node (lf 4094042145) (lf 7527109347266800336942) (lf 4094042145) (lf 4094042145)) (node (lf 17114521807) (lf 1117012562409111636) (lf 17114521807) (lf 17114521807))) (node (node (lf 14026940559) (lf 3547567) (lf 7305703363693911605260) (lf 14026940559)) (node (lf 34637770711055) (lf 1135043454599921784) (lf 8117450194722365145136) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 1116991671688134708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 123152819322976) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5973155865) (lf 3457393) (lf 8559982885914686996500) (lf 5973155865)) (node (lf 99517816152213) (lf 927853678659469340) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858316945) (lf 1135007169977909302) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144045712428351662) (lf 1022435872199081998) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12819030159) (lf 94566926155820) (lf 7674701301061115166742) (lf 12819030159)) (node (lf 9224227823600260169882) (lf 6862972516317008347180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 8265123241897275113548) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2072827) (lf 1130524463487221792) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204357) (lf 8523817073) (lf 1022435873809694758) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1116988374025961518) (lf 7231916395095520575514) (lf 8338730055520019054755)) (node (lf 68723570745373) (lf 7896125292435443646508) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555817045) (lf 9298276018015710412876) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 13624369291) (lf 3178785) (lf 6124985642184786214924) (lf 13624369291)) (node (lf 11611234443) (lf 119855693725786) (lf 6936768495413189017636) (lf 11611234443)) (node (lf 55531042086981) (lf 95665028497454) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272225) (lf 1144050653250650196) (lf 15101272225) (lf 15101272225))) (node (node (lf 12013723795) (lf 3211601) (lf 8117540246923703418892) (lf 12013723795)) (node (lf 3288719405) (lf 1144008871808172060) (lf 8117450202418946539582) (lf 3288719405)) (node (lf 121510062301387) (lf 1116991671688265780) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941731) (lf 139646433362020) (lf 1941731) (lf 1941731))) (node (node (lf 14698111115) (lf 3441023) (lf 6936768486617095995412) (lf 14698111115)) (node (lf 105015777091763) (lf 1144027563506122780) (lf 105015777091763) (lf 105015777091763)) (node (lf 981902380672499858) (lf 963872582355566650) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 1044959918052671508) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 565253) (lf 3162371) (lf 1022420481854636088) (lf 565253)) (node (lf 810742502202318980) (lf 1008906381149601846) (lf 8560226083593100328986) (lf 810742502202318980)) (node (lf 8523341871) (lf 963864885774172204) (lf 8523341871) (lf 8523341871)) (node (lf 68725718556749) (lf 9371927887421373104206) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 918828891648401540) (lf 3375405) (lf 6493947545257412608012) (lf 918828891648401540)) (node (lf 90673421238059478307651596) (lf 1144037459110920197) (lf 7674674288259443916838) (lf 90673421238059478307651596)) (node (lf 127007486173379) (lf 1144009971320258606) (lf 127007486173379) (lf 127007486173379)) (node (lf 64328208785445) (lf 1135024762163855446) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 810731505810817156) (lf 3359067) (lf 8560009904213916385294) (lf 810731505810817156)) (node (lf 3691421747) (lf 819754091852234780) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 8043699250522946633782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 1022398488668962828) (lf 7584194637) (lf 7584194637))) (node (node (lf 33537319477269) (lf 112159246352412) (lf 7305793440084505690132) (lf 33537319477269)) (node (lf 94300641405253634983526424) (lf 1144031961552699420) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12618104419557713788998) (lf 1144016568390025274) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852433461) (lf 1022405086678351898) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 598033) (lf 3326217) (lf 1022438074309378108) (lf 598033)) (node (lf 8486322024707362447494) (lf 1008918475643289676) (lf 7674638256163890004000) (lf 8486322024707362447494)) (node (lf 4228358201) (lf 9372062976718496792620) (lf 4228358201) (lf 4228358201)) (node (lf 15101255887) (lf 981902372551442516) (lf 15101255887) (lf 15101255887))) (node (node (lf 2214731791) (lf 3473719) (lf 7969714092754625363980) (lf 2214731791)) (node (lf 130304812884109) (lf 1135033558995271782) (lf 7674692308155511570480) (lf 130304812884109)) (node (lf 7047094345) (lf 918833287546896436) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1035947767908565082) (lf 1908841) (lf 1908841))) (node (node (lf 14429905047) (lf 3457383) (lf 8559964871516177481748) (lf 14429905047)) (node (lf 33538930286629) (lf 1008906378532012060) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 9150566945342316298294) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1044959917515800588) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805764239) (lf 136348368306204) (lf 6936723451720333836310) (lf 10805764239)) (node (lf 94905178124558541550665754) (lf 139646433263644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 1008918473160163404) (lf 66526426865737) (lf 66526426865737)) (node (lf 8120901689) (lf 1022407286104293408) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1646745) (lf 3326229) (lf 1022438074980466758) (lf 1646745)) (node (lf 15637749927) (lf 8926396500) (lf 7305766425083811184672) (lf 15637749927)) (node (lf 466993) (lf 7600977388355065577518) (lf 466993) (lf 466993)) (node (lf 1144037465285902542) (lf 123152819290196) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 11879587985) (lf 3260741) (lf 6936804511016068513804) (lf 11879587985)) (node (lf 97318524510351) (lf 1144052852273938437) (lf 8117504237917893689392) (lf 97318524510351)) (node (lf 6107521035) (lf 963869283820683316) (lf 6107521035) (lf 6107521035)) (node (lf 128108541313192) (lf 1035951067114553440) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14563877015) (lf 3424627) (lf 6789122476433113088020) (lf 14563877015)) (node (lf 103915996881045) (lf 1008918473160097820) (lf 103915996881045) (lf 103915996881045)) (node (lf 8265082710607389065360) (lf 7600977394952135344186) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722695761) (lf 1022401787740766228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 855771900466610318) (lf 94566926385196) (lf 8560226081394077073430) (lf 855771900466610318)) (node (lf 4094124061) (lf 9297942734051098345516) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843141784) (lf 9298140910026889052236) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072701) (lf 1022418281489170468) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 286725) (lf 139105000063164) (lf 1022431475628900388) (lf 286725)) (node (lf 6509830173) (lf 1144008872412823596) (lf 6936696432321592819738) (lf 6509830173)) (node (lf 33539064438813) (lf 810742498443296812) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696388745191309338) (lf 9150593979034708475980) (lf 12765696388745191309338) (lf 12765696388745191309338))) (node (node (lf 1812045835) (lf 3293463) (lf 1044959922079203408) (lf 1812045835)) (node (lf 15637815465) (lf 139646903238740) (lf 7674728328156437577760) (lf 15637815465)) (node (lf 5570601027) (lf 9371864819434403758126) (lf 5570601027) (lf 5570601027)) (node (lf 6510321745) (lf 7517012052) (lf 6510321745) (lf 6510321745))) (node (node (lf 1543675923) (lf 3293511) (lf 7674692288364302270476) (lf 1543675923)) (node (lf 131403519221903) (lf 810742494416699420) (lf 8117414170323392626744) (lf 131403519221903)) (node (lf 13893198019) (lf 981883682330198068) (lf 13893198019) (lf 13893198019)) (node (lf 1007725) (lf 1135030259722092640) (lf 1007725) (lf 1007725))) (node (node (lf 14563942553) (lf 3449251) (lf 7969714097152671875092) (lf 14563942553)) (node (lf 846777897163456660) (lf 1135019264605519900) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728595) (lf 8265069188806141919290) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 1022413882368851988) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1204363) (lf 1040481) (lf 1022420481317765168) (lf 1204363)) (node (lf 55528894308389) (lf 981883683739484212) (lf 7010591495007622332442) (lf 55528894308389)) (node (lf 103916332548268) (lf 8043708252224643252268) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725718605909) (lf 113256409235534) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 42334217805837) (lf 3424547) (lf 7231790286609372577804) (lf 42334217805837)) (node (lf 12550758539) (lf 1144034161046044762) (lf 7674692301558441803812) (lf 12550758539)) (node (lf 918844288368394372) (lf 963865985285799982) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709622460577) (lf 9298140915524447191126) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1220629) (lf 3473749) (lf 7674512145478718750734) (lf 1220629)) (node (lf 7583703085) (lf 927837185984806940) (lf 8117504248913009967172) (lf 7583703085)) (node (lf 114912724033677) (lf 9371981916323250487348) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 1135033558256975974) (lf 1958091) (lf 1958091))) (node (node (lf 18143888236565) (lf 94566925828124) (lf 8560081965106489327636) (lf 18143888236565)) (node (lf 101717107859607) (lf 126450682986524) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 981886980865081402) (lf 64327403610181) (lf 64327403610181)) (node (lf 1859763) (lf 1022413882503069718) (lf 1859763) (lf 1859763)))) (node (node (node (lf 122887) (lf 3326211) (lf 1022431476971077688) (lf 122887)) (node (lf 88858040197222780681601030) (lf 1144014369970962486) (lf 6789140497428692369440) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 1008900881242652716) (lf 105015911309487) (lf 105015911309487)) (node (lf 139103053766861) (lf 9371954909019137376334) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 81605370723237347941498886) (lf 3440943) (lf 7674539165976971395084) (lf 81605370723237347941498886)) (node (lf 103915460059301) (lf 126452897726564) (lf 8117423167627042734118) (lf 103915460059301)) (node (lf 8486466157489772093574) (lf 9372080992216517935150) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 65427989127207) (lf 1117010363386036310) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1237015) (lf 3539291) (lf 7674638246268285353998) (lf 1237015)) (node (lf 12550840499) (lf 1008905279020367900) (lf 12550840499) (lf 12550840499)) (node (lf 12322920481182758551566) (lf 927841586313281590) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389501005) (lf 1022407284762116108) (lf 8389501005) (lf 8389501005))) (node (node (lf 33537050976269) (lf 117653515763717) (lf 8117540251321749930004) (lf 33537050976269)) (node (lf 136901614280857) (lf 1135026961187029020) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384919) (lf 1144016568390123578) (lf 14564384919) (lf 14564384919)) (node (lf 8523800679) (lf 1022418280818081818) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1253511) (lf 3162383) (lf 1022431477373730878) (lf 1253511)) (node (lf 3825541159) (lf 1135019265209892940) (lf 7010591498306157215776) (lf 3825541159)) (node (lf 516153) (lf 810743597954924590) (lf 516153) (lf 516153)) (node (lf 2089185) (lf 1117010363385823316) (lf 2089185) (lf 2089185))) (node (node (lf 5435957261) (lf 3359035) (lf 7674584201973245181964) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 138547391594608) (lf 7305766433879904206896) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 927840486801653812) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 9371981937213971415130) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3825410071) (lf 3342697) (lf 6936669407425293664276) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 102260219002908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843434513) (lf 9371954895824997842998) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 1022408384407977998) (lf 7449731119) (lf 7449731119))) (node (node (lf 1564833) (lf 139646432673799) (lf 7674638250666331865110) (lf 1564833)) (node (lf 105016045559963) (lf 136347495825436) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297449857048) (lf 1135019264605585484) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16711876792) (lf 1130506871300915232) (lf 16711876792) (lf 16711876792))))) (node (node (node (node (lf 286731) (lf 14093884496544902529086) (lf 1022413883576811558) (lf 286731)) (node (lf 2885984291) (lf 981880385204600878) (lf 7969714100451206758426) (lf 2885984291)) (node (lf 4094074909) (lf 819749697698054188) (lf 4094074909) (lf 4094074909)) (node (lf 14832853195) (lf 1144026463994675276) (lf 14832853195) (lf 14832853195))) (node (node (lf 2885804043) (lf 3277083) (lf 5903597691702104670220) (lf 2885804043)) (node (lf 3959791659) (lf 1035945571099918422) (lf 8560181050895361425440) (lf 3959791659)) (node (lf 13624729795) (lf 8265069182209072152622) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 126451354222676) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3422740499) (lf 3457357) (lf 7969849200743446724620) (lf 3422740499)) (node (lf 7010555477762724118670) (lf 927836086473162780) (lf 8560145035292481929272) (lf 7010555477762724118670)) (node (lf 51132727140421) (lf 8486511179185817124916) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 9372081019704308629600) (lf 909387) (lf 909387))) (node (node (lf 50031738707987) (lf 3416479) (lf 7010501419716539875348) (lf 50031738707987)) (node (lf 34638441930775) (lf 981897974504865820) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933395) (lf 9371873833230728282170) (lf 5704933395) (lf 5704933395)) (node (lf 958515) (lf 1022420479438716948) (lf 958515) (lf 958515)))) (node (node (node (lf 1597587) (lf 8389533793) (lf 1022424879364341808) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1116991672560844852) (lf 7969840201240773361690) (lf 88255274414891845003001860)) (node (lf 138551150149804) (lf 963864884029325356) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725718605853) (lf 8265105228598277226574) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 81000834017453136398098436) (lf 3260709) (lf 8559955859918876213260) (lf 81000834017453136398098436)) (node (lf 33538393350181) (lf 1035951068523839584) (lf 8117450188125295378468) (lf 33538393350181)) (node (lf 1630279) (lf 981880383795314734) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1008923971792142422) (lf 843875) (lf 843875))) (node (node (lf 46731190542357) (lf 3473751) (lf 5903651735997144842254) (lf 46731190542357)) (node (lf 797232803100295312) (lf 1008901980485435420) (lf 8560280156475442823248) (lf 797232803100295312)) (node (lf 121509793800333) (lf 9372062981116543303732) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 9372081023002843512934) (lf 2056395) (lf 2056395))) (node (node (lf 15944730714125) (lf 98964972404764) (lf 7674692292762348781588) (lf 15944730714125)) (node (lf 828762948696850582) (lf 139646433132572) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 102762974726248130400632852) (lf 8486511182484352008250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 1022421579084578838) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1171591) (lf 3547567) (lf 1022421581634715708) (lf 1171591)) (node (lf 100617059360931) (lf 102263507779642) (lf 7010510433512864399392) (lf 100617059360931)) (node (lf 140200551866543) (lf 9371954890327439704108) (lf 140200551866543) (lf 140200551866543)) (node (lf 1135030266232520908) (lf 9150621001731984375886) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 113811198713999) (lf 3375413) (lf 6051252709085342334988) (lf 113811198713999)) (node (lf 97318390243469) (lf 136348368306276) (lf 7231952435987167510576) (lf 97318390243469)) (node (lf 5436416071) (lf 819754095744565300) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 9372081014206750490710) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10256777044238889312262) (lf 3424613) (lf 7969849201842958352398) (lf 10256777044238889312262)) (node (lf 12282388643) (lf 1116991671687872540) (lf 12282388643) (lf 12282388643)) (node (lf 114912858267791) (lf 1144014369366638646) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 1022420478901846028) (lf 16980484269) (lf 16980484269))) (node (node (lf 85837127663781805736280084) (lf 123154362794012) (lf 7010456384819777716246) (lf 85837127663781805736280084)) (node (lf 9150418326558640242840) (lf 123152819290140) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 972895731106496662) (lf 7896134317226884448332) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 1022424877887946778) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1253509) (lf 3293455) (lf 1022425980218163268) (lf 1253509)) (node (lf 7046766629) (lf 113258623828046) (lf 8560118000500578123808) (lf 7046766629)) (node (lf 4094107697) (lf 8264961095818015064110) (lf 4094107697) (lf 4094107697)) (node (lf 17114554575) (lf 119853479051348) (lf 17114554575) (lf 17114554575))) (node (node (lf 9731956877) (lf 3506491) (lf 6936768482219049484300) (lf 9731956877)) (node (lf 26941189316623) (lf 139646433361927) (lf 8560145030894435418160) (lf 26941189316623)) (node (lf 14564335817) (lf 98962758074420) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 9372063002007264231514) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5972893717) (lf 3539307) (lf 7674539170375017906196) (lf 5972893717)) (node (lf 103916265447603) (lf 1116994970222805020) (lf 103916265447603) (lf 103916265447603)) (node (lf 101553901283135817486237712) (lf 9150620988537844842550) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718415) (lf 1022424877082640398) (lf 17114718415) (lf 17114718415))) (node (node (lf 12819062927) (lf 810742499852582956) (lf 7674674279463350894614) (lf 12819062927)) (node (lf 9224227824150620029082) (lf 1144050653250650140) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043033) (lf 963882477960216652) (lf 136903762043033) (lf 136903762043033)) (node (lf 1040507) (lf 1022431475360464928) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548899) (lf 8523849841) (lf 1022424878693253158) (lf 548899)) (node (lf 12013838499) (lf 1035923580733145134) (lf 6789194537325686030362) (lf 12013838499)) (node (lf 8389107741) (lf 9297996777246626889772) (lf 8389107741) (lf 8389107741)) (node (lf 14698504347) (lf 1117004865827897420) (lf 14698504347) (lf 14698504347))) (node (node (lf 13624254603) (lf 3473693) (lf 5682263784414951669772) (lf 13624254603)) (node (lf 11745468587) (lf 1135024762163740677) (lf 8117540257918819696672) (lf 11745468587)) (node (lf 1613893) (lf 963865983540953134) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 138546787516500) (lf 15101305041) (lf 15101305041))) (node (node (lf 12013707411) (lf 3440975) (lf 7969930265536739541004) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 1035922479140667420) (lf 7969849227131725791292) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 9371954894725486215220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 614443) (lf 1144040757645852772) (lf 614443) (lf 614443))) (node (node (lf 12550627475) (lf 3359103) (lf 6494001592850987663380) (lf 12550627475)) (node (lf 65425170161703) (lf 113257214492700) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134419) (lf 102262098264122) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 1022431474555158548) (lf 811091) (lf 811091)))) (node (node (node (lf 106501) (lf 991345) (lf 1022438073504071728) (lf 106501)) (node (lf 774711505958748292) (lf 1144013269854748679) (lf 8117423161029972967450) (lf 774711505958748292)) (node (lf 8523341883) (lf 1116987273641623596) (lf 8523341883) (lf 8523341883)) (node (lf 68725987057741) (lf 8265123242996786741326) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 918813498284261508) (lf 3227943) (lf 8559964867118130970636) (lf 918813498284261508)) (node (lf 59926403915789) (lf 1135030259721961477) (lf 8117360117232259432486) (lf 59926403915789)) (node (lf 98531217785703672605851654) (lf 9150593962542034059310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 1035945568885309526) (lf 1859747) (lf 1859747))) (node (node (lf 83418980732527781374738436) (lf 3227993) (lf 6493974567954688507918) (lf 83418980732527781374738436)) (node (lf 97318457376912) (lf 1116988373152940060) (lf 97318457376912) (lf 97318457376912)) (node (lf 8707800064226900869260) (lf 9150422830154240180278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 9372081032898448162936) (lf 1941613) (lf 1941613))) (node (node (lf 51129237069837) (lf 102263507337244) (lf 7674701299961603538964) (lf 51129237069837)) (node (lf 3825655861) (lf 1035945568885194780) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9371954898024021098554) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1022435872735952918) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 139271) (lf 3227913) (lf 1022431477239513148) (lf 139271)) (node (lf 6715398561535624495238) (lf 112159112200268) (lf 7010555469509138186272) (lf 6715398561535624495238)) (node (lf 17114325175) (lf 1116987273641852972) (lf 17114325175) (lf 17114325175)) (node (lf 15101288655) (lf 9298276019115222040654) (lf 15101288655) (lf 15101288655))) (node (node (lf 7600842263877932630150) (lf 3522869) (lf 6936696424625011425292) (lf 7600842263877932630150)) (node (lf 103915460010125) (lf 126452763590758) (lf 7010609521500759752752) (lf 103915460010125)) (node (lf 5973286981) (lf 9150422829054728552500) (lf 5973286981) (lf 5973286981)) (node (lf 1071984270166999206) (lf 9150593986731289870426) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14429659287) (lf 3359079) (lf 6493929535256949604372) (lf 14429659287)) (node (lf 6863008549520194945170) (lf 927841584031383580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040714439) (lf 9371909859828724056118) (lf 16040714439) (lf 16040714439)) (node (lf 8523751535) (lf 1022431474018287628) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805797007) (lf 126452897726492) (lf 7674566193072293806102) (lf 10805797007)) (node (lf 34638710399003) (lf 7517011996) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882133) (lf 9371873843126332932172) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440164409) (lf 1022438072027676698) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1384593) (lf 3227925) (lf 1044959921273897028) (lf 1384593)) (node (lf 11342766245) (lf 123154362794068) (lf 8117414157129253093408) (lf 11342766245)) (node (lf 499761) (lf 8264979110216524578862) (lf 499761) (lf 499761)) (node (lf 1761487) (lf 1135026961187029076) (lf 1761487) (lf 1761487))) (node (node (lf 10805715085) (lf 3178821) (lf 7674638245168773726220) (lf 10805715085)) (node (lf 91277957943850287122169894) (lf 1144050653250650117) (lf 8560172052492199690288) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 1135006070466052148) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 1117015860944076896) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268893333) (lf 3482023) (lf 6051252713483388846100) (lf 10268893333)) (node (lf 103916265447589) (lf 112155823800348) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085573321) (lf 1144014369366868022) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211049) (lf 1022438071222370318) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237135) (lf 981879285692973100) (lf 7969849206241004863510) (lf 1237135)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 981896875664425036) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089211) (lf 1044959918857977888) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335429) (lf 8523817057) (lf 1022438072832983078) (lf 1335429)) (node (lf 1351717) (lf 1135002772535476270) (lf 7674638252865355120666) (lf 1351717)) (node (lf 103916399665325) (lf 8043699245025388494892) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555817037) (lf 9372062994310682837068) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 7453250302387237781643) (lf 3211553) (lf 6493920523659648335884) (lf 7453250302387237781643)) (node (lf 11745452195) (lf 1035947769988956250) (lf 7674638258362913259556) (lf 11745452195)) (node (lf 97926090784102505085681668) (lf 1116988373153251374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101206689) (lf 1144052852273938516) (lf 15101206689) (lf 15101206689))) (node (node (lf 14161207443) (lf 3244369) (lf 8560280119092047478796) (lf 14161207443)) (node (lf 62125695688749) (lf 810743593928343580) (lf 7969930293024530235454) (lf 62125695688749)) (node (lf 114912724082829) (lf 1144013269855141940) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 1135043453861691492) (lf 2056429) (lf 2056429))) (node (node (lf 14698373275) (lf 3473791) (lf 7010555462912068419604) (lf 14698373275)) (node (lf 101717107957927) (lf 117653516222492) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369477) (lf 9150548933142830039098) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056419) (lf 1022401787874983958) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1155205) (lf 3195139) (lf 855785090914435128) (lf 1155205)) (node (lf 1368103) (lf 100064484524086) (lf 8117540254620284813338) (lf 1368103)) (node (lf 34638576148527) (lf 9371909854331165917228) (lf 34638576148527) (lf 34638576148527)) (node (lf 51132995575837) (lf 8486511193479468286030) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 1171471) (lf 3440941) (lf 6789095450437302304780) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 1144037459580928096) (lf 7010609516003201613862) (lf 90673421238057828838834188)) (node (lf 127008023044291) (lf 1116988373153480750) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280644) (lf 1144031961552814166) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 83572884127876) (lf 3391835) (lf 6936723447322287325198) (lf 83572884127876)) (node (lf 3959857203) (lf 837768490630152220) (lf 3959857203) (lf 3959857203)) (node (lf 1695823) (lf 8265060179407863906358) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 1022399588180606988) (lf 7584194605) (lf 7584194605))) (node (node (lf 51129505521685) (lf 113258757996572) (lf 8560172037099036901396) (lf 51129505521685)) (node (lf 136901614297269) (lf 1008926169741606940) (lf 136901614297269) (lf 136901614297269)) (node (lf 12618104419557713788950) (lf 1035930176393625658) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523817079) (lf 1130491477735243802) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 335897) (lf 3195149) (lf 1130524465366270012) (lf 335897)) (node (lf 8486322024707295297670) (lf 1035940073407561804) (lf 7969786161343779700768) (lf 8486322024707295297670)) (node (lf 4228358193) (lf 9372080991117006307372) (lf 4228358193) (lf 4228358193)) (node (lf 17114603735) (lf 1008923970718318676) (lf 17114603735) (lf 17114603735))) (node (node (lf 3288473615) (lf 3522871) (lf 8117288045344570212364) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 1144040758115811430) (lf 7969840213335401267248) (lf 6936768500368374268044)) (node (lf 7047159881) (lf 9371864822732938641460) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 119854284439642) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7896026202252887867526) (lf 3506535) (lf 5903651739295679725588) (lf 7896026202252887867526)) (node (lf 33538930286613) (lf 1035927976698888220) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750412365) (lf 9371927874227233570870) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 1022398488803180558) (lf 7449927759) (lf 7449927759))) (node (node (lf 12819112087) (lf 136348502523932) (lf 7674593214670058078230) (lf 12819112087)) (node (lf 94905178124558541550600218) (lf 126451354222620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865689) (lf 112156897607756) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 1022408385615937568) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1646761) (lf 3162391) (lf 1044959921408114758) (lf 1646761)) (node (lf 11879653541) (lf 9060614228) (lf 7674701306558673305632) (lf 11879653541)) (node (lf 466977) (lf 918829987132964910) (lf 466977) (lf 466977)) (node (lf 1843297) (lf 1117015860944044116) (lf 1843297) (lf 1843297))) (node (node (lf 14027071633) (lf 3342661) (lf 7010591487311040937996) (lf 14027071633)) (node (lf 105015240155303) (lf 1144052852743716988) (lf 8560226095687728234544) (lf 105015240155303)) (node (lf 13893214411) (lf 9150548929844295155764) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129196200) (lf 9150621011627589025888) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10805780629) (lf 3473779) (lf 6936696429023057936404) (lf 10805780629)) (node (lf 846777897163571364) (lf 112156897542172) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 941365585509941392) (lf 8265060181606887161914) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584194641) (lf 1022405086275698708) (lf 7584194641) (lf 7584194641))) (node (node (lf 1318945) (lf 94567060602924) (lf 6051252716781923729434) (lf 1318945)) (node (lf 8389107771) (lf 9371729710346070769708) (lf 8389107771) (lf 8389107771)) (node (lf 1117015867454455960) (lf 9371927886321861476428) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389369917) (lf 1022420480512458788) (lf 8389369917) (lf 8389369917)))))) (node (node (node (node (node (lf 90119) (lf 139104999932092) (lf 1022435873675477028) (lf 90119)) (node (lf 10625756950164750401552) (lf 837765197128482862) (lf 7010483408616565243930) (lf 10625756950164750401552)) (node (lf 68723570860077) (lf 9371756731943835041836) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584816600607743361050) (lf 9298167931624653324364) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 2885787659) (lf 3326231) (lf 1022438076188426328) (lf 2885787659)) (node (lf 15637881001) (lf 139646433132551) (lf 7969876233336327274528) (lf 15637881001)) (node (lf 13356277955) (lf 927837186387722286) (lf 13356277955) (lf 13356277955)) (node (lf 53332555735073) (lf 136347495727188) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1812111379) (lf 3342663) (lf 7969840193544191967244) (lf 1812111379)) (node (lf 105015105904807) (lf 819749693805658140) (lf 7674701319752812838968) (lf 105015105904807)) (node (lf 14698537163) (lf 9150566944242804670516) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 1144037459111051360) (lf 893003) (lf 893003))) (node (node (lf 14564139161) (lf 3187075) (lf 8117288049742616723476) (lf 14564139161)) (node (lf 1499191) (lf 1144026463994478620) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 927843785336537146) (lf 5839167571) (lf 5839167571)) (node (lf 111225344864161882050265136) (lf 792714906532446228) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1335435) (lf 8389599345) (lf 846773495223779376) (lf 1335435)) (node (lf 55528894341157) (lf 1008905281503756340) (lf 8117396139432208695322) (lf 55528894341157)) (node (lf 138551150198964) (lf 8265069181109560524844) (lf 138551150198964) (lf 138551150198964)) (node (lf 51133398294557) (lf 113257214541902) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 80999653353768227677749252) (lf 3178789) (lf 7674512144379207122956) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1144034161180262490) (lf 8117414159328276348964) (lf 1417261)) (node (lf 109964384813188) (lf 9150548926545760272430) (lf 109964384813188) (lf 109964384813188)) (node (lf 1013430876934635680) (lf 9371927891819419615318) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 29139004465171) (lf 3490133) (lf 8117234003248553295886) (lf 29139004465171)) (node (lf 91882494582086001678942224) (lf 95663149137948) (lf 8560226106682844512324) (lf 91882494582086001678942224)) (node (lf 130306960662733) (lf 1116991671688364084) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 1144040757645934694) (lf 1958059) (lf 1958059))) (node (node (lf 18143888236557) (lf 94567060045852) (lf 6936804515414115024916) (lf 18143888236557)) (node (lf 105015642841255) (lf 7516880924) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 9298140900131284402234) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 792716006044074006) (lf 1728691) (lf 1728691)))) (node (node (node (lf 188423) (lf 3416479) (lf 1022435875017654328) (lf 188423)) (node (lf 88859811084653856798556166) (lf 918836587491065914) (lf 7010501426313609642016) (lf 88859811084653856798556166)) (node (lf 12819325111) (lf 1008900882047959084) (lf 12819325111) (lf 12819325111)) (node (lf 139103322218701) (lf 113257214672974) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 9961593105863934074886) (lf 3457327) (lf 7969687071156861091852) (lf 9961593105863934074886)) (node (lf 95119232770189) (lf 8926396516) (lf 8117504232420335550502) (lf 95119232770189)) (node (lf 8486466157489704943750) (lf 6863008549512073887796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1135024762163953750) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10256632912558071889926) (lf 3318163) (lf 8117360104038119899150) (lf 10256632912558071889926)) (node (lf 12148170915) (lf 98962757812252) (lf 12148170915) (lf 12148170915)) (node (lf 12322920480632667160590) (lf 100062269702198) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389500973) (lf 1022408384273760268) (lf 8389500973) (lf 8389500973))) (node (node (lf 51129237020685) (lf 117656804573212) (lf 8560280123490093989908) (lf 51129237020685)) (node (lf 833265998702641304) (lf 1144034160575987740) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441649815) (lf 9372062984415078187066) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 1022420479841370138) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384583) (lf 3211535) (lf 1022435875420307518) (lf 1384583)) (node (lf 7046766631) (lf 1144026463994478597) (lf 7231952427191074488352) (lf 7046766631)) (node (lf 4228259873) (lf 9371756733043346669614) (lf 4228259873) (lf 4228259873)) (node (lf 14698602703) (lf 1135024762163740756) (lf 14698602703) (lf 14698602703))) (node (node (lf 3288604689) (lf 3391803) (lf 6494001588452941152268) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 138547525812336) (lf 7674701315354766327856) (lf 8707709976289488437388)) (node (lf 14027399365) (lf 9371873829932193398836) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243881) (lf 1117012562409291866) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5972893719) (lf 3359083) (lf 7010456383720266088468) (lf 5972893719)) (node (lf 93091568025198314593337364) (lf 981886979388424220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1035927976699265078) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 1022413881966198798) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111055) (lf 139647037456412) (lf 7969786155846221561878) (lf 10403111055)) (node (lf 103916399648923) (lf 138546787516444) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930391) (lf 1144026463994544204) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904768684216) (lf 1022421579755667488) (lf 136904768684216) (lf 136904768684216))))) (node (node (node (node (lf 548875) (lf 17114718399) (lf 1022418281623388198) (lf 548875)) (node (lf 87650737709102135901454371) (lf 1008901982968873006) (lf 8117288053041151606810) (lf 87650737709102135901454371)) (node (lf 8389107765) (lf 9371765739143089799212) (lf 8389107765) (lf 8389107765)) (node (lf 14832853147) (lf 1035940071998275660) (lf 14832853147) (lf 14832853147))) (node (node (lf 9597722763) (lf 3375389) (lf 6493893502061884063756) (lf 9597722763)) (node (lf 3020251147) (lf 117656670568534) (lf 7969930276531855818784) (lf 3020251147)) (node (lf 14161600707) (lf 8486430111093989425198) (lf 14161600707) (lf 14161600707)) (node (lf 6510288929) (lf 1117019159478976596) (lf 6510288929) (lf 6510288929))) (node (node (lf 5570224147) (lf 3490125) (lf 8117423153333391573004) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 963864884028997660) (lf 8117504242315940200504) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 1008905280094470196) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 126451354222692) (lf 909355) (lf 909355))) (node (node (lf 50031738707979) (lf 3441021) (lf 7231862348601457147924) (lf 50031738707979)) (node (lf 65425170178103) (lf 1008919572671741980) (lf 65425170178103) (lf 65425170178103)) (node (lf 6107619411) (lf 1008908577555513402) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 1022421578950361108) (lf 974947) (lf 974947)))) (node (node (node (lf 1597603) (lf 1024113) (lf 1022425978875985968) (lf 1597603)) (node (lf 99517413499043) (lf 1135006071070359604) (lf 8117414153830718210074) (lf 99517413499043)) (node (lf 1564735) (lf 981879282807242796) (lf 1564735) (lf 1564735)) (node (lf 53332555767885) (lf 963883577471844430) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 112711552835723) (lf 3309861) (lf 5903633720499123699724) (lf 112711552835723)) (node (lf 26941055082509) (lf 1035951068658057312) (lf 6936768496512700645414) (lf 26941055082509)) (node (lf 47834057990211) (lf 9371927869829187059758) (lf 47834057990211) (lf 47834057990211)) (node (lf 811043) (lf 9150593984532266614870) (lf 811043) (lf 811043))) (node (node (lf 46732801155093) (lf 3490135) (lf 6493947546356924235790) (lf 46732801155093)) (node (lf 97318457409704) (lf 95664222879772) (lf 97318457409704) (lf 97318457409704)) (node (lf 130306960629901) (lf 9372080995515052818484) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056363) (lf 1135043453861691504) (lf 2056363) (lf 2056363))) (node (node (lf 33537051025429) (lf 98965106622492) (lf 7969840197942238478356) (lf 33537051025429)) (node (lf 855785096552431766) (lf 981902372551442460) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 102762974708232082422267924) (lf 1008908578629353530) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131061) (lf 1022424877619511318) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1237127) (lf 3383707) (lf 1130507972691607612) (lf 1237127)) (node (lf 127005338427555) (lf 1144016568860000314) (lf 7674593220167616217120) (lf 127005338427555)) (node (lf 17114325179) (lf 94565517000748) (lf 17114325179) (lf 17114325179)) (node (lf 138553297944780) (lf 1117005965339525198) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 11745222795) (lf 3424565) (lf 6125039685380314759180) (lf 11745222795)) (node (lf 130304007577765) (lf 138547391594596) (lf 7674674293757002055728) (lf 130304007577765)) (node (lf 5973286983) (lf 9371765743541136310324) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 1008926170010091610) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10268893331) (lf 3457381) (lf 8117423154432903200782) (lf 10268893331)) (node (lf 12282388627) (lf 1135006070465789980) (lf 12282388627) (lf 12282388627)) (node (lf 16040730831) (lf 8265105215404137693238) (lf 16040730831) (lf 16040730831)) (node (lf 15906480301) (lf 1022421578413490188) (lf 15906480301) (lf 15906480301))) (node (node (lf 85837127663781805736280076) (lf 8926298140) (lf 8559982887014198624278) (lf 85837127663781805736280076)) (node (lf 1116994424628641944) (lf 1117015860944044060) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1777753) (lf 8043708269816829296716) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 1022425977399590938) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1384581) (lf 3326223) (lf 1022431477776384068) (lf 1384581)) (node (lf 3825606697) (lf 981897977390645326) (lf 7010609512704666730528) (lf 3825606697)) (node (lf 4094107681) (lf 819750797209681966) (lf 4094107681) (lf 4094107681)) (node (lf 1794255) (lf 1035947767908483156) (lf 1794255) (lf 1794255))) (node (node (lf 10805715087) (lf 3522875) (lf 7010555458514021908492) (lf 10805715087)) (node (lf 34637904994319) (lf 139647037456496) (lf 7674728336952530599984) (lf 34637904994319)) (node (lf 15638077641) (lf 1035926877187506228) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205487591464) (lf 9372081016405773746266) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3825475609) (lf 3285391) (lf 7969687075554907602964) (lf 3825475609)) (node (lf 101716973740197) (lf 1135009369000722460) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298454544) (lf 9371981917422762115126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 1022425976594284558) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269903) (lf 837764097616855084) (lf 7010609507207108591638) (lf 1269903)) (node (lf 9224227824150619963546) (lf 1144052852273938460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930377) (lf 9150548943038434689100) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007707) (lf 1022435873407041568) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523849825) (lf 1022425978204897318) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 95666438012974) (lf 6936768489915630878746) (lf 11476983971)) (node (lf 33538661785629) (lf 9371783753541599313964) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224362949183415074970) (lf 1135019264605814860) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 10403045515) (lf 3490077) (lf 5903624713299868942348) (lf 10403045515)) (node (lf 11611234467) (lf 1008926172224684122) (lf 8560280130087163756576) (lf 11611234467)) (node (lf 55530505150531) (lf 981880382318870574) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101304993) (lf 139646433362004) (lf 15101304993) (lf 15101304993))) (node (node (lf 14161191059) (lf 3457359) (lf 8117504218126684389388) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 94565516541980) (lf 8117423179721670639676) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 1035926877187637300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133264657432618) (lf 136347495825508) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14698111123) (lf 3383707) (lf 7674593213570546450452) (lf 14698111123)) (node (lf 65424633159703) (lf 1117005965339246620) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569923) (lf 1144016568389894202) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 1022435872601735188) (lf 811059) (lf 811059)))) (node (node (node (lf 172037) (lf 991329) (lf 1130524464560963632) (lf 172037)) (node (lf 810740302977712260) (lf 1144013270459334708) (lf 7969930273233320935450) (lf 810740302977712260)) (node (lf 4228309039) (lf 1144008871808499756) (lf 4228309039) (lf 4228309039)) (node (lf 53332555702301) (lf 981897975981359182) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 7527046280383705464964) (lf 3260711) (lf 5903651734897633214476) (lf 7527046280383705464964)) (node (lf 90671650296583557193433100) (lf 1135030260326170720) (lf 8560081975002093977638) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 9298167915131978907694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930430971941) (lf 117655261184086) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 83418980840614172431630340) (lf 3277145) (lf 7010483402019495477262) (lf 83418980840614172431630340)) (node (lf 97318323159184) (lf 1135002771930857500) (lf 97318323159184) (lf 97318323159184)) (node (lf 8707854109071898132620) (lf 9297996782744185028662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 124805308178464) (lf 7584194661) (lf 7584194661))) (node (node (lf 51131384569883) (lf 102263641554972) (lf 7969849205141493235732) (lf 51131384569883)) (node (lf 8120639543) (lf 117655261069340) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587207) (lf 102262098395194) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 1022438071759241238) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 204817) (lf 3260681) (lf 1130517868296405052) (lf 204817)) (node (lf 8486285992611741450374) (lf 963882479369502796) (lf 7231916398394055458848) (lf 8486285992611741450374)) (node (lf 17114325167) (lf 1135001672419770412) (lf 17114325167) (lf 17114325167)) (node (lf 17114603739) (lf 9372062995410194464846) (lf 17114603739) (lf 17114603739))) (node (node (lf 1187857) (lf 3408183) (lf 7010483400919983849484) (lf 1187857)) (node (lf 130304812884133) (lf 126452897808486) (lf 7231970450385677025328) (lf 130304812884133)) (node (lf 7047028805) (lf 8265060178308352278580) (lf 7047028805) (lf 7047028805)) (node (lf 1044962122311188646) (lf 9298167939321234718810) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 12282159251) (lf 3408231) (lf 6789077440436839301140) (lf 12282159251)) (node (lf 1482805) (lf 963870381587218460) (lf 1482805) (lf 1482805)) (node (lf 13893165199) (lf 8265123229802647207990) (lf 13893165199) (lf 13893165199)) (node (lf 7584211023) (lf 1022435872064864268) (lf 7584211023) (lf 7584211023))) (node (node (lf 12819112091) (lf 8926396444) (lf 7969714098252183502870) (lf 12819112091)) (node (lf 34638576115755) (lf 136347495727132) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769431) (lf 963882476215369804) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032793) (lf 1130524463084568602) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1646737) (lf 3277077) (lf 1022431477910601798) (lf 1646737)) (node (lf 11879653543) (lf 126452763508820) (lf 8560136014899087638560) (lf 11879653543)) (node (lf 499745) (lf 837765195719196718) (lf 499745) (lf 499745)) (node (lf 2089175) (lf 1144034160575987796) (lf 2089175) (lf 2089175))) (node (node (lf 11879456909) (lf 3195205) (lf 8117360102938608271372) (lf 11879456909)) (node (lf 91277957943850287122169870) (lf 1144050653720461432) (lf 7674737344151785357360) (lf 91277957943850287122169870)) (node (lf 6107537483) (lf 1144013269855010868) (lf 6107537483) (lf 6107537483)) (node (lf 136355080093896) (lf 1135030259721994336) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10805780631) (lf 3359091) (lf 6125039689778361270292) (lf 10805780631)) (node (lf 103916265447573) (lf 963882476215304220) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085573265) (lf 9372062982216054931510) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913489) (lf 1044959917650018318) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1564823) (lf 1008900883457245228) (lf 8117423158830949711894) (lf 1564823)) (node (lf 4094124085) (lf 8043564137036567134252) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454570648) (lf 981896876469731404) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2056411) (lf 1022408385884373028) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1597573) (lf 1040505) (lf 1044959919260631078) (lf 1597573)) (node (lf 55528894275619) (lf 1144009971790233646) (lf 8117360110635189665818) (lf 55528894275619)) (node (lf 139100906021045) (lf 8265060173910305767468) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057755) (lf 9372081008709192351820) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1155085) (lf 3244321) (lf 6789068428839538032652) (lf 1155085)) (node (lf 12550791339) (lf 119855693824090) (lf 8117360116132747804708) (lf 12550791339)) (node (lf 97926681079912863791333380) (lf 1144009971320127534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 8265123247394833252438) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 12013756563) (lf 3342673) (lf 5903624714399380570126) (lf 12013756563)) (node (lf 3288719377) (lf 819750793317302300) (lf 8117504245614475083838) (lf 3288719377)) (node (lf 121509793849541) (lf 1035926877858742324) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941707) (lf 1144050653250650212) (lf 1941707) (lf 1941707))) (node (node (lf 120409073868947) (lf 3506559) (lf 7231916391796985692180) (lf 120409073868947)) (node (lf 101717107957911) (lf 119852807913500) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 9298122885732774887482) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 1022405086409916438) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1220741) (lf 3227907) (lf 1022421581366280248) (lf 1220741)) (node (lf 30239724216359) (lf 1116992772072472630) (lf 8560280126788628873242) (lf 30239724216359)) (node (lf 69823216705591) (lf 8265123224305089069100) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718556701) (lf 1008919573745631310) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 43433863553039) (lf 3457325) (lf 6936669403027247153164) (lf 43433863553039)) (node (lf 90673421238059478307602444) (lf 1144037459110920199) (lf 8117414160427787976742) (lf 90673421238059478307602444)) (node (lf 7896134315035445444742) (lf 1135002771931398190) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 9150621006130030886998) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 810731505810817156) (lf 3440987) (lf 8117315068041846112270) (lf 810731505810817156)) (node (lf 3959873587) (lf 918833285130780700) (lf 3959873587) (lf 3959873587)) (node (lf 44535523139599) (lf 918834387058524214) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501029) (lf 1022401787203895308) (lf 8389501029) (lf 8389501029))) (node (node (lf 33537319477261) (lf 8926167068) (lf 7969930269934786052116) (lf 33537319477261)) (node (lf 136901614297257) (lf 119853479051292) (lf 136901614297257) (lf 136901614297257)) (node (lf 12618104419007622332438) (lf 9371981919621785370682) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147495) (lf 1022407285701640218) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 598057) (lf 3244301) (lf 1044959920737026108) (lf 598057)) (node (lf 1384489) (lf 112159112429644) (lf 8117360113933724549152) (lf 1384489)) (node (lf 4228358177) (lf 8043591159733843034158) (lf 4228358177) (lf 4228358177)) (node (lf 1843415) (lf 117654455763028) (lf 1843415) (lf 1843415))) (node (node (lf 5435957263) (lf 3178809) (lf 8560009903114404757516) (lf 5435957263)) (node (lf 8707709976289488486564) (lf 1144040758250029158) (lf 8117414165925346115632) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 7896134304032744914996) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 1117012562409193562) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253401) (lf 3539303) (lf 6125012668180596998164) (lf 1253401)) (node (lf 31339638464533) (lf 100063074762780) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434573) (lf 1008906379606097974) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 1022399588314824718) (lf 7449927727) (lf 7449927727))) (node (node (lf 1319063) (lf 138547391594524) (lf 6936768487716607623190) (lf 1319063)) (node (lf 94905178115550791936065562) (lf 1117019159478976540) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103971162662587912732344344) (lf 1035940071327039564) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136904835801273) (lf 1022413883174158368) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7379454317793767374980) (lf 3211543) (lf 1022435876628267088) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 136348368306260) (lf 7969849211738563002400) (lf 12416524453)) (node (lf 401441) (lf 8043699246124900122670) (lf 401441) (lf 401441)) (node (lf 53332555800657) (lf 1135030259721961556) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 14027202705) (lf 3162439) (lf 8117396131735627300876) (lf 14027202705)) (node (lf 97318524477583) (lf 1144052852273938439) (lf 8560280138883256778800) (lf 97318524477583)) (node (lf 13758980291) (lf 9371909858729212428340) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129196200) (lf 9298194964217533874272) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12416393365) (lf 3506547) (lf 7010483405318030360596) (lf 12416393365)) (node (lf 846777897163571348) (lf 1035940071326973980) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1008921229322190992) (lf 918836586081779770) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584161873) (lf 1022407285298987028) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214830105) (lf 1116987274514333740) (lf 6125039693076896153626) (lf 2214830105)) (node (lf 33539064504365) (lf 6862999537914772619308) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 1008918473428697164) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 1022421580024102948) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))))
set_option maxRecDepth 524288 in
private def p38431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51a646888bf92ea22fa99bc4f9266d519e0d68fbaa8cb00fc020934ca74f48048bc81ad21a1274e12189d2a6770a449d351ff85224cea8bbd1ff219e06b48bb546385861cca871c03f007a010487154618b1e180a48bc975122d517ea2e90d5035a4812a2ec1a5037242faa14c5a72851514e1139452a8b700fc01e94599f1e3d3c0dc8fe6a89f0cf41b2518d8d424e4a46dc8db289d438e8c692470372438a4a7c94f12ea2342a2bc28d07f24e9aa2ac7ed0eb62032a29c7b90d561d0c18d828908161afc15c9451929a261445e543d863650f2a27c33b076a0e62a26c8c711d5512e21382e4a6b74d6c3cd5449807e0104a23c343077a0e02a22c2271ff9510e130901ea83f507c03042fb85f60c041f9544180c2507c056543f80d601bc1965439a8722bf2a1ec28905e950ee2f387e0a873209455b543792ea253a432c045130e219406148559306215403054358ade4fc69f88060a7fb01849fe8228a86725344c2898ea8630bf412b542f926221f64c3887ca85b17c403f542b92b62502a04c183281125e64c689790f35504e1039413110150a6a118135284f24cc439c98910e5509640c88311581508e26a85e4a83f503442948cb8c3e507a436c8cb128e21b2a10ce6b0c7637caa0fc6290c4a376aa0ec1050291506e7688e3509623a7a9c7d38f1c0f506c70386231cfd506e30d861d1bc94e3e76b8dfb0c5e39d242ed38f10b923664c288d8a8331ee44bdc98512f61e6a49ac9831269505e44d9415930e2192a09c983113d504618881f9061d503e4ad88eaa7671f2c2dd93b30d91246e48d940d93122172a05c185281303ec03f5407904a2ae2a02c4ed0fc1500e07e807ea80320644188ef8a7ff24842d64aab95522aac03f53fd9152214a9fdc375272d4fe62f2885780c2215c49b53f786ee109a9fac0610ae24fc69f88854a7e724d49f8c98312394fbe0268316915721a44c188aa95a72b44569807ea7db03cc03f53eb830e01fa4a1c7c70b1e180c4a1894911da267c1ee870f10194fa61ee93e70c114f263fa876f27914f9e47788f312894f963fa8767102124ae4c2892aa6c71fc40c5862b26c54f8e47988ee91b7236c4adc97512b54eae38b93ab11d54f869aa898aa74f1fc421893a6a7bf03fc2c193dd80fa0cda488c99712214ed635693b4a7b71ca43d18616a7b312c436453d7835606f48b353d585060f429e9c0a5093614629e8c4eb00fd4f3e2c786009113261c44453cd90ae01822cbc7f90e620a8c152859691c7251c47153a98da21bf2427c84f117525a64b4871691930d2c464493b932e24ea2fbc7f906964ea22f9c7f90696111c1f643338be601ec2fb432f866601d419753cb82b60ec2282c5090a0a00c2366c6ad0d994f26226881088a7114c40853c78d621ad412b4967909e259c38b48c1921e2524460484b9096250a9e2c7f908960fca49ec98d12794f0e28184ff00614f062af85168aff15fc49e53bf88421d3416f53bd8dba1b2a9ddc6b30d6a00c2486c97512194d1e3239346a7731cf42af84f5014a145a9d7c195033200c29bdc74f26f54e7e2c486230c01239e069829f08960c4a464c15b0755213642688c890931fb49d748478fda20344cd884911b2266442388e705220cfc9cf83d912b311b41cc48c5918a26144ac53b785220bd29dac4b10d994ece4ad897512594ec607b8334a75f0a2421d831b273f20349cf82f4a75b1c5c4a093ab92ea25a29d4c44707d54d469a8880ca74f0cfc1ec53a58c024e8e28b893b132e24229d0c93b132e262a463c975118d4e7e463897513394e7612a876b04b14e6e02882550ed64d9a42bc96f10ad4e6624384c0a72f010413a8211046d4e561d183c6a72703ec10440b3807a0b44059539190e64e3e4c4889c822b045c08a87a8a71b0d141f5538b86860eaa9c4c5c10f514e1e9c3925104e649829c3c26f04e249b29c2c1210c26166a945c4cf09b24a2a9c1c03f02fe01fa9c0c21104694dfe029848d09fa12fa9bec27704ea0b7a9bdc7f905321cca920c76909fa1cca000c00f0002169c24e42d984c609a492040b7807a0b6429580b6a6f3014413c807e8277044c0bf813a8b9317243d4537780a6139403f52938f021e14949537585a20cda9b9c6b10fea1ea29b8c2d526d14dbe1c183c6a6db0dd41e3536ba6d202d43a782dea6d300f405948a9931222a29b3c27500a2084412c5365801e001c00080610966214447fc98711fd1c1e3f588e511da213c425898b1286180c302878b0e0e1ffa9b1c3df0f32181a9b0c227082e242a9afc4ef00fd4d7638187ff1316213c472897707b21c4c3cd47038e061c243cd83d926b725ec4c288e8a67b04440a0490b8c7a126c3db80a50d561b044a68849117a242c99e87150a314d6603985f4a6af065c0cd8030a6ab265c4725353849a0c5a0f3c1e7076115fe42389988af315e403b857ea67b1d2499e5351a6820f7299cc6ab0f721d0c99c534f826216b29a6c34507054d2e440898310d14d263f993478e9620229a2c4e90fc14d0e4128f26a683266499fc98d11cd4cf605282bca6770cf41ec5339844e1b021e5c865130e24621e4c3cb00f20f2299bc7ef0b1218943004995932e265299ac411014a073a2cbc6170b2e166401853338d621dac12986d8a66313d42588542a65f01cc37cc079066d1bde37b807d0df1) (ReplayFast.packedGroup 6 0x1ffc4938992a9cb03cc18954e3890e12faa70c7410ba21edc2c3862f093616ac28a94df921a2492a6ec92f12d5536e3d5858f0baa5322a6cc6472955535e3b384e309e21b4a064c2a101920c4aa6ac27b04a9534e10c8254a9a310643ff54cf893a23c403054cd8baa16eaa65c4e309ca1f82a64c49b2811531e3f194c589e21f92a61c55b0a85530614386faa97f0a0c1e354bd86260c5414e8258a97716ec495893ea97305fc09f54b7853e0faaa5ac115027d4f3e3a093cea813188ca04896ca967266449e896ca7434e843ff54b18e8e1ffaa57c14b295b21f442254ab8e96200aa54c61d09ee25caa2ec61d28b9529e3248802a93f1d2c3228802930f15744c3548b922e2502a3cc74b100951862c7862928bb13dc3005441850a1beaa18c589283b13e430054098b564fa6491893ea7b313dc30253cf89361af29d9c73f0ffd4e9614883e0a73f0a1437f4915922a24ac2dd5395851225929c2c48709854dd641d884492db13dc4b6536d8096527a9b5c03528814d8e3f893e8a6bb1fbc9d248478882211a11bc27f046d4cc63f5935ca3ff0caca4549978d5a4eca4c6c4f726c5250e3f889428e0b00f49b547038e0a1c0a4c4c7cb27b121263b1884892171d2448549878eba4cc2229c7f508a526160de947885f71fe417d4983837651724c0c7f123fd25fe023941c92fb0144a184977850650224bac7ed28c125ce3f793ce92df05e49ca496d8fde4e7a000c4d5000125a62e0938492ab09fc9b6494981ee4dd21eec7f107b91af635586bc826700dc09946c98d5a1b22115c039045508b601c822c845300e4114449f8076127a24ec03b0939128601d84a0815700d405540a7806a029a054c035015102b601a80ac8297011c0a54149808e05220a6c0470299051e0238146826f00dc09b40c1808a0302062c0450189030e02280c2818f011406342478092091a124c049049109160248244827300dc09c44a38076128a125c049049504d601b8134896b012c25a44b7809612da259c04b096512e602584b88d971ab43654891931a2242451c997114521664cb88589207265c4aa484192de210247dc96f11f522de4b788b6915b25bc456486192de2182435c96f10d523e64b78902907f260c41f48f3930623e245ac983116922064c1888090eb260c43a48dd91e6237246ac8f311a9230e47988c2913323cc44c492f929224ba493c949124d243e4a4890e912f252444b496592ea25a24a6c97512e5083e4c2820e919f26144674923930a248a47ec985129923c647888fc92c723c44b2493991e224e248fc8f1123d241e4788906928f251c4b148b9928e22e2457c947115d20f64c4883c91ef262447b483b930e20ea458c98711611e6e4c0879a92d725fc3cd48a592fa1e6a451c9770f351c5e4b6871690b725ac38b420f914a083a42cc8a3041d018642d806090a72164030485190a60182422c85100c1005e42280169083210400b48439086005a41fc83f002d20f641e8016a94b126c3a087b70a32027c172821d0d814d4622087630fda062c148935091df23bc47989a110194ef63a986ad27790f663f883d887c31fc41f043db8fe20f6a1efc7f107bd1ffe3f587fe901b1fb440646058fde1812304c7ef0c1118063f786008c071fbc30146078fde181a35fc6ab0d7d1b0635586c0a6c31d249b0539b84ea4e6a9cec051273902ce07b80b2a733014c9cc53bf85324efa473c77111cd4d1e3f99346a71b1fe49c6538184ea4e0209dc03f027502de07c80b6a94702449b8425580a2095212bc05104ad0966028825884bb014412e44c380a6130a263c053098d130602984c0897f014c25f44c580a61312408c7f51021096e028825a846b010411a43f38ff20fca30bc7f70c2d4d263229348900f1fcc40340b9807a02e205ac03d0169086e35a821a89271acc2494141807e050209ec03f0279035602680d48db31ac436c533d807e4cf20aec04f02b902ee01e80ba827f00fc09f4143807e050a36bc6b10dad1b5635886d48da71ac43694233808208ca11dc0410475528602082368473010411c44a580861292254c0430951129e02184a68957010c25543eb8ff20faa1f6c7f907d90fbe3fc83ee87e31fe41f848098fe62022402c7f31009200e3f98802a7b71fdc9ed53c780a24f1a41dc83b002d527e2669434a93b0184099887310a52feea4e8321064a2feaa4eccbf0636315aa4dc4c30d66123c3d451c9a15e454c0d691c8a9331ea4091948ea92f3f9c3489064a92b1cac15282a329271ea4a48c5930b2a00c2a47c72b291d50a60b6803b2851523e394809d2775523695792c90722477a931d48d24c611ec929548d88fa11fc964548b852a03cc07c831126ce0b82a44c04d00a20c42a43c743044e0ae2a42c34b088e4f2aa41c6b50e5608dc170518187824602a40c47d08fe43ac0d39214a8ff50b4353547da21e46e40dc9280a8f70614104542d8bde50b2a37d46f170a37943138dfaa8f306940dc90c8a8ef1f843f19475830e0f1a8c0c3bf00fd447e8c1911f0a8246028d9d0d722fe071c9405123a24646d42a091b2a26f49ec89b854124f951ce0ec86a6a8e3013c02883b0a25b44b484681ad223d51bea37863d0c5639d2a37cbab0c462f12a36c3c102a60eaa472c6ad0ebe1f3412186ca909f213c47248c5918a0bd2a35c3b30fc5)) (q (ReplayFast.packedGroup 6 0x5364591823b0e762cca11dcb3329b22c8c11d8643165613dc59385890c3218044a0890d0a2a157c59288230cc22ce2590c93b0c012546a1b8940921f243c4a84b1d895613ac9a2423b964e536459196791006201c38c87350e9a0fd45818b2f1666126c11d841f16420cbc1928b1d163e515c19f843111d623a4a1b88d90d7a1b6c36e8b310daa1f843f1823d0bce0ecc59487cf07312c765938b23165e126c1de94c709564ab4979423b964e2c8c597849b16662c0cb3c8b1d044e1b044a88953124e235411d85cf0bce2ca42c385ab255b188c59586572ced08ee3f0823b255713ac255436b8676228a11dc7e10fca0ecc143836b04764ab42d192aaacf32cbc3db8b26acef208c59c5675922e150ab39c3b30b9e1f92b38c3430f5159be14683d8acdb0a34581566b84220952b34c345269a0df40bf813caa670ef49c554d38ff254ca9a1d3431df51bd637a94d30db1599e08a9654accb0bcc122559786be08a208ec4c3097e4dfcacb411b823a046c3d4566389fa1dc4b145661ac9e2112b2fc5a7020a04dab2ec7190e4a14d229dc6d90df514ce29d871f0a65596e29785210e6559661a882a307e1595e2658483026a589c24e565582fa04f2b29c6c7048d59460bc8279074a0f32b27c87d028d593601a80e51089592e39087310a6d59260dc80acac8f041c0d28134827323dc439805f00ba04d409c80132c8b08942505643920e221ab20c5a709061272b1fc12506be169c1c08cec9a7310ec21984371a7123c624e88f110c558f627784ed00fa01ecb1dc7e1079d58e607f8582ac6f14a42c1563581f21602abbc0792aed58ce0a38011048958c60c18208ac5f0cd4141962d850a1fa2b15c7190e4a14dab14c74f2a75589e478887aac4b1b7475f562380fa01d42c046ff8fbe1bfa432c08b10c9588607d833500f20822b0fc0f528f558762688854ac3701f419a561986860ea2b0bc76b04a61b52b0ac74d1011147628e852b0e65584e1358039008e05949e6561182da04142dc814aac1f047c04883e70345583608f87a8ac17041409a5609842a5282b03c1332c0b002c0535603822604f21cfc39f0f51580608381ad026957fe2a595fd8b9612faafdc091016957e609a88712bef21f44bf55f58722082c12455f3890e129aaf8c083018602a4a068866abdf04ccacc8148818b020c06255eda4ca11ec92a55eb8216064c0a48881111557a62e184beabcf1e941d655e58fda20344ce899b12ca248c3c485b0abc7024c07c80b4abc309f4a5055df84fe08d2aeec33b076a0d92aedc1632b9a042c434888102914f4602193d0abb3034c22c55d78b1e161c73a55d59822104c6d955d38fde1fb477655d181ba036c92d55cf82fe0ddc1e855cd8116030aae5c0e901be44d2978c4d909a64bc2ae4c037007600e48c755c789b24212ae2c17f0705570e83c901b0d8e4222ae0c5a302691bc642989470de156fe2c785871ced56f6ade8d2d0f763a6aadec7ad0f5e33daa74c7b529d10bde14882f6a70b137c9c255bb841608a2adcc2cd046956de7cd8361201556d61fb840b081a2c22ad9c30101e20cb2ad8c41307fa103c5ff55af808600f429a55ad895a16faad5c899125156a64128be8aaa71fe4aa955a78302050aad2c29907dd3ade75b93611875568e74b8e191a563c6c9b08c5883a702940e95575869655d2ad0c35307e1567e2e881310b0e16b2acec0f50175566e099959990e621faacbc7690e6556563b1880cab27233c1b35591883e0d14402872107e1563e3dd958d876a0cecac5c13106cd56262ae8decab0f20c4769558584da4f32ac1c825106e3cc2ac0c8251dd555fe3b087c7101952c620d87b32961555e1a584492aae5562abec8251b8954de3a09536aaf70cf41fb83daaaf30fec2088c12aaef01cc19a5575888a0a7c1f9557389ee1462ab8c1310b6155be3b18cb2aadb24ec447556b9a1e3bcc1138c46aad3209473d556797d220945e65565a92a0faaab1c74d08422012ab0c25307615576aae8f32aa6b2064a9a555f877a5512aaec819104a3c12aadcd870aba35faaacc4491021555e39383f2aaab1d34402555386961ea2aa8c68b0a2953c62e794f0aa9f01cc09e554d82622fa2aa5c2270f721afaaa4c71507c1551e3c9880caa8b0d0c1bf5543aa222012229c76f08a555061a68256aa7f0ef43f2553d852a0c4aa9dc2950e6554e62c48602aa6f126c360553590623c1aa99c345292a4e32a98c4f90eca151aa97c3e70f5154b64188bcc8e0f10240c58706aa571c443005529811e00c2a93c18b128553463da94d0a7431d149d0552584860bd2a91c34507d95486a90882910263c1aa90cf31102e3c0a9cac7652729547e42a8868aa3b01f403c85fcaa374f9c30255198b1e16247315517867e0f6a383c70707b5545607a8534aa27544c69484011b85544e20c840919a5544638c8810aa1f543c5e64c57aa22106420b8c56aa2334a420d8c04aa1f2f9c4148be4aa1b01dc252550b83060f3aa84c0730b050b5e16b8732a99b161ca66550780e617f2a82c33d07bd540e1fc9501851a0f72a7fc7710e654fc61a287a88adb4fc42b654fd85324e32a7dc09326d153e611782dea9ef225c0e754f58f7625eaa79c7e10da6173c25685baa9e31b6c3f054ef804e0d52a76c131039953ae10a8232a9d304c420c85b129cf) (q (ReplayFast.packedGroup 6 0x1cac3a68de923fe4d4421a8fe708fa40fa9a8c18700fe0a0caf251ff86561ac435a87e10fca0a1c8c08257086a38048098bcb165a090c5ad4e798486404a700c4352d7937a6b5d947b0fc90cae035806d041237a2194c9892d6e108c3d286b10e9a39e4194832b28821f84a3b94711c0251ec6f44e798e461cac1709397061d3806358832b230251043f14de9939610d4a2d498988461cac35886b50e9a26247008de92d8e528417094411cf1380670089890e9a200c40584210e461ca435886b3007a47fc22c935103f219d4261855901f214a405a8021230147fe70089890e9a200c391872923fe034c2ac93c181f258da8ffc6b10d6619d42614e0193121d34401880b08461c8c3d1872b0f4a1ac435984c11bd2380433d81f703e21734ad38649024647fc01e82d1015e52249dd51ff9c021d3440186b113121acc32484a71bd2114439187290a6a47fc2c04e019bd21ac44c486b309821d3440184230c8a38049e096c78e561d34b6383292bcb09fc17053c18e461cac35886b529420b844be853b1cf31f8ca3b96cd10462aca700cde91312108c391872b007a0b44a448e01016a023c1888e792d5601e43f183c128ed39e64c4807f26f25b1a700c7230e561ac403a80ed0df60c443f183a128ed37a6358898926a237a4a6087e09bd3108440581f103f207dc22c89892d6e1d34401842307ea1e8c3d286b12782050c2fa8e79024619ac32485291bd23804a474de9955a272c5078de9152d4d46210880b03ee11643d286b10d6a5b1c9a853c18f4a1ac435a8079030e4d4612b83ac9cf307c40fb89892d6e1d34401842307ea1ca43d187a50d621acc0a181230bea19ac32484a70a6a56bc05793bb1c032abc4e68a11153237a63e29350931310bcb5b874d10061864405842307ea1e8c3d287f300d201c403b807b00fa531ca659405041225bc1e389890fc217ac0a193c10cf611440fc81f10c8a0cd4a4c8e01013e1f143ad880d133a2664486933f1cf237a42588feb08fe40ba9e0c7230e524f024c4c07b084601f4a6383c712de5014a6580772d6e1d3440187230e521e8c36d87df0b9a26249e0c1f90ab1262621186b5294210bc30c880b07ea1cac354874d0cf61144322833505c2027c70087c50eb620344ce8999121a256c99f8e79131237a66f48ea91d5a1d0427a93c09cf3338c4c08c8c9c031ac47788d0d179638f47558efb1962380473c87610f8e1cdc14884f50262161c24d95e4a80b13bca0256cd8d6a0e841df94a12d9a0cac8c0882315615b36391872b05c20c4401e80ed23015b2e13f94a0ad9311fc7c256c78fca1f8c03a828528f65b0ab62cfe11fb60d7c7be56c3ad7e5b067f0847b1fbd5afe23e847f20415af6b5d8fe708fe40ac1688f4f034e06e47e5813b1f1d5aeeb549630ad73078c7ef56b788425a9e4118daea8371084391941b1b6a20443588dad0d6a1acc22a84570cf219dc699825d18ea36142638d99048612c480b541bad3a108c1fa87230d521ac4a0d8bcb17922d145e987b910225adcb538bbcad6f2f243588bcb0d66527c334866d16f62c745d884c7171e2e8424d96b5896241b2b53c42f067a1fc422a84570cee2d6c5968bb10f9a26042c7935aa8375a743a696a703161c8c35886b50d66200ca0d96b51022115422b86710cf219dc6ab825d19563b442638243202d5ad6a0d86b10d663be476c866b0cde19142638e09163a3a0424d906ca8371ac4a0d8f011db219ac3378eb309623912a0dc6b10ce219e433b941aad4f5a7421187230d621ad435996a71022115422b81f103ca19e433b825d1f76131c7e08fcf08fa3f14b5a818700f601e437d87e0ad6b1ac41e396b305063f647e186c70f023beab59c287078d5a9e3a696a710055ac67ec908b037a07047cd8f5b2d5f044cb56c09127755aae358807b00f21beab54c07501f603d4a4156a788463454b4e83f50f4a1864b5596a71f765aa4abd842f08625ab46b280ef28da0822b53cd15067a5a9ab55c4231a2a0cf41fa96ab2d4f5a9c235957aad4f3be468a87b911d2233cb53847d06cd5aae30c84231a2a5a741fa96ab03ae0754b5696a92af55ab639187a5086210cc6b28cb928da4e4ca9e56ab8c32108c68a83f52d5255ec2328fe102765a9c7be56a991da225c0e696a782623a02b52c94527c60f6ab4ed69d1e055a8e27c8604ad4319c476a569d9dea1ac477e86dd0dee5a74b4fc8231e155a763588efd0d6619e433b8e41098e3abc258907cad3713bcb4cc0ff0b014ea627293a890af215c2ef56978e321c841895695899e120c2d384b70bc223e449b53a984f64ea2b49c89d10e604cab48c27904b15a3e36887e0ad1b0844119568b81ee4da2b43d68705de5a2617992aead0f5a1c17581ef22815a1e0f7913cad0b0d4415183eaad0705f409f54d58db253543694c7b8ace158c63d568181ee03fc29a551581fa5452b3fc0fb28f551860f883f0966f107c4024b33966e2cca9d0d4610c524e82309c6ad1311165e3d3860b0c26165c1f9567da4b649f42309268966f20e44178b36a4831ac4920567b84ae0ea259bcb2d04762cdab3cc349022a0e0ab3bc93b12d9513e19282b8a68b0ee4a274b358242166a597c34b07d508ee11d8b32964f259c45d48a592ca229211dc23b106a2cd211dd4d916462c9c11d849b165d4ab62f387e48477) (ReplayFast.packedGroup 6 0xa0c170830f016a0244047970d2e1e06942358f8eae1f11ac7e5570d97be08ec80f90392e170bb47bb5701a1123e5c7e981a517bd5bf603d807d07a15b9e840878320695aa603596a8aba73e3c2d390609dbf05f40a14db9aba61aa43588db91e22346c76f8f1f067a062c3dd8589086a1f149ad83daadc71ac47498e8f9d0e1b7474756d59bc6377c36f8ddcad7f0524a1785de93132624b5ec12b0e9a1a5c401498993123f8421196bd2d7e0b447a581a703723f147c496c182260502b5ec6b12d7a1bdca638946ad7b412c3f18bdf97be20d4b7156bb8dba349a778c1a71a15262677889890256108421186b50d661d343ec880329b21f8c32184a92d76050c0a080790226528423e8fdb1fd23eec35c8db917ae062c76f56bb8d6612a43ec96c308fa0b2c7ed8fe92d8a1ae468d4ef1931211f47fa4d0b81c20214053885d90ba081a4c4c98902561ac43a688031a161bf414296c29a171a4c3f24989a98e13ac278807b08465b540a1847d1fde3df4b6287db065233ca095c4230d621d3409587d12dce5af44c48d0b1de23f847fa96bb0dfa13c43ed8feead775af43a6842302565b9c4c48d0b1de23fd414296c09de31f4435886b52d765aa4104807b00f205dc0be94a10dfa5b34b63904b076e332a685c9892d7a5b9c09584230e9a1b6c6858fe12d765aa4a3d96e89a171ac477886df0772342a778c3b91a192626b5e96e702561f4421186b10e9a2624b758ff51de25af43a68423131204ac3e896eb1fea5b9cb8056eb8d620a1c37e807b07a15af6b73812b08461d34b7e970b2dd65c04b5e57078d6a5b2ab5ec6b1155a1f441e4881f08d63c0422a96bcadd704acb7396fd2e165c1c21186b12dd6569cb808d0d07723d2c0dc8f88ae171ac45e586df17915c2682487dd210d5bf6b8396fd2dce04ac211874d1eb65c24b7887d10506573c1e88f9b00f6061c0dc9089292e41d42d38ba0ae131cac35a82e12d963802b83d6fd2dce04ac168970508fe40e2b82c6b12e075c04778cef10dd23beab80c6df0dca3bcab7fd35511995bf609587d12df71ac437b56f9804a02d2b7bc6b91fd15bd60b18148ade723ec44156f188fa412a730c04b008e3ec272fc6b11cc21b7c72f56ef8f461ac435985cd2ddb152c26056e9add25bae3eb87d9208d5ba682587db21115b9e41b812aadcb4d044c056e38d622f7436f8bd4adc35b843468687210d5b86840868320fd37a64d78de8adaf0f7c38a8606adab1ad414094a099ab4fa42d64853adbe3fa2194cfe90b4e3fba095ccd50652108c35a874d025601dc03a806b2d52251ca5087e11ab6214ca4b96d72db65b74b6a96df8d2241bab6ec69121095b6e3489004adaf3fd47ed8fe92dab20e435c8bd4a92f1acc25348539ab601acb548077128e08147fa8839104a214a6adc06b00ea03e407f948290a7569c03596a91efa1ad403a94a11fb601dc39187291fda5b647f588531e86520c0d680f11f763d842ac96d30a82394a429cfeb1fda01dc39187290d6603b40588f610ab212942a08fe90d72391a095c74d08460ca4b688cd51ab604ac4a3940509e2214c1028de99fda1a2c7f74853928e108c42949478d625304a2096c290a71c8cb1b881110725aac3d1807d298e532ca0284f1078e25bc2e68453176e2e9cb1785d1128e3fba095cd5b0fc2569c09588531bd201f4a02947708d658dc22a94969bd3356c6f48852ac6f20e4ad44de98fc61f840c38de91072275c4ec807e9bd31cac033806f05064d44b1b894788fe1a4481848538fc21f8c39186b11fea20e44128bdd17d237a440896d500fa09e4b6c96d71fb904ae3f087e30e561ac41028ff51efa20e441280371bd23f7c23482711fce5b5403e806700de09e49a88fdd2c6e01247f684db01d65b647f586c71a3e1bbc095894710a55b6635886b30b86130ab6acff50fc61f840c3872b0d621ad4a5094771fb60b841d0803d1fba5b5403f805315ae5b5e3638feaadab1ac4a6584e91fd63fa436386b91e1d37a67fa87e30fc2061c16582831fb60cd4a3b845315d63c6c57786b900fe13a47f44d5bad7637a24d7c68f0d2241fa46dc7cd086e239412188da935b503405349ab935a26bc03f49a9935226ac03f4cd5865233546ad55838a46139c2524d5b90722f9266ac3290842108c1028cd51a6b20e4ac14cd58e462044b698d5b19aa11540f283c91a6a0ed47f04d5b8d621ad422a845703ca19c40fb83c904ba3eec7cf8fe11fba062c1c88d5aada71c8c0f88810ada31d3440156cf87223e7ab57c03f2d5d5b363d286b10d6a0eac1d6845104ad5b1e8058f9b06be412ab5dc06b00da08225efc6b117ae2f9436e8bdead6f05fc0a156b18d622e9c5d286dd17452d1e3588b4b16921b745a3569d89ce03e42928582abcb1ac47458e970dba3a42a0dc6b100d2019c37d4329ad3a0ca4a0d51ffa3fe3d640dc8f98a3ff06f40e08f3a9c03412c23c903894773fec35c904094232f2c36e8bcc93135aec0c1806b04110cae84581ab2d610ca6211874d2d6e2624195832905a210d4815847b08fe40fcb5d8fe6908f42143c2903886535adc4c4874d08460ca470094c686532624b5b84230f4a1ac43a683292bca47fc5579471142228ec3e2875b0486211aaf2c32b0d6201d4a4194410fc638061958e0128b7208c5e651ff86525adc4c4832b0846)))) (q (q (ReplayFast.packedGroup 6 0x8403f5767822a04f2bb2c36f0f513776a068ddcaec701cc03a839b06da0f1a244c48909495d864bc89570d9957a6276854b2bd15d7e00580a8aebb14b4252575b8096120ca67575986de5282babc2870df915de2bb942caeab1da436a575386ee52e2b23c1692c8d02561bb813a8127024c04a8732aea313b40bd85c50be95d3e27584a6ad1b09d4b46574d8a82030aba5c2ed01815c4601b9710ae9300dc0b684d92e2112d624186c709695d1e0769368ae8b00f407a807e8a9315242a98732ae870fdc2198980ac2b108cb0a5421891612a29c7d743271e508431886351bb15d0e465938ea8df51bcba197450c7e18ec5bc5745ae862e7c3208dd8ae8718b4312862916e95d0608381b10b52595a47ac4c900ee23d4b20850b01695cfe2dc8148857f041c1af8132856f0adc38482beae7b22e4124573b820e06c40b685a32e7304d4a1385deae6f060409e57358aae12fa9acc07726b108b6130820b04595666acc8134a723081c9c88134ae67137c2ab94e2a6bf03fc9af5731807613549e6572f811603024c1c983212a06a485040018e9a0004402570dae1a06fc0d48f3eae5b16e47dc572b88ce117c812537da6fa25f41d58258ae535ca48128479207559260709648ae5311bc2399020ae4f025c9dd5725893641d2508ca1117915c8e7e9868d1fa15ab667696acae371cacb8d5721877a5c1ab8fc68d208d0d761ae8ffb20760d847c4571d81b63dc2b8dc2e52bc20b8ab8cc5a72d615c5e7be816d1fdd3a0e3728e82adc70584708c105028d383e3d281e103b60ec268dc6b11a365b8c24d8e150dba384268dc6e90dbe383c24d8e8c9a2f1ac468b8d1b0dca3462a21cf4f20ea134c84253a3a746510c805571586c256eab89c17102d23e5ab88d3cd10ee04d2b86cfc7034e3d32b80c041007a0b92b28c72b0f4a1ad417182df2d5e5942b6cc0e12da7021405355e18d6a5782b64c1810bf95af607580dd1ee15aee27484a6aca30dfca5056258d623b14b128eb8ac0f05d4088813cac0b05f410455c983c60c5a690d6bb1a410d761ae8f8d06b63dfa1aec35d06be3ff2118c0790462050aae2c52901694ff61e495c5079d4e8e13682671fed3de601d803920013d3e26d84d720dd3cde10593fc9de31b1c8294e879d0e06ec0d48f7a9d0f3e340d28fc69cdf03840748f549bbf2154428885f1bbb21ccb034db996fe1b7c5be4d938a5a12a26c8ce5f1cc9342e01b803b1f2122464488f4d03723e32448c1bb112133b6010806301692a1e5ef8fd894f30de4b8349c1a10a1a3484449ad809201147b24989811e0352448c1bf1e752106420903904c6407a420c27104ce40323adc4e32db104ae7cb868d1f290006000812b0e9a125e3498802890b3fa40d28fcc82733fb40d28fd08213391c6e9849b1c4d0006b5e8423131204ac33e84210e9a0a9c40194d90c865adc6dc87d10fc200040848f9702e204e47bd84851de23cea242c2d12d9104e623581f11f1d049e7c985b91ef1042609c81690212049c0dc81a51eae57ec7e94127854e049c7e9847f20660b446858f56824f57ec7ab80e1040e11ac44e9067281a07b405380831ee504260b486b309525c1c1538127021240047a285a72846038449981b9281a5814a144363834a0d6608394288213049c1538108824f1acc25482d1024d04e635880772981049e0b481272bf60d642d39423126621ccb238138821305a436d86b3095204242d38f5101c206e423590611de23f340f68f6d040e020c4d6889c821318640b497072d6e1acc25495c9090a2e8c5b289c116822dd45cf8363044a1d040848f510d7a11ac4a593551de255ea084c4f702d21354a119429126e041c08493cd0c0e038407493a2890b06e40d28f3f08d607c47a7435988fe40b209cc47f1f85049e03b894680031f843e897072d6e1acc25495c90d623f6c7f78fe91efa13542d3816d0bca24cc49b88f706b204e40008a791b26377c7378cef092e062c112821f024e21047dd93cd0142035c242413989aa05b42d385e5126e24cca1489c3137e270409c8103020e4eec9e68fbb0122025c7a180d91ec1000635984a91fd213543e896b71efa05b42d385e5126623dc439940d126e5c1c7ed82872b920fd40008fbb035a041c7a1813705a208947ef84691fce25bc7cf8047279a035c06e80b5011e3d82000cfdb0d6612a47f4816d0b4e135430c96d30002379c67b8a87044a33b2000c1890d6612a47f48fdb0db60a9c3ad89571122073c6c8850f01ca00040554d919fda50144a3475b8eb61f140b684d50d961b2402482612c8233b69e680d701461216afd8f4286b31acc2548fe91e6e186435486b117463a0c6ee8e6d19da364425084f703160d8c1ac84850c0e3eec49f96d312f61f147454db98846262409596b70d66536425496bd2e0e5bac6dc8fdb1fde3fd47f48f7d0d721f5c2d38e869b73108c4c4970f2dd60f243a6812b2d6e1acca6c84a91006190cb83867d08420fd4b288db92e022f7c8448fb920ea04142d39429106a2e9ab80c1b92e0257ec7ab970d1eb55c060d281b92e025c347ec570f80ea01cc1e8570d8d6612a43eb96e308fe169c7a882d1205936e635984a91f2e3e6c7bf8f910fae2f7c35c96e308d636e422a8f8eaca3108c4c496eb07921d3409596b729b25c1c391872b02f259441d183d100ea) (q (ReplayFast.packedGroup 6 0x4b7cba280f526d202d429497a9030a060c153850b25b64b5c96e92c925e20d7cb2f8877115a23ec114801509395ed60118119242e06940d6925321da05dcba2579b80ee132427284ef09e213ac96c92db25ba4b5c0b688f523be0464be4979b242d23d627892dd02da139496c84c902065ed447a57c9806e03340128119242e06b487681db016a450428580df2eb55ede015802d00960124bdb92d9255e056427286d109855ef60a7807eaf6f012c02492d92f8a4ababd5c0e9034a05a408185a70d1a4e421e6c3cd2f335e548ef5759a04a40a43d443cd805a5e6496c975925ae0f3426a84d325ba5d96af492da8bd3061407e976a879b5e6496c919b02c2011c01b80cd2f6e17a403980d7108a21f4bde80250046006c015902520521f7cbd597a5070e5244bb283cc8bd305840238037019a006c01693772f8e220c2f493ccaf8f061cbdec4e5028a040c01685c32f7a130a2f4c18524a6139407480db25b645042a684bf0bd21602bdbd7b725b95f0692981a52f82047c90b57c38a1e4b6abe0d0252052069490b81210f51147628e857caf6f5e6496c975925ae466c0b08047006e033401594a106ae0d24b2f8877279a5edc1bf57bd8da252340a357b78036035c9bb802b2942139401690252052060c92980e901b64b6c8a097650a9a165425f5799a33600b4bcc92dd2f6e5bce0b0802b2de6040c43897b590fa5cfabccc02b204a40a4a5083492f315df61c381450046006c01580d700fe061c0c292c9291a494c1c6825501b65df2bd5c4f1008e033408181872ed65e9406b85b5295d5e66bcc837eaf43052cb2184b6af330d240128023003600acbda5759805a5d3ab79d6f32cbd23d60b08047019a009427784eb25b64b5cb2688f521d95bce1ab94a0819b4094814811501995a4e9a58146a927169c24196112de612822bbc1852e890f2e307864a819b03341e5834906fd0f2e01580cd259209ac94d825f29410336a49979523be097c01680cd25b215dc1ab83cb2eb2466cba792d72d264b740c387df079d5d662bb8349204a40a408b87a8ad2716e402f805d2cbe169c438887710f623fc47d89390bbe17843e897aa87970334a49802b0795591601293688aef097c01597bd019a4b64a49825f2c8a4b74bca91df04be00ac01690252052528494d8261255e09643618115233615dcbdb5645830e1f7c1e645778906017c2dc84b7120221cc47b96448797097c9708267255e08de12c939d0da5033612f802b046e4b84136929b204a40a408a94a123365a4c12f9493005608dc9708267255e0954136929b2f321f4402f80590046006c016902520520d5cbb285950242485cbac92dd09c617d4bb584bf0cfa15dc29e80cd25b645043bf95cd079615babacc2e92f2a477c02f805d00b25d6426f84e125ae4b6c2d3965f10e221eca0a89390bca1a3492981e32e5e4502bacd79523be017402c825f020600b4bb584bf0a7a03348a095cd10d221d4b2f813702664b5c2d1978d035a4b7c29690ec846f5a4c3e894932f2a477c02f805d04be006c015802d204a40a427287df2f8a045496e92af2336098494d974f25ae169c11b975906ae597c438887b282a24e4be085e0af335a4ca49825f00560f14be197c5255e5e84bcc57c58da20962be1d693078a097c01597bda5c209b4bd1d4a125355a4ea49805d00b2097c081802d204a40a4bd192dd2f7e466ca8583c924a60d5c1a487a90b2a0484bde9217034a5a4c10357c180b200b481290290b6a12fc29e97350f52450409095cd242d5efe812902902295ef634692db09c2152c25f57bb84aa4ababd1d49304be59e60c383cea9270094011801b005600b48129029069e5e8c94d826104da4abc97096790da2524cbd95679af464a6c13692e1069e0094011801b0056409481496792f6b524cbd25679a5b259e496e57ab80be097c24184b3096e1274361855d0dfa13bc96d567982065e548ef838700ba16e40a5887f11ee21cca0697a3253609b4970834f2cf25eac96b84832f6a591602f805d2cbe169cb2257ab80b200b4812902909d6129428581150f52466c09092172f56168c96f852d21da5ee60d69782acf35e8c81290292cf15edeba792d6af6b5adc8cd57b389ca130abd1c34f204a40a4bd187a8af631f5c2f057af8c1e193abd1c3872f2a477c02e825f020600ac08b85950242466c90b814710fe21ccbd192dd29420d5c1de8133066606940d892530d424b7abd6c77f0ae15e8e02e979523be040c0a3887f10e60094bd183572cbe04cc96b81a50362494c96f97a9835a5ea487657ab80ba5e548ef8103028e21fc43980251c22591cb0081b124a643b496f97a981ea5e9e29680b4af4b061c3ef84f10bf15e8e12f97a180565282a01c0230036139ca01579f893a43b4285979d81ea02d2bcdc1a524a55e66130929aaefb5df48a0579781ea4da2bcad0252052046abc9c50b0a1e5e4605a90ecaf1f0964957578d8b4e5e2e25292d6af13121c26f84a4af0f13a42fa578581ca143c0545783810a02a2a09c16328260522bc0c28700fd566647188849c230584acc8e10aeff020c06c80c2aefb0c2496a577b8d22081abbcc0db03f24502bbbc08f01da02d2bbac52501695dce1cd87a8aee30a049bb576f850e0f42bb6c1132e6d5876025961caed7006c011807e842b08541aa57698032) (ReplayFast.packedGroup 6 0x215c2a4925290af00dc0668025005a06940dc81bd2846485c87692df25b65f24bcd85e58d1a215a2a4c3cd0b6a477c023812d25c202dc96e84dd0aee466c01b80cd02060094011801b0292220c44393cd1272035c03f818325921f742f085a70b464b5c96f97a910f10f368ef83cd005a011c09692e1016e4b7426e8577233600dc0668883279a147625f854b2e6a4b6c06f9140879b00b425f853d23be011c09692e1016e4b7426e8577233600dc06681030056051c1c3854b2e6a4b6c8a080df108a5054ae680c7242e0ba412a92af07260b1e0f892d4816f15dc09692e1233600dc0668103005600b41e69253016e4b6427182c725b603a426d851d2f6a477c0238845282a21f40a481470b6a0e1c25f84c30a7a1da436a825505d2031c06991408a3b04b497082c725b6136c1e6925301d202dc96c84e30b9e15dc8cd8037019a00b42e184bf0a7a14748ef8119242e155c8a080452a3e573228ec0e9006e033408190272046011c42293cd2e2221f443b81330f7605240a385870f9e16ec19d94dc86174f344508206858f02dc96c802d2bd102de2bb812d25c2466c01b80cd11ea4b6c27680b723be05ecbb580d72c3a227c2f29750816f00948cd83cd24a623d496d942309da15dc09692e1019a040c011801b00564094814887b01ae0384bbe80db00fe43b40a39141030e221443f92c9117221cc099835706be4a6c05b8233058e15244c482e90a3a0c2c9d4451d89da147243dc3cd24a623d496d80252336508c09692e109a2012c2bb8037019a040c422887d10f5508e0dc81bd21da4b7ca04c0f92b8921ee43d8146a7534abc363824a91eb033409692e10aee466c01b83cd24a603a4b0e889f11ea477c08c9217034a5dea47ac04b025a4b84268919b006e15dc06683cd24a603a4422887d2c3a21a4081802b028e0e1c43d81a5242e07bc0f8914125aa150406382e904aa5a1a43dc3870096033409692e109a215dc8cd8037279a21dc081813306ae0ed4a3a92c88bd3069410345e58cfa0f34929857723365ed410343cd8aee04b4970919b006e03341e692db0bca17a496c487983b2485a2f4c1d903c6485c8a080df01161504b0e886901851796bca91df008e04b497083cd25b6136c0c285cf0aee466c01b80cd0206008c00d90252052138cba2807f21da035c077964d279a21448a0887d111221dca0697cb010606b4b00813301525e140a481930f76161ca044577a3360584bcc43cd89da17a2124c54103ea4502096d19b004621e4096816902da494c2bb92dc825b21e4af1812d233600dc066802300360f3412492dd09e215dc92985e500fe17e406b80ed01f216d48a092db10f625fc8ef81190b8e485c96c808b099a547cba6487b90fa226c103867d0bf917960118577030e498a124c3cd10f2578c096919b019a040c00d802d11ea04d44388877116223ec43d94230a16179496b84d52e62590424e92d9002a13949bb93a90dfa4abc361824704920ba4b4e925301b603a48a092db0a9a2622b4ec17703065232a11d19b025a578c43c802d11ea5be443dc0cd0206035c07c974925b51796081802d11ea04d443d89392bc60334011852d0a4a4b7c96d974909b2037c33f80d701d245042ef93d124a616d40bb91df0b725ccc96c43cd90f2466c01683cd0bca4b7447ac5a70b464b5c96f84eb2eb9179601185e4879b21e401183cd25ba17962bb87df24c50f360968103233604d443d89390fa221e401688f525ae13ac1e685e509b24b6c471c52509490f3647a92d710f2578c096919b019a040c33e83cd2e925a7496d43cd91ea4b5c1e6812d0046035c9e888e303061a3c92948f5a3360f340968103026a21ec49c87d110f2008c81290292846238c08d91df0d1e23d492981832e89238e8cd929b25920e141af8b4090f3466c812902910f205844714879a1da21e407080d924a6584e0f1914090f343b443c812d0206466caf180cd005a5c4426496130a165d6426a978aaeb3466c09690ed10f2584c28595e302060334b8884c9005a4b74bc5802d0996134cbb292d8ac27040c09a887710c24094814961290f3578c096919b006e03340169025205221e496e816d0b4e168c96b92df09d61294285852325b6039426c8851281a584e05480852f95578e02397b723bd21e609683cd2536466c01684f110f24b7c2d484a725ad21e6812902910f2238e08d91de90f313c40668103005605140b095e30fa21f7c964835f026621dc43c88e307760e1cbbe948d24c65f14b0985e925b2133496d55e382c213c401b81032bc6494c070975902660d5c1af92c9030e5dbabacc04709e20334016887110ee21f49e697592f8e4b6426584cd25ae4b6c29184a4aeb31a4c2fe55e38d4206142fe412d879a466c81290292eb204b4af190ed035a5f2aaf1c025004603d405a857725ba169c2d192d70a5a4b7a2bbc4f10aed04b60968037019a040c012802d24a606940dc81bd242e43b496f81192f92477c02388f52f364b74bae92d72bc64b6c26993cd11065bd42da97a524c5578e07c85292bc61c12bcdc5a72f1a14b496b5759a3365e6cbe0411fa42e048408f9758af93035c07495fb0a524b6abcdd19b2f360f3494d902520525f24be5d2172c1b0484b0642e78a461a8c2c142dd85ba1c8417357c9af6a477c0b080cd004a008c0d681b121da))) (q (ReplayFast.packedGroup 6 0x54606f9141023e078c9294135910625fa08fc11f02065bd444288b902a2450409a92db046e15440038075019a009406a82e92ef24b5423192c904f209fc957929b07260b9e1058244846f04d496d804702c6040cb7a8883046e05448a0887f281a001c06694130cfa0b9c96b803b279a132c96c854d2c450b9e33e800700ea01f42a8857b0a161494bc190ec826b011c0b181032dea220c11b887f281a001c03e80cd005a03a4a09868725be092496b975d21da04d425242498076134c9e6415182a208de0d28191af7e466a0a8c0db2bb614f404581032dea220c435887f11ee50340b18047000e01d403e80cd005a57aca09867d02a24b6425f85c325ba1a34b98868325b64b5c96f85230af5054633e808b00ea01f405b92db0af6142c05490ed0a4a14a496b92df0906132c30d849c826f008c00d818109da01fa096c85d01510316271807e816f022cba64009834e021401a80e902c6011c42293cd10a221f444488a1281a051c0a481930322081cb6c80a90b1e515c9f3945c800f5efc0668103004a008c00d919b006e04b49708577016e4b7426e80c50232485c1e6815102ee001c96d80fd280601fc96b84e10b4e4b64025975b2e22142c0d69790800f03140a88177016e4b748cd80070b4e4b5c004804b008a4b648a084df01de5daa004c0252336031408c921702a202dc96e80070b4e4b5c2d192df2f520f3409692e109ba15dc01b80cd005a2144a06800900ee03d4bc690ed026b142cbc14009a33600940628119242e054405b92dd000e169c96b85a325be15dc09692e109ba03341e68037108a50540bb8023003601fcbd384df21da4b64042974d046d001e0a883cd018a046490b812d25c202dc96e84dd0aee466c01b80cd0206009401580072f6a06b40d8807721da4b7cbce81db2f4e142c8a092d7008a4f34428887711ee128c09b4007818a05440bb83cd025a4b8405b92dd09ba15dc8cd80cd02060094011801b2e2204d40258045000e002443b92d92282218447d80ef00fe137c96b97852f3d05461e680c50232485c09692e1016e4b742bb919b24a6054496d82492f564b5a124c119242e069426e80cd02060924b88804b008a4b648a085cb2e6509263468037019a0b9c26f92d904921dfc9b642e78b464b7c3468119242e069426e8037019a00b4bc6979b0a1643b404280a910be218cb0e891f25b215ac29e95fc82a3466c0628119242e494c0d283cd025a4b8405b92dd09ba15dc01b80cd020600b428e90ed010a1524273815110a25c44a0682e72f190546011801b005a012c02292d92282153407984bf02a201fa2a4c3cd018a04b497080b725ba13742bb919b019a040c01692d70b4e5c4402592d909c257fa28ed19b018a046490b9253034a0f3409692e1016e4b7426e8577019a040c011801b01f2147496b85a72e22012c96c84e12f79147607c8878879b03140fa914101b6077c929423783b64502062c12d25c202dc96e84dd0aee466c0668103005a477c02380c5046e4b5c2d39711079a16d42dc92d909731474270854925b50f3626e87d7079908de06291df025a4b8405b92dd09ba15dc8cd81030bc208dc92995f909ba215c2f080470bca12e242bc5e1008e00dc066810309ce4b6c074868d108a4f3443e8877126e052c09985e3076a0d5c3e896fd259117962d192df09ba00dc066802d2f1a5e6c285852321da4b6c070868d2c9a58749e688ff10be247449b80a90ae2178c00786e5096d17860238037019a040c01685b50b724b6426f84bf0a3a14f42a588552e224b6c48e85d12f1a142c2b54237846e12e696c84df005a129a1e6c135284e178211bc0c523be011c09692e1016e4b7426e8577233603340818025005a0f3411b961110fe21f443981350b464b7cbd390ed2c9a4b6c27385232f1908de8cd812d25c215dc05b92dd23be011c06283cd09ba00dc066802b070e179442b90ed046e450443c92db0a82037c25c890700c121e60129774846f477c11b92af0726078496a4237870e04b4256802b046d215e015812d25c20e1c8ef80b725ba15dc8cd885704aa21e407280d925b64504a01830903064b541c692c890f3011c26e8037019a21e242bc387018a477c023812d25c202dc96e84dd0aee466c01b80cd02065234b4e9403078e4b6c1ab80e52939179636186c72f1d0f3626e8037019a040c016807701ae03d4077961d2e2243b48a0885f2f1a020c173c50b015103168ef8047025a4b8405b92dd09ba15dc8cd8037019a040c01583cd25b216e442b92530bca4b5c17380d701ea03bc07e961d108a43b48a092db10d223fc43e8541018a12e40a582e90d8e0e1cbdd45e5816e4b742dc812d25c213742bb919b0b4e120cb79929b0d72128447b89332f610b9e8cd80250bca4b6c273977521da071c17392de8bcb04b497080b725ba15dc8cd804709ba033401285e50b464b7cbd390ed2bee593242bd2e125ba137401281b9037a508c42b90ed25be13cc03b97a6879b477c01283cd00ee138426f92db25ae5e4c43d854981d21524929487b816e4b748cd85a7008e04b497084dd0aee00dc066802b279a214443b88f72cbe128e25183570d725e8a2f2c047006e179443d92528bcb03a42f2487b808e00dc2a48879abee21122a4c0df2c250f368ef8047025a4b8405b92dd09ba15dc8cd83cd0b6a) (q (ReplayFast.packedGroup 6 0x1c4c1f057bb8c465eeabf3c4f90c0d5ab614b96acafcb0a74127821aafc7010401e82dc96330fec1fc8b18afc311cc22e9280afbf1e5c4b257a98c465ea2beec0a50e920aeabedc07900e60cb2becd19d243206b487757d7a36244240dc9274afab1d244b257d385060cb2be8c1c5038e49d2be7c39124955f360bf9602af970a641a2841d07e153f620e94fcaf9313e430457c79e5e5f1678c86df1e495f063748f28af7f468c90fd21f035a43dabdec09f2eb9235e35687cd0486235abd4c7b709365ea4bddc5892f615ede913926b034e43fabdac353069605041e491a6a94b50dc48694a4af6313dc30357ab812602d2bbec6232ef95ea64a886c0af4703dc05d579985060f3abbec7b70e6e1ba42c4849b09ee1af44a8860690bb21741f8547d882210346034857aefa5e640de947c888b111442b579baf36494aba4c44b2e915e7e90081b321a15e6e87681a7242d51f6bcc81b1240146cea3e91b3037a07048515799a2c206ac8bc577da4be468c0d2921eaec35df4bb08c58af2b014c25e8030893b102c24e579384f2095abc8c0f90bc15e3e9c0830f062e09f4bac578d8dba3cb2bc5c285066d5df6192831b19815dee3728f14aef318f43138dfcaeeb0b8cbbb830caedf0dfcb03938aaecb12442cd554daa9a34aabb0c32117f95d7639e82baaeb70f3c1c0575981e20cda366c95b0d995d561a5844707e54f1614f93c4aea313dc38b896527c625044c6574d91d623b445f8897057611fc0e7574b812202e2a7cc29729f134c6698843508623532698cd97087234c2ba4c29f271923163af832111895d1e14e824d043530d65d48de3014a30d2b9fc25104355ce6020806f007e01b49b78384ad5b08bc10d48c584862314b5657359b2a2e9c0c58e70ae67102c18d97318512521ab8dc3b5086e4c02b8ac227051a513a597c299165d5c4699996172de7139425f56d98fda1d8c148844112ca23ac4a083e10f32181a593c31d05122c9c15d56ad8dba2392b37c33d07fe59ba741c6e91d055aa63569760aacb1fe4ab2539182d24e42b4ec4cb2eb505460b28150aca31c6cb2854958ff25252a4dc05329354d7627b935ca827042ca095493899e524a004c10b00115a56045974a8bd3058c2f4569382da5a52383c62d0e0d53263db94c8a9071c6ca4155db867e576ab43c76729a9052e0b3814a857f05ac15f452b8a5214aa05bc0df016d59ae06f974c896b135c25a565f82ce5cfab29c2612e29593601e96acabe30364af85641899e5902b0cc1672cbd565e1339652aa6b09acacb46ff850e1bfa357c82f2a69083e357820e90b31abc42c547581ee51d29cfc4ef273d15262818548ac271a64ba855bb84c256eab08c71b2d51356e38d8d5aac171c6cb8d5601834e5b62affc3bd2c31184e3ae8612a96318fca5855b984fa56e2ae8c0df2ba1572e07595ca92ff05844bf497d84ee25f24b4c48b12d125261418948abfb023cba355f984ea59aaafbc17d2c0557ce26f95f2931303b44c455e989d2525aa71c4df29c54e6e108939aa733137c9cc538180824e02af1c77101a60c5aaedc28d087e0f62ae2c449165d23ee1a488faa68b1ebc9a255c182da5ce2accc455102153764258604a96f4f9c1ef549d8afe2032a46c4f10bf94fae14193eaa8eb09f41668336a8bb09f4119542789de0a1438048d792f2235c1cc542382fe5d9aa01c0f9017523d61fb88f4829716e4085814aa7e301f403d8255005605729d4c04702ce21529b6c07d00ee0cda115c2670d72082c115535f8ee21562970c10702da06c4ae052dd81ee178296cc0790e014abe07e8208a53703e429495fa9cd71a9473551df854e0cda814c181026e04f25e2c0ff066d2e7e1638bbd173e18c45e250278cce15e2735c0fd28f5026e142935e8133026c04c87329c2303f42c1499783025d9a47dc347006123d619e97432dfe0d9a444c7f927e121ee3b78457102114161a383490a0921e627a851490c313842604315ab9a042cb49430d862a1c9c186485d8e422022295c7f70a5602449ed80928a3b14742984857869652da36bc17d027a580c08b86168bcb10041ed45e181224da2163c2c70c36188430f8baa8aef2ef473585558c7e3b5a2a4c0af0536027228ec74f26d214ca25cc4b10dba265a251c1d90c2d1276113929a879b041470842c7858e2f443128ba0858f18b43138e7e84930584b05411fa79a24dc2f140cd8fba0d7c67e4007af324094814800702c204548cd4007800e033496e811f24c601e403a869b041105461dd9599028d047e08f85b5000e01f403c80cd25ba00b4812902904f20a1c08a92af25c258340a892d90dae1b1c2fa921723364b8434d869924a64b6c0d2877f17b9054625f97550985033608f85b5000e01f401685b925b212fc2aa84c3019a09e414386d4826b020c0a840cda592047c2dc92d9005a001c03e85b5097e152c96d84d9019a011c25c8135242e044c8cd8037279a220c0818147071a0b1a09ac11f0b724b64016800700fa16d425f854b25b61364b9a91410a7a12e40238145019a040cae68869110221540a38039253609fc13a948c823f04d408f9253000e01e403a82378d3a08220c8c07900ea08220a8c0d9015104d696d813502c2064209ac1350321005600a822a826b00dc02380cd005a04d40a88249279a4b5c26d974f25c1) (ReplayFast.packedGroup 6 0x3422c5fd8871a0962f61888458aa2f0feca8b58bb852e0952c5cc3fb07ee2d3aaa4d33f127a5522ae4c1e52b915f563b097d4ad7f059cb5f58b78aca150a2f2c18b0bc95526aa48608b16b1aac3a087f10ec60a444b258a38fe6628aa59d4b3101961e6c3c9836b167068473d58b18ee254f2386d3e3134223b4425858f101a1c3430458af8dca184aa8bc18b2a2d62b6620818b162d62ae0c597b18c565ec2c54d865133160d63b08ce4a9ef189cc1a42cfa9ee23b2160c2c1059e1ccac53c84f05756036355849b3019629620b8289063a5f72baec291080a029418e83d9109e5d72c51c7712a7562869aa898086cf04c42008366a7c30f649f087feb13f1c64b15853909ce1602b34c3450706044cb34589d8eaa1d8471f589b809e01340fd55db808600f429c5593ab26263a46cc4052bb50e6612188e911b20e62388c6270e216176c2e8c4cb13304c44519898925b01d406594bc8d9b1b3449655218fa2209ca9058238522608a385c70b101962664668366b12f1fc414697d589ea5f5215ac2ab056a2592493c9270b594e3620f938d0e422cdaa69c41f29a55f7e202828d0e7a5f7aa28c737063a552ca289486af3b0244bce494f844e552c4a78368b12b52442e656ff867a0a3411383df2dfe0da29ffc401080a300a3d6c7c10f5a161c2ea88a327fd4fa62d693e90c01624e3988312b12302f418b58378ec22032c11c76509ea259a365c6db0d954d6e27c983692d7608c1b347118b1204c43d6833d031610044b586070e2a1c449ad83deb11f1c9c1715685888a5a1412b496b867a1eb449f89451096248c46793e30b5a0d9c1ef87d50e2625aac46c93b2a71622e39b8964b11304c45e95803869a600ac43c74d08462012c42cb7b09362f22c41c439086a34cac3bc3710f515496144831b2a4961b641a9876b0d7265445d585d9c123be45e993611a29068640f81a0affb06948d7436b808200fc1c141a1906a3c1c338881f106a3c1c0d0882b06d506860d0986b083e113caa147c3889e4f920d0c81f30f661b4bfe87c330d60684211883530b91f0ec35986d100a1d3438c87ad0fe2566441a8d5f188e3b4c77987c3067e515c2c486ab26b562065fc987f988e0c6c6595873b0e633442078db2abab10541fd8db29897312caea587d833a4f12a95c93d2a555fa61fd87ad0b12062cbf458658fe24cfcc3249438316189c4a1427584ea095ac3dc8351e0d068641a81a0b0f315fca0e41a1834261de40f8f06b0eb10ec63a587387fa0fdc6895871903e20ac786586f810603640554555858e15545cf57ff886a10cc65c558d84ee0cb2625c3fd07f2312a0d0c6712b19067e0d0819f2775586e4158f04ab8b01dcb0d558d905661bc1b5d7ff106a1eb43e88d0f1e0a3b4c6d78bcd077204c420687ef0b12189cae298711abe5634466893b2a560daac38cc4708a61124aab8cb3065e5b040ec831b233a11ac8bc57fd906a343c76997fd179961be41597ff106a3c146d7874b166d5ffebff88350f5a3b4c6af8bcd0b12062c1fd97e98c4e5fa2bffc453106a3b4c5e68cb303160fec31397ff302d61b641a8daeb0d720ac41a8f04b0d3062c9b15867882a103c5a25865b08a25e2bffd3e72a715ed627e8534ab8b108414c95c52f6a0f24c3257fd87f6189c0c585890f5a0cf4bff97fc97f30c941908bf8b0cb469cb6083f0b0c71084597559b820a0584acd57e98fe21f0c218833f2fd26042c30c0992fe5617e0e290b6b0bb380c7698c471b5e2f3431e818b2f7625044a288bf11324f8cc0945bd828a16f2c2dc8c31289571614c95c4a5b3523427892d886d71f0c1b558598c3650c2c2bc7670da554ee3a680012a7512ae27484aab0ab19e467254c98b125322c29c21105c161462808536b09f243428a584d8d5a1d7427c896482b305642ca8122b0970d2c2239755033251c40ca93ba8bbb0a2418d97dc8bb7176c2ee830aafbf5f7c1ef58498316181ac23c7b30fd6161cbf658458e261e5c1ec5843877a1f9a1f7c3f307de0d1421652d1b0324b42c20c6b9093d60fe312863f178d60f60d690dc90f3126c43c583b826228caae9d5d320cd60e662886dd18a560de3b28964b06b062cbf356178db6585ac19c05100a61b62c18c245116f22dc44157e78b125f9ac17c1892ae96066c0c92ea9237246c2b5582da82e081a096c08501c2069c096582b88c211e4940559bab36051ac14c037007616c2bf6c6ad2fd9609e23181ccb04b04540a048439172210aba3c34d2e8d608e49388d2b043157c43c581f8fe20cfca2b87cf26b51dde24d87b70d5613dc311873b286e24344b293cf0eee1452c0ec18b302d606e2289560b033118c92f581788660a441ee581592b6184abfec3b92ff9604e1fd828d2fba0fec052950308ce073ac08c4312a2d243e4879804b01f0fec2198291301160362d5980b924e25aac04c18b2f76601e9f383dc8b2316443d458058c4655cac01c34f0061600638a83dcafff5b5c46645078ee2141c39957fd867a562a9a2c3f726895fee04881a2af77062cbdd56d792764d54b6b57f9804a04f2bfbd5fd06220e8418957f581d2504abf9d60d03455fc68cd97a3214155b6bdd956d03a15fbe98296b7236152dea5b97baafd35fa447486070e2225eabf6c7cb12f55ab61a396acafd71d9c36a57e98fe224fc4a2897b27c6))))) (q (q (q (ReplayFast.packedGroup 6 0x196477384f70d561fbc1448717118617745f254f58f76562a20dc74708361ffaa2ec74d08422022a2ac8191e5d51361d481e90759202e4058f08a76b11ec8e9535b92b63aba951c4f931ce522c2a34f0b837244021f0c58f0e1a55241f089990e1f1c3c4064f098cca3cc2781c58f2f913b567818ed52d3d3bf627084c29dab0f5cb504eaf8f964d6a720c0bd0a8d381627a98b513390e663e683989b631edc45243d787ae4ed26b0c58929e934463e29454996b10d43e3858f07f6062c304870d30013126200818b2a090fb6355988a87af0f5c27c993e87af0f5c33b8eae87af0f5c42583ed1b62163c77e8608979f062c313953890b71ac437e43d7b2663c0cb4f88ed07da36c41eb8d112e8632d4c9788ed07da36c4218944d179d0f5e1eb88ed07da36c4c438c49051a0fe4c9843d787da36c41eb83fb179d0f5e1f68db110b60f5c6b087971e061fc47028f0b0cf23904338875725463b52702c85b07da10d46d84d6187da36c419e8d111e061cf439c8c49310e3c2242dc3ed1b620cfc6b099391e163c0c4768453196a0a441ee98ff1e060fb46d8833f1ac2114c65a875905220cf468887970fe2621c624873d10b6517470294ab0c8a2f3c0c58ed4a8bb13dc27a990ca89b545cb5053d58e821ec431487fea5931aac3a084f510b54a8e27c885a891b1b6436a848d2de53bf60c58bce85eb10f499d8243289a0bd277ac28104690a8e1a882a307e50fb61f693c927690fb69da83ed1dea107cc994ef59cfa344477a955707913bd673e8ef52aae358277ac44f326a312465a831b1dfa0ed419792ca87db32d4ca0993518920c6c73e8efd0be6358477a844f07da4b541a297db27aa5c6c6884ef59cfa17cc6b09659328264d4624831b320a34441e483b52592517495182271de96416c8298eeb28364d46248e7d0816104c68895911e116416ac88e7db2723c2c22799051e1264e478595431cfa64d462499051e1264e47858f03064a2f3c77e841f1a225b049e48131065e467277ecefd276b64e4785535b8eba4ed277ecefd279232d277ec43b1e1619e472086711daa10bc5e786771d5e64d46248f030e7a1fbc144994112824d6c35693e51df96506c7386271cf964f613d83aeb26b64d477a593b8f7604c41b455a182825b04ad059378c821d14a685935b26e1084784873f326a34445e7993b1daa18b4a68898b127664f433b8eaf31ce64fe33c8e40b27b64dc21098eeb27764dc210867131dd64e64118f02b26f2f3cc9a8d110ff239f409899390f4a6094c9b5939b26a34445e78e7d02620a641f896c1326f2f3cc9a8d11053210342fb8d6107920ed48d35935b10e64cec828f08a74b024401848ef8ec610ec40645918fee16423c8c7990f22110447793a4b2630f64c9884311ac164c62298433196964be2298d60892312442459514b25b630c5b884151b9164ae020803f0701627e392989eaeb701bc020803f00da5d6ac94d3e51e49649e0248f36b24b18e45cf44e589ca1302c89c6ab3225608e3f89822b2475f2c0f894fcb24301dc9bf9680a99b1f04a66558d81e20bfcac6591f88aa4f92c8ec0a5121d646e15e80e3057164662ec81a0b22f25b4a6489410fae6456a1b93ceb2271d0c9ca591190363a52c87c6970c2d0aae38a82aab20364045d486411bc5643676a866d1c81642e148935ab213162424d86230b61551e3f6876109ea2594475899d2a8e0f62c83c8ad11c11b360a2823d0d9a16fac82c82f1e05640e36e9326b20318ec31f8b82a86718ec9e794330ffd63fe4178f08b02b60544a058fd8c4a2efac7dc5c50665527640d8f189d1f52744ba4e8d8eae1d646494e859d0a3a4c36f8e8c9d073a0c74746e58dca1b7478e4519844e63e2155c2ab0a3153862ae84f529c155464b68941121a13dc24d87412aa25322c7cc96d12a254dac7ac4e309855e0607d83369b7f13bcbc04dbd8c5663e26d6cdbd1b5a208c6df4dadb1ea19946d658f98e9202949ae534f8f764d3ac7bc62d31cd3356c2c81310b123352c7ac8391b7963ce013802b03453cde1308f36ac67220445a9632b1e3020c06046118f52583430881a2b1df637478488191e15505e16892dc8bd3036c2f494172e5d55ce27b8749014a145c2699572924f03dc19b490fa79e126c48748d3924e234ac76d58b17d163ae41598d0ab171034ac558e981725d2c15283f0a9ff0a7ca7f58e78b1e5072c72c07b0411181649d8604ad47062c31096a2aae718acab958e3906e61eaa0fd41f2c014f6631593d8b1c3196477558df87f60fe458d58cf903e3a94c6758dd906e61c2c6dc7f32ce1177620885dcb083135cc2057d183725f4258cc3fd1631141e3fb8506ad2b0374b4a55378f6e54daa9dc7f32a75612e395984aa79f1edc9e7573f869a5cfaaa5c7432a95635627886feacc30124b30563f876658fac67c8351d2d5fa636f8f1a87330cfc1cc933a9d4b633c752881f31aa5fa4c6cc83517d1635e312863b1bed635641a8eea8af713b42bd566d852259b2c69c13111e9634641a8f329d4b199475258cf8cb23a92389c93f128a25ec9f1871307bd3a9641b81a097733a943138bb8b19b2fbc3138eeeb19716242c38ea6b19301bc020803f00da0f3c1c258c780e615eaa83c0772a0d57be08295eeb18b0a441ec58bfb17e3102c61c3fb07fa2fbac60cc43310e) (q (ReplayFast.packedGroup 6 0x19ac0ad87f928da54cc36586d30532618ca5a97551092056ca998819104a197c5e88d130aaa192c09891b908d607648c348498da6111cc3186cb0cbe20644128e7e8da7111c1a59471290a08f4019984b0d96197caa994952eaa164c0cc85950062093412888251046311c77d8cb30f8a2122365c6770cbe1b2c74086d190723a5a365c447119200cc1a5946d0cbe1b4433b984b02b654cc33587f90d96618ca5a8d2f1dde3c3432582c717de04c410291b9230e11a4b1880fb23451b2e369865f0cee1b2a369c6d30cbe19dc44acf1b10723be2369c895290a111c0ad95332d1a00cc1a5946d0cbe19dcc2594710ff2089ca4a95532eaa164c2ca8199006209341979761296a462c36981312c6d264678688391e652256223815b2a66197c33b8d150fff20e469546cb8d963132369d8891a290a8e9e282a304ad1b4632f8677106220bc78340338cee00cc40c80a1905e2baa019c033088a19dca428447119209e4368806d07a2107c0508afc8da31b4433b8895031201b40358071290a111c464827902b654cc36989df13c626ac4df9863104a26944e789cb044e1d0ca6c97a913711b4e22388c902b654cc33b865f00d658c4a1c899130c61ffc3698a03104a27da4c8ca33104a289a3ffcad1104a2aa2369c03f0082089c87187ff150a2af410286d28fff00fc020882508d629cc369c13122e91b4633b866b154a197c4128a9687af18cc66a4033888e2324a4282790cee00cc1a5806d07a20dac20f80a115ee20ac57e40a1903e20645784033888e0f5cc31803314f620bc5404033888e0f5cc3188950cd6056c464948504f20a64368874f28de2cbc1fa9533031200cc3698aa313462a6c4e48a5901422892369c44707ae618c44a866b1192521413c82990da21d3ca378735165e0fd433b81890da61b6c32f95391282212ca1b89930ffe500456747ff8f6e4f3c3ff8a648da70f5c3fc834b088e2324a428279278e007412b82990da21c642e486d28da301ac01e80410d870cd417043d7a90a111c4648279278e01acbe9889506961fe40ec83d727121f821ebc447003a5214464827904ae1f4436188950b6a1f7c36883d7131e26444f6846b007e010c972919d2d264b8a4f6c46b25d1264601f804324ba496492b969322f12256035844711920d2c0ad93c5112a197cb18498f86360c9450b489580d6006433a889487af0f5c4c7955313e627fca2489ed134a04c433589f50c4e06242c2865f289227b44d2840d0cd627d44fb8205039a223c49d8602931f111c464948502b61c6c394984b270227e40388043007e27fca2489ed134a27cc0988f911efe126c35c89f11f3656bc3ef96ee87af1f4432f86770cd6263c6268c3f103e0f5a4c7c8250d9525763108c2e8d971b2c41b8c5a912b03540fd46cba90a111c0ad95332d1a301c501984b069619ac62188c9076608f4a389553292a559458d85852eaa0fd41028621186e06240cc87bb026252440e6973f2e8e22544498c5317fa256c49188cf0ebe16b4ac585cf0f261b2c3f04957ab261ffa497c377078d225ec0187a88e8b1d9cc1945b38ed6094c246953a8b1b163c4ab895d127a24bcc7386810b75162e0209770843f207c57140a3814a3862050c131326e264c44b81d10142028c0e6898f12462644a1b87b30e8a126ca19953729d216cc13684dd043e162c2c6817126e90d361a687a89a4f62cc571495990562b8a062c053018923763b2833f08621f3c1218eaf12ae257c99f884d11ba4cec4ac93b6997b1cc439095da98ab1a2c98f4be5a62e443c0e291b895c71c5c69a8ae1889a19c477345e5867a17924b9c4052a01113638b8d3517ca2b845718cbd08a635c42268dc10316545c476884b1d8911365718cbd089a25ca571c7171e122b847918dc11c9e35c41748be50e2e0814ab18c55065e0c6c5718e150e962cdc7498d27079204c41da91991dbe4942571cbe50e2e18842ee88bb12762b8a762c71717ca18847624f238e2e2f94310818b07f6605c476884b1d8b54e47494e4f85d22f9438b82050892555c0ec88311e5e558c62a832f06364952570c42f27ca3c8c570903d19792b865708dc1085e25ce9f28f230cee3b1414f876f0e2e2f9431086791c9e1d742588973254608f4c48503d97ca1c5c310875f0cf2393c33b8ec5096225cc17992a29e635c3cb18497389f225cca158eae9e2f5d0c42797329e1320c47974ae38cee19e476298e71c9d2b862198431197a114c6b8480b8ebe0bd238bced50e2e2f92386c7c70e191c5e38b8dc10cb23b9c0c58f0910323cbc40588ed109632d481e480b886a55eca818d27310e315238bc717088e202c7988ae118aa618ca2a4ae195c232f44058f310876196477386631c9e13e43f7865f1d8a55fc4ce99131e2d2b8638b957517ca06540c4844507ea0a7c223880b1e6219647738ae315c220647979863083e315469386631c9e552449f89451246226474985890c4e1eec09885b103a2125404f80a51c2a191c3a5853903de1c949a993c2aa93196477384f90c12163c81ec65f1d891c5e78494550e2e112c5f28d710f921964773938d2ac6349c62a833b082e0f2421c83b5207a3a4ca82c7ef0b121eecc4c47179e1220647978cbd1ae2110c3b187c90cb23b9c38b86471d2652cc70a4717997a3c5ca6c8e150e2e517462a47178e82) (ReplayFast.packedGroup 6 0x3f7c4c8817101d22cdc08f8db50b6e607a9d7d7f7275d50f624b97f7109a1ac435a828704b21c8c395830f062e03c419b93af800239e63578f0c92bf07e418848e581f658c2426c84d1cf1236e24b872b0f4a1ad43598a1f18e228842188c79275e0fca426c6b1092e1ad414382590db610bc22c97f7092e1c6c3588f011972359446d875f11ca090c59b895f1e1a2f4c4268415287a404420e8c4c9cf31ac424b86b5050e0964bfb8f011972359421b8e78afef5cfc3ef86b12f925dc46f457c98d62530403b9630af8b1abc4c857958d625302bbdc6b12ee313bca6048db9a2a3c0465c88db1ac95cfe3588287092e1bf403d83ceae53313477c8d1528a632e2a33d4672e4f06e40d38f7aae4b0a1442d56cd8d6a4fb20bbd631041205dc03c96ccae3740147a2850f20015c3e7a8851120dd5c2e1f8992cadef3d34828850f20a95bce39f9432adcf08d41ba82e2ad433f6c7f0835b1fc5519ea338f7cad3f13c442d559398ba34bc6e483f92b263ff2b4ed03520120abc7ac5693a0423fec1578f4aad0b3fe435c902c8b8f1ac435985c7098559667fb86b9202957963d286b10d6a0eac4be95e6abb75bdc7ed55afaf1a3c82ac9cf21044e3172762c2810b1613c429d4e4f86be401a6adc6b117c61b745ed44979d8a20bc7628e4f0d62125c37b96ab077a530427784eb1ab61ca438d81432b263a7469788c917de3e547c8840d0f0a126c7c68f851c3e252429a55939c9e1ac424b86f7077a5304038871b00022014c258424aacb3fb423f9030aa931e147bc902f1ff240b47c28f492b1605b42d380e50a1e088cb4e5471a0ee41b42878f529ab7125c72786b1298213ac37b83bd29d20a1c3ef96ab1d8a356ca22c82f1e41356e745800118a20cdc1929033205a050c2d38f84892f51147278ec50e3655941df83bd2e4220bc3f08d5b092e3c826adc7e12bd21ca438d9471201641d46ad82a7064a089c81c8cf7066e5a0424d8cdc9ab71f84af490750e521c6cac58b0115fa3a7462e942d0936356caa48e1eab170004a6c8c370936308aa38c6b10dba57946928f2d00025364a388e1326c22f8aab2d4451d8a5536a2a867d0d6620d42aa8f1f29b23a6c25497251c395526b408846aa433e142d3902caa034214818832528e1511676288391c9e1ac4a2286f72e420ef4a7482871d8a3be468a882f132200045398337064a089c7fc54459c9e3b1435894451df23c0436e882f106a264476a8001077a5c845398d15044e402aa22c8391d89393e3d286b1288a1bdc72787e4a9d31ac4a69c07700ea1beaa62c3bb320e56ea272c6b10d661392a22cec5288a1f8ca2a904b292a0cbc232845120d551563589454a92b412c23d9038a90b0c9461b54718d6260e2a2ad4510dd21b7479554518d625142a1cc7e328715146bbd8f1ea88b1f8c0008ec5287320e42aa541fae523f8c7f0846d1fbd500635a82cb27db09f411a503dadce422a762caeb1d8a612c6e24ec59d8a40f4791cf1b0d623c9c38d87e315c61b7cb74904b1e46200c23e89f11fea1a84783503d9d8a1e9481e8e4f89e2251c72783a9875207741d6503d9d8a3c263588ee78fca1bda762cec51e361ac4793903d1dce3c246954ee7a07a3b9c18c83b31d8a3c6c9f68c5900023ccc5f4940120b618e431698e11e0d500678d80011e661cfc1ab833d0f720ecc76286191502255a81ecee706320ecc76283d31e363ca41de8d2b207a4fb619e87b9051a089ca43946906c94d4e80486b920e54b8e394871b0d66139c94ac5370951438e7f48f511f9a03840b4941e9e5325241418f1b0d623c9c37b8ae32b9e1b7c7cd8f231eb6000419b80fb1fea06e45f44ee787a63c6c3588f271dce438c37b8ae30dbe3ca2871cee707a60ef421283d31e5d3ca678d8f292e0e34ac8058227207b3164797c001084d3ca681c87230e560ef41ba900b1e46000462c9761055e5fdc7ad4f2395c620ac7994ee79d8a3c6c3588f271dce3c261de8ae30dbe1bdc82f4ec587f20ff47624ee79e361cac38d97071a560b7c1fb944518b13b1662c80011e653a4e3f284f1288139f6b748ae29ceb0464b934e4f8d621bdc13d8dc09c2b13c437d4dc1a98a1bea6b8d70b203d33564178be8973f13b42c04b2fb0f63b52554c81f1da92a8e4f88c4695371acc7fa87df2e9e0ca254bd83b13c52a06aa68e9694e720e46264a25851251424fac4ef10b527b64f686910d1e4caa4f9c9f315c620b43728f2893e720a441997c493e320dc41c8ae293db4a54345929093bf34b468e86df1a4926e64178e96919334bc5f781311d3915562aa98d11e691556417882b0e2d0a8ec888e9884a30a8ca90825130e10a8e4dc8ed484a320cc7994033888e19dc2aa9485119209e4335803307a20a8c128968507ea197c4ef881f104a39f24efc18931c634b473e8eed17da3a6c0988621040a0734c46888e80671554223867700660d2ca3894d3139326fc33e89c9103e63aa4e4c9c9105e1c5a4e4cf3510461c5a4dfd8ef104a63744dcc8311e690a9615281992ea90946019834b088e51c4464948502b6061c1518199032a09424d2c0fb2fa5268e27693ec9093138403f42a3888e23240bf81870066521413c834b28e2056c1f982a302b20a9412846d3b24a0b1c5cf86331ce91b2e0d08ed484a30944bca98948aab00ccc2584470696))) (q (ReplayFast.packedGroup 6 0x1ad424b825d0482403c0f2847d1fb911be35886b5092e0ba412e82410fd6403c80983e503ae40442378fdc8fd70ba424b86b10fd6090c56e85549dcb0ba424b86b11dca1fac1218add0aaa090439587a507e64f8481083911f4a0774b6153e18f4a1cac1f986b104860904176831b18a65f2c69283b51ed24f460f096c29dcb1ac435a849705d2097480686b10d6a125c174825d048211ec8074adf8d622b7478a8adf05220cfc35a86b30f621cfc9f086191dca4d5c9ed4ee5892e1ac4772862528794ef66d6824318f14cc634790709e5301ec03e83c686331acca6c84a884830c64a4b8319092e090403d807d09d258ea6adcd5b20ed34d669a8fea9de351543588ae32fd23c9a6efcddf09ba136c83f4ddfab8e42226d0c6b32b05356e84286c7203134d67ee86c71fe929ce26b84dd20e126e6800822d202924be0bf892e93231ac435a969089871ac435984c30cce13024afc95f175a2fbc3188bd292bf257c740863f1e19257e31c86331d3924b683686b92005225680385a71efd1fae5228adf0486288235dd47707910c6612084970f4a1e7435886b506324d9cb83837506f209fc11a800104a25f143f085ef0bce257ca4d86bb20ea3e6c2d4869321151aee35887eb0d763bc480847eb9e4e20bc79646bb8fd61aec20a8f328d7720bc35d47eb9ab62fa235dc6b12b5d16961418bc486530ca47be459f86ee5ada2cec5a71f350c6612087290e360c642ce82830b4a2bac57786bb0fd6417c79487e10b3e50b43fd89b92d025ad23f5cf1b15de2bac3588f27092e1ad412c87290f4a1e7438d96590dbe1b1c57187e1285a17bc2f380ff01ee5a04a4d94711c311aee2d28f071e36167412089f10fc2061c9c996370d5308142db45a58b3a0a0c12087290e361ac42d2882f107222544c88f010002201436e833714e62524b408f5b17a6029470445a58f4a1674120954d0fc217bc3ce86b10bce526c0c384970d6a0a0c12c882f0b3e1dfc2d29019200a41dc83786c70d723c522d2c71b0d6203fc34f8ad310065e322cfc2410fc2125c2ce828328ee0c64805905f12920ddc7cd86991eb641d43f085e7092e1ca4354871b0a6a42142878d411c3e38346f38df1166e562c35d859f303e36022cec241092e1c6c2ce87e10792094469a8b37165e55346ba87171b8a3a9474b459d8b4a09043f5976108fe125c2ce8aeb1e3616dc4968f330d361aba496c1870e561c8ca4487a30f4a1e7438d86b1100a200c350963100ea03d4077892d03ae077449794988b3b1c6c3c288390b3a0c94a8088030d3e31323f5c71b20725a1478d889528a220bc3bf87e11e4240c434f88028b4b090400082510fc2169481c9685288a3c6a2d2c18700020944395871b05c209041d9847f0b3a2bbc78d8f330d5e17bc2f3895f1d92161c2d28d2b07865d142dbd5db1fe916960008f330fd63c6c3d884971aea1ac479387cd0d520cec3cd88d531d9167623f882f0f0a1e044c890850d4a3fd218cc241092e1cac3d2871b07ea201418c8383079251dc14182df0b3a0fac1f881d708ea11dc7ef4555832a155218cc31900ce00fc38d83f5100a1cac3d2992d07e2044c2aac199277509462aa867d04a116761fa95b12b250c6624b83f50f4a05fc1e3871b100a1cacc96966907e1090639587a50e3616dc402824106325f34b854319850e5cfc3ef941b29d25aac9e886b12982532c24b85b704820c6482c90510b4216942ce90530e3620143d1872b0f4a5f34b0383f10b9a3eac2dc8ec31b42355476687cd067e10c499843198e3620144af4241ae7e1c6c2db8805050e125cb5583c706ae1ac4a6084ef0992506ca7493d10fbe1ad436d87a526de08d44af82410632240e417841517d10c6682c90510b4e3e32120c21d0e36201424b86b11e663c847968d790e6e1edc3e686bf129623f44818971277a090418c947515361e14a4243198d623cb43a98f210e6e2bfc1538d0b0e521cac38d82e30a6a0c6470f878709365bdc2b490711f223d440b681c51bbd16de14384972d560f1c1ab86b1298213bc264941b29d24f44b9f87df0d6a096436d87290e360fd41bb83750b6e0cdc4a482a7000214d44af96b52a9220bcb8d8e1ead6b3c6c7998e190f6e5bcaaa4c82f1e42387c24d907120de342c7908e1f0ad2126c80a8f9102da649a4afc9b91d3916dea0d94e9050e5aac9e8973f0b6e125c1e3837706ea1ac4a6094cb09de1f7cc00895f290a1e148198a9b13723a2c74e95492a430004a6c80baa90b41fc8378f952062169c4dc948500023a724afd41b29d20a1cb5593d12e7e1ac4a6084ef0fbe3a5c54d895f20fe41bc2d38f9495375484819495fa83653a414396ab27a25cfc3ef85b71d2e342c36d826901d611a423f95d31536257c7cb8f910b421a5c7cc495f892e35d457686b11e4e5cfca6094cb0992506ca7482872d564f442db867d0fbe1f4435a82590e461cacb5a901b0486257c66056b582da169ca1a96b5023d60068028ff9200e40047bf87850b4e3a5abfbc5350c9d50f674882431a992a6e54d8f7ca75f40b4426c47f1fd116de35894c109de1324bfb8abd29d20a1cb55937715824f44783943d092e359477c8f01157e2aec426973f0fbe1f4435a82590e461cac354871b078e4ebc77a8c4d066e0c94188902d205e40348188ff92066078435d8241105e) (q (ReplayFast.packedGroup 6 0x3ebc0ee906086b70a9c16895bb06b641426aec47d1fd2229c236900104161cac3d2804d1aba0a9c00095bb2a6a0d5c1ad8f9120a2025c21381e107e53576026847d1fd2229c19188df08da400402b82650e561e940f090610716116c1dd905106ae0d7c7c8809707e61092191c32308db357481680dd01c611b47b68f5120a20b54afe4d5da80211c4828432387724004add82a7064640b46ae906f01ca3d446b580df1ed935ae047968a9abb1f44a138d4d8fb241d2634c08f01652b767e6976d266129160b4813294875004b669051054e06fc0534957a93641b246dc265072209123e6c31713be0c4a39fc43918d1097635886b505d20bcc12e90148d93036c0738f66892f2064a4e8f1c864f1b7c36e8ae285730134028831684831b2415c843704820ae421788da8483090415c842f092e1c8c39583270f9a0c3a193ce9304831b2415c82410862290a120c001057210bc12087a50d6a4e3411c83270e7e255c4364a438572119436482b9085e090424b87230e5610dc235846918f23f8481089df062e403c0ed8a0587263ea2193c6c9057210dc193473f8e561e9415c842f07e61b24120873f15ba281450185548e7f2b4443646c98e7e3a4c15c842f0e461cac24b873f13be1b2463883171ad609043d28001181e5b345228ffb044e11ac6678fe107022d84afe817d14863d2a522c4650571290e052939329b2350239fc2b9085e090424b87230e561b24638830f08de1f8c77894948d93125c5218a45057210bc39587a51a7215541f942b984821c6c364873f2d8635744018d4d1ade0ae43f28ef5a9d251ea15ccd5d092e0ae46a68d65106e35da6aec497057235e424b82b9105e35d2364c49705721c6c1fa88050d9235e239fc2b9092e1c6c39f8d790002200c5f18d6e9a9b1c6c4018d6f0db6125c15c8d6b0002303c3a1864329b235746a08d4d323a2d826b7c49705721ac46b78d6b04821f8c6bb86df2dd2412c41b847d1aca1a847fa473f892e0ae4120873f0fc620ac6bb473f892e0ae46b587b10e7e290c52282410e521c6c35986db050a20c44158d651aee1f94a168d4d2e9e5a04a198d408d9310545b042b985721b247494ee58e521c6cb4085352ed202ca749c24104a22ce63588e930fc5277e35886b504ee0962436c86d00a2277a1c4c3891fc1277e391872b08964fbc4364957b25628ca436c5550f4a4f1215cc72b0e460ae43649411092e1f3623782410fc6094204bc03f0d6a1acc04b81130061103e39c873f1e350ae615c86b10d6a125c12e840f0f9a11ec815900d03ba0e447d247cd84825b0a207c2412ec24082193cbfd1976090435a823915ba319a15cc7cd05721b246628cbb0e7e1ec435886b5092e097420783f504820a9c20e8b3918ce0cec1da903f2042403c1f282631f8a255c4178fe103c23da406e969510da0c9a4abc1ab034a255a3e6c4970482116481f847b20551b2620784970002277c20f86c908b25d84197902a8d931b2412084970f9a3b9423787e29dcb0904391872b1de91f36000824117c61f8a364cee5081e277c20f800105721c8c39486b10dee3bc41db906b19863c7c6e38c5b1e562b8c3a194570f9a1d4c19288eb2072256c4a683010d921e1c7bb84ad0a82156c2ac8e569deb3c541874ee5881e277c120903f1dca107c24b84590482125c791846f1de93c8e120904b1f5a3c8a77ac0010e461cac35886b51dea1bdca63944120993b9620f849708b2000412087230e561ac46298c51182e633c62d8c590dba412c2378ee528823c569e883109dcb0904a6349df8002090435a823913be3fec15c8ee51e2a40fc81d840ea09b5a4cafe8310a077000422584249f5b1f8ca2a4f159976089c5fe4ee593be00041208d1d180e1ac46928d2b0dba0c94825902117c753a4bc549df8482277c1da83b71a5a1c6c40187e508f611f48158fe715bf06148c649df85722b7c1da89de95bf103c0008424944306e47a2446f8d621ad413d8258881f103c237904c93bf112c633446f88de3eac120903b03ba11f47f1446f88de090481d84970f4a1ac435a8391202209649b3827b06fa417c3f189de88df09041da903a881f11bc207800128fa2d442058b1a881f103c697840d17dd103e20a840f16a1240e7d18fb90d8e3ec23f5cfc11f3a0e447e2446f892e1ac412087a506fa4d9c15c87230e561ad4237806900ce0134510823506220004a20943915dd11be3d282b90e5611bc1f887eb07fa20bc6e247eb8f4a1cac15c846f07e2125c358824106fa4d9c39187eb18f2372400096cd283e0c440f0830e88df240c23787ebb1be0004c61446f84821e94c95846f0aaa31e2237c2410f4a64ac1bf81132776025c24b86b106fa4d9c391872b06220c5cb668001089637221c4d6cf1fb90ae624b86b10d6a0ba412e846f08b2404c12193bd057241341fe83f91e5a000462942b98d621ad424b82e904ba11bc22c90130486090481f83b51a4a4ef41488f1507223eb41c487a507ea631447588bf0fd63cb40008c5306361d0c15c821d2c0e0e023f5c6b1092e1ad4174825d08de1164809824315be4ef2237c2410e561e943588ee508de0fc41fa87eb04863c545f193e100020b44be58f2d1a4a1ec439f833b076a3f147a581b5035a255a9f0cee505d20cba56ec3b5044e3fea3f5c7a50e5611bc17483f30d62) (ReplayFast.packedGroup 6 0xc5c045846d1fd205a442a8869018111b60c182092b3a112ca6c842887771ad4adc900106b60a0c063901502f222a443981250e461cac3d2905107060d84b2982a72d1602447e68107035e04cc0b481611fd23ebc4d2896f062d0ea60838a4486b705e445480c7202a0974439804d075240041ad8fe902d20eec01e808f2776040c634905106c206ec09943bb806e031c80a8179115209741d4900104c207a4024835b1fd25034394871b1ea214d41dd82a70002438cb24970f2f5e41ca1ddc0f105060cda1d4c04d050605e4a0686b500825c1c11a95b906ea0d5c1538f5120a207146ee96d302c23f3473a8fae86b70a0c0bc88a9018e405412e81e9200209841ad95b320c200dc0ea81db1f9a3ebc0838161072659821add01520020984105818305060a9c11483571c1e0f1a12ed06f0d6a03ac06f80e5205a3db47a88c692b7235ac8289001054e594a063c1e920de09e49e380c701d6037c81682ff1ed907a6264825c818f031c4c883a51f5e05841d09061064600dc9e6888308da0ea2063c279278e0ba435a81e9110621ac1ad902d05fe3db4c7880c71ea214f42a095b920da4004272826d20e90d6e4c883a120c209a4800939706ea1174828417990fe05e40f4c3bb132105e60928037202a01241ad81791f5e05840f485c710a21b8483780e510923d42370c1791f5e0414370887f09da138437f907090931e9435a80eb01be03a48168f6d1fd20a0cadc8c6903064dba370c1791f5e21fc08287a50f3a1ac437090712dde526c37fd65f20d91b860bc8faf10fe061c4bf85b50d3217d22e3c6b10d66132412e83a30b1641d426896ed20d9162e14387df13e90e8e26487a50f3a1ac483884cf2dde255a12ec6b10b8e41ba0bcc58b20c205e47a883a3137105e612e902d050605e41ad81250f4a1ad4adc894926dd0e8e43383a30b970364c78425d8b16418412e80e70b95097680a82630b164184024803704ba1b84428425d8d62132445b825c8dc305a42e5c1dd1fd10e8e2c59061202a0e8c81682ed1371171e26c94430dfe41c22c5c3a3075311a481643a3850605e41ad90150092258401b83cf075241bc1d1858b20e205b426c81e910a1162e83787d10eb61f7c836907528861b1c133877f0ddd0ea60bc8283079e5decb1e80ff0fc25dac2e2815c874703a406f8fe903b63db21add01507520d6c0b481df1fd10d6e1d19061070e22cc01b86b503d2162c83a88b706b62124105900100825c1c13f823506ea53f482885cb1eda037406c85c68b97013c35886b31cea3f341ea8dad0d8e41b42ab85cb098d162e2c583a320c205e40278387009222cc370900104162126b3281f51ed91b8614386b500825c8403f89f5099241bc42880e501d6171e7a895b9205907a635a826104c6099c800902d20ea5004adc977b03d23d422c5c6b100ee162c133825c8b17035c03b83a320c20e1c02488b30d62214445b90752eae5c843ef900120e2082c26c966520de03cc7b643a9870e21fc1d4446d85061ac435a825907770e941c383a9adc63eba1adc04904ce2142191c049008e40541d28fae83d3049482881e90506027c23b8fe901f60c8cb05833686471ac41de86f683d341bc141893320a21e9423b8fe9030603ec1e3936f2e725e642c581e90fa21f7c83690710d16178c2dc81df1f5d07a613f86b1099207a412ed4c120e907a65398f4f09a203fc062906c827f04fc0f48387072209747d741e99a9a07a212ec1dd03b6418412e8f6c83d30ecc11e87a503d21f8c1d490750d6235b41938d68848b209412041e98d6251041d986b109e23b9a09fc26500921ad4191803f0b8e07a46a6846d08fa3fa407d817d027e1b841ad83bb1f5e237c470887d11620914002820b279a400413e95b91ea203647b6804d012e268c03f8fcd20e213840a5906c8dc30c8c0ba804f03d211b46a6803f04ca03ec09f835b0776026c46f907511620914125820b0d8e4004836827d109111b60af816f02e63fa4838869b272507a62e38323007e099402487290e561ad41c8838b1f5e4184027811127763a4c0f981e9013a3fa47b68fcd2b7205bc685972f1ef2547a1add06f07661e9435a846d06ae0d6c07280df1ea23db4adc8c6906f9171e19183b3047a1ac46a685c71f5e579c1c88d6f20ea1f8c6b486e11ad935be2648d5d8d6251022e3c4c9007e013c0ba88b720ea5c9404d87e50b8e41bc266906c9a17036c4dcc1f31ed90c8e191847d1fd122de2648a7309a2171c836432387661bb474983228ddb1e94a00837f2bc10c8e7c8816b1a16099411e80492002082c1af8245116622c445488df13720eec1918d5d108a1bb483a446d84ca5784800820b048a22c446f8f79009211f47f488b71ade3e440b583bb06461f4423688449adf5784800847d1fd222dc132820b048a22c446f933d1f5e05946a683ba916f0d7c09f817d1f2104fe1ab95e120020d7c7c8820b267a04fc7d781030722059446d88b7028d35366a68d5d8fa25c9427887db20e111b6264972528850d6e837826500920eec46f88e111620914002820b279a4004a2184cd008209f49bb906c864709942369001041611ec816847d06463fa445888db1ade0912191c8a70646237c236900100ae099423e8fe91aba3db406c8f5106b65a2c0128e9307760d5c1af96831f213a4e1c88d6f8716)))) (q (q (ReplayFast.packedGroup 6 0x30c7c884770b3e4142191d07120de13640c9867d01863e441d987db0fca178cb038faf148641d40f4c77f0e2d075e0eb8931282a24e40618f91064629e48008f7900c2097c1308269202a40b49e382ff05d207a2242c0c30b8e3e42226c7a3009e014c2e6435b809a54a20c9c0c31f221ac4359844d0bfe0d6c56e860f1f9a12147f4817d098619bc0f181df098e3db47d7906d0116042c0c9888b111a2204435965f016e41c483784ed0be9130e335844c890b113433580c31f2212147d7933d16221b8408881752a7e0572242cb1120e205c42268add0c1e3f341ad85ff0cd61214261906d0b722ec4af5868d0102021483794091ea11216370940509922c44838844d15ba183c7e686b10d6641bc34684850cde131c2794b11889a030c7c881810cd617d4276835b0d6213c483a96df14212b768398add1fd21a240618f91089a1e8c394861706b600fc35a86b3139a4d5a1adc44d0e521e8c1ad90730c2e21342518fe8909b030c7c881c3038241447a89417012a40b423c904086b70d6c370844d01863e443078fcd109a5cdc45b8fe903524144ba987e4909b11343078fcd06b6030c7c8802528123d440d388b71fd10d6e0618f91109a3fa40be85db089a2c443078fcd01863e444268fe902fa3d440d99051272640b42cf835a96870b842164b11909a3fa456ec44d14e71ca43d184a2909b11340618f910e521e8c38d884d20e6185c29881c1022659347a8484d889a030c7c8860f1f9a06a44269050890b05c40858a43090a50bcb7a4a438d621acc2da85b92f6641b2370ca431fd21b8476a80c31f225b7c347907109da5b22522c5290ca1255e0c084ed0bf51b86370895694871b8452181e520c2078c7b680c31f2205f412087230e564e4c8168313103a206c1778cb294871b84120844d0e561e9435886b30cde07640f2866b098e0fcc830906d086a36b46ce84b11b111b86338844d889a030c7c887230e3620440f28fe90dc2213440246e18c961b824fac7e113731f944d2d40529811b8637082c720e511362268957903e0902470c1112775232e4658e0691bf1ac46dc48b782fa4aba429d7f926d1113612086e110a63b54410844c90a709040618f911032208c4128f050002214ca7496ab17c608249d748538fc61bfe38d859f10091b8637090730c961c6c42988b71fd2201400086ff01863e441bb81d6916f00044298b1101863e440be88e11ea2082435a807501f608d481682af2001214e3709073116e214c7f486490186255c7c84853800207f446f8f5110a62586294940291bf030c7c881a715b922de00080c31f2230fc46f8f51014a37cc4ab8fe9037e22da4abc7290e3605f4499d5150411237e00080c31f22237c7f488e181ea4da4012965491bf2a640618f912d5e3f340d488b7a0a2030c7c8884d8b3e075a370c6e1109a15da433c6370c7237ea426c6e10da5212638d88028dff2c445df86b5168608e411390008dc31c6c30c88028d77013404b46a5a0da1a8e35886b31df9176e07a82088b8f058cb038fae890b177cc8c85e288db1ad4359803d27490eee13b82ff278d09763c18ae2827f0d6c81640c3818609747f440c3818641041dd813f202a277c0ef95e4877740b4061835b88f6410212ec0c303af11f482041798d62097c139907509de1bea063c2e10849030e061902d109a076406340c3818e05e40eb80c7018606e40de8f51253641ca0bcc0c32ef641d406381250f4a1ad40bc8f512b72505c800905107060d845a341d783b23fa20bcc0c702f2038406c8fe903aa3db20bcc0c702f250340eb80a7010607bc7b6423b8bb6047a0ebc25d0185031e06381791f9a08ec7a881ad020e030c439813302da058483896131f5d031e0bc940d1f9a08ec7a881ad03ae031c81641d781c6075cb6940c7818e3fa41ab9707018603f40c18fcd04763d440d68179281a1cac38d8283078e0d6c06c8f6d0776000419a957528950eeeac68e0e86b75b4c12ec2a70b49031e7e6823b1ea206b408380c302f221cca0681692c02097409982a703ae41441ab902d050603fcbbd80c684773f341ad823a86470124191899120290d6e06180f902f221ccb1886a50d4641c4970907284bb041c0bc8873035e04cc1ab83612e0e400211dc0c301f23f34083817910e63fa4242816902660d5cb83900106c24144426902d05065dec16880c7865a1aecaba84248187030c81680c7109907a6b978f6c818f07a4061902d018e40540f2906105d61c8c395830f03061ca43d1871b04121a5c8398531094651bc11d81b1038e3f34afd8f5083d3030c81680c7202a05e4454825d281a03d40778f511eda075c04180a7035a07647e641d78d6a0a9c15795df2001030e0bc88a9018e405412e81e9281a00dc1ad8f6d07763d4404180c31fd2060c23681d7026a029cb8782a720e65b344d2900105d209849c981dd0d4263c47d79071275221a20ebc1ad03ae3f32236c0c31fd203ec0c1835b1eda0eec7a8808302f222a4063901504ba5034391872b062e269415380a7038e082434b907281870d6c7b683bb1ea2020c0bc88a9018e405412e804903d241bca06803702d2290c0dc9001026a098442a889f10d2030c2ae820687770d6c7b6828302f222a4063901504ba01240f480370e461cac35a95b901ee400413083bb05a2505c1968fcd05d2) (q (ReplayFast.packedGroup 6 0x1492352c04d011e00c43d187a503b6075409145258006149427586a48a4b1b8429248658d62348468b484dae0a3b52370c5c700051a96b7d97950fc914960f18f770fc23dcc7b884e78efe05ce3eb8ae2810705cc0418003292e139c358853d27321accba785252bd218a63f08bde8a4b42142a0907c89bf207c4ee432382c257ba188c1e51021020e0b9808300061acc18884e7090a129428583232be23d4a191c6b1273212146d084de8623000c35883230e521c8c05e855900061494188800309d61ac437d4311817a1c8c395828504f640bc80b831105da2c92292c0bd0e461ca4314855920fa1ac429246298d620c8a041c173017a000c39187290d6212b4041823f0b8e15648428525972614945c8461f8d66168c25490810a1614b409a8f548b8f139ca4b4193874a2642041c1730ab61ca42568723017a156404180030d665d3c3588b93172214947fa40838e5212b439180bd0ab615640b980030106064c314861f0e521e8c25181e50cca171a314c7290e4602f42ac86770c3f090438d880310322e620c9c52d16e61a5c5c785671729020e0b9808303b2000c25687290e4602f42ad8559137a010ca478193095a1e8c35995e9022217345c585db0d2e12a45c48b8f0a161744af88f568bb7421c2dc8fb684bb161c2d841938f461e943ce81df2931020e25684cd02e6000c12e81930105149636e8b948327000c30c8729095a1c8c05e855b0ab21e8c0ec8617171a064c2928b8e8327186430f81928a4b18643d187290c2e2e3435984a917121894a6c8b9881071ca439180bd0ab615647dd8083137a5abcaf48f7d1fde168c5c440838c32037c2ad87290e361acc29b8f43094a020c28880a909d2218c7f7891f0cfe15aa18cc7fd1fc509763428729095a1c8c05e855b0ab2097430c87a30e52062430b852517320c645c745258c522e3212ec4cd01be14920f4c8190481064e38d8803173105ce001819304ba07a40b945258ad62464a0a80b683d312140ebd5e903ad05ce7dd8045017a1c8c39486b31e8600d4a3381b501b206ccaf48ff11fc63fbc6d095f30b3e4a2c7f685591fd612a4ba78fe10fce15042858ff502e61f740f4425d8326000c12e85250bb6525c34b80772c09176e00180bd00861e8c3d2879d03be526403494968a4b4b8ca4b413f8f46173483d813f210d137e394871b0d66137c252854b0a6d097600186b104ba0c8e191939884bb000c0c9825d090a149483b8fcf09e6037c285852d20f657a483c84d90cfe15ac43289188a4b064c00186b31b2657a43d187290c2e121439180bd0ab20974279850b0a4a037c26681df0b9a176c33e856b123a24644409415016e59ac7e98f9d0016597a2edc1e50b8f1c8c2b7c8110cf515b603d949684bb1acc12e84a90a4b12147e880f50a5a42040db81b120aa3e54af4817d0ada421427585251e1115b683f872b0f4a1c6c36d87d70bb619f440187e10e2e1e0481882d1085207941f9425d8d6214f49cc85411f9e13cc296907b036e06c48298f9302fa0974a4b4525850e5dacba9425dabd241e4275907d027a167c01287e7208602cc3ee825d205d13ce35984a889871a5c10444858d66139c471423b8d660244296950d2f4d0466027811908d9064e0c980030d6608ec2738da1094a14940ec83a39efa3fc40e38f428477076400195e904750c8e33a9384847f1accba7423b8006075e0eb949683d31ac47268e490dba1b8c2b641d789d63fd47f78fed1bd207a20c9c00302f3044c061413fa1163edc3eb85b92c49030ea4b807b0279025e6e8862b1c69000e0618f91012e3f34089813f000641cc0c987290e361a6c34c8fe90a622134b268178812f025c7b6813f000641cc0c9867d0e461ca438d869b0d321d6c7f4906f100641b42ac81ab01b6133405b854110de505448f889b0ade081c3bf816f105e20d483a90410fbe39520bccf51012e3db409f800320e6064c34c875b20de5c3c83685412be1025e09f800320e6064c33e80c31f22013404b8fcd02f207d47d7869b1fd2058c0eb8f512e1e04b20ebc1790e36000c39485312eed05e609f8699032504fe001907301863e440bc802502263f340eb81b5036e3d44828859f016604fa0ebd07101863e44b038faf03ae08fc0bc81131f9a040c1d1819304761a747f4423f8b6a16e4352423b82ce064c33e86b10292504c44380e7127240b42f187d1273e08fa0bcc0030f46030c7c8960703ae0e8c7d7907120e6064c33e87292caa04f47f4807b2dde1a8c83685b902f23f3430b810b03562ebcb5f86230c4a2ddca6c8bb882f341c400180c31f22581c7d781d7027a01ecb7786a320da16e40bf904102f259547f483a302ce011c83981930cfa1aec4268f6d173a271406d823a83af000c0eb86a7032508fe5ef907483af000c38d87290a6241cc0618f910dae200ca3740038326000c34b8fe88007030c7c881d71f9a5db4838800309b241bcb0383a28007064c001869520dd000e0618f9103ae3f34bb684850ab6030c7c886bb1eda036c83881930cfa07ac7d78003148641d40f4c7e10fae07a2001c0c31f221aec7b68323126208fc43e800302910c8e0618f9106465f34820423f808a1ac435a8931126e505443e93cd029a052412f838700160964060823f2029075e24281930d2a1a4c837907109b203a40eb83232082) (ReplayFast.packedGroup 6 0x20a11fc003000a368404181fd1bd2000c3598525000600146d080830c3e00140018da11bbe04ac18585c70dc618a4041817107662384124823f11422144030940d123e1a942798f932f9a3f3a279cda1126e05fcbd684f2926f3e547bd854103de3d72450c629010605c41d9823f00c2247c45042498492000a470c005000636846ef812b0616171c314808302e21acc01b885100c25034439891f113e364c450c0031b425eb47aa489f8256020c00181b90152002c0998357292e1f84b7e46e38c52020c0b883b30006368402186b3292e12a4034807b0a5a39bc11f885100c2503448f856b20ee3d5435284f31fa206e4054813526ca3dc42dc8e751f651a960d39782847f00dc01c8035047e3cea314ca050326398230fc0d7123239bc04797a68617000caf98083000600146d0908501d227040b88ddf20fa012c30f8f5b006a05e4185461f80060014124c6b31b2504ae00180050d660924095861f1b263d6a30fc003000a092409587e7010622846d08ddf0d6612a4af9850b0a5a3d4c7ab8f551e96012c3ee868d01d218a4b038f3b006e187a314cf5300963d5c3d185cd1e7a16e4549811e84931cac3d2871b0d621ad412f824904e209cc136826720423fec807823528021bb4b03937c8493097c35886b5209609bc132826b2072407c80582590dda581caf2412b8106228400180051b42377c09581790106038400186b3292e12a4af9807700fa142c83e804b26d6477c70041798106000c0dc81a71f3605e47ec412b8256020c3f388a1000600146d08ddf0492020c070803500062f7c0d395f31b421acca4b84a900f6142c279861f00963984b038f928c3f01842d1c91f2f5913ce7ca96031fa1092604187e703722f7a095c0831142000c0028da11bbe2704279812b0492411c2d195f320f1168e13980830372038401a80030096587442f803510a221cc35a86b3292e12a403e850b01524dac00582a7026608d472742498106000c0028da1138213cc09581b901c200d43f388a11bbe010c3d186b10d1a41143ee82730b46171c83b804b2c3a214442f88730492174430f94971ee201a403e8e75061217346ad8ebe849309240f58fb28b8f57cc00145a3810606e400180051b420384b9185a32be641da2d1c085006a1accb0e885f0a4a02a2279c08301c200d44508003000a36843599497095257cc03d850b2c065c8c04281a70152217c279961d20f21a3483b44f3818609ccb8f40058006171c00244858e461cac35886b504f2095c12c9379074203fca7242758d621ad453c93a3200609642dc83a51f4108fe7a28a791e95001600186b30e3600143949294818709cc136904514f24012002c08300061e9435a8485000a03a40738919210241fc818808f2b7202cc8029055038608fc0618f950706168c1b08b4081871214afe80010776420439487a30d621aec30b95f31ab618a2002c08300061214b7086b11622377c00284f30a16525caf98069018609d4844908b210a41f47cd85a3174a1a9444684b1023215ac7ec891d10ea591a352c5a32b825cec081846d1fb118a65f08ba50c4a2f022b6cba331fa2f6213acb110c52030e0018005292e01dc03495f31622121404180430656030c13a84e79faa06947cc4275835606f47bd40c382225c4c3d18ddf2dc21ac408c85e10b9a398400082750186139c31f8ebb1d822a5437186df023d09d60888127037a2712088d087037a3e5a061ce5f0fc23992002c56d2c0615b40a180c301060ddc00280b796ee06ac0d4905a800b1e9439580c306ee0fc438d880906ae29e400184851622377c04186b10d6a00147ec8fd31f7e3f1c5ef81710072610c1e182591f82012479b841307f22dba002c0c306ee29e42b68003090a2c446ef80832dc2010c39586b10d6a04445ef8a1130860f0c12c93a3016e057452194972be601dc7308705066a0ba4103889b113e22c442a8039000a400cacb8ff682bb013c47040b7a746000c2428083004a023c4d680b71486197c0ae40b79bbe020c05b8f6300720c2a088c003090a377c04180430d6a1acc8448b4702e2013c08880b70062023c7bb40c3800612145888ddf01065b8402186b10d6a1acc3f388a101862a1c5ef804f02223f64018808f1eee24dc05b82e92b7240e413a8d708187020c00184851622030c0d584e68187020c58887e7000612147ec8fd11faa1a940e18ae31f8e1e0c7e180b3004a030a5bbcfd503863f1a543ca8717be2d1e04180030d623ee447194130b6a4e122b6c56d00052c46359974f00052b7607380e11e91290e0b881631f6928160258049202d27162ed907a914305c40b79046816f011404180030d6224dc10382e911362284a0a95cd0a7a4e6449c93cd0072401405b90029273097c9e393a2926f60b4b97491981d25c72471cfd9210a3ee444697f486131e9435886b504ae096418483aa911b4224b96907c9117403c502903e8d4b3f4c7ec87dd1f8908e6395871b0d6a08e435282e290cb1ac468b8865064e1ba468f4887977218fc3128bae90e3019410445258a1612a20ebcfe71fb60eec7ee81031efa1e8c39587a51f3e048c1d88393282e593c7f1838307d621c445383612ca604cc2028cc68107020c00185250b8e075a437c28727051b863bf884689cf1f84840908b09ce421a352c6b50d661a92292c0032bd2))) (q (ReplayFast.packedGroup 6 0x30c7a180d701be03747aa8f490d3a0574104823b1eb63cec3d2807b03060614b7786ed1e960e043f38f57019a3d120aec0df1eaa03747a480c31e861a742dc967f1ead051e0a38f5501be3ce406181e31e85051e0618f4302fa035c11b40c380b6035c00180e101b6030c0a38e6f1e7208ec1dd8f5b1e8e09247a984830d8e057479e81ef1e7e042c0f984b72c865bd20f9c2491ea616e47ab85510d322e7a0aec14701c2036c0fa8f38828f030c0748147123231a402683bb20aa40640ae822d040607cc22f9064845b1ad4adc90052d5e3e54b2982a725b9080e07481471f66030c48c83bb203231a482a872b0f4a3f441f881a903f241941d8839307aa2d4a0aec0e9028e1ad406195b9200a24641dd9019009a00f404793bb020631a402b80d70e561e9445388ad10ee05747d9964f02ea0e1c832830103da035433c83f12bb1057682a803d023205747438f9506c204ca0bac0570726593a0a3c6b5018656e406d80030d6208ec0a38f771ec61ae413a8f6f02ea080c7b982fb00a2277c4be83870616064c3f38f69045a1f7472484b102b63ae2185cf731ede07f40018f5f29263d74b5781fa85f7036c0a382031ee609d47b78003018608ec7bb86b52b723d8c35c86b11eca1b1c17d87e11e210bee11d87d71eed08b67b98f770d621f9c7b4822b8fba3c42101c0db028e09d47b78003018608ec7bb86b52b723d8c35c803d01ae1ac427696131ebe0bec7b286c7158a4facaf28f690722359a0bac0db028e09d406186b52b723d8c01e830b2c2600f40a386b5018656e406d8f6304ea0c2c027853d1ede000c11d8f770d72016c06b87a51ee6080c1158f6504ee064c03f8f6902ea58fc7ae422b8006120c35c84b5120222a447b822d09420d5c2d3933d1eb9080e01e81470d6a030cadc80db1ec609d418581190a7a3dbc001823b1eee1ae439587a50d6215d4101819312923d947b583f1096a1b1c4808dad115208b41ff822a8407036c0a38f730006030c11d8f770d6a56e47b186b90fce3da442687dd04062f5a185c53d01b63dbc00180c304763ddc35c87a31ebe0c2c27685751ee617342dc8ea904062eca185c0db1ebe000c24180c304763ddc35c805b01ae1ac41858f732dde16e42598eb51516240436388f71eca12844ef82770b4e579403f817f1eb90c2e06d8f5f00061ae4061805901ae1ac417d8f65096a1b1c4828ac511724facafa8f6885f701444ef93eb2bc9049602b805b024909d62a5825e8493153412f414783de051a11fc003092a24b43639658828f013401e808f2776030c1dd823b0d6a56e402a80d70f4a051c2a880d505d20bec124825f03ea040c00187290f461ac47ce8fa11f463ec448194090416120cacb8dad0c2e08fc459425f8d621acc43042498186051c11d81f51f7108fe001803b0d62082c35c883d031e3b6a11dc4ef1ab9051e04780d7028e154406a4125824a0522100c4830965051e061808f009a00f49dd87a30f4a051409183010402040c06183bb009a015c06b96f5028e16d4351823b07260e44831903f2cbe0a0c0bf89a320cd08ee0819013202e0e34b2f900f20360a0c09b420181860c04174808f016601341dd86b52b72016444288b9040208ec809845f202108ee35a95b9007a016406b839307223ffc81f820b05065dec0bf824700fe41ac27086c720c5080645c820108be3ffc1739012840340441738ffc825760c40a34125910623e425940c381ce03a43648add2062023c06194092069030e07386c901d240c42a880e701d240c400180c30b4240cc27685a91f0a060456e86c901ae00f404787230e5603540fc902b061e121423190208187039c3648add01860804026803d011e4eec09281f920550496231972b204204942cf8f84824b05143d187a5024a0f340918431032a2d92061c1f51f49020e3ad907c80bb041c9c8400589a24f32001c0032bd2000c00284eb0d625304784800581061ad4095823f01860014844824904e209b41339033203656e4254823b1321001600180050d66364c02e41798d6a2104adc93a280bb08fc0bc8267018604ac00180051b42020c12f90190d1a017212fc083018608fc0bc826d0256097c138830b095201640c9827489532244a008a211efd0c2e395871b0d6a3fe4b73970684eb1ac435a825705d226441c383bb04763dfc7a28fa11ec663c49a596e284775c845ef405d80ba016412f86b51f023d1c9d19707046a0d5c15381b904e905e6061823f00ba016412f812b000600146d080830d6a27047cd81792e0e08d41ab8375054e417c0dd823b1eb609d66ee889d040d08ee0618f9b01060014095823f000636844e081792e0e0dd482f86b52b7211cc81c417980b2020c00193a31272402c4c882e904d20e1c1d290391f720eecb718f77110617a44358fd931e208ec7ad40c3847e04ac00180051b42020c3598d9314f205fcaf993a32c0626441d28249018627047ad817911c5030e53c93a313220e9402c825f04da030c7a282751f423efc34681a728250926844826d200d08fe0958003000a36846ef80830d6608fc83f908901d209241858d9302fe12a47ab96030a163f4c35285a310c50c2e11f85c720f204ac3148083000600146d0907f01d242246ef86b32e263e5c01b961d10a2217c43984a90a1614b444f8f568493000c0028da1135e) (q (ReplayFast.packedGroup 6 0x22dc1bf823882eb04dc000801700220b445398147206a03740f18f74828f1b4c1638576826f00040088a4500b1016e00b80d700b658c2066d03501ba3dd202dc0590d3a005a02cc0170022016c02c80d700a9016e06b8003092a1ca43d1871b0a625674bbb95fb0002185ca37908101be3dd202cc0170022035c39487a300b25674afd80010ca2643c3274059802e1a5c00b80d70412016caf289df0022016400b80bf0e461cacae497da817f01943d2803d0f460004057864b2776065c091405b80b2005c00887a30f4a02cc02d95fd0246000434b83ca80b3005c00880d70f4a0164b2a802526d23b7c066837d05a202fa066c011002e1ad4adc80bf83c602ca02cc01700b25952059d6bd1ece037c8184059802e004406b8003092a1ca438d8025016a14c402ac6972c61005e00880c30f461cac3d286b5019a04dc7dd810b002e3fb406f80eb1ec23f7c1dd805b2bfa56e46348123054e0fc40a396b71fc65794b508389198e102459d4017818604dc7dd810b019a1fec00880d70f461e9400b8023004a048c9b480551fbe02cc02c84ef10de0c7c0618011019a04dc7dd810b002e1e8c3d2812301ae00949b487fb00aa3f7c06e8f6101663f6c0118059017e3f7410582491fd60a9c02b8fe10712236cb2788b9114e2214add814b06ae569c7f740598186000c24a85b700b102fe277827b27060c22059c02528123fc416a831880b3030c00887a30e520094a0486171fe2016431f862d1cd901667f887fb0ad901563d18729004a502430b8ff11f76000c24a86b52b7208ec05985b71fc606dc2b6401781863eec00886b500b63d8406e808b1fbe56e411d8fdb00aa09d400b40558d6a016c358897d03f5005e00180c31fd6120c7fa805500b200ec7ee8d350416005c41e8907116612d405f8246826f00440618003092a1ac435a81371fda05d4236805b00a2014c7b080dd1fbe56e411d85b71a6a2b120bac0c3026e3fb400886b5022607bc7b080dd1fbe56e4001929b1fe23df42d48495282e08ec7f185b703922e8a09bc0110186015c35a8174819b004406180570d6a033409b8fed02eb037c0758f611fbe016c35d95b903da075a09bc01101ae03342f080010186000c24a87a525363fc409b81131efa16a40f98e89175607247f182d50b6e162c1c096c519e904de06186b108da016c034805100a62b6c7b08d3501ba35747ef40cd8022030c00184950e361ad40ba813700b63d8406e8fdf2b7208ec2db80cd0002500c2948802819b08ec13a80cc826f05d40618fbb0022035c00184950e521e8c3d2802502464da4a0480011fe2185c09b81f309da07842db8d5d0b165b0a0f9c0031fde05742d086a31cce16e47f5413781860094a048ff101ae4da4000800305aa08c47f18137036e3fbc2d08baa83c32f6477086210d323bda0bac0c31f76004439587a51fda037c0758f611fbe0eecafe8c691fba00047f183f103f23f9c1d8839307aa34da0a3c0c31fb60eec7ee83572b76229c0ba81f91fcd033635886b51e2607ec4be8d3480b700f435a86b306b50046066801101c603647b380c32d710046101814702ba1a8c0f980cd01b2030c06b8003092a1ac411d81e100220e1c4ef96311f3e3d847f78ff51fba34d47f583930b723f9c75a95db03da29e4a338bb4802307840f980cd01b2030c06b8011077658c47b0401183c2080c11d814702ba1a8c0f980c300ae016c02c80d7000608acb188fef1fba34d47f584830b7212dcbd0890500225cf2115c0cd01b2030c7cf81e31ebd0786101823b028e057435180cd01b2030c35895e50fce277c0f082fb04563ed47dc8fa9120608b217dc7e71fc21ac47f78ff51a6a08b63ee8d6c845757944ef823b0fce057435186b12dd235b46a995c30b72078c7b741e1abca277c11d815d0d460e240f0822b280208b41c88471202108b62388faa84571f9c358825f1f6a3ee4481822d0455097e3f382fb04bd0786af289df1ed2078444542fb800612541c89017203e59642dc87dd1d7105763d1815d0b99049e00188950b4e64647cd81270d723ae212fd0470722406a11bc0030fce1ac417d889504be570c11b908885f71e941c086b11a8e3524664823f2d8d097e00185a73232049c6a94203819a036407280c31fda078c7b841478406033407280c3028e3fb211bc6b91acd051e0f981468407035c0f9947b0405051e0c28146845b000c24a86b92cb228ec1c88fa0840713b406680e301b2030c06b8003092a1ac47b08fdf009a092411d83bb1fba34d410193eb008216dc56142039fea3e7c3588fe12bca1f8c1c887d91ad907ce06681f30d320394061869b1fd907ce06680e50186000c24a87290f461c6c35886b30406173432e865b0482097c26084e50a6a3fb484286971006532c0f94203819a030c101822d05f60c0411b869d1f3d0c0634e8fee85f7000c24a87290e361a5429c42378cfa038c06c80c300ae016c00186b10d3a3d847ef8feb04760eec24185b91a6a12dc6f58eb511fe126c49885de845b080c06680e50186000c24a87290e3614d47f68fb320ee41fc2dc869720fe000c84085130b42375a101c0cd01b2039435886b30d46131c2ab8f7083e7346c24b40cd819a3d4c0618f430eb6078c79c80df1eaa1a8c0aec4e12ddd051e06b8208819b030c7a180cd03c63ce2066c1471e7a) (ReplayFast.packedGroup 6 0x494492290d324ce0abc35c89f8896701bc03680c707a20284210943f026e01ac104807106161bf416f838908fe00fc01e80410086466487592cd253206e435c89ce871349b423f92d2861701bc050801d04aa031c12480710ece1c0436a40c7818e092409b806d00de01c422793e50cee1bec2fa87e0818f0924050806b007a0104037830b08aa031a1aac03f007a4e9a063c811066a1c6439380c686170924037806d078e1f94a3b801d00360d5403886790df609243f980a1003a007c03886b10ece53549c484be85f70284148828d13d109261548137061507b6349896d0fc2250436d9914826f0e2409b94d9055201ac00f806f00e207b45428a5514f6195c33084b514da15f453b84c10df6157c36e943b265212c453841ed8712536415480a100d601bc0f68a1f14d22bac4f182fb14060cc418e824885f70aa40f684b30c862a9457598872ac62a5c17d44b3855202840f68a1f15d60e24a6c8a6900d601bc401874d14060cc418e824913c507b61c4813729b2028403780710cae198425a86fb0fc2173c25981ed1412532450644b394a6532453741ed80de01c432b84b50df601aca6c86610afa0e2402187650966296454f8a9d093607b225ac6610142006c00e801f00e21d9c9f2865d0b3612fc9b994d5074e1b62259c589026e0e24a6c806f00e21bec3f0943b0b9e532452f8a570972297220bd7730f520db4a3b4389855201bc036806b00e219945694137826e2b3441a8ac6826f0284036806b00de01c409b8a1b13521c041c494d914110e260508a170552287c32b8a0d14161ba439b803f00865df4487849b035a46f209bc13705522bdc32b8aa113b619f401f804300de01c438b87010e6e29fc3db86270712621c5168131082e298c24d84f7321246f4492877f309d105e3a680a100d600f4020806f0c8e32f43614389826e276c1548af70cae2a8433e871714fe189c03780710e020284035804100860cc44ff831d0492298c323838925e61ae494f4249807a010c1244137814201ac03783350f5604dc190831b082d12a63f79750882f01044eb89fb310e4efc5158a4d14f60ee4c694137882e191c09b883514f6126c52f4137882e190c01f803d0036006402190f1233e20d42548137083e068c90d81ad13ad12a6021806d00de01c41e884a90e024bd2254c04100861f6496686b92531105e154801f00de01c4380883515d6275c1c486df15aa615c330865d097d0e2601f803d21f246940e392fe85530e24254841710460284035803f008601bc50b8ac713ae0cd415487b913f629ecab1849b026229348cf847b11e9080e3a18202863f207c18f44a98952105c41189fb310e28aa254c2a90713105c4118a5f29b20e22154c0a1054e50fc20b882313ae0e241548a7a882f208c40c8ae487fb0a44c3443d5a33a43bc0dc9254876f14449774353814201ac01e804100de1d3c14c86c284570cec18440a1814220644118ae50142208c412822b29b22ac2115c0a110460edc01f801b0032010c1c48ac714be126c1ea89fb06a608acc43874d13ae28ac40181310c862a7c0d1818b22d10f561db80a11046297c1c4806b00de0a9c19b89d705532b1c24d803d00864d8431e8411014a242c5159103222643c420f864308d20aa45269809153d0f363a493d2876f02844118a7a87132094558435b8e9600f402185010c8a14e21a9ca4d045627ea18fc82315c50c6602394ae86172af441c8aea86131aaca0c4301a30a436c0d6920c826f04dcc6442df85be28b41da8a3e85bf0edc1dc8a2284bf0ff4c5c40a190f60282123d6a50c0504d68c3983d241d0286542825f01422a5c16f8a03026a1d34575842105f62a9440189e315a201b403586430c8a2af41048205048d0bee52789e315a200fc00d8019008617fc0c581a322d2126c534883929b22af216fca85152e278c5688a3300da01ac01f8041044e4d8453494d9157a08241029174858f105c0c596fe84bf2a14035803d008601bc050988715a2280c4f18aeb066e20e41928abd29b229a4124c49b014a43c2123caeb157a01ac021807114d2160c24d8567250908e620f9464846f42848be81a722c908c63328ed4845b0d0cc95422b884204d2101c6ab12ce22eca4341f382625fc20f6c55f320507861a1859083af20bc57e417589364ce209bc34306d504d614a874d2e0102860508afc824f014402787a7076102fe09a85411235005635c80153081016e0ca83532789015e9ce953d04a9005e3658ba08023015c06180171f3e004406b8003092a1ca438d805b1f66037c7af97772bfa14c4104817d017d03364f9884c80b7015c06180171f3e004402d85292b3a0004328405b802e3edc02b80c31f3e016638d880303c1015e06180171f3e004400184950e521c6c34e8fb301be3d7cbbb86970a61005e00b80590d3a004402c8127280614a4afe8057019a035c9b487230a561c6c401814680af004402c8127280614a428580d726d200942f0805b002e015c00186b52b7208ecaf289df28f60574b2a86a3046e097c3f5904320925d047c44127802e035ca3d81370002016c02c801700221e9435a815d0d4605d40f0908720f6176c0eb95b904760df43f3908b1dbe049c6c841d7802e000409b81e102ea016c02c801103ae03320f0c7290f46128c0a341d78e361cac16f803d0f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21b600c886c8aab00642aa40c580320312433c019112d218e00c980290c30064c25450580321412420c01911f50cae00c832a907b00649a845978032165a3f5c01929211f9e00c94828fbb0064a4c47b18032523a3d5c01928fd1e4600c91808eef0064a164731803225da38bc01927851c4600c93ba8e1300649bb4031803200c203fc01900fd0ede3b186e085630ac41db92fb0a1e4bca1dbc513076d0ac687b90f50a1a43c2156c2b1055a4392380c7b127651bf635587b9067625e212bc76f0ece095a2bbc7590aed1bb63f78d60802b09b400a42c78f720b1a151c81905450f863e383e08dd300e4c9346e38e8221e2155c70905551b863e38e8e8da71fbcc8546cb8c365542364d83f31991b0eb8c8002896718cc259405d834a0172352c79f132d0a6e2af829a8d471fe4a7f468d8ab61b8232dc62110cd1236392848c869b1ad41a6463f8ec61e4230fc7b7321117ee315957286cf1eec1b3454b87fe152a284c7412f5108062658200875306941d440718a1201c2173c26105cd17a607a96308bbf1d547464159869e05622edc4112e99171e3db980c8b471fc4bef458b852a5dd22bec3432edd15de39e8b268aeb18acab6456d8eae62da2abc7ed2fa90d9e19e83668a971ee4b7f452b8fde1c42292c73d289d14463f7877689e760acc0c44e1886e2312268cd1b000512e62189516896f1cecc1044b5803213c4142940a859b0b3496e44b38f76567a0cfc019033e4f6a24ec8251565112638c871f0ab110662d4810502c2595a1ecc74327550e664b68951279d0e26a54948b130d0afe0d282be86d700646df405d81b601721adc4d3007603a40b7885086ab056c2e64353875e55041d542f581c21a92154c037006a425a14dc4f50eae150a124c2ef05da4b1211cd147227e0bac8a741379d16089c3dc8743067a0a341ff81372a96253c4a5895326aa230c1ef82bd035a2eb209bc3ff1d16089c3a186db026e234445f97151d2d04de19e8e8b0f724d141b2946b1d350346014802d0345031eadd88ab2d2902863a7829b015e0b8204dc0392b0901c615080d1013901be2b3855f1b0901b620f934c80d71d3416e82e304265282021c01900fe4fac14287e28083006407f809b27d61f8a01ed51727ce5ec200fd31f221e143c98d401d851a629c99d4019818e006441788310cca2ac200cc01915ca00640508a1d0642006409b80a100d601bc19a8019007a51241548afd159e028400e806f00e2010437d876729aa00641548afd003e1984036401f80320aa457e801f00e212fc32e806c80830064520806f0142007412a8a1d05522bf4bf58ad90dba090c95b403d8032007c0388043018e092436d803d15ca2b3c36e8ad90966615a01ec239007a20bc52f403d85ea00f441789fa807b20bc17a80a100d601bc19a803d00320104563898f085a1272124c239007a09241a98a5f05ea27eca298ac686a7092411c803d003220bc53282f51402514c56742f5814201ac037833500320d4c21397e28493028450b8019014220bc50e42398472031c00c8665105e01b211cc0c7007a006457287b50cee19c45478a9f274210644eb422d8e6214d20ebc31d2e61031e15480c680870aa402180c795d600640eb4043808619840634137906a2bc2063c01915ca01b641c8ab6808720bc3308831156100fe1af9242807b28ac00c882f145d006e00d868b0d1e460a00dd1bf0d22461200cc0a100d601bc19a8019026e0284035803d0082010c038801b131e01b424e80c7007e08e44028a4d0e960fe42c18a5f21da5f0c96b40c78082006400d80a1131e01b424e8249026e20e450788050e321d2c4088a5b085e289c1b5823906722924bae89ca80db04dc036806b00de01c45558839158d00fe51388391455006e00c803d00820b744fd8137003200f402082dd107227da00cc03f026e01b403580c704120284211943f083e00f400d8019140e29244f789b5040a0c6c1aa90d1034602941ad8a46807f00fc11680c700de01c4a248700845b0924050801d003e01c425a803f00de01c437d403f818e02841fa8249045a00fca2487e307660bd451e8a1715aa0bee218839885eb031c12480a1084650fc116813700da01ac104806f00e20e2417a8a13141e28544d486dd040a498217ac0c7049208b409b82f510722ab217ac0c708460bec1fa803f28921d641c4813705ea20e451c438981420e2201fc249026e01ac01e804300e212dc01f87190eda200c2c0965d0c910e264c7832113d10b7e0dc81a5217500fe09b80c70142108ca1f806f049208b425b801b083e00640d182fb00da01ac10483f5007a01c4acc83cf2eb60ce433c8811085e19dc1ec85fb11d6231c2c08449071200fc190875929024edc4e989b0807f00fc021929324c249748bc92570b4e3a0a116c0a1003a01bc9f297eb04aa0e8411640c78972200412480c705be1094acc80a100d600f4020806f0e4e1b0a25cc4b9018d1306401874d084912e640182490e32566225bc671049112d63b394d50cf212ce33b84be871304dc0508a0f106e286a063c2df018e09241c48449949a2b8451e8ea514f50e2609b830b906a27c476a42df80de01b406383d10492028400e82df2ab20d2c22487672cf50b7e09b806d00d608240508421287e01bc06383d1007a0104021807106161bf416f83890966) (ReplayFast.packedGroup 6 0xe2c8ee4989871a0e4c95d47118cf22622091c1230e212af692f8783252d254602389509563039c07492fc952b039c54a4aad955a460a534ca69152905be0b4816e84df09a4137924494d303ac5344aab95622aaa55cc0d70b062a7255bc6b50f512ac626984db25e92ab68bc8783231125460248045225105ae4a8924682c305ac0b4816123a521e643c91a093c701344f14aaba5fa135c9774879a59e479443c92b281b303640729144954b1dfc8f44aa184fa0a0c1c24a9fa1f21dfc87a4a9d953a038407490f4953b4344072925a81b7036c89a80d921a12a5e967846325cd001697e800525ed05be0b7816322ad03b602680ed00fd2a56ae895cb22892a4e92d877f24c12a3e8d2877f23412a2e13e82830701036e07080db211d2a1e8cc919d08c645e2542c82f10462c0253fd381075929ee41c882f157129ce5398af310362c0253bc32506422fda539c819104e2be2538c8db06422fd2537c47524c529b641197c494c705a45314a5f94be46a24d7cc7b135e3202534c0dd2271299606e80e32119298e0b6816123ad05c60b1817122b127ae192832113d5012e23a847f24ed0016025800494bf11848da4a5d81f2160a1adc87306b5296e3c2911894b31e148e14a57830a5e1a52ac81f1c71294e38d87290a69120e17f827704a904962418124930708dc0df89828887357c2218cb2949f1e048e74a4dab6a2cf41fc8b04949306bc0d99096846f517c11b42ed8926018c420809d29a61c9c15086f4801b0bb40064a4788fa11fc8cc4a43a19e425c85790d3219a05841c8826506be531251dcd4314760ed46714a4182c605848bc4a3fa6b251ea51ec78530fd28ee71e8d85191a0bec6a14a39965a23745ad48e1a852169c005801311c128ce8479121035a44ba517d0eb233206b490a4a2b945628bc3508185041219dc03b8a04945f200c38c8310945b16a428981c716e928ae33287e503061f84188876729a60822063d19723424644853912522da0abc063484f90f62c3c4278b15160e2c2446e8b02944f086c3f5480b943a287c4d4806f135a0a445c08b7f0642202a511c66b0c91213e33c8b0c8a4b0a341fc9457109e1492510c833174d287e5aa8b5b16be2d5c5ac8b5d0ac621da50ecb2b165a2c8c5928b2907122cc250dc76f1021285e2c794bb31cd1a8e43686a2942b30642e88c1a94271eecab84a0f8d6259c2506c71726f5282e0c180fd06d528263b5953a90df01344374a078e521c8c2ac4a05830a17d2501c55f1b79280675e93611be10f860c583e081a71dc406949ff979653645bf49fba2ce481c0dc90c092634a048dc81a5246924b649689308433086412c49f9a5021a3c99049f7a272493c176925a93e70e440a849d3867a274a4f7d1150d22436a4d1c567134524c64988c1693d306b40d3917e93c703c403f49db8eaa60d23bcc0a50e7a0a3427b97bb031625044a2890d117e4f8c28b97dd0ef2168a4ebc6271395274e19d8d32939f014413d807e81a7034ca5e49cb867a16240c596d7115527062bc91ac87bb062c20094dd07b926d6b0687a929de068a4c3c33f048d1d66a3c8648855b0ab44c347538eb21d5c3a98c8e93631edc3dd8d1c923715fcc1b4907920e435c93781c522fd241e48d81bb120d26be659855f191926b62b3855d172926a65e68b7b0abe2e3a35fc7b70d7d268e2af8c2685670acc35c858c80df01bcaad8dae80df01bc6be85631af5263e4c787850f0248ea4c7d21d0efe48824c3d2a5055e44124bec0d32d2d25de25892a2826f33dc61b81371b2d0ae63908719057124c65f98443181124b64968930887b25dc6da8d65087a32e24bbc97718ea110c6994977888210fc63649678316163c1234951a5061ae493c494f92721a3c348931c927349fc345927c926f5da4bb581a280f301f403c85f4858f04c41634931981e10f45fe492d888210fc5f8485d868a107c42e43d78f760f5a48dcf0b23552466aff9381288d243e1a382348b1b243c6288823189d090e3e7824309621634757490f921e313a48ac3bd0fc5243e41c86651889242e03983c68dbb1b74aa54907a2fe06fc851490584aa09e413d87e292074f94480cdc10fc523fe03d950891f70a04143838086130cf4184429d84a60a7247ac3750465122e275848b094d23c614a98ba825704ac1be834704a9052e023814b099e52b2471c78501d615c2470d7850a1e23c246dc3250636320a465d4f50262609a462c39929e25322459c76f1a3e22cc63148b9928225149f185a2916720bc41c8d231a1a195ca6c8d0319de3364c078b4882570d0c1be400d84c658cc43480c100160034095476983025e1a25dc3fb26750a763b486d90976034c228831705420a74431803102ae606a456c4412b291e6627b862b0c010f760c583dc8e1f062c4b943dd933e23b41ed8799048e0f743c9870e9157248446687bb02620d9cb3985ac914f601cbf348a190723b22421c82f1d910b9e024884305cd227e05c80bb004a553a44bc035007200ec01b9193213214b48c7488f89661eec2c3980a8f1b189c01a803703161e3444781d0912b10e4c3c4893887255fa447c8930b12248cc14478d8f1a1e2c01a803703160744b6b888e91170da4a3482bc90f30e44acd48778f9612c43ae84f90b1e24542a144859196196c76b401980321212437c0191345)) (q (ReplayFast.packedGroup 6 0x108ca3b87df07ea558c3a782a712aa142c3fa85cf0a3e538c39982c5052e23c4a6a88391476290c5ecca1f176227fc59688dd16d1290e3e89481223e290c11c81ad0f0a480241ec74f10221c9cb2e84e9107a240a598c87b26b201e419a8a57313e14cc4088769089e2b94a55842916612b96299874f15ca200c27f974f1783051c55e4a5794ae59741884bbf8f4a1e8c3ee4985930a04d40d581c1212929960738a64977307148624a95a3821e148d14a69838e072485f4a4d952a29a2487c90f24c6293412fc25f176b56d42088bfe966308dc58ac83916290e4e1c8839325952a7e97d8b3101ba4542238c47f0471092623b847124a1010e0338042803b199400e86710c92201c338864910f619e49ac8a1d00f22ed43fa8335153e2554278899704912ed634d8a3e96c7215c3c2887990f22d8a587cb11161e49d2598cb3125f52ebe07b8042954b1e145524a9f8cf219c42bc938f1579296e54f878114b52d563c091fa86a7114c1a94a59951e1e0452c401d8cca0072419c82f17d620cc5e8401d861600745da8b550fea2ebc0c087f5132e2ce41bb8283078e555c2134bb583021a4c2cf8bb3a98e17d25d7c8030e36265a5d5d0350f02422a5d2c3770fc52e8e3c282b096ab00743fa86790cca15e403c8955132d2af655e8ba49693265c38d8803271e2c7681a8785210101768a291a1243a4bbc2d4805c84732a4c92d87df047121e643c8b4923052b3e16897a2957b1e145d54a1d89da160a4aac6b11c2a05ba43cca1d16c51906948918321b228b494244c5953e2a3c51692ee847311ec934401d90f6199403c9359066a2e8c33286790ce221ec00e871103f2204438c864910064e3c11c84f1049108e62bc84c5174900765d186650ce208e49ac86790af221ec324801d09e20924401874d255602ec12d8a7117f22b3c23f929084b719242bc88570562138c5aa8b7516f6186c97d42498c9215e49c7887909c64a44063c47f25f50076324844f08aa4d6403c86790af221ec1fa85cf15a2096c12488030fc651dc3a68b1d030e25541ab80bb0c8200740638ba5145a29c497742498c9215e49c78249174908e633c887b102207ec38c817b0bea13c432481fb0af2200c9c78ba5135e08e49f883a515792eae3bf92fe974b4bec3c0932c9747199451f4a7197f229dc30e8a7081e303c40214b67928e05ba18ac161062a0b7c51797cf2391260e547878314b121e6242887916c6297409ac98302692d8e91c91c1034a4a4209cc1391f2928760de81ab22d90c5616f8a3323a20c5490048798f0a215a405c98f15262e2c0d2878123850d7e1af88788c830cbc124c80b135e0c8442b4239849208e432092ea908f28bc346c46524a905be423868d0f0240c200ec87b065e15e4401873502de138c50f8a1d109e0c9400e92fb16ce2da430e8b6282df05bc3c0885697270fbc2144b8ba43a46840d2925a971311ac23e92ca96ff470488b81ad24712a4e9498a9296ef06f40e181ab22c90dc61b894ea96e7442c0dc91b496db2dcc5b6909d037e466a5b9d25321a207148bc4b31a3f24c3c963915102cb05945984b6d837206ec876422d8e4208b254bd5e916b111e6b3e8479152d140e281809c96470d14c744b1196222c8c88481a7245d2d760db81cb216d2c460d481c316212b7656e91c703724472595c4150822305256ccad916ba07040de909c85bf2cac16f81a721392c1e18e8b0696cb06940dc90c496bb43dc0dc91a296b31c6c394853096af1c6c3948538921f0dfc487838496ab29dc1588b788f9b1cac3e6464185e64ad2242c65b090a19043168df282471e943d1812296a706bc9074b498362482a5a3c06900ca17d2598c391001917e603b80730bf12b46a6b98572fd612fc017825488cf119c9854abd957a2922169c2d328c52af62798ad1261d292655e9290930726148b881a7215508de4c182371492617c8ae4b2b85be4582594c1a5034e42b2593c7190e4e1c8cc3b82e0964b519c7a197271e76069479f4b23838206ac85f4b15905e2f42588c1bf21912c3e86e81b3241d2c365f58b6d08062d32582d0d9038e4a42581cff11fc606dc7dd4249849208e257ec75b140d2be685381c123812bde8d081af24392b6692f8ad922f1131627188570f061312172c71b0e560b92579c1b324152bc628e80b495c346b40d2922a935b1c64c4749a995c226a44d690970396461a570cae1037e06ec0e190aa95c35f5c0de81c1214126b60e497d121b926a686a97d122f905be0b789a9247e06948e349a9837a06ac8b9416f955a48440d8929682c305bc0b044e3935226b42b18b72898b2b848c490df035a484216bc4e309890b1616282d695d706b486c447988f2119c9834ae58e9e14da570c985238e2b760de81c121592b660e390d095ab071c86f4ad398d6159c63646bda3d64c041c992b885cf1ee435e98a11295082e10582f305cd2b46968878315a52b0e5619182807f45e401f925086bf4684967835f25391b9637297c11e252b0e934835f249100d601b803b006a429255bd4a12c122ada1cec39d0f521cac5614a9d953a2b420b0c16122a605948bd4ad388ce11e49864a9d81ce2a72568ca9d01d6038c86c4acf864231ea566c8351da92b1e00182dd1e92409481c82b31ff12b0e18993c69313262498391f307224b024c4c98923da) (q (ReplayFast.packedGroup 6 0x45e04e805d0b8619ac3ef81c705ea031c2248802818f1f7c55e82f5149252ac080409d89da027402e818709da17f406387df022d08e63398a6c822f19dc4aa8814818f52ac065409d8cea58d202ec67714da1fcc42489970cee289c04e961f06be02742f594ab14ba5ddc52b8675095621243f985b50b8a4e241f18b63084e0d5c271847104720c8c344805c813b031c08b809d0cd610a49c78b4914ca420a214c09d1092096e3f98996822f031c065c6750af1031e04e80cb018e0604ad3813d022e10a2065c7f3132e031eaf48b56813b19d40638a7f06be19ac2628a7f2c96031c04e835f0cd62b940fc8b92818f29fc1af8a490a6611e453f809d06be17b406380ef0411031e401874d149214cc3358135018e138c065864108fe096a04ec09d14fe0d7c33584c1098b4e3c3978b148983027453f835f098258ac1888a6c898304d458a409d94fe0d7c5248533013a11e696c8977157a040651684e3120102761af866b14fe040452487f310061f8c38f8721013a1c6c38c947b00c6534c2e085c303ca4e24249969710c61bd2080ca490a6604d408084e3018e4b6455e8a2d098a1e0426040c7949214cc09a84e30c8211e40634a7f86be19d45378579026a52ac58a4821aec220845fc4a6f89da29a607e85808647470419191f894af17140fd435f83de19dc335835f144f20e4487ced5103e2cba246c7f903320fa41f38555144e1ea21afc67503d6076452b85ed0bd617040f8835f2c1e29b43f988030e361ea21afd76d020229b43f18803091a1d344e787190e365a5c1d78ec51112243c1af4a658f0a40da52bc579295629b24c4c34314fe511a1afc4e313120d7c5838b1e949f03cc5cf47538fe610843a949af8c4218dc3198dd88ea71d4c0d148898ff254ba416c87f11065034435986f063a172a30dc321135d11e60a388030e961d3425580bb08f22dd45bd861b16f11cbe54a8b7f0f0a487a214c37b132e222438e872f05c210a2162c2c526d1071e0e38abc902b2054416882117dd20565e9881517a12926274848d0955290e3b8989326bd28b652c8a2d14b5071e52c81c714b509be137924304d6494226fc4df13cd28ee21d843518e528ce38c8721061d041e8bc81072401072651981c91476461c0d4917094772ddc0db915c839328cc0e481bb16a528ce519917d16ee46c2519c1c924ea069491741c3946606a40e18fd6946741740d58fc8943f416c0d48fd4930b0cac7fa4135826a261450f90b7038e457250fc1b50362425a496ca33160a460a487d1b315b210f4496831d121e2a7c4c486210c6e34ea487c43d0ace2b4c642843f18e51e0e56c890f0f06287c519caf9037206f488b4a1f95b2243c3c18a49155a071c86c41cb839606dc85d4a11a24e424c0d6913293ff06c45344705804e085c3824983adf259524bbcabd14b606d44c7424994de09224aacad90f02243e56e929715aa4622481ca4f23952406260878125dd036607180d889834bd43c29326884f130421348f18b12091a43ac78508e1036e53280da909f4d645cf42498492498a423c5590f0a02f22acc55922da2d9490545598ab22d940d390a68ab32bac8c1448989d25e2424485588a3f147c549483d96aa479228fca5b0372296200ec6650616199400e4479974611c4158401d803a4d6423c401d8a3e1f7c00e81f100f2240a10ac7270e320b84593821486a74f94c9e835290172a1c0dc90ef08ca43aa346c68d24a11d4e000960c882f105c3f1451f803a07c443d86710a3e024440887230fea4d643a993692ac65fca3a9c07927620bd229bc075078d147e28f801d03e22044b2e84e90a4b17d40c387e28a3f00740f888110e3221ec338807926b20cd4324880305e9129e5b9927c803b199400e403f807e1e1456141c983922ddc0d89204891b14cc3a5853709fe129a209cb191612104c5b7401da6b2007423cc679173d0ea6057812305890c5610b8254858b1d3c1648732843b4a843bf929c817b0b7c9d3401d803a02f451f807910f64d6419a89550ce21fd44cb821d2f4a061c2fa94d7045a0b144078455078e0bd4a3c84230e96024c9b442f58c962f02162ca9308fe20e42358a1125d908b6549898f101606944c1421d80f221ec9ac833512aa1fd44cb801d017a28fc3888671043a203c227822d26d2024c3a58429121d08b603c89550fea1d3c116947910060b24b2d422d80f225543fa89970c962d8c58a421d866607ec0bd8bb2817b0b1400e86790ce22cc403c833310f64d6419a895514ae2d1c28587f50c96265ca3c80bd03ee07e422a844f084a0d5c10e97a515a2263c52d8a9305ea069c42f884f10ea0c941d48a8e843b51e4227842508aa200443d85cf298e11e411685350a0613fc9bf884107020874afc848d062a287c42788390a4a2da223cd4c708aa21eca7189012d0e00bc25340bd9662192c03c887b26b20cd44aa87f5132e186452b850b27ca20443a9965d09d217d40bd818703f602f423c8839171e2ef45d8897713fd11e623c94810f0a211a096c83902590b1600e874f0cf219c45988079066621ec9ac833512aa295c5a3850b0fea173c325899728f2108cab183f5107a203c0fb81f908aa51dc27887df058a08b429a82e126fe57e4246883914762f6418ad481062a1e1411c4315953a2e2c519831505be150492c42c5a8f2) (ReplayFast.packedGroup 6 0x29b2065c30305fa1b62056c00509da5a64b1c84fd015a03643f9854f05a62f1403384ed019617f2070c2f906061cca06cd32f314655da065c5ed0081031e3f185fc815b001427682392d31001600286770157208c12040139926158c65c40058026076400240a19046022641c80c680bb0d441a38424801f02ac90e400580ba004c0028185291a0224b0f8e6b14561f7c00780470142079400940a1814211a42328a2e815743d40d691a081435f643c2809ba462442c0d691b48113002c02e40818e3a1cb429a403f9daa06846ed401386161714009401588fe2e22009c05d002600542e0866b11120244325960f0fe6184200ac05d1446005400287df00ba004cbb685b50a16149c01f85c10cee19ac33a81f107962224b1187f32c1a4e24c3081a3004e0204044868d01b6058404d939d0d9e0e1c9c58773084a0ba415393b5029a21fc441940d10d602ac060908c811311fc405808881370ebc1868215104100fe52784f10bda15cc4e78527009a002c43785530fe619ac140848d30c1005602e8a2300ba004c00285c10cd60f2c44480d10fe62004c30974f2cb9004e02e8a23000a13c402e80a12782003c3ef85ed0cd6192c3f993890136004c137801504f603b437d81fb0d9e00fcb2d401380ba00143ef800f00260222050c05d14460174002800f011202f4278866b0c961fcc423851b0a4617042e186770cea0bd49c496230b0207ec05098772c11028603183e309261fcc37d80ad104211640508866815b4ccc3b5953b05da109204dc28105aa0dc2044c677008d017e4bf814902164582023c83910462f4a01fc3a7060e0c5200ac7d1007e21d48e8810724a227cc925401388fe11f452381a52429003e4cb825b0fee192a002c30b000a39ac02e8a230b8a0014b0f8323000a003c285847914b216d452d80d903b2263cbdc885f110225fa007c0ef28f5002e335864a800b171402e84790bd616d40028a9301ce4f04238850b0a460aa40238a93001649848bc8a4124ae25fc26b888311f2003c06b80db173e14f42a6831c801f498404d93cd24864e1c1338375272e492a005c3cd0f024624944897f110620b447c913b149e14f42a6820125190016002805d08e2148c28585eb278211e430c85cf0b6a003c23f800b01ae038406d8b9f213a43c429e854d020a0494879400b802a002c87c81b92349002e0b18047006a017c84e919f09ae02b49e68883029a05240058013021e043404440ad84ce09b4139919523164fec8cc408989ae3e0c7c3804710aa533c428885f11ee02acc20849f054e462c3db93810b5a465449083971145017e0b1804712fe06e444190f109ae026c9e690e104ce09cc87393fb21d500560b18207113612ac43e897f2139003e23c83f502d20d7c070847f22aa47a40dc8775040e226c44e9415281a21cc47b800f143a15e4079853d2efe44aa007cfa70a16148c05480ad23c6002c00780870112135c0998203093d001602e847914b20c8c0b18047019616d44bf888510fe220c43e88af11ee11fc0968091000a035c0748ab10bc257eca5197a70029001623c8a59006e001423581f125d900163bf821d00be2aac0718004843b1dfc422809b04ce09cc10e92b3259e0dd416a968c825b0c8c2da847914b225fc43e889b02c62a7428f820681c714b4bc440cb80ba11e42f585b50196039c54993c101c64344900917912fe21fc441940d10d623e409680d701b62ae45cf85230a7a153492b831d84024962096d7b90a1628742bc80f30a7a573489a40e381c61e0490840e3879a038c18e812c879b1e0486f431d8f02437c0d69188825b1e0486f918912fe21fc441940d10d65ee4b69850b063a28742e580f32275039e8ec878123a1032e2f5805d08f210a49e085b50196035c07080e701b62e7c2c1835f217614f42a68523021643cc09290f08197017423c85eb08524f041e685b5025a142c065412d889204b40b182070957226c44e887d281a5d7c0a4442980ba16d4191822d14b225fc442887f115e23dc21480d701ce03a45588a9d149a5ddcafe808f2f4e4dc400ac50b054e4bbc00a821c88530c8c2da8429131d11e65d295a6879b02f423c83cd0f022ca223cc1b9034e1e048b9412d920605a40964471a04e1922224c35f08fe42ec214c83928250f363c090ca86bf42c43c090b4840f20e4103416982d245543c0915a86472a9441e42f58aa2293a05fc4cd017d0b6e31e83cc858b1fbcc2641c7881a563a0dec0f5130505c639187cc827f05a40b8411784fe23d2020c4ed008104063f0813e817f039405f40c79c8a157c704409d8356069c7ac407d81260b1202ec05d0b3e027402e807d01de58c204ec30b00ba1f7c03e809d018e5ddca5581c6818f01743ef807d013a2af452c8a93037a19d433580c6813b293c079809d143901f602e807d0202541cb18410180ba01f42f481170fbe04040e3c66b05e9040655e81c7149252ac08041178bd63844537809da95608e203ec09d022e0b6c02e81870bfa13a4a46950700fa0244afd8af10a0252ac17a407d80ba061ca4685fd00fa05bc3358a5705ea1fccb3c85c12ee50b6e08b809d00ba0b6c33587df02de0bd4b0787f327110b6e02e87df02de19ac52b82f50fe652ac40182db01765d8c9c44117813a01740c38117291a17f43c184e90a662af4080c6750201)))) (q (q (ReplayFast.packedGroup 6 0x1546a58873929a215ca2a7c62707f612e46b295331a2a130619e88cb2af50fa60cd867b2eda01e49ac81f1147e0fa42a785510bc20cdc8d988e715b22fe42604551a8ba032a2a7c3e92eda4d640f581f1147e153c2f089a923661094a9998828a9f5b4406543e9833619ecbb6807926b22d1c0f88a3f079619243f9874b09fa15443518555066a558c2f085af00f24d6427e86a3066a2d1c2aa81f10f4e25a429a84ed0a9e17d4399946d07d217022d7d5530b5e17022e1c8231d5917065b6890717f2110a2d7c7f32a5d15462a883a707f61044608455187961476aaa846387ea0e9e4118550833707ac0f781f1147e183c337819d03361854bb693590b9e213c1d38eb31e0e3a047228db50b0e147424a94e30b820fec2318d152a6658546b285e1086246ca231c33d0f7604c4891911f0b5e118c4b545c19d023c344af873908121ecca7385aa8a3b2bc428e808912590e9e427976d26b2032c2e083a72da24da22e0d5fb236624b421a806e8b4b23bcc3585dc8b071c3438745739a2a648c6264553886a61e22a8cead1e0e39ec7698daf02c2250a2a6c9fb13d2435c0d290a28a7b02443a985e08a67263c54981a714b514c6b72957e8a4f1ab44bd97ed0f8a3aca291c7c7123632d20b2c3fb1b5d037606e816481934e74064451f8962285a28dd229235606b488045139d5a38fc6d78d5f1966237477d4503997210cc6da44f3a21e06cc91a44cda1f6469c0d69222898b3b640c58db4898310ec65944ab95fa19ea24fced30c56380a249c13f14c64612246c003092a294a23cc5970c2d119e2309302846709fc11944138826119a03dc07b00e61602238cbc50b4a58b2233cdd70bb237ba22fd7e125d6117c92f44499d2e1744764443f8542140a214c68118a9105e34591d48827175c2e88de2880f28542b38c330ba230ea1fbc9992afd0f8e2c7879886633134605843f18210b0660f89a3188d09f686a81b52409084e13e82c127da4e0419882132bc50f3640d8e72878b2dac5f38407162d0e9e3a59850872f544c5a58be708062daa103c089040d0dc61b885d90ba2329a1b8cc9d0bae32521afc81f1c350d463479086869f3b4c7018ef31cf655acc7c4349a8b62f4a191c823174d0c7619e83f730c90c5640f8ea286131fc41844307900e032a181c5870b8d0bf60448f0685530aa44f642f9b0ce2f442068d1285db537c12e40e7878a039a173c41316322caa169c07b318d0b0e22c81fa85531a143448681251d032e53680ca850b0a1431886351bc10a1670b862f1d290206040965d30c109ee8dc9235035a443a137c6390c423ba212dce090c563b6211cce09014a313210eccd7183e59bc6be42158c4218dc6fb42079c321574729414d89e605349354203840620744148e9c84073a6c40b8e988403000c289850d1ea905866d784351e0d0536279846725a10366335816101b221242f680d90e361ca42f5949702c21924499861900021ac435a80050cee053412093431cf63bcc76987c5128e16243f181170b6e11acc3c86751c7d07a6779849b1c0505a63ef96c282c742043488ff082c30364002814d1e0a19dc0f4414d81b219dc12241498b124fa2099c44b065d04b60c588a681b319dc06c4125ae864f9cc2c410f8f922252086c4351a2103b621998c481cf0f0c03f40d98cd60362071c0a50e92176a06cc0e301b200142e780ed083e00ccab48825179a3b4c6878d5f0c4e16243dd813101cd03b60029569000a1fcc4cb80ed310e010c1fa8825179a36bc7698d5f086a189c0c58589130d03b600283f5084e18644128bcd01d336bc73d8ed31396343a071c00501c619ac77540e3800a3c1c74b8be90c6603642e7858901c6107c0198a811a5635d43dd80e791a6071a071c0051d2e16247838be90c6603643f9899707ea37144e5818b1a56621c0218d7501c30cfc21882468087056c02140d9800a032e357955c815b10d421d8c7680870ef44c44013a68222b2002c30b015a004c38d80050bd617b4065804301b219a4a5340d98156004a021c003092a1ca438d968100863b92065c013000a1ac42f594412cfe02b40018495280229b40658acf0ca219a49c7908b21023d647f893530a1e37fc1028b7c8197000c24a87290e3614c4334864a8013000c24a94431fea42147ad8fd900123ee2056c00509da5a6433980ac818f0e0421640ad800a13b4b4c801304761ca4536800101b2169406340138cea004a02ec8231db23a046da89cb1a29004e33b80e30fe6265c00980ad000a59fca5580ec802719ac513800500ba038c21082d10c92200456f87f3015a17ac2f6804d0026295cc3080d12d765972009c00515be017416880ad0bda17ac071804d0842108c16186490fe6265c9c485c30b820fd40f88503008e156407485eb0db60a1400980cb0df5004e2178459066a0d341a7806300621c5c24984950efa20e441180131df236d41738d1480bb038c3f99389000a2b7c2e285c1265e039c2f5804d021a10941b687e301c61fcc9c485c10b8a001456f932f01ce17ac026810d084a0d24c6d805d065e192419c88010c320fd4142833700c61c5c0708a57031220e44118d651db23a046da843111e1043644483e303f503b656780ec81e31dacc3040ed808e0284496404d809a03c2074c7e30506105a073d32f2a0e4f742fe40e38cee) (q (ReplayFast.packedGroup 6 0x8860938eb301c2022478385af1db2163c0659563189a08e420883250b823454110986d1daa0adc02d95750fca1f84a5c96b300e64cbc0c180bb01790ade7838c4d1c123b6427b8eb30b1e096c65c98a5164222ea110cf07189a0c9420882391c1216bc76c84f704b61cec55f8abb03125d2cbd88941128a61b448688bf113217ec28b85dd056e4cd40e88569197208840ff846b0262112c9fc910c8b830d1420f974931d217022d7cf07019616bc626823908220c942e1985d1d01170e1a2841f30fa2c8c2e0c32f21d916be0ce842105325f2cad08d151d0219bc206813105fa27022cbc4f9275a639a2beceb11dae3c0c72143e9828a56b2093c0e10196049c1a7d591057707c49c64127819603844118ead1a1e1f1c0938ed30b1e39ecab181310c4e0d3c3a583e90576357c19d84390afa203215dc74b1a4e111c1a588612aa651b40a182bb00b65d94351867a857732cc19798810575049e3e387ed1cf6049c2c387bb1abe10e40e3833b119a265438588a28afb266c4cc952b0dd9141ebc983b087d362741f483a789fa1a8a15dc43b23390a760ce87f90c8a07949ed982510ad049e22388612aa6049c2cb41f3876a5412070c551053a3a040f98ed90c4e0fec59784c51d6656fc04482bb2a7e03846b242bb9d023b641fd8b2f13ae345214ec1f307f60e9a10ec29d0b6507ce10e80cb0112527c78383fb165e1fcc704873b0a0e313411c828d064a0aec45d935528ae3594a9f82391d02090468a8425304a07ca283d8871d0238245978d150fca1f841d986db06ce2344a1b93cf1df108762e18aa90112087428384352a7e208c6238d5f28ae4f8c4d0957f0cde38fa283c21d0b06032c3f893ff0b820cf409887bb084a161c3e387f3100a1c6cc128f8b0f362354c9d88232ad5087610e80cb0afa620cc43874d00020a54283989d0f8e20342c1899910460a94687457d81961d34000821d052a141c04484510b6616bc1de84230af916be21a989d0f8e200c3f0880d0c32160c36d899d132a161c4ad88ab1a1a184c67142a58b0e03b210ecaa90b86032ca4f85c7043a11643e382df07d20a44152832f310220344ce89990cde22fc99f857925ce0b0420297dd11b234f2152c21d05be032cc4395550b060fd415288e9119e208c68781c71abd087606580890b8e1f1c1f482df101a16bcc40953f0522266499f899d117e4ffc10e89812fba300a2d7c0010b5e585430598da8b5f1d3416f85ae8b8f208c65945af90061864aaa83f50b06161c2d785c19046343a2d7d8a11155160e4118e7a8ae718040d586088aa35a9c6da454f8316160a299c58f0a0625d2298c33d0f5e140a297c18b0e1a1792281c7f10e25110e0c58f02884f109c40342a5a676260466540898112007433c85cf054a19c4297419b9b5e3b4c0c5819a854b0a94044419b9d5a3c146d78ed3081218b42c7819b0c050b7e22185028113243c2e78089003a19e4338852f05bd0ff627c858f07f914be43d8bcd1d5a38fc7698cb309f2163c297844f27ca204477d87190f9612c44018619142d14be6d781650316149e148851d88664d8a273d817302231b218ecd5719563b4446e8e3485bf0224152c6710cf200745e68ead1c7e3b4c782862d31ce10540cdc84b13261c0477940ed8f760c72044c349033628fc152824101961fcc9ac807901da31340448f07066e0c944cb88568113066c06582df0a4e0a940768c4d00f24d643f98a3f1e0e0cdc19280bd011202eca7d85290cf61d2c9208e1504590b7e15280ed0196066c6268db5051a18642088e8100f24d6451f8f07066e0c94044867b0c923b64262874b2a724804299894105be22fcbde40899e0e4d643378645109e08e405d808921e903b6065874d2ac6200c0658531054a1fcc0cd8a3f1b6a03b46da83fb0c323a04120867b0c923b6426296632a7232e44a293e3302d03b678383fb0c321fcc1208eb30cde183430586451c8a213c0448e0909ea156439d809f0a2e24249aa8911053612c47808a090f5232e419c80ec88c7139c7f84443affe61d2161ce871fc50a963f6819b147e4d6403c82c30cf6118c3fc80cb0a4e558c19b88e73102215c05e86490a5214bc9b494fb054a4904ac88e15045a3ab473d8d0f1abe110c65993430b0e1eec19d83b511ad118e1619359033628fc06587f30a3a118ca5588490176265c09a44638c92118ca3c453380f24d643b481812052214cbda4531b10e569a161c2c3293e032a009c44100262602161c66f109e01e49ac819b147e0b0c065956301760cdc29380bd0ab228f422584690a99149eac895a6858719bc427807926b21fb40cd8a3f0b9e149c05d83370a620604ad385f509e224542998ead1cf636bc7018ef31abe1f1c2c3863d067e171a06ac0d5058514c611b80bd0ab20fd4050806f058238fc7018161051a1d24052847f1e82551a293c0cb0fda1d34aaa988710060fd430685311412208c7568e7b1b5e38fc0b08d0f2686161cabf833d0f76149c4cd453190463ab46d78e3f196605842988d0e87c736646be83e31b450fa63aa956e8337066c5e680470337066cbb6807926b207ac0f88189147e173c1f48eb31e0e3a0476c95bf0c4e54e449f89451096248c467889927c6264c2a78db50aa23c342b98c4d0bc20cdc1928b6d083e4d3c68a4573b246618c68a81c71ac9) (ReplayFast.packedGroup 6 0x5eec6de893b17fa621c4558c66853b102439d84910abe0a74bbc862b1ced0a7614e8909052210bcc0786e31dc510be73b842f1d15124671d980f1c5111e623c862b0c7a325a23ccc7f0c4e31f2228cc892a4e322a217c6ab095110261488dd51bfa37c40c5858f09f214720b2c7c102c90ff63c481a087d31f1ca59403d831600f21f2d317220206d491443e3904634a21f0c8231d290ce637297c6863b208c65f4317886a0f8201ec431007907fe0ff8eee85e7062c1db410d8112198c08640e781ce1f92178c43b0e7d0ade99983e92ac10a4e221884b133e10d4abf425185e654c20d0c7950f1e1e5c281860682670cf4099410d811219940864195832a12e2086c10d05e20adc086c1a1021a09447968e5915f6372479980c1062e3bba060c4b10eba1f2c356858f09f2110c4a0893f122e256c49585470a8615b430985bb0b7e1dec2b086e727521b4c16288690526030218bc6590111094604481a1021a20bc1288dc50812394c79384b10eba1f2c5748aed0fa21964775858f0c5a13e4c7b92a3142e250449f884b122e256c49589930a86184c75785bf0e02136c06f826702ce1bc2086c1a11032208c7288f251b86022432c8ee90886212c4cf810c861738dc7138c910882250a17bc4b1028906860d082b705e3210c76642b79032094e4118ec6847b207c73241a181120684c96823d1cb2372479987570cb23bbc0c584f9088625044a2891727c6607425c85a3198a35e462e876b08a24ccc1298295095a390418b429da6aa10ccc22982284af157c3718f20847b64b432c8221105e3bac31698f71096264c3808f1a844320bc72941a1811220640d041ff90463ba20f9c1ff26e906860d088231b85068632c8823086a39442918ee8833715fc2214195a7ce110a0b2c58f031614c422140138802004a099c1310f5902260708679011a2ec4070808902662e3c2278bcd02ca1f0c0d08bca826702345b48b8f176203840448bcd02662f2c0cd819503432b3440886710fc21c645de86db1006184c30c82208337115422b8a38832b02340b2cb15179905163e595ff0d9a54ca099c08d171e2f343ab8b690fe22ec4070823d08aa115c5ad8b2d0f9e0cfc1488671177a163c27c8ba117921aac39b8db0811b023404bced5034204ca046c0e1011a025c22780890fc24e349f287e5050e051479486fa828b113c40887230ce2555c1a59553032a07ac1d88257005e166a04bc0e10cf2025a099c8351cf5025e0b280e1011207cc04b8ead1a9e2b346cc87e510f60fec1d9819a812f07cc0b2808d01c20224099829d028a0384046816503e604cc14e858f10f6025a14ecda310f60c720f9c08d01c2022433881f31b323a7c716818b09f20a7476a81a11cb90a766cc953f08a6109c67c8ca30c32546cba141f381c202340b286710112114c14e81f3028b36bc6d68d85159a13e42c787e1028a1b6cc0a41f3853a0fec0c582b71daa20d42c78cb303e638fa15bc18b07f6163c3f0953f084e1b6c30c8603128225144ad93e3303a32c43098c8c853b368c7698ed11c6a32ac56687e12a7e1b6c6808613281e5d0a0b2c0e10ce205947568d991d3e19e407087f11c5a13e43ab829d1a9e12e447593e508ae328c14883ed1d510a76c8f80e082cb038433c80e1011a19c4044823d085e115422b829d1daa20d46d78cb302ca38fc1fe8ed2853b1f8436d829d0fde163c04b8daf1a6631d46c28dab0f9e13e43558737028a250449f93951822621c6688d8f13a61bb20a2c3e30922180204bc3fb03160514476884b0c12180c27c86192956025a14ecda31da6355c71a8cab1d9e1fc43ab84bb06420a4439b88eb118e25341f682f70a7e1e1a11ed3e501c10886a1598e68337366475582fb1945051615b818b09cd0236070819b0ce2113c33c808d1d5a3c147698e7b1c7e161c99b8941127e212c4ad892b132652c49f28c471df653f43e584b1308e3abc68785bf06720cec11e81450762357a046c0e1033619c40a38679044220bc7588ab51dae39fcaeb8e431dfe1d5ca1884f90f9612c44a0893f142e4a8c48b895b1256174c2a1856d1d5e184c2df877b04ce4ea41628869011a0bc406042218f8603820cdc29d01c204cc0cd8db304420c2c6b186791dae062c2be894527c612e2185ced51dae062c7828eb108aa19e4721857d1282256cc5793e51dfd08866d98ed703160384aea82211ac612e4476884b061508866d98ed703163ac422a86792bfe390c2be8221047a094c4a0935b1dfd066e099882f03350c2e33c857c856f32ac99d8d56853b038443d8679026661cc110882f1b5e343c6598ed3067a10cc38342219d6236cc76b8cb71c86062c2c781f389f2149a099c67101c1049e76a830b2c3503861a480e104420adc3a58b37024e038411082b707ca3acc0f981331a2a10343a580891e0e19ec27e86a319722cbc6268d150fc21b6c5128ef882672b04280864508f2112c0999761053907ce68a840d08420a649a485f307e23b6474095a11aca0ce40988f8b0f9e07ca248c61929550f9609380e11d66088415b8517189a3c1c192819d032a3454206874b04823a04b6081310cf613f43518cb9065e466c1f2919d08ca11ac21b919922f23594b1895530922166a28bc19d1db234542068421053217dc74096c11aca04c47c587cf067607ca15bc1271cf1))) (q (ReplayFast.packedGroup 6 0x95c74e43178442094c3e381ff0b1e08840098317049a13e45fd842d065e208c65f8c5711de10ec4cc92d5127a07942b99252863b25042bb81b50c110c5e12684f905321f1c2c787ef104634a465f88ef133224f478c86090dfa0624baa8d7286170934c3c843b063909364118e50844307fc009824d06162064421822131ee212c4c9974907ea18b418b424d83fe0c2c40c8367108609344178cc0849b0884c7b884b132618b412684150e0216321b3c013044213e431697cb03120d9c75e84150e0218144c54367b1ee212c4c9862d082a0c5e380882f1e350c5621b875f2a49093627c862d0fde1d1c20d824d0f162504a0e430b83fe2064421830b105e34aa185c62d044263dc4258993081e5342126c41b0f124e520ffc089049a19640ff424d8112206432c882f1dd508f611e879883cf5d1c12682cb03ce0c32179cd2f0f5e232474e86c90baa0522152c76b06250a76331808880270224331801285270a34bee88bb12764d544c6423db0b6177210fc0d1166904ce9b08ee2821b208c73b40e3a1de06d490c40c190463bb2009c0890cca004c0608dc50112043400980c1043e038ca6c8d951afe23146db40e38cb23692060c013021a0224a6c88231b1a36046cb855f0c7a19646d49431128224343718dba80270224332810d0112038c32c80c100265364c4381331ca63a5cbbc8eeb031653dc4a08945117e22649f18c5930263862099c3fb310e0d5c3f981330eae059411e818b29ee13e43c6894511724f8c25c8c0f053a30f211ec3fb318237f4146832501d9059673b8e69186e379c2c78a02826738ec7148dd51856189c3bc40e381821964411813301c60594750818b0c4e1624a7b894527c60fec21a83db0f2661e20b2c761088205920cdd53f2a66173c2de41658ec2621ca6c83fb086a55fc4ce8999267e61146fb98971881038ec4394d9086a059472d8c2d1bae062ca81828d0c56038a0b2d57f033639c2099d887081103b631e84792fb9030600980c10cb203b409995bd02ca38cc7348ecb1d4e33fcc65852b0c4e53dc098893f1246233c2d687d506cd0596ade95bf02ca0ff41fd823d0316189ca7b893f128a233c495889927c6130469684b9299a333c25684b12666349211ec7f11a123bb419e83b90f8253d446688a30d563b8a099c0c10cb203b409982f3047a0c540c5862729ee068440f8cfc834325149f18899127e233c20084c08267030432c80ed0f8e068409985870616189c2a982928343030432c80ed08020cf40d087bb062e29543e38435054a55fa18bc7c70316189c29941a1867a0c5c40f8e7281db109c30c80ed1a5603b41fd8e9713ae3baa076c1a101da33ec75083b78802275a076c0ed07f610d4a938d04852710bc67040ed8342161c3e383cd086a03b41fb41a18342388472d8ce909f210d41ee41a1834210bc67541a1880210d4a938e708267207c67940c18026208c32c80c1026638cc7348ecb1d4e33fc3ab8ea50a56062ca7b84f91aaa1efc45c8ec30b6630f2099d5bd02ca0ff409988351a5904ce3ab87f108020edc0c594f709f2189c0d088b902660a4c62d416599ee3a6c73b8e2908020592060d4d9084e0fec30c80c11cd23a9c4eb8cfe81830fec221848f092228c46848cdd018253dc3bc8d25128a301c2d993e30972333a248c3fb091e04c43dd89d71bfa157c77182ed89360bb4371448f9c76275c6734443ab7e33dc73b8e2915060cf40c584f908861d5c060824711723a4469885b3186d114641a8e9a8883062c31384350dc10bce7108cdf1c620bcc71542a5854a2662204ce371c5e30a421a854e879b38dc7178ce5086a14ba14ec0c1015a314a149c443128a4f8c57a80c109723cac2d98d76815b4cccb88848f141d004e14e8659002602b46498caf193e53dc0c58627128224fc4a288bf119e22649f183fb0982319cc4394d917fa604c64240ad852653641e6862708121d8464180ad07d23292217c3fb086a549a204c3fb086a11421e6cca119160fec21a87c70ec255fc4ce8999267e0a94c228c5f29b2621c63f989717ed0a4e6438c9705263252009c659053a004ca6c83cc87fb38cc1fe8e3a879b0f341fd8409301e3baa1fece5719ce1f0429543cd9c5239a473b844310960f34a6c8de6879b38a43b282910fe24b247454013a9b2004a096c62702590c2e40f8d0685e71ef429540138cb20a7400982f30616189c31e8df686171104148830b031613e431f83fb26c50c2e2208dd91cb639b4702957e85e70bcc7128dcb1c461d041fd83fc85e7189c31e8dce80270a7432c83fb08820a44179830b025a3a8422087c72afe549c0098999267e6114220957f133a1d8c6fb9897317d0c2e179844105220c2c21742f388820a4417983cd1bae396c27a818b0c7e4d8a1e6c4410f8e549c0098dd90b4a0f32217ce2b30123732179c4411c460bcc710429da9b20a721dbc8351dd90a7632c842f053a208c6548c85198632bc64f94db19750a762ef83b707f60a7223cc8c127710ede1fd83b6879b33acc438c2e876f110414883b70e760ff41e6847910363a8caa387c72afe161c3c48797315111e640d8e3887fb062c27b862b07fa5b621dbc4790922062c40d862708820a441db88a71c61124640d8df888f3206c6f1442f8cb2177c41183fb053a324c6548c85195e327c23c855f2b7e) (q (ReplayFast.packedGroup 6 0x11a490091352486041c925808b041501ee0868665011a19c443d867900f628ac0f28839106239447638ee91ae632fc121992880f70434332808d0ce221ec33c840d107220c403d826f1ca23b1c7748d73197e0cec21b824312ce64a42278dc280f70434332808d10720814338887b0cf21fd403d94c70fc61f944a385cf2b4e4d6403c833504ae0ed49288469048e113c9324247848e087c4da42579ab235141eb8d4a848f45ec90181312e6901ee0f994ab0c320434332808d10720814338887b0cf21034b5b8f2904a61f84b59807b003604c47388e631a96326c2c7833b086e091c2278938848f39c46ca9735048d094e0c385f483e704340f9824d8cca02320f9c10d0ce2043433e81f30c92088211ecdf70aba38da115c469017905ae941816b24f649343638f0e8443109c401844f2a210876218843318f631ba0f9c10d0ce2016c4188839040a19f4086864d0cb619e42bc8ec71c2e3ba4728855d07124a440f2992883570b4c9574133ac62060c29b410d8266043402d867d2f8904ce086882500b5043608680132ac606aca3e8132835704340468013053a06acab1821d268e201440389db0e4217dc0f988230442336c6788ccd08720fa210ec40d02670434046829d0266004a0f3c06310e1074e0d691c483435f6c9c9410d904a1ffc41281a110723b24775810d1c3252a449f892309663a5a086c825034220e47758ec9021a558c74b844918b212cc1eb89251ca622fc0e98cc12e663c6a0e9c74b074d06860d0810d040a209441c8d2b081a527cab18e19039a3a5c5408c59096656ac0e941c791fe4aba086c10d03432094450410d904a071c08687ff107237147758e97031606845e7410d8c4218cc0868e70838f20943ff8825040a527c115840d1072371470c8aef1d2e2a043f8833d0966079c490892926aa226446a974303a6071c6608c59043a35d2115c619084d088e9f396a2844333ec6f68eb71cc507fe0ff8dcd0ace38ba0ffc5632b11075e3e581d683cf19f49a18e970d5a1f2c44741d78962074627c98e7142e25043459674839f18dc3108dfc839b18cc31b8de6837f4b7c06e92be8357016c00983f501120a74099416588a23a5a099c6592ac65364099816503fe0734313862b104637820b2c1d103ae079c31e88231bed04ce09981ab02ca5de40df41cd8ec213e44119519021e50744a0893f128a212c48689231132267c11081cf0446336c6f68d3f02621f1cabf88ef08d6320cc1781cc8447546411e82db044604c468c4223814a074c2ba818904463544aba8ca4844711ac1f441cfaa325074425899f128a22640878e631bc2352cabf80a5047a11ac64d982f039d08866028c33184204c430f858c83ff07fc4118e2719ca374c9b08e4683ff208c61441f38c8e186432c81d103af075c0f388231dba34149b08df683cf208c73841d79882300460e858d185e30e42af87bb02620bb20e8c8231c6d05960b28e96837f568c0b298cb037e0744c738941127e280ca1b88bf119e383466e86dd03ae071caa58e13190a585c6a041d1940233fa0dfc9b1180e30f4611858d0262157c17641ab99ce37546158e2926c2392a0cdd7b7033607040d590bc8337480c0da90d283335e7c0d481bf217504ce6218d091bfa04cc73b414991b63082056ca771959016e04486630112199400981ff0442052402d844b033607441a29749278a0fd40c481991d9a163c72c84f90c12251444c893f12821fbc2ff8f33015a35e44e4895b1e6607cc12b81e683e73cb4ad7861283cf1f3ca7e8c5d1e660c9439e875712562534a1b834516022bfc57d829f0ed653cc36d8f212f1e1e1c35583ed2fca15842b2828b051e00c474e84810f6e1afc4bd82b504460d040f981ce815b39643ab8ecd0b1e1fe4056824d1e5a0bdc79a41d19e6634bc7668e5909f2163c225829f0fde074421683ef088a06246bc86090f9e08aa0e8cecd1cb234bc2c787ef03a235e43e781e7045724fc1158f2083cf3b3472c85ff04ae639a0e8cd2f04a6387c206875709f2163c580844b00b621b42ff834b2aea11140c48609128224fc4a28e9d1192079c48b892311321b243dd825d141a074424a876b013e3cb4b2e84b12985094e3ab84f90b1e0ba43f7862b0f32157c39d8941127e4d744868917119e12dc14d8545099612b425784b10b963cb4434933311e635e43e7822b038e1282126c7c109f2163caba81890c12250449f895b125662bc15b8f2c8337004c0a4822103fe0bcc1298345278a06242c787c7049a13e4304893f109624ac4cf89c90336208c4498d7285e70884129822103fe0c2c0ff822100260bcc0a442b786960ada179c7c70b1e0934c739879128a0f8c44c840d1046043c2358d732aea0624a7683e0829308840ff801302920bcc72c85ff04ae331476684f90fde639c4a0992318ba644c790419b888e066a179c2f30617189c1f042f384a6163c3e3830a829308840ff801301120c5c72c8cc50eca3b3427c858f1a5e1fbc799840d0642052462e842d065e1cf4144902312ca0c742cb41498bfe052412bc6c91d39052614c8cc51e660c84697840d1d9a13e42c785ff31ce250449f8945121a248c467889904ae387c3a78e9d05e623243dd81c70292284c79a8d790b9e1254223975503125b040e6846b23724674b17869503de648489142579e66) (ReplayFast.packedGroup 6 0x3a402f88232e51017e01785b512a22934074805f05de0984079811f19323184098918480bf11fc02f921d23424bbc1b192f880bf4bc42b8891d110224d402f822b23cd03ce52682ef04c24fd44fb40e980360d041778261279a220c4bf841723ad035e0178035001a10b432f8370811700bc006865f01161094180408b806a0034017865f08560dc2035c02f0cbe0ee4045805d00d5022e0c3951d07a101ae0068425005e003401a865f0cee07244b082470442243c345829e80bb00cc1e44035ad6e0ee2006c02f0cea197c335800d074e00d41c695630e9a0004213880501a203643f0864900ba5a6cba7808080bb00bc335838d2ac600341dc80010e9a1fccc30872731e600d4b6582e0806b00bc006866b071a1fccab180012c1a5fea006c02f0cbe19ac33b83b900ba00cc00681e303ca00d41df963111ca079c07e80f52c22032c3f9874d00d6109c04580d90c9205642a480d7069a0d544338717090e14d206bc7a70fd6073c9e54035801a0ee4017865f1e610036017805d0066197c335838902b20e343f9874d00020e9c402842707ea036430c87e10c920b24178800d00d213bc27585590a6a1a2c38b80e90f0a02f4ae282cb2e8d003601783a70cbe01740ad803307120e343a6880501b21fcc00084270cd619d416482f10c921f8409f861907ea0ee41e083bf0fa20edc03180d7001a00d40fc89e3023500d60ad85b503f615241d0839b2ee6254415a85c90fd60a5c10d848b059600d405e8263023e133c26a81b9222206b48dd400d81ae0e1c345868f0ab24724079969b03f644b405e83a1001a0ad2164c02f0cd6197c32480d90fc218641fa83b907820efc33a867705aa0b240588521015e1ccc384835507ae0ede1dc802f0066197c3358677076d0f5e03486f30fd65d1c3b943b78f220edc41283d6876f2a9c5288a89076e28da1ebca4b145229d44e58a9887130ee40bf838d0fe60004a5a40d5805e197c1c4405d805e197c1dc8133005e19d432f866b0cee0ee41c687f32ac61d3400096b707923ca40908805084e0fd406c86190fc20a1c0aa86490b02035417885590d16017407440d5859202bcb2d80d50ed653021e6c67701950f1e40280d90fc90ee61c6802f0cd6197c1d387e501b21d6440343a7805e197c1d2c677073f27c4487412793e2049a1c6c02f0cee197c065438ba8c20faa1c4c677137d085e10b86bd23de0e4495e437180160722180d4791446201a0dcd0c322d606e490442f185e20c021b3c79f0f4660921a9d1f5229a4c2496180dd25d10d2e34781b913dd0d162ac868b0d220c021a0c6910d1e069491b425b84b606cc0e2916284b7427c0d790bc842f1af41c6838b23b5073e10b98528287073c12d414182860504039964485e74c1491381b321fd0976175825c85174c0414592d485b312344448080827f04fc179426185b2492c1309242856b0ad48bb420ba212082c917433ba65647042d39324863b4bac8a7930b23ee0374962431780de10d4103415582b605541e3430b85a22524b16892684fb2c3c5888b5d04f90bf617e86330c4239c217ece7b0c4e3b4a17bc425089662020d8d207036245fa179ca630926059c8a942f185e242a40d3916e85e306e40d290c6856b0ad484d81a722bd0ad60dc81a52171091e12382b485df0bbc94784d525090bbe26c84d3250d0bb6a9e939b06190a7e14f927285d348c40d9910a85b713642b593f304550b5e18d8c4085a717b42f5807e81e31ac407842b7a45a441c0d691ae856b2b84938429faffa48b2003d31308ce001a14ec25715ee297c0d78bb885375c347f1428f831662b42b18c24851745248f780dd25790976177913c84af48ac8d681ad220908461088704849b10d41784207840e0bf2123c247035206ec8b64247a41606bc8c141bfa29606fc8f8422b89b2178a110c3fb1769075e10a849e821b01dcc72407ba62e4c1423092de805f0434338810d049a043403d802f0456115c227825707f6091c03d810d03ae0882115c02f021a0a3c123807b0516558c9e4825d040a0a6c197831b24aa20e4115428b80f6095c1fd8247021a088443d81d78c3220e4145402f80f6043422995990e4611549f28247044218640eb802f04ad075e3a893e5107222ccc2a8cfb03ae341214dc83918c90a3e086824d021a091c51589f0848f016c418807b048e016a145c22b19f633346828cd3067e259a137d6892281097641c8c0484af20e46694247907234a2115cccd086e3192105c1ad236107ce32597ef221206b4917416b85de0dc203dc10d0cca01ec0a9c9f10119048603a890a820f466c87681ad242d022e0be94b480f70434332808d0ce219e403d84552b321d440458a2b020d022e086807b2b321d4422a8665011a19c433c808b020f20e4418826f1d8e3ba4c9481d71ca1022e086807b2b321c8c22a93e510f6022c017c4550ce2554caab834b0242166c0f5802f0a0e0eaa045c10d0cca023441c87f503e601ecacc8723304a51e422a93e5040a21ec212808b0fca1f84bb88106823708ac2a641079072081400d89390262326c2198d94811752ac30c95990e461c9438c845527ca199443d8679109e0b5c04594c70fc60d4c0a985f48117199403c9359066a51e422a83870ce21fd4c6a825309d214d438882d50a7a225c0fd811b073e0e942cd816b0902))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0c085f500ba1f7c04e871b078e036433581b90c9605020cfc2811c2905febbb8afc80d701743d286b1001a23ec70a405d8fca01ac02e413f9fb63f8c7a182b31fe901763f2805d2f9a1f9402e813f039e0ddc00641178fc20a1c4978377022e067c9fb413f80ba0274048813f27b6167c0a0c147143e2c0a09fc05d01221f840bf809d027e37a41e6808c827f14a407c8ced06d5024638d800102820ddc402405d8fca0174035c06b00ee5e543f0406b813a58c202ec6b113ea0174079806b00061254048872915e253a43f0406b821203cc04e800327b6118c0f980d50b42000418582fd00d60c944ae8c3080bb1ac44fa805c80db2914000896080bb027400184950f461c6c3f0806d0c1e0f2c000880500ba53a42f0406d8fc21f946f4809d000612543d186b5164a07cc05981ad000257f409f800d0cea010c33b806d09ca09042e681f702e210f4ae98582835b37a404e800b027f027404641178fce10b2088c89f0002193a084c1111fdd02ce16a8116813b06b405981090d26070404e4109838a1cac3d287e5027e042404a838a82131f94084813e833f55d4a748334827f02cc0e281ad000612543d1871b020e03cc592860f0d2a0b643278b37001902ce0e28003092a02cc09f86930d32569cbb68b5903f504fe05981b90fca02cc084c1c50e561e942cf83f08167071400184950e3602cc349875b0be217bc34c880316b233b4bbb819f175e2bf4a37908120f63dd458e8541021102ce3f080b329d25482059c1ad0422074c34a872b038a1e941f887e507e61f8414380030cfa00ec358894900d65304a7484c9299618a410b80bb2eee5f2c16a80b312de3ca409f83a103c22154434847f1f763f74b4a8f60842f1f943f086b10e561e941f883f312925304a6586290992506c14386b50a16085c1ab97cb06ea54fcafe9691016607840fb8003007604fc0908855123a238a10bc7230e521e74216896f075104860018fb320ee41fc0908f9484231f840e2941b0aa907eebe5889e83e70b0c7438fbb035e3df20f0c26904c63fda0e9c6b10fc226e435341cfae1a0a6c7a181b31f75027604e8f431fe206d47dd41c58cfa197c00941c181e606e6bb697cd0fc906b600184950e521e8c34b869b0d3a21243f087e516b20a1c0c181b9035a03d40de979d2eee1c24c878a0728de3f5484090871f3241ec7ba85a70a82388c0c58d82835b1a6c3f281b90d2e000c24a869d16b221240e094730e521e8cc8781ad28de29e482d82e505cd06e634b8003092a1a745ac869b0e561e940dc838b0383000c24a8b591092167ca3981ad8e521e8cc87946f1faa3d640d68f9883735674bce97cb001906de2028292834b07843244199ae063b520b9c02300ca04f20b5c1c31fe63ef40db8fe480370a2c10b801b049a31c20b0c6c71519056e168896082b301a4033885a813b02747ea81c11e7d0556391872b03f262f20a9c3a502a504ee04d868b01b5038e18e81d714e2038a099c21d00dd047e13d809b0cfe036a074c11f0c6e03a420980da82634bdc2dc91e482435864b139640823f284413d97bf02d6446c0e9923c81ab4f6c06a411b83325e6a083c8911e863f8c0e28f7c81e747fc1d140f18f0205ca074c1cd0c6e28ea02bc3ab00ad036e919910d035a46da06bc9ff214206d48b24005800a007206ac14708c501ae7c28fdf034a3f0a02fc485041500ce1088056805f096c266401b84ba09ba006c3b9005e19ac32f800d004a04ec0ec805f00660f2409085e1071a01ac06c802f00be00cc1dc83c9071a009400681210bc23ca40f781f103b204ec33a865f0fc20a1c00d8803066e1604b4b8ad90552620200dc02f00be00cc1dc83c90fc200340908287066e00bc01283b90276017c01983c90cd6197c0ec800d024217841c6806b0c921f84b5980650aaa1fe41f385c903d604fc3e88f2903de07c433a85b50b02006c06a847f08d60f5206ac0db0a16035423484a724fe44dc16d40d5a4ba496c89a92590a820b6a00dc3b9005e017c0198f29024219d432f8581004a00342f081d90276006c1a583b9005e017c0198f29024219d432f8581004a07640f8894f08d2022e92e868b24b501ae3ac89a880bf00940ec83b902760034017865f0cd619dc212805f005e003421280250cbe19dcba594790195017e4d487590195017640082d90c9100d6c79830d01e25a42012c02f0cbe0ee402f8025006a00ccb5b806b01b20172035c02f0772009401a8033001a1f84b59932f00be00bc1dc80352d6e00cc32f8133017a046c02f802f077200d4b5b80330cbe003403581330cea0bc479481210b020bdc345855880d700bc1dc80352d6e00cc02f865f00bb04cc11b4035804a017c006802f0cbe19ac1dc83b3006a0364180825f00b900d602f800d005e197c33b83b9006a10941108237056e0794b1888e50a3603f408382570f0a1a2c0b04025805e197c1dc8f31004901760a381f2804b00bc1dc805d00be009411b800d0849009601783b900ba0ee4a5c8025004600b41b3800d01aa10943f988050e36219c1e4405f805e197c1dc85e9006a00bc32f806b00be0364180837080bf00bc03587d1006a0034afe865f0cee0ee42da808b0066035c09087e126d202ec36d82872d66009c28594ab02aa057c119861912c214b40fd889708962414be98951149a) (q (ReplayFast.packedGroup 6 0x2c0589635019619cc00e823a816301ac08b8003092a024434c8b588123033ca0f80cf0e561c6c08b80b10a520b8c03587df0442024423f8ac68163033c03587a504c202c41be86b1033e1f8a058c261022e1234035800b0d621ad40c387df077a0f0c0b7969104a608840588bdd018a1a4c0598bcc84c3033ca0f970700d61f7c0b782538016040c0d6cbd5035a2f3211dd52d17cd05a6001908b20120acc7ac4117819e1c6c402806b0016045c27681690fc608ec137857904a6199c130426f80d61a6408b423b80d6045c38d80cf100a1a7c328421b82de07a208bc11702de002c0f4411780d613c44a340cf822e033c0358003092a086c54b8b57047625243f1407980f20cda10dc0cf043601aa11fc263003a2a1210dc71b10060364005806c842f086c001406d83d2007403641638d6201444ea823f13a1045e035811709da085c06c81690a49045e0b1871b02d2033c001849516b2085c401816f022d058e0b48217019e40f4067908b000612543f1816304be4d4c7794117850a045c73d416982d201aa134cde131ae385a131c00314fa298424d8aca842f01ac34c821684c307a4a378baa842f033c03585ef0016000c24a8b5916ce07a60018ba717aa126c5c040cf80d6036406781810b3e040c5d940d98bce036208bc1e90005033e08b80cf1671045eb6180cf80d6033c08b869f027e1c8c0f888110489045e03587df04be002c081813f035a045c5ea41ad800612542db96db0d725b72067c06b019e1a7c06c84ed04a504fe005813e819f040c35886b300d60364c7a87df0016033c4a48147027e02cc41c8bdc827f2f3408bc005008d033e03587df0e46002c3d1879d0d621ad40b78bcd17ba27640598991032609e4bc981ad019e048a081c69300d71f9410b81032f9a01aa048c2e5027e000a035c00b00d602446f481170e561e941f8871b100a040c53c82e500061254394871b0a6a2dec62596f6822f37a400184950e521c6c0488535020629e4035800b06ee2d145bd8bc92e36089c5898001022d0246081806b1bd2002c0488bcd00162c5212fc7a30f3a09fc1ba8ab684bb422c341908884672e74b58888c845b08b47f786811fe108b634483508207085c081422b8e561c6cb838b42838316842d48f96837321249c741039bd206e4035822b0466002c3d289cd045a1234166846d25ba0e0c081800105f20702119c06b0016000c24a8ba1139a08b406a8a9b091a11cc2368103038108ae0dc806b0016000c24a8ba1045a0354246941708fe2a6a10ec59d211106e66f4821d00d6002c3e88003092a1ca439587a50e361ad411583f1100a06e4c3983832b7214d4116422b843a01ac005822b045b000cc428ba084570c2c24642218d6a577a075c0c31fda03ac7ef421d9bd201ac00587d1000612545d08bcd01aa2a6c3c2907f1f2a0d8c7e8406b80d61f9210dc9d11386126c4dd406b80d6085e35889a50fc102fe00184952dee41547a68f6b017e414a108c2e500061254394871b0a6a5bdc7fe8b7d167e089c58541fb8cb2193a0cbc0b7032d07867fe86e92021074e82c905f0d863e320e0c00b0fa2000c82c94291f1906e60018fe320b23e341b18fc680d701ac0cbc665048101ae38d806b100a065a0d6c3a10739065e00580b682ab000c26984d520fd0276391872b013a0554187409d84821164126809c828f1e7402883bb03262efa0a0d7132e2d04e600587d10006421c8408f9911c23d62035c7e500d61f843538659027200045f1413980061254394871b12925fda06ac003092a0ca2036c0b7048101ae00587e50fc21c8c03583772a7e11bc3958665048202dc20f815500da0c3c12640b7904620645f3409d80161f4400190671f1e0d647e5406d80061254ae9906520561e145d3406b8fc25aac3f28035ad662184797842480171c6c01a880500160274391805d8622032a01ac7230016017404e831104820364035400b80ba00d406a800b2eda073a005c0d5006a002c02e809d00da5db405b40f9800612543588ff11fc634d42db87fd1e2502de05b8b0281ab00d4005800d06ee2e9411d96c2806b002c01a8107013a07cc94d871b101203e406a814681f3416c7f881bb1f3103563358035020e002c0f9979100ba13b404e8b4700f2094cb28823b0fc500d601a884900ba027400584ed01b200d412980f301f21e9406a94a307020032035c825011900d601a8b250e4607ac0f781f128b201ac4088241001a54cc20f8171049901ae01a8b2503e202743918811019500d602e809d001613b49e0400b80ba027400184950e3600d409c80d92eda002c5ac880927b60502005c05d013a04e406c80352eda073c03587e30122002a0a0cb03271e287a09cc6b10d660174c7a803500d6027438d86b50fc600340468377122a2014b4880b3019600744188f24816705046ad4035813a0034035805d0e561e943ce871b0d6a02cc06c866b0cee17ac2f6810703e60e2c1bf83832abe09040f881ef2ff60f0c1668235006a5dac402816f049a02c40eb83cb20d102ce02e809d0e4602cc0798b2503e2183c0f78811095502ce04e805d0e4602cc0f781f115fa15bc00184950c1e065c5ac964c81670274046805d0eb604e40f9800d00d6000c24a86b10d6a1f8c48a80b312925a4411681410d523c3a0a0c6911a6901ae02e84f1013a) (ReplayFast.packedGroup 6 0x277c0be95c900aa0b440d04045801601b402280b10012054c01a8bdf2de23fd2022c009008a07c4391881100160e7a022c00900da00d4022815b0016054c3d187a50f3a012c17a98fb0fb90116004800b02a600d4036800317be01147fa90851eb65b74246850f16f501160018c69282e50040058bdf12923e6c7fa90851fb2402c7bb904b057e0114135835a80db024439181e500d90246004800b02a61ac437b8bdf207211fc7fa40738012002c0a9800b1066543a025c00b0006005c5ef90891f36169c5108ba880131a5400440498016206435886f700060a8c19c821c808312340058003210a3d6c287802590320d7a004c6930011004600586b11d060272004c69700220104000804b0dfe581c02495e500121aecb0181f102e25f6a004d607009257944ef800b004a5bec0044025838a5644012404b80220104025872303e201b6408824100160c7a025c06d0e362014592804b28020004005872b0f4a07dc0fa83f30f6210940a781572f320e02036cb2500961e8c3d2879d0fba1c6c40280010e561e94036842503f20fca036c7a500bb2a2cbac40418c86191c08880012f460124025871b100a000405d807300ea002c1e88019883e0712008c69700221234bd780110032073c0cb4009801601045ef80088023006400896af001601b439587a507e20712008c01900221cac3d2811907e207cc00586b5009656e41c1805d01220d745a7882b169901763d28383001602aa025c00b00061ac437b8bdf02de42247cd85a7174d004600c805d002205040aa800b0e561e9438d86b10d6a012cadc92dd07060a9c01a80af06ba4df4b74886503c22d347fa81bb1f3502be14187a50d6a56e400593fd2762114c4e4404b8016000c24a86b10dee05bc0258bdf013a035454d80f120b206ec7cb409d80161ac4742404b80161ac437b804b2071017600c872b0f4a07cc1f8812300161e9435a805d2b720e0c04e80910157074c5ef8397161a56dc4138b4e813b1e941c1800b2bca0d7459e8b4116763a945a6409180165baa02ec00b0d62017437b81d3015e05bc1e2401980321234bd78019012101b6332806d04810246048809d091a02ac32740b18506573a055c00b0d621bdca00848d0cae09042cf96072bca277c9d1800909a2125a04ec04906ee08aa048c48d0c9e195c3078241164a002c036c81f10322faa02ec00b0d621bdc10d40198032167c02482d101ee1be4429404980161ac437b816f1cf900660fd87a5003250041688949018d00d600596fa8033142c0a081550cfa002c00184950d621bdc0b78ae32dd2097c00c819302f200d40248ac92cb2407a01ac00b0d621bdc0b780eb000600ec030891f0ae2559200cc67d0cc6197c00586b10dee1acc02d84c717be22345db400b806a00640058003092a017434b869d16b2085a02ec03503ce006201ac035003239ac01a801900da1f8201ac05d012200d404e8019030a1f8ca748208813b024400c88e50fbe05bc38d8805001608ea02ec7e50032000c24a805d16b2002c39181e9062202aa02ec05d0fc25f2400c405d8d2e006202ac79d00a900d601a809d0e36200c39180190122017204ec72300321a8409f83110489024634d8018806b1f8400c803500db282c3f240358fc200d43f2405583c6077c5df40358b3e00d400c87312b8a252402a801901f61c8c395963128e6051cae4405580aa1f9201ac7e1006a1f92035c1c1000500d600c87290f465e54a7494cb006a0d5c1bb837500aa01ac251871b100601b40ef801880db1cac38d82e1000612545ac81550f4617340369087210204e4b4e840680db000c24a820104d20484417878515363792035c003092a2d6435886b52a7e5a441bb80190e4617a4afd80bb0cfa0c4420e809c80ab0064a748054806b00640c18034808301041398267201d01068258265203d00660488b390122033c035800b0e36061c4028019008202cc03586990033006403587df0e3601b453c80cf100a002c58a81ac809b2b9c4188ab2803301ac3ef871b0162000c24a8b5900da29e40678805030e024400586b10d6a1acc33e85e70bde63d40268019077a5a4407c80bf047e2eba05fc477017d02c6036806b01220a0c05880ff205102c6067806b00da29e438d880501220a0c3ef800b0006125439480b12d0205cc1298777162901b6067871b100a02440058003092a1ca43d286b500320e0cadc80c50a7207a458a80cf0e362014035800b0bce01b2062c0910d6a033c3d28019070656e438d806b030e002c00184950e5202c429a804100061254394871b0a6a1a7c38d88050167273441889e08033033c38d806b100a024414187df030e002c00184950e52578405981032d022d6406284ed0032010407c8699139a058c344908a820702cc04895e1019e1c6c03588050fbe061c00581032f46085c020821102d21ff41008b8482070244035810309da1a64b1c41038122033caf082e500d61c6c04880f7019e20141418187297e4ec422980cb0e36024414180b3019e20143d58a8504c502ce058809100d6061ca5f80cf0e3620141418003092a1ca4b4080b30a6a582c34f8041065a114c1209425280d02ce048871b00d6061ca5f80cf100a0a0c9d884530206032a058c0cf0e3601ac40286930ca10246035871b022e000c24a809116b213b45ab80cf1012))) (q (ReplayFast.packedGroup 6 0x19bc32489af25be11841794007853a001cb2a4035801a07940ec9523038a0644bc0959d005e071c0ef81e313e254cc02f807b01d60c5cb4b80b520ae00d412b40b5817e0b9a03dd52300f600d43f982e7209d01ee28d80e30135017e0f2800d03b2548c0e2802f0cde032c3248806805f00340f281d92a4607140ef81e30ce219dc33c808d005e19240c897812b3a071ca91807b016a0dbc1bc80f905ce017a07cca2b2a164e041d840b583225e04ace81c72a46201c05a40e387f601ba05ac2e7090a4c6491792df22124a9c03782af051d01eea91938b00f62024b4b80f901c6040c09981d714e2072c96d407b85ce01ea017c1e703220434017810101ea02d4ba296310052009c0be938b097e0e1417696870df6621c3f18126820300bc0804105b10e1932081c2f3063a116c0df41018fea19244d7806b2f7e2f9422e820a805f23949c9817d070a51d40178649135e2f9422d820a81bb040408181b32432473489880dd2425006e9c58255003501ee242807a820743bc859909101ba43a2080d0fd03664892075cd3901d503e6afc812a802b005407c846508d2494207cc0152bd903ce006885d002503ae12680ea81e31fec00b40eb98e210c463c40c7845e0df201fc665019a00fc32180c7016702cc5e340ad94ee0b5c05640cd8cca033206ac8231695033606380cd019f0c7cc6c8bec819b031c01f8647016e031c066832303da208c5ea40cd975a07b45ed40b7816e2e1a063c0c70389032618f8164818f00341a7803e818b10c409640c3864a06da05fc3f5100902de4118b808167208c5e140838fca0db4041400180020692058c001042502be00098da8103000404040ab800259c203ec00100f9027600097aa81330004c30409380021a92048c001132d020e000859080ff000404c40758002024a039c0012c1901b6000976680d70004b3340598002047202ac0012c5101260008114808b00049c4404180021ea201fc03b0cca005a01dc67d0cbe016a012c0bb2f4601d401240358002508a012d777017202ec18680270191005e05b8cd517dd00464178bee80174ab41e3400982ce052a001ca330b1500060048001002e016400840018012000484580171092002c35880cc8003005c0008ef50021000600480170022000c24a800116b222dc03940018012005c0088003006a422c00081bd1eb200fc28788b72101000600480251eb2421c0018f990b4e422c00580010fae30d2012c009210e000c7cc85a700225674000c00100161ac4004908b0332004439183110405005e00b80110012000c24a803a802f004434d80091092002400b801100161ca4022946f27b6195c36b979d04821a7403582011026379200bc0110012000c24a80352116009400b803b8d3a2d62012c69b0021005e00180110012005c7ac803b004a00fe00480112bee3f5476f800b0006125402481b320b6167c1bd970926a6382a01dc009210e00440018f990b4e0274012c50f0d3a420200bc011037a01ca008c0090016000c24a86b10d6a0094008806700a2014c0ac80171fe234d47fa8aaf158a576c11a800115b618e44ea4017802205cc008806500d20094004800b0bfa010402a806b02121a0c53a40118016004401a8ff500da2f7a008c017004a0044344803a802f005c3448010802f00240018495007e2d5c01280170022142c5ac84ed00fe5abc0058957006a00242da80c306563f64a0985c51f7101fe004800b000654742fe80ab02f60cac7cd8fb90832020a01fc025002200fc00586b10332024431b862f2d6100fe0088017004a002400583332a0e54740558ff5007e42142bd8667037100fe00580030a1a1a1c01f403b80162132008c0091fe2030c00b80250016000c24a83332a0e54742da8011007601fc2768b59004a002c35880092a3a02ac84581992102000c057806d11be126c2ae850f172205fc7ac403b80060024055908b09ae00ec35886b502be06040c3817b1f3241247db810504e60c641c3839104b24072057c06d0016000c5c1849b17ad01b6012806c8023002400b8025001654740558011211502ae005969e81230274319804991be002c5c140178012009400586b1002e08b40cc4017806a0024012800b130a3fd412e801680831134005815900a6014402780090d62422c80e907b138a0582012c0091092012434c8035009202ac0048003092a2d640058041012242142868269004a090432e801c8083012401a80ab0012000c24a8b590016195c9ed8653048217e4022976d2bf6010410080f311bd02ae00480352116420400586b106721dfc4ac409d80161ac4b6a409180161ac419c801109a218ec3128df480e7002c35886f70012000c843908b1f32169c008404980121a9c33282750cfa0904024960702ba196402d800900161ac437b8bdf046604044468886808b640470d8beb0c7a3a62004c073008a079c00440738d2e0116004806500d2002c02285fd0012002c022815300a901b6005815280ab1134005815900a6013c35889c713ba27444ea86df1119012e3078936808b002403280630042019c03480450002191c321817326d2085c0838b25001a107c49b404580121a4c022800b0cca29ca022c44d00160564029804f0d622a445658ad7064e2232004c0090e362014039400980da0024391872b008a03ec0bb939303b2) (q (ReplayFast.packedGroup 6 0x59bc24c883f10b20e54175810081f70ffc19e82270b121b6c3dc88bd119e0c241b283b30fa61f8c70e40f9858e0a341ff833d044e1d0c2c487b910aa211442f88b101f204a407d82bd117a22ec47e88cf06124d541b283df2cde063c1c78f1702021b04107849910750406362824a81f70b1c04280a881f30a341ff833d044e1d0c3dc854b1116063c05440d78dd63862042c3ff010a13ec06b40f381d204dc0308519001a2c6a074c0610f7200345d68b871636089c0ba850912a6062446188d508165cccaee8b332aea2d8206ec0dd01cf00345c340dd8732018a030ccdd00c20372071c5890c46126c30f816d0b55018633e874119ee188c24d84f7146228d44b68399299263e44a0893f04da137448689230a2a601430f80e502da214403088a912c6038c2889435058a645c37740e3841a0aac11440dd9a2a33dc3658cdc81af1624146833d0a960f7c47588ed286e212c99c85a90c0d02fe41c80b480cf209405a4063801a2eb2009c01300c631d2009c67d0cbe004c5994063907231da02fd4d9008d015649893d70361014ec43800c80a3378402888231bcd01466f088390cca00d2018c03100a9008601080be809f0084073404d80420b4a025c021096900ee01087ea8063008438b4023806200860298023001a00ec031802100ce017c0f8804b066a01443fa804d310e4da4027811b017a054c034c37700cb02443f2404b80be00ec22b804a80bf017c01d806500c6019c034989b126e19c4025405f8046003401d8051089e4e3402640538076079a028c04b0077008c028800d00760aec0e240518046003401d95910389012e025849d15dd013e4f589fd06362862026ca7b0099012e41c88231581008e01181e500be2784025955501ba019c027806500a20f3c0258063066e0922028c7450096018c033806913b20cdc12494c110721f8400e89cc809f008c074845513cd012e4ec80230096115441189e68097035c4db83f500be2784032806300ce01a44d9804b134e108c4d583b501ba008c3a2845713aa0bec599404b9366035c4db802328ae23ac46380dd0e8a115c4ea83151665008e06b80230042012c027805103ce626c0d1867109bd0146025804f13ba1994071404b81ae0194031806700d2012c261989a809f017c4f089d901ae26dc0298051009e019c034842710062744a9996150e320ae44d9966d0a761b5459984e113a9037607489e681af018c029806700d203a44f387450cca19dc33c93c913aa27642c08335139a271c4de80d701b903a641189d881c7207c4f3405f80be199441889cc81bb158c25892f681af0c8459940c79072022205fc8410081006e148801a80e301d403840b5816a0222041c0d9010502d633b83488163541c06c9358814b01ccbfd407baeee0154afe405f9032279a00ec5e7003900d601a80578cee022201ac5831d01006e3e5801a805f19d432f802f006a62743f88435104638fc77984f90d562f34006818b10323c14c438c47051a0f644b940358cbe19ac017803390463b4a017c65f0cee00bc32f86770cd619d401980351aca3b5473c8343077a1fcc02287e4806b3b6402b8f0d1d0200bc01a862717a500d67229431128a4f8ca2b803480af0cfc218870717a500d6c438c4c806719dc32f986c805f00345e9402d81e6016a00dc4b10d5a1fc42c784f912f25aa4452891304a21c0a003c23d0ace158c6e740038c3662040a4855d18520c6c6484001801a07940ec9523038a06440e3802f000e0224335867500065674bc0801b000201bc18b82c1220248a4052818b1be50006a91931324564b6c882825700be06d41bc9319055a0004198401baa46312c07182e9100e00042088330800700340f281d92a46071400380890cea00bc0e381df03c6000c071802d03ce06440869523003603d4ba2963102fa4e2c1c28af705da03ac03d8a5e803726b4174953d05bd001e017800d03ca0764a9181c5038e079c0c8810d03be078c00380030036038c3378675006662c402b81832e8a0b741bc8a05006a1924074953301d5015ec58952300ae5d1416e938b2bf203ac06e4057b162548c0be8185070a5514afc80eb0d160d4a019c1e70162003200dc1c7003600b6472939302fa0e14a3a82e908b6096a00dc1e703220434a91801b00ae03d4ba2817d2a8a2bdc0198a5f005a01ee0d7923080af548c16e82e9053a08bc016837300ad006e0f38191021a548c0c19745135a0ba4a9e80eb077a27c2001c02f001a07940ec9523038a071c0f38191021a077c0f1807b017e000c0c1974505ba0de405a400380360a54001953d2d2e0a944d694f904b25d140be9544817f071ca9188e5272605f41c29475016b146c18b825680f700bc00681e503b2548c0e281e703be078c337807b016323949c9962101f605f43b8838506fe1e8428280b080f7079c0c8810d2a4662c400d81832e8a0b741bc80d7020a082a00dc01b068e031a02fd30308c24b6a016c3af061a03aa003d59d001a07940ec9523038a071c08681df000e00d48f7851b26260f940be813d0c9200b4337866b097e28140ff93110b724c5201ac1c505d2038c3378649135e13ca003c035001a07940ec9523038a0644bc0959d005e071c00382e70fe6201c324866f062e01ac14e4007806a00340f281d92a4607140c897812b3a00bc0e38007062e) (ReplayFast.packedGroup 6 0x2f5458b801f16be515c4758025172a00ac32a8bc280570014403841f2c2a2c5c00f8b5f29562e045b5945711da212c4b68ba6804b0a3435585570cca2fa200fc807083e200c0028b6b2c2a2c5c1468bd50d5652ac5c087350e32007c5ca80252b322fa2012c3f5086a551a00fc6630005001641180032956007c5c386630009007e3328003800602d44f88003016a20e44038003003e28ac05a94ab17022f5401280d9007219e45ca94e1174d00965c080b5055215e45d3866d0d962f0a00fc04d0169000e403841f29561fcc0018097003e022406c8087010654fc1b6837700821614a108035007a009433a857901420cea012c8230285007e018800393e2007ca5596150fe60094515867908ae07c42bc832f0552024442b800310f1009600f8807083e52acb0a87f3004a00ac1a183bd122a02aca9f8093288e23ec11a9381004e0eb4a2680b903ba04d2015c8392afa20943f88d751c323c6c7648e97039a0cfc3e785d10605009606c8087010654fc1b680410b0a20e4ac0882500e1007e40187192c2a1fcc00f804b10220e7a00fc8030e322044403839f004a0364070804d073e201c01280d901c252ac00f804f0056081441292810c6e3862027c39f100e009406c80e1083e00ac4128d7508623712015c39f100e009406c883901c1009601580b5073e201c20f94ab2c2a1fcc044866b010e0db41e183770082161401e802527be5e04567892d236619d418b403d9abe380c769803d1b5d00ae015804d808e56a2015c803073e201c20f94ab2c2a00ac15493df0af200944be866f042a03ac4fc402b8cfa01ecb0a87f3009a007eb0a880303225e0408694ab038e567403d87210e3e1c64403841f00fe0e7c0428025003e128c2cc9655140a013c077831301d6076408f401f83225e040e3959d042a00ac18980eb08524bac990867b0292122400f402b83aa00aa042c0d9010a013a03fc07b00fe0e7a042c0ef062603ac214931d0d0a4c8203fd5a92c2a0644bc0802480fb2e0430e8bc280f75444401405582a627c405a404d80960e7a012c807008e013441c802506ee021c046404d9072200c3a694ab100e107c3908719009a07bc189404dae96011c21e882121de208c11c4025808e201c20f88030e9a52ac41c8025087a208402a959d2fb10096401874d0e421c64a558025062604d40778191021a0224026804e80e338646e28be9007a35d2025d53f01222462024c07f00e100c63328056805b01f404e402b83f200acafe800d29fa07140168677005657f4b0a80ca805b00b40f18049005657f4018800d03c60b44025837708d2215a025c1e3005657f401882d103f20532024c1f9040a4a02018c07b009600acafe81f92b4a078c9409275014e00c4182845e806357f4bbb874f001a569405380a903c607240b58049006101ee006804b005657f40fc95a52eee1d3c04781fd0386072404281c5014e0c1c3b7807b09fe02a40248022815353e417f96ac814f1c440754085a46a06a498b404b83ea00acafe81f92b4a0034b0a9533038a049a015c085005600340f1920f04fa0ddc23e9226805707e400680a7010a443c0d3928103b647dc0d9931706ee4c2c025838707224b14042817d0152120c015813c8097029c042910f034e4a040ed91f703664c5c1bb930b06f64aa41358357021605443ed87d926424c8c02580a988f64baa053c00d03c609f4042837708ca066a043c0d90fc902160f1813480c71d6432540618cd6022202fca8b066d007600e80170cca2c5400ec0bf000b001441a831f0cca2fb2002c00500c2200a002c061017e007434c80bf0cca1d34002875700be1cec0428823064a2f6c3f086db0f0e25c447e93cf1759007605f80631456007435340638e9a018c192808590462c6a031c7190e421d3402f80bf00c6142cace869b010a0ac4411874d0e421c64bc4865f1776077c042813125f10216197978104ee5722031c6a70b9e021432c8062810b208c5ed94c91759018e4118bc6800b142c4178b99106a2e5c4118b9b1456018440386650af22e3c00282a880c320e401f80b480bf20bc2af850b09c6156c5cc8835172e017c4118b9a80bf195c515801d171a0334353401197b600445e3403980722eec3328bb100a320e45db403990462eda008c00d00722fa402f80108073018c01c8051001a2dc2028c0e70c46126c27b8589010a01843dc8299014e250449f884b286e248c4c99537010e16c41b093d500a22fba053c96d01cd0146210874d294900e606e806100a21ae405489210072379c5c380878b12189c50940398152248448480dd00a21ae403082250d6e00e419e8085054e1ee427b80630b12188cc028a130c3e038c2d5851501ca0d8426e89e510a25034b6980a7010e52da054c06300c259dc9aa893b1bce2e1c624871501d101460288715015224ec06b8de7170e03a62c486273091035ec7c8062815301844a580d72a6e018a028c061015216240288bad03163124476884b27b102a605480611296035ca9b8bad31564f9c62440d7919a0cf46f38b87080264ea054c06126aa31245c3806126aa3124c7c8bac810b037403087b90d561fbc07481370b1203cc5358a67184636043a18227067a0ffc14682c701ae03eca43991b057a09c407c8085015204bc42f83690a9622d446888cd031a50dc9aa88a30d82)))) (q (q (ReplayFast.packedGroup 6 0x445158005011234c42e8804b1d91004e01c8003000a007c0ef801103ca54cc51580010cf6078c0ec800703220064bc080db01d60c34521968f01a5003e07a800e800f0014001810d14d219e401f8005000639ac07e96310fc9000e00c8007000621ec19781f10cee550c020802b0029000e01c80030066001c00981132e6e004404a87e48027000400387f3014a008c01e80070046010401c87f3000203440098021005a001400e874b0c9100ae01c87f30055004e0118007100200e402080af006a004a020c001043d00f600080050cf500d600380010fe601cc01a81a28027004c00f8019065e00f201ac001000a1fcc00e867a8047004c0088001003e001c01c80190fe6029401180331002026402187e10fca0a1c01a84712c7a1bec3b5803d81d6116401283d4806b1fcc01980110046001400088010c921f8400380a501a25d3c0404033a8f200040028648805b004401c801f2abe00f2011c00b0021004e0088039000a007c000808d00161f94a9f80030fe6018c01585850cea00e4001801f0002001403183f5006a00640098e45189a3b646da8d65051a0312009c0390006186400280131046357c0878e3e802700040028032801700e40018001000a03640314007800e002c0118019265e004a011c039003e006411b8aa1124d002e01c8003000e0104029802d000a002c06c80888017002c00c8005065e00e400f800100fe017c02e808d010e01dc3f083750c9216542c9843f00465f94a694041800a007c0a9802d003200140038047265e010406c85f48083002c01c801f00320d1403f80ff00bd00b601c87f306ee019400840138fe601b2003c0070026007c0008005104620e4016920100ae1312016c0071072208c01c80030c32004c00f801900020014235847d08ee015c2628c4d1b6a485c4b992150e7a0a341bb85db013e02f2003c013003e006400080050082001c9299479040a380c6238daf036e3b4a003c01f000a001c6d7802f0119001e01c800310021864009801f0032000400287f3040a20944f89201009202f44b0808b24b6173c06c805110f619e40038da51b36361c03780710a4236b405887670059001e00f82050032258492d8801000200143f9818b195a001c219852124aa02c4407802c80a3007c000958103163712024c9f100721fcc0344041803e0064abc401380a201d404f846908f611fc00c80130082304a009c31b002611a423f84750072000c30c801f0092062c167870e80930c6c23480010091014601c801f0002019c1fd847f08f611a403a8041063601440c5804980c20124ac04051a40a42dc90182af06ea47f2024c01f0032000433c887b015a3244111870e8083007c1fd8039000618641ab801900021fcc02498bf315a4814901836d077a3034028804080eb00640028325104620e402b8c4c80cf019c192831b0027004c0028daf104a21ec6e240678032001460988391821018600c8001000a30fc1928ed280a7001404b40518b0a261a024c019000a0124551400f80321fcc05d93690e9601d2005c0192f4603dcbc5874b28f225243f4800b001d00460088005106e025a01cc00d003f00e433b801e8073001405a803900a1012e21c8d50808f00649b640398072011a007c019000a003a01cc01f000a02d4000804b007220e430c94ab00f9012e00280b50ba2001405a8839174d00e601c93e5000a02d441c8bdd0f96147c33c8b948073019c01c80478002001405a8839178500e60308455089e163c00280b5003200e430c867908ae2ccc41c8b1716be2dac5ca83f926764f9ca0e401f80f201ea00cc00500a602d4412805300020064002801f0cf60064002804700950066c43800d00f20014c4380192ac602d40008bc316d62e9c33c887b172a04945994079800a02fa033c00500cd007e33b801e80ef1fcc020401fb10e003400f806197d20014023401fb10e001400680668003007c4128000803f00140304001800a0184000867110722fa2007d35900f1000633882050cde001400793490af2081c000927100a6007c03b90d9033a2bca000c00f2692000203bc41107f6305a007d49f001a108c102866f000a003c041866b113e02e405d9403005201dc9ac84a5040e460c94792850b4e1b42041c00f001a19bc002820708460814002857921b220e40518c58801f0034211866f000a1fcc0c8959d035607940ec80832f0201ac04d8469001d020e002866f040d01fe1b687e480f70014ab3404b8cf22fa201fc39f000b1994002401180922b8a002c011000a536405b4011807e01fc03d8005009617fc008882310061d34002804b00f600645ea8519162d01fe0028323175901ee32c804b001a02ca038c7cb0a3d013e2b1804d8f9607443408876809320d4024404b807e000a024c04d019e0134411839f0096012400698870006536462d86431c3a0c9420880c90182030c0768dc70512107cba48cc28097012c026c8390461012e1cf86631046395a024c1270cca272201ec45901d6241a01cc003084d00ae1b68040804b2094bb0401fab3a5d2ca01889f048d00763b88048800b00fc0024019803203545a84019804a2d2c00c801d167e52ac00f40259696006400e8b3f017e191c00fc82f169d00665a58661017d00160068003800a000c00c8806800b000c403841f295658540028b8116d6) (q (ReplayFast.packedGroup 4 0x90c00440178cbe00aa000c001002d00ae000805a8053000453640278002362a012c0011e09008e0008d9e804300045f3401f8002369a00ec001196d00660008ec6802b00046b9401380023942008c001197d003e0008f32801700046e1400980023ba2003c0011e4900164178e3e8007032c000c039069e000c0f2800b1072003c003803900120014001819100325e040008677007e54cc00581d9002248644128050802320942188d74801f000433b800b2afa20e4005c001000a19dc0178550800f00040028019000e00bc6d783251821001e01c800900060004002801f002254cc0f181d9000e064400c97810fe611a4007830d0016096410c8027008a5e5c035813a801f0054001400b8002000c002801103c600240c880192f0200e43f9830d049e0a94150803b004212f400585cc8013077c0014001800600140868a050002000c3f9806a800300e4001800503be00440f295331456000433d81e303b2001c0c880192f0204343f980132b3a5e5c07a94fb001e1d2c0148027003a58c402c939d01d60d4c00480050006022400ac019002228ac0124009a43247848ce92b122864b9497392cb006e09941c980df0011004e0018005003e07940ec8089000e004c00a868b0135005601c800303be00440f29533002a001406340158006) (ReplayFast.packedGroup 3 0x20443b6875114364f94332882f19663bec28984b10ce200742c7801b028a343a003c0310cee20443b68011000e20e401940119072004a003d3e5000e1f2c33288110ea212c400886850ac60744338801c80234f9400388110ea20044338883900110046258804c801b19c401a867710221db43a88a1b27ca1994018801f0022009c011955703d654cc00680bf0041009e0038839005a0062003c839000d008e41c8014803f008c6d6800b004e007c258804e806b20c4018401dab0e0022008c01110720072008c011106232ca019c831003100be0178665000100be05a80bf1062008200dc4030f6a0cf400d402d8026))) (q (ReplayFast.packedGroup 2 0x19f4003800f0012005402a8455000900260048007001e113c3328025106e00145714007800e19f400540098012002e01580208013002433e8002801319e4009800b003200bc0ca86710011001e4128024800b001c41880070cee1994002800d105e3ab2002c00710221db43328004801b001c00683d30cee) (q (ReplayFast.packedGroup 1 0xa400b8000800b20e40184003800a20c40028003006200ac07840038cbe015c0014005800e000c33b8004800f197c002c007001e00143328024800b) (ReplayFast.packedGroup 0 0x18005000219f40144001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38431 : (runProg 6 (evenMask 217) (s38431,get4 s38431 0) p38431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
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
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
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
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h111 h114 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3204,Z6370,(R u1 Z4 1)⟩,⟨(R u32 Z772 32),Z4182,Z7295,(R u32 Z772 32)⟩,⟨Z1506,Z5080,Z1506,Z1506⟩,⟨(R Z2316 u47 47),Z5688,(R Z2316 u47 47),(R Z2316 u47 47)⟩⟩,⟨⟨Z175,Z3425,Z6658,Z175⟩,⟨(R u68 Z1012 68),(R Z4582 u106 106),Z7457,(R u68 Z1012 68)⟩,⟨Z1659,Z5251,Z1659,Z1659⟩,⟨(R u64 Z2466 64),(R Z5773 u106 106),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z384,Z3644,Z6839,Z384⟩,⟨Z1163,Z4732,Z7688,Z1163⟩,⟨(R u117 Z1905 117),Z5390,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2718 u114 114) u120 120),Z5846,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3841,Z7075,(R u68 Z587 68)⟩,⟨(R Z1338 u122 122),(R (R Z4845 u78 78) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2081 u120 120),Z5531,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 Z2877 64),Z6118,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u64 Z3272 64),Z6450,(R u65 Z24 65)⟩,⟨Z875,Z4252,Z7341,Z875⟩,⟨Z1535,(R Z5134 u120 120),Z1535,Z1535⟩,⟨Z2352,(R Z5708 u106 106),Z2352,Z2352⟩⟩,⟨⟨Z237,Z3472,Z6738,Z237⟩,⟨(R u117 Z1065 117),Z4638,Z7510,(R u117 Z1065 117)⟩,⟨Z1736,Z5277,Z1736,Z1736⟩,⟨Z2493,(R Z5792 u120 120),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z431 65),Z3707,Z6889,(R u65 Z431 65)⟩,⟨(R u32 Z1191 32),(R Z4770 u78 78),Z7787,(R u32 Z1191 32)⟩,⟨Z1959,Z5409,Z1959,Z1959⟩,⟨(R u117 Z2741 117),(R Z5862 u114 114),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z645,Z3886,Z7112,Z645⟩,⟨Z1372,(R (R Z4861 u78 78) u106 106),Z1372,Z1372⟩,⟨Z2147,Z5558,Z2147,Z2147⟩,⟨(R u121 Z2941 121),Z6178,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3323,Z6502,(R u68 (R u65 Z64 65) 68)⟩,⟨Z926,Z4362,Z7398,Z926⟩,⟨Z1568,(R Z5168 u120 120),Z1568,Z1568⟩,⟨Z2368,Z5735,Z2368,Z2368⟩⟩,⟨⟨(R Z302 u15 15),Z3533,Z6770,(R Z302 u15 15)⟩,⟨Z1103,Z4672,Z7599,Z1103⟩,⟨Z1814,(R Z5309 u120 120),Z1814,Z1814⟩,⟨Z2585,Z5809,Z2585,Z2585⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3738,Z6972,(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1251 57),(R (R Z4789 u78 78) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1984,Z5453,Z1984,Z1984⟩,⟨(R u53 Z2759 53),Z5969,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z667,(R (R Z4011 u78 78) u106 106),Z7159,Z667⟩,⟨Z1430,(R Z4878 u78 78),Z1430,Z1430⟩,⟨(R u111 Z2216 111),(R Z5581 u120 120),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3002 57),Z6242,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3376,Z6570,(R u4 Z158 4)⟩,⟨(R u4 Z973 4),(R Z4500 u120 120),Z7432,(R u4 Z973 4)⟩,⟨(R u32 Z1611 32),Z5201,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2435 111),(R Z5756 u106 106),(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R u4 Z345 4),Z3585,Z6794,(R u4 Z345 4)⟩,⟨Z1125,(R Z4710 u120 120),Z7650,Z1125⟩,⟨(R u68 Z1851 68),Z5365,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,(R Z5826 u114 114),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z548 4),Z3794,Z7056,(R u4 Z548 4)⟩,⟨Z1305,(R Z4812 u78 78),Z1305,Z1305⟩,⟨Z2036,Z5491,Z2036,Z2036⟩,⟨(R u53 Z2820 53),Z6042,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4044 u78 78),Z7229,(R u79 Z739 79)⟩,⟨Z1473,(R Z4896 u78 78),Z1473,Z1473⟩,⟨Z2266,(R (R Z5668 u106 106) u120 120),Z2266,Z2266⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z6306,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3208 u128 128),Z6386,(R u1 Z11 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4206,Z7300,(R (R Z810 u78 78) u96 96)⟩,⟨Z1510,Z5088,Z1510,Z1510⟩,⟨(R Z2321 u47 47),Z5692,(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨(R u1 Z182 1),Z3441,Z6682,(R u1 Z182 1)⟩,⟨(R u53 Z1027 53),(R Z4588 u106 106),Z7466,(R u53 Z1027 53)⟩,⟨(R u65 Z1692 65),Z5259,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2470 64),(R (R Z5777 u106 106) u114 114),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3671,Z6844,(R u1 Z396 1)⟩,⟨Z1172,(R Z4754 u78 78),Z7700,Z1172⟩,⟨(R u117 Z1913 117),Z5396,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z5850,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z599,Z3868,Z7080,Z599⟩,⟨Z1343,(R (R Z4849 u78 78) u106 106),Z1343,Z1343⟩,⟨(R u57 Z2089 57),Z5539,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),Z6126,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3276 64),Z6456,(R u65 Z30 65)⟩,⟨Z885,Z4288,Z7353,Z885⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5144 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2356,(R Z5716 u106 106),Z2356,Z2356⟩⟩,⟨⟨Z250,Z3489,Z6743,Z250⟩,⟨Z1077,(R Z4650 u114 114),Z7535,Z1077⟩,⟨(R (R Z1763 u106 106) u114 114),Z5284,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2507,(R Z5796 u114 114),Z2507,Z2507⟩⟩,⟨⟨Z450,Z3715,Z6904,Z450⟩,⟨Z1209,(R Z4775 u78 78),Z7821,Z1209⟩,⟨Z1965,(R Z5413 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2747 117),Z5866,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z655,(R Z3982 u78 78),Z7122,Z655⟩,⟨(R Z1389 u123 123),(R (R Z4865 u78 78) u106 106),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2154,Z5565,Z2154,Z2154⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6190,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3333,Z6518,(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,Z4394,Z7405,Z941⟩,⟨Z1592,Z5175,Z1592,Z1592⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5740 u114 114),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨Z310,Z3543,Z6775,Z310⟩,⟨Z1110,(R (R Z4679 u114 114) u120 120),Z7633,Z1110⟩,⟨Z1818,(R Z5317 u106 106),Z1818,Z1818⟩,⟨Z2634,(R Z5813 u120 120),Z2634,Z2634⟩⟩,⟨⟨(R Z515 u15 15),Z3763,Z6992,(R Z515 u15 15)⟩,⟨(R u121 Z1271 121),(R Z4794 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2007,(R Z5468 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2763 53),Z5982,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z671,(R Z4018 u78 78),Z7173,Z671⟩,⟨(R Z1442 u96 96),(R (R Z4883 u78 78) u114 114),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u111 Z2226 111),Z5586,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3012 57),Z6256,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3385,Z6586,(R u68 Z163 68)⟩,⟨(R u4 Z982 4),Z4510,Z7438,(R u4 Z982 4)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5208,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 Z2439 111),(R Z5760 u106 106),(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R u4 Z352 4),Z3593,Z6809,(R u4 Z352 4)⟩,⟨Z1129,(R Z4717 u120 120),Z7655,Z1129⟩,⟨(R u68 Z1859 68),(R Z5373 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,(R Z5833 u120 120),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z557 4),Z3806,Z7060,(R u4 Z557 4)⟩,⟨Z1313,(R Z4819 u78 78),Z1313,Z1313⟩,⟨Z2046,(R Z5496 u114 114),Z2046,Z2046⟩,⟨(R u117 Z2844 117),Z6058,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z743 79),Z4122,Z7236,(R u79 Z743 79)⟩,⟨Z1481,(R (R Z4900 u78 78) u120 120),Z1481,Z1481⟩,⟨Z2275,Z5673,Z2275,Z2275⟩,⟨(R (R Z3104 u122 122) u128 128),Z6318,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u123 123) u128 128),Z6410,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4228,Z7305,(R u65 Z840 65)⟩,⟨(R u32 Z1514 32),Z5108,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2328,Z5699,Z2328,Z2328⟩⟩,⟨⟨(R u65 Z206 65),Z3452,Z6722,(R u65 Z206 65)⟩,⟨(R u53 Z1038 53),(R Z4608 u120 120),Z7475,(R u53 Z1038 53)⟩,⟨(R u65 Z1703 65),(R Z5264 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2474 64),(R Z5782 u106 106),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3680,Z6856,(R u65 Z415 65)⟩,⟨Z1178,(R Z4760 u78 78),Z7734,Z1178⟩,⟨Z1939,Z5400,Z1939,Z1939⟩,⟨(R u53 Z2731 53),(R Z5854 u114 114),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z620 u15 15),Z3877,Z7089,(R Z620 u15 15)⟩,⟨Z1349,(R (R Z4853 u78 78) u114 114),Z1349,Z1349⟩,⟨(R u121 Z2121 121),(R (R Z5545 u106 106) u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z6138,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u32 Z3280 32) 64),Z6470,(R u65 Z34 65)⟩,⟨Z901,Z4309,Z7364,Z901⟩,⟨(R u32 Z1554 32),(R Z5150 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2360,Z5722,Z2360,Z2360⟩⟩,⟨⟨Z270,Z3498,Z6752,Z270⟩,⟨Z1090,(R Z4658 u120 120),Z7569,Z1090⟩,⟨Z1782,Z5293,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5800,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z459,Z3725,Z6923,Z459⟩,⟨(R Z1231 u120 120),(R Z4779 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1971,(R Z5421 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2751 117),(R Z5870 u120 120),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z659,(R Z3990 u78 78),Z7133,Z659⟩,⟨(R Z1393 u123 123),(R Z4869 u78 78),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2161,Z5569,Z2161,Z2161⟩,⟨(R u57 Z2951 57),Z6206,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3351,Z6538,(R u68 (R u65 Z117 65) 68)⟩,⟨Z958,Z4420,Z7423,Z958⟩,⟨(R u79 Z1596 79),(R Z5182 u114 114),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5748 u120 120),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨Z323,Z3568,Z6781,Z323⟩,⟨Z1116,(R Z4690 u114 114),Z7639,Z1116⟩,⟨(R u4 Z1828 4),Z5333,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z5818,Z2649,Z2649⟩⟩,⟨⟨Z523,Z3782,Z7023,Z523⟩,⟨(R u121 Z1279 121),(R Z4798 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2012 111),(R Z5477 u120 120),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2806,Z5998,Z2806,Z2806⟩⟩,⟨⟨Z677,(R (R Z4028 u78 78) u114 114),Z7190,Z677⟩,⟨(R Z1446 u96 96),(R Z4887 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2243,Z5656,Z2243,Z2243⟩,⟨Z3052,Z6270,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3412,Z6610,(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R Z4554 u106 106),Z7447,(R u4 Z989 4)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5221,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R (R Z5764 u106 106) u120 120),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩⟩,⟨⟨(R u68 Z366 68),Z3613,Z6821,(R u68 Z366 68)⟩,⟨Z1141,Z4722,Z7662,Z1141⟩,⟨(R u68 Z1864 68),(R (R Z5378 u106 106) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2692,(R Z5838 u114 114),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z564 4),Z3828,Z7064,(R u4 Z564 4)⟩,⟨Z1319,(R Z4825 u78 78),Z1319,Z1319⟩,⟨Z2056,(R Z5503 u120 120),Z2056,Z2056⟩,⟨(R u117 Z2848 117),Z6078,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4142,Z7253,(R u111 (R u79 Z747 79) 111)⟩,⟨Z1498,Z5058,Z1498,Z1498⟩,⟨Z2287,Z5679,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6334,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u32 Z3268 32) 64),Z6426,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4240 u120 120),Z7334,(R u65 Z851 65)⟩,⟨Z1519,(R Z5128 u106 106),Z1519,Z1519⟩,⟨Z2348,(R Z5704 u120 120),Z2348,Z2348⟩⟩,⟨⟨(R u65 Z218 65),Z3458,Z6734,(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),Z4624,Z7501,(R u117 Z1058 117)⟩,⟨Z1720,(R Z5270 u106 106),Z1720,Z1720⟩,⟨(R u111 Z2485 111),(R Z5786 u106 106),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u65 Z424 65),Z3689,Z6872,(R u65 Z424 65)⟩,⟨Z1182,(R Z4766 u78 78),Z7755,Z1182⟩,⟨Z1949,(R (R Z5404 u114 114) u120 120),Z1949,Z1949⟩,⟨(R u117 Z2737 117),(R (R Z5858 u114 114) u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z639 79),Z3882,Z7107,(R u79 Z639 79)⟩,⟨Z1363,(R Z4857 u78 78),Z1363,Z1363⟩,⟨(R u121 Z2128 121),Z5552,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),Z6154,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 (R u32 Z3284 32) 64),Z6486,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z915 u114 114),Z4342,Z7384,(R Z915 u114 114)⟩,⟨(R u32 Z1560 32),Z5157,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2364,Z5729,Z2364,Z2364⟩⟩,⟨⟨(R Z279 u78 78),Z3505,Z6766,(R Z279 u78 78)⟩,⟨Z1098,Z4668,Z7578,Z1098⟩,⟨Z1790,Z5297,Z1790,Z1790⟩,⟨Z2576,(R Z5804 u114 114),Z2576,Z2576⟩⟩,⟨⟨Z466,Z3732,Z6940,Z466⟩,⟨Z1235,(R Z4783 u78 78),Z1235,Z1235⟩,⟨Z1975,Z5430,Z1975,Z1975⟩,⟨(R u53 Z2755 53),Z5954,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z663,(R Z4002 u78 78),Z7141,Z663⟩,⟨(R u32 Z1407 32),(R Z4874 u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2198,(R Z5574 u114 114),Z2198,Z2198⟩,⟨(R u57 Z2955 57),Z6226,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3357,Z6550,(R u4 Z153 4)⟩,⟨Z967,Z4482,Z7427,Z967⟩,⟨(R Z1601 u96 96),(R Z5189 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z5752,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩⟩,⟨⟨(R u4 Z335 4),Z3575,Z6787,(R u4 Z335 4)⟩,⟨Z1121,Z4702,Z7645,Z1121⟩,⟨(R u4 Z1836 4),Z5358,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2665 u123 123),Z5822,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z535,Z3787,Z7048,Z535⟩,⟨Z1296,(R Z4805 u78 78),Z1296,Z1296⟩,⟨Z2026,(R Z5484 u120 120),Z2026,Z2026⟩,⟨(R u53 Z2810 53),Z6014,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4036 u78 78) u120 120),Z7200,(R u111 (R u79 Z735 79) 111)⟩,⟨Z1469,(R (R Z4892 u78 78) u114 114),Z1469,Z1469⟩,⟨Z2254,(R Z5664 u106 106),Z2254,Z2254⟩,⟨(R u64 Z3070 64),Z6286,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3418,Z6634,(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R Z4571 u106 106),Z7453,(R u68 Z1004 68)⟩,⟨(R u32 Z1623 32),Z5234,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z5769 u106 106),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨(R u68 Z373 68),Z3635,Z6827,(R u68 Z373 68)⟩,⟨Z1157,Z4728,Z7673,Z1157⟩,⟨(R u53 Z1885 53),Z5383,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2714 u114 114) u120 120),(R Z5842 u114 114),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3835,Z7070,(R u68 Z580 68)⟩,⟨Z1328,(R Z4841 u78 78),Z1328,Z1328⟩,⟨(R Z2077 u120 120),Z5508,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2869,Z6102,Z2869,Z2869⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4166 u114 114),Z7279,(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1502 32),Z5066,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2292 u106 106),Z5684,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6354,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3205 u122 122) u128 128),Z6374,(R u1 Z5 1)⟩,⟨Z773,Z4186,Z7296,Z773⟩,⟨Z1507,Z5081,Z1507,Z1507⟩,⟨(R Z2318 u47 47),(R Z5689 u120 120),(R Z2318 u47 47),(R Z2318 u47 47)⟩⟩,⟨⟨(R u1 Z176 1),Z3427,Z6660,(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R Z4585 u106 106),Z7459,(R u68 Z1013 68)⟩,⟨(R u1 Z1663 1),(R Z5254 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2467,(R (R Z5774 u106 106) u114 114),Z2467,Z2467⟩⟩,⟨⟨Z387,Z3647,Z6840,Z387⟩,⟨Z1164,(R Z4751 u78 78),Z7691,Z1164⟩,⟨(R u117 Z1907 117),Z5392,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),(R Z5847 u120 120),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3854,Z7076,(R u68 Z589 68)⟩,⟨(R Z1339 u122 122),(R Z4846 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2082 u120 120),(R Z5532 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2878,Z6121,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u64 (R u32 Z3273 32) 64),Z6453,(R u65 Z25 65)⟩,⟨Z877,Z4254,Z7343,Z877⟩,⟨Z1544,Z5137,Z1544,Z1544⟩,⟨Z2353,(R Z5709 u106 106),Z2353,Z2353⟩⟩,⟨⟨Z243,Z3477,Z6739,Z243⟩,⟨(R u117 Z1067 117),Z4642,Z7512,(R u117 Z1067 117)⟩,⟨Z1738,Z5278,Z1738,Z1738⟩,⟨Z2495,Z5793,Z2495,Z2495⟩⟩,⟨⟨Z436,Z3710,Z6892,Z436⟩,⟨(R u32 Z1196 32),(R Z4772 u78 78),Z7792,(R u32 Z1196 32)⟩,⟨Z1961,Z5410,Z1961,Z1961⟩,⟨(R u117 Z2742 117),(R Z5863 u120 120),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3943,Z7114,(R Z650 u78 78)⟩,⟨Z1373,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1373,Z1373⟩,⟨Z2149,Z5559,Z2149,Z2149⟩,⟨(R u121 Z2942 121),Z6182,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3325,Z6506,(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,Z4366,Z7399,Z935⟩,⟨Z1571,Z5171,Z1571,Z1571⟩,⟨Z2377,Z5736,Z2377,Z2377⟩⟩,⟨⟨(R Z303 u15 15),Z3534,Z6772,(R Z303 u15 15)⟩,⟨Z1104,(R Z4674 u114 114),Z7600,Z1104⟩,⟨Z1815,Z5311,Z1815,Z1815⟩,⟨Z2613,Z5810,Z2613,Z2613⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3739,Z6973,(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1265 121),(R Z4791 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1998 u47 47),Z5457,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2760 53),Z5970,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z668,(R (R Z4012 u78 78) u106 106),Z7161,Z668⟩,⟨Z1435,(R (R Z4879 u78 78) u120 120),Z1435,Z1435⟩,⟨(R u111 Z2220 111),(R Z5582 u120 120),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3003 57),Z6246,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3380,Z6574,(R u68 Z160 68)⟩,⟨(R u4 Z976 4),Z4502,Z7434,(R u4 Z976 4)⟩,⟨(R u32 Z1612 32),Z5203,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),(R (R Z5757 u106 106) u120 120),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩⟩,⟨⟨(R u4 Z346 4),Z3586,Z6797,(R u4 Z346 4)⟩,⟨Z1126,(R Z4712 u120 120),Z7652,Z1126⟩,⟨(R u68 Z1853 68),Z5366,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,(R Z5827 u114 114),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z551 4),Z3799,Z7057,(R u4 Z551 4)⟩,⟨Z1308,(R Z4814 u78 78),Z1308,Z1308⟩,⟨Z2038,Z5492,Z2038,Z2038⟩,⟨(R u53 Z2821 53),Z6046,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4046 u78 78),Z7230,(R u111 (R u79 Z740 79) 111)⟩,⟨Z1474,(R Z4897 u78 78),Z1474,Z1474⟩,⟨Z2267,(R Z5669 u106 106),Z2267,Z2267⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z6310,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3211,Z6394,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4214 u106 106),Z7301,(R u1 Z814 1)⟩,⟨(R u32 Z1511 32),Z5095,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2322 111),(R Z5695 u114 114),(R u111 Z2322 111),(R u111 Z2322 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3445,Z6694,(R u1 Z186 1)⟩,⟨(R u53 Z1030 53),(R Z4600 u114 114),Z7468,(R u53 Z1030 53)⟩,⟨(R u65 Z1694 65),Z5260,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2471 64),(R (R Z5778 u106 106) u114 114),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3674,Z6850,(R u1 Z398 1)⟩,⟨Z1174,(R Z4756 u78 78),Z7701,Z1174⟩,⟨Z1924,(R Z5397 u114 114),Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z5851,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z609,Z3873,Z7083,Z609⟩,⟨Z1346,(R Z4850 u78 78),Z1346,Z1346⟩,⟨(R u57 Z2091 57),Z5540,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2917 57),Z6129,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u32 Z3277 32) 64),Z6458,(R u65 Z31 65)⟩,⟨Z887,(R Z4298 u120 120),Z7356,Z887⟩,⟨(R Z1551 u78 78),Z5147,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2357,Z5717,Z2357,Z2357⟩⟩,⟨⟨Z251,Z3491,Z6744,Z251⟩,⟨Z1082,(R Z4652 u114 114),Z7541,Z1082⟩,⟨(R (R Z1764 u106 106) u114 114),Z5285,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5797,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z452,Z3719,Z6905,Z452⟩,⟨Z1211,(R Z4776 u78 78),Z7833,Z1211⟩,⟨Z1966,(R Z5414 u120 120),Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z5867,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z656,(R Z3984 u78 78),Z7128,Z656⟩,⟨(R Z1390 u123 123),(R (R Z4866 u78 78) u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2157,(R Z5566 u114 114),Z2157,Z2157⟩,⟨(R u57 Z2948 57),Z6194,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3337,Z6526,(R u4 (R u1 Z92 1) 4)⟩,⟨Z942,Z4396,Z7411,Z942⟩,⟨(R u79 Z1593 79),Z5176,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5742 u114 114),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨(R u79 Z315 79),Z3550,Z6777,(R u79 Z315 79)⟩,⟨Z1113,(R (R Z4680 u114 114) u120 120),Z7634,Z1113⟩,⟨(R u4 Z1822 4),Z5320,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z5815,Z2635,Z2635⟩⟩,⟨⟨Z517,Z3775,Z6997,Z517⟩,⟨(R u121 Z1274 121),(R (R Z4795 u78 78) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2008 111),(R (R Z5469 u106 106) u120 120),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2787 117),Z5986,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z672,(R Z4022 u78 78),Z7176,Z672⟩,⟨(R Z1443 u96 96),(R Z4884 u78 78),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u111 Z2233 111),(R Z5653 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3013 57),Z6258,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3386,Z6594,(R u68 Z164 68)⟩,⟨(R u4 Z984 4),Z4511,Z7440,(R u4 Z984 4)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5210,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z5761 u106 106),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩⟩,⟨⟨(R u4 Z353 4),Z3594,Z6818,(R u4 Z353 4)⟩,⟨Z1134,(R Z4718 u120 120),Z7656,Z1134⟩,⟨(R u68 Z1860 68),(R Z5374 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2678,(R Z5834 u120 120),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z560 4),Z3808,Z7061,(R u4 Z560 4)⟩,⟨Z1314,(R (R Z4822 u78 78) u120 120),Z1314,Z1314⟩,⟨Z2052,(R Z5498 u114 114),Z2052,Z2052⟩,⟨(R u117 Z2845 117),Z6062,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4124,Z7238,(R u111 (R u79 Z744 79) 111)⟩,⟨Z1495,(R Z4901 u78 78),Z1495,Z1495⟩,⟨Z2276,Z5675,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6322,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3265 64),Z6414,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4230 u114 114),Z7323,(R u65 Z843 65)⟩,⟨(R u32 Z1515 32),(R Z5111 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 Z2334 111),Z5701,(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3454,Z6727,(R u65 Z207 65)⟩,⟨(R u53 Z1043 53),Z4609,Z7477,(R u53 Z1043 53)⟩,⟨Z1706,Z5267,Z1706,Z1706⟩,⟨(R u111 Z2481 111),(R (R Z5783 u106 106) u120 120),(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u65 Z418 65),Z3682,Z6859,(R u65 Z418 65)⟩,⟨Z1179,(R Z4761 u78 78),Z7735,Z1179⟩,⟨Z1942,Z5401,Z1942,Z1942⟩,⟨(R u53 Z2732 53),(R Z5855 u114 114),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z621 u15 15),Z3878,Z7091,(R Z621 u15 15)⟩,⟨Z1358,(R Z4854 u78 78),Z1358,Z1358⟩,⟨(R u121 Z2123 121),(R Z5546 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z6142,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3281 64),Z6474,Z35⟩,⟨Z911,Z4310,Z7365,Z911⟩,⟨(R u32 Z1555 32),(R (R Z5153 u106 106) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2361,Z5724,Z2361,Z2361⟩⟩,⟨⟨(R Z275 u78 78),Z3500,Z6755,(R Z275 u78 78)⟩,⟨Z1093,(R Z4660 u120 120),Z7572,Z1093⟩,⟨Z1787,(R Z5294 u120 120),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5801,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z461,Z3726,Z6928,Z461⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4780 u78 78) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1972,Z5424,Z1972,Z1972⟩,⟨(R u117 Z2752 117),(R Z5871 u120 120),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z660,(R Z3992 u78 78),Z7138,Z660⟩,⟨Z1394,(R (R Z4870 u78 78) u114 114),Z1394,Z1394⟩,⟨Z2162,Z5570,Z2162,Z2162⟩,⟨(R u57 Z2952 57),Z6210,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3352,Z6542,(R u68 (R u65 Z118 65) 68)⟩,⟨Z961,Z4470,Z7424,Z961⟩,⟨Z1597,Z5186,Z1597,Z1597⟩,⟨(R u111 Z2428 111),(R Z5749 u120 120),(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u79 Z327 79),Z3569,Z6782,(R u79 Z327 79)⟩,⟨Z1117,(R Z4692 u114 114),Z7641,Z1117⟩,⟨(R u4 Z1831 4),(R Z5336 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2660 u123 123),(R Z5819 u120 120),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u79 Z525 79),Z3783,Z7038,(R u79 Z525 79)⟩,⟨(R u121 Z1280 121),(R Z4799 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2013,Z5478,Z2013,Z2013⟩,⟨(R u53 Z2807 53),Z6002,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z678,(R Z4030 u78 78),Z7191,Z678⟩,⟨Z1447,(R Z4888 u78 78),Z1447,Z1447⟩,⟨Z2244,(R Z5659 u120 120),Z2244,Z2244⟩,⟨Z3061,Z6274,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3413,Z6614,(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R Z4562 u106 106),Z7448,(R u4 Z990 4)⟩,⟨(R u32 Z1620 32),Z5223,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u111 Z2444 111),(R Z5765 u106 106),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u68 Z367 68),Z3620,Z6822,(R u68 Z367 68)⟩,⟨Z1146,Z4724,Z7663,Z1146⟩,⟨Z1865,(R Z5379 u106 106),Z1865,Z1865⟩,⟨Z2700,(R (R Z5839 u114 114) u120 120),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z566 4),Z3829,Z7066,(R u4 Z566 4)⟩,⟨Z1322,(R Z4838 u78 78),Z1322,Z1322⟩,⟨Z2060,(R Z5504 u120 120),Z2060,Z2060⟩,⟨(R Z2857 u120 120),Z6082,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4150 u106 106),Z7259,(R u79 Z748 79)⟩,⟨Z1499,Z5059,Z1499,Z1499⟩,⟨(R Z2289 u106 106),Z5680,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6336,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3269 64),Z6430,(R u65 Z21 65)⟩,⟨Z859,Z4242,Z7335,Z859⟩,⟨Z1520,Z5129,Z1520,Z1520⟩,⟨Z2349,Z5705,Z2349,Z2349⟩⟩,⟨⟨(R u65 Z219 65),Z3469,Z6735,(R u65 Z219 65)⟩,⟨(R u117 Z1059 117),(R Z4626 u114 114),Z7502,(R u117 Z1059 117)⟩,⟨Z1729,(R (R Z5273 u106 106) u120 120),Z1729,Z1729⟩,⟨(R u111 Z2487 111),(R Z5787 u106 106),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u65 Z427 65),Z3690,Z6874,(R u65 Z427 65)⟩,⟨(R u32 Z1184 32),(R Z4767 u78 78),Z7772,(R u32 Z1184 32)⟩,⟨Z1952,(R Z5405 u114 114),Z1952,Z1952⟩,⟨(R u117 Z2738 117),(R (R Z5859 u114 114) u120 120),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3883,Z7108,(R u79 Z640 79)⟩,⟨Z1368,(R Z4858 u78 78),Z1368,Z1368⟩,⟨(R Z2131 u106 106),(R Z5555 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),Z6162,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3317,Z6494,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z916 u114 114),Z4344,Z7386,(R Z916 u114 114)⟩,⟨(R u32 Z1562 32),(R Z5161 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2365,Z5731,Z2365,Z2365⟩⟩,⟨⟨(R Z280 u78 78),Z3527,Z6767,(R Z280 u78 78)⟩,⟨Z1100,Z4669,Z7582,Z1100⟩,⟨Z1803,(R Z5302 u114 114),Z1803,Z1803⟩,⟨Z2580,(R Z5805 u114 114),Z2580,Z2580⟩⟩,⟨⟨(R Z487 u78 78),Z3733,Z6944,(R Z487 u78 78)⟩,⟨(R u57 Z1239 57),(R Z4784 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1976,Z5446,Z1976,Z1976⟩,⟨(R u53 Z2756 53),Z5958,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z664,(R Z4004 u78 78),Z7145,Z664⟩,⟨Z1418,(R Z4875 u78 78),Z1418,Z1418⟩,⟨(R Z2210 u47 47),(R Z5576 u114 114),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2956 57),Z6234,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3359,Z6554,(R u4 Z154 4)⟩,⟨Z968,Z4486,Z7428,Z968⟩,⟨(R u32 Z1607 32),Z5191,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2432 111),(R Z5753 u106 106),(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u4 Z339 4),Z3577,Z6788,(R u4 Z339 4)⟩,⟨Z1122,Z4704,Z7646,Z1122⟩,⟨(R u4 Z1837 4),(R Z5359 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,(R Z5823 u114 114),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z538 79),Z3789,Z7051,(R u79 Z538 79)⟩,⟨Z1299,(R Z4806 u78 78),Z1299,Z1299⟩,⟨Z2030,Z5485,Z2030,Z2030⟩,⟨(R u53 Z2817 53),Z6022,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4038 u78 78),Z7217,(R u79 Z736 79)⟩,⟨Z1470,(R (R Z4893 u78 78) u114 114),Z1470,Z1470⟩,⟨Z2256,(R Z5665 u106 106),Z2256,Z2256⟩,⟨(R u64 Z3071 64),Z6294,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3420,Z6638,(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R (R Z4574 u106 106) u120 120),Z7454,(R u68 Z1006 68)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5247,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u111 Z2448 111),(R (R Z5770 u106 106) u120 120),(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨(R u68 Z377 68),Z3637,Z6829,(R u68 Z377 68)⟩,⟨Z1158,Z4729,Z7674,Z1158⟩,⟨(R u53 Z1891 53),(R Z5386 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z5843 u120 120),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3837,Z7071,(R u68 Z581 68)⟩,⟨Z1331,(R Z4842 u78 78),Z1331,Z1331⟩,⟨Z2078,Z5521,Z2078,Z2078⟩,⟨Z2871,Z6106,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z752 79),(R Z4174 u120 120),Z7281,(R u79 Z752 79)⟩,⟨(R u32 Z1503 32),Z5071,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2293,Z5685,Z2293,Z2293⟩,⟨Z3158,Z6358,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3206 u122 122) u128 128),Z6378,(R u1 Z6 1)⟩,⟨(R u32 Z774 32),Z4188,Z7297,(R u32 Z774 32)⟩,⟨Z1508,(R Z5084 u120 120),Z1508,Z1508⟩,⟨(R Z2319 u47 47),Z5690,(R Z2319 u47 47),(R Z2319 u47 47)⟩⟩,⟨⟨(R u1 Z180 1),Z3428,Z6666,(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R Z4586 u106 106),Z7462,(R u68 Z1015 68)⟩,⟨(R u1 Z1668 1),Z5257,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u64 Z2468 64),(R (R (R Z5775 u106 106) u114 114) u120 120),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3649,Z6842,(R u1 Z389 1)⟩,⟨Z1165,(R Z4752 u78 78),Z7693,Z1165⟩,⟨(R u117 Z1909 117),(R Z5393 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2723 53),(R Z5848 u120 120),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3861,Z7077,(R u68 Z590 68)⟩,⟨(R Z1340 u122 122),(R Z4847 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2083,Z5535,Z2083,Z2083⟩,⟨(R u64 Z2879 64),Z6122,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 (R u32 Z3274 32) 64),Z6454,(R u65 Z28 65)⟩,⟨Z879,Z4282,Z7344,Z879⟩,⟨(R (R Z1547 u78 78) u96 96),Z5140,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2354,(R (R Z5711 u106 106) u114 114),Z2354,Z2354⟩⟩,⟨⟨Z248,Z3481,Z6740,Z248⟩,⟨(R u117 Z1069 117),Z4646,Z7525,(R u117 Z1069 117)⟩,⟨(R Z1760 u106 106),(R Z5281 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2498,Z5794,Z2498,Z2498⟩⟩,⟨⟨Z440,Z3712,Z6895,Z440⟩,⟨(R u32 Z1197 32),(R Z4773 u78 78),Z7804,(R u32 Z1197 32)⟩,⟨Z1963,Z5411,Z1963,Z1963⟩,⟨(R u117 Z2744 117),(R Z5864 u120 120),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z653,(R Z3978 u78 78),Z7116,Z653⟩,⟨Z1375,(R (R Z4863 u78 78) u106 106),Z1375,Z1375⟩,⟨Z2150,(R Z5562 u120 120),Z2150,Z2150⟩,⟨(R u121 Z2943 121),Z6186,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3327,Z6510,(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,Z4368,Z7400,Z938⟩,⟨Z1590,(R Z5172 u114 114),Z1590,Z1590⟩,⟨Z2382,Z5737,Z2382,Z2382⟩⟩,⟨⟨Z304,Z3539,Z6773,Z304⟩,⟨Z1107,(R Z4676 u114 114),Z7601,Z1107⟩,⟨Z1816,Z5312,Z1816,Z1816⟩,⟨Z2622,(R Z5811 u120 120),Z2622,Z2622⟩⟩,⟨⟨Z493,Z3741,Z6976,Z493⟩,⟨(R u121 Z1268 121),(R Z4792 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2001 u47 47),(R Z5460 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2761 53),Z5974,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z669,(R Z4013 u78 78),Z7163,Z669⟩,⟨Z1436,(R Z4881 u78 78),Z1436,Z1436⟩,⟨(R u111 Z2222 111),(R Z5583 u120 120),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3010 57),Z6250,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3382,Z6578,(R u68 Z161 68)⟩,⟨(R u4 Z978 4),Z4506,Z7435,(R u4 Z978 4)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5204 u120 120),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z5758 u106 106),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩⟩,⟨⟨(R u4 Z347 4),Z3589,Z6800,(R u4 Z347 4)⟩,⟨Z1127,(R Z4714 u120 120),Z7653,Z1127⟩,⟨(R u68 Z1854 68),(R Z5369 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z5831,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z554 4),Z3800,Z7058,(R u4 Z554 4)⟩,⟨Z1310,(R (R Z4816 u78 78) u106 106),Z1310,Z1310⟩,⟨Z2040,Z5493,Z2040,Z2040⟩,⟨(R u53 Z2822 53),Z6050,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4047 u78 78),Z7232,(R u111 (R u79 Z741 79) 111)⟩,⟨Z1476,(R (R Z4898 u78 78) u120 120),Z1476,Z1476⟩,⟨Z2268,(R Z5670 u106 106),Z2268,Z2268⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z6312,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3237 u47 47),Z6402,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4222,Z7302,(R u1 Z817 1)⟩,⟨(R u32 Z1512 32),(R Z5098 u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u111 Z2323 111),(R Z5697 u114 114),(R u111 Z2323 111),(R u111 Z2323 111)⟩⟩,⟨⟨(R u1 Z187 1),Z3446,Z6716,(R u1 Z187 1)⟩,⟨(R u53 Z1032 53),Z4604,Z7472,(R u53 Z1032 53)⟩,⟨(R u65 Z1698 65),Z5261,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R (R Z5779 u106 106) u120 120),Z2472,Z2472⟩⟩,⟨⟨(R u1 Z401 1),Z3675,Z6851,(R u1 Z401 1)⟩,⟨Z1176,(R Z4757 u78 78),Z7703,Z1176⟩,⟨Z1935,Z5398,Z1935,Z1935⟩,⟨(R u53 Z2728 53),Z5852,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z618,Z3875,Z7086,Z618⟩,⟨Z1347,(R Z4851 u78 78),Z1347,Z1347⟩,⟨(R u57 Z2093 57),Z5541,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2918 57),Z6130,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3278 64),Z6462,(R u65 Z32 65)⟩,⟨Z888,Z4302,Z7357,Z888⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5148 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2358,Z5718,Z2358,Z2358⟩⟩,⟨⟨Z254,Z3493,Z6746,Z254⟩,⟨Z1087,Z4654,Z7542,Z1087⟩,⟨Z1765,(R Z5288 u120 120),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5798 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z453,Z3721,Z6917,Z453⟩,⟨(R Z1229 u96 96),(R Z4777 u78 78),Z7838,(R Z1229 u96 96)⟩,⟨Z1968,Z5416,Z1968,Z1968⟩,⟨(R u117 Z2749 117),Z5868,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z657,(R Z3986 u78 78),Z7131,Z657⟩,⟨(R Z1391 u123 123),(R (R Z4867 u78 78) u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2159,Z5567,Z2159,Z2159⟩,⟨(R u57 Z2949 57),Z6198,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3339,Z6534,(R u68 (R u65 Z115 65) 68)⟩,⟨Z954,(R Z4406 u120 120),Z7414,Z954⟩,⟨Z1594,Z5177,Z1594,Z1594⟩,⟨(R Z2398 u78 78),Z5744,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z317,Z3563,Z6779,Z317⟩,⟨Z1114,(R Z4682 u114 114),Z7635,Z1114⟩,⟨(R u4 Z1825 4),(R Z5323 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z5816,Z2639,Z2639⟩⟩,⟨⟨(R Z518 u15 15),Z3778,Z7004,(R Z518 u15 15)⟩,⟨(R u121 Z1276 121),(R Z4796 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2010,(R Z5472 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2788 117),Z5990,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z675,(R Z4024 u78 78),Z7179,Z675⟩,⟨Z1444,(R (R Z4885 u78 78) u120 120),Z1444,Z1444⟩,⟨(R Z2239 u123 123),Z5654,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3014 57),Z6262,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3388,Z6602,(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R Z4514 u106 106),Z7442,(R u4 Z986 4)⟩,⟨(R u32 Z1617 32),Z5215,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2441 111),(R (R Z5762 u106 106) u114 114),(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u68 Z361 68),Z3595,Z6819,(R u68 Z361 68)⟩,⟨Z1135,(R Z4719 u120 120),Z7658,Z1135⟩,⟨(R u68 Z1862 68),(R (R Z5376 u106 106) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,Z5836,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z561 4),Z3809,Z7062,(R u4 Z561 4)⟩,⟨Z1315,(R Z4823 u78 78),Z1315,Z1315⟩,⟨Z2053,Z5500,Z2053,Z2053⟩,⟨(R u117 Z2846 117),Z6070,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z745 79),Z4126,Z7242,(R u79 Z745 79)⟩,⟨Z1496,(R Z4902 u78 78),Z1496,Z1496⟩,⟨Z2278,(R Z5676 u120 120),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6326,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3266 64),Z6418,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4234,Z7332,(R u65 Z845 65)⟩,⟨(R u32 Z1516 32),Z5113,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 Z2336 111),(R Z5702 u120 120),(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3455,Z6732,(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),Z4613,Z7479,(R u117 Z1053 117)⟩,⟨Z1712,(R Z5268 u106 106),Z1712,Z1712⟩,⟨(R u111 Z2482 111),(R (R Z5784 u106 106) u120 120),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u65 Z421 65),Z3683,Z6869,(R u65 Z421 65)⟩,⟨Z1180,(R Z4763 u78 78),Z7736,Z1180⟩,⟨Z1945,Z5402,Z1945,Z1945⟩,⟨(R u53 Z2735 53),(R Z5856 u114 114),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z637 79),Z3880,Z7095,(R u79 Z637 79)⟩,⟨Z1359,(R (R Z4855 u78 78) u120 120),Z1359,Z1359⟩,⟨(R u121 Z2125 121),(R (R Z5547 u106 106) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z6146,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 (R u32 Z3282 32) 64),Z6478,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z913 u114 114),Z4311,Z7366,(R Z913 u114 114)⟩,⟨(R u32 Z1557 32),(R Z5154 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2362,Z5725,Z2362,Z2362⟩⟩,⟨⟨(R Z276 u78 78),Z3501,Z6762,(R Z276 u78 78)⟩,⟨Z1095,Z4665,Z7574,Z1095⟩,⟨Z1788,Z5295,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5802 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z462,Z3727,Z6934,Z462⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4781 u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1973,Z5428,Z1973,Z1973⟩,⟨Z2753,Z5872,Z2753,Z2753⟩⟩,⟨⟨Z661,(R Z3994 u78 78),Z7139,Z661⟩,⟨(R u32 Z1395 32),(R Z4871 u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2189,Z5571,Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6214,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3353,Z6546,(R u4 Z144 4)⟩,⟨Z964,(R Z4474 u106 106),Z7425,Z964⟩,⟨(R u79 Z1598 79),(R Z5187 u120 120),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u111 Z2429 111),Z5750,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨Z330,Z3570,Z6783,Z330⟩,⟨Z1119,(R Z4694 u120 120),Z7643,Z1119⟩,⟨(R u4 Z1833 4),Z5337,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2661 u123 123),Z5820,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u79 Z526 79),Z3784,Z7041,(R u79 Z526 79)⟩,⟨Z1282,(R Z4802 u78 78),Z1282,Z1282⟩,⟨(R u111 Z2020 111),Z5480,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2808 53),Z6006,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4032 u78 78),Z7196,(R u79 Z733 79)⟩,⟨Z1450,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1450,Z1450⟩,⟨Z2245,Z5662,Z2245,Z2245⟩,⟨Z3062,Z6278,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3415,Z6622,(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R Z4564 u106 106),Z7449,(R u68 Z999 68)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5228,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z5766 u106 106),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨(R u68 Z371 68),Z3632,Z6823,(R u68 Z371 68)⟩,⟨Z1151,Z4725,Z7665,Z1151⟩,⟨(R u53 Z1874 53),(R Z5380 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,(R Z5840 u114 114),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z574 68),Z3830,Z7068,(R u68 Z574 68)⟩,⟨Z1325,(R (R Z4839 u78 78) u106 106),Z1325,Z1325⟩,⟨Z2061,(R Z5505 u120 120),Z2061,Z2061⟩,⟨(R u64 Z2864 64),Z6086,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4158,Z7260,(R u111 (R u79 Z749 79) 111)⟩,⟨Z1500,Z5061,Z1500,Z1500⟩,⟨(R Z2290 u106 106),(R Z5681 u114 114),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6342,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3270 64),Z6434,(R u65 Z22 65)⟩,⟨Z864,Z4246,Z7337,Z864⟩,⟨Z1531,Z5130,Z1531,Z1531⟩,⟨Z2350,Z5706,Z2350,Z2350⟩⟩,⟨⟨Z225,Z3470,Z6736,Z225⟩,⟨(R u117 Z1062 117),Z4630,Z7506,(R u117 Z1062 117)⟩,⟨Z1734,(R Z5274 u106 106),Z1734,Z1734⟩,⟨(R u111 Z2489 111),(R Z5788 u106 106),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u65 Z428 65),Z3691,Z6879,(R u65 Z428 65)⟩,⟨Z1186,(R Z4768 u78 78),Z7782,Z1186⟩,⟨Z1954,(R Z5407 u114 114),Z1954,Z1954⟩,⟨(R u117 Z2739 117),(R Z5860 u114 114),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3884,Z7109,(R u79 Z641 79)⟩,⟨Z1369,(R (R Z4859 u78 78) u106 106),Z1369,Z1369⟩,⟨Z2138,Z5556,Z2138,Z2138⟩,⟨(R u121 Z2939 121),Z6170,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3319,Z6497,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R Z4354 u120 120),Z7388,Z917⟩,⟨Z1564,Z5164,Z1564,Z1564⟩,⟨Z2366,Z5733,Z2366,Z2366⟩⟩,⟨⟨Z281,Z3530,Z6768,Z281⟩,⟨Z1101,Z4670,Z7588,Z1101⟩,⟨Z1805,(R Z5307 u120 120),Z1805,Z1805⟩,⟨Z2581,(R Z5806 u114 114),Z2581,Z2581⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3735,Z6961,(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1242 57),(R Z4785 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1977,Z5447,Z1977,Z1977⟩,⟨(R u53 Z2757 53),Z5962,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z665,(R Z4008 u78 78),Z7150,Z665⟩,⟨Z1424,(R Z4876 u78 78),Z1424,Z1424⟩,⟨(R Z2212 u47 47),(R Z5577 u120 120),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3000 57),Z6236,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3373,Z6556,(R u4 Z155 4)⟩,⟨Z969,Z4494,Z7429,Z969⟩,⟨(R u32 Z1608 32),Z5192,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2433 111),(R Z5754 u106 106),(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R u4 Z340 4),Z3579,Z6789,(R u4 Z340 4)⟩,⟨Z1123,Z4706,Z7647,Z1123⟩,⟨(R u4 Z1838 4),Z5362,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,(R (R Z5824 u114 114) u120 120),Z2667,Z2667⟩⟩,⟨⟨Z543,Z3791,Z7053,Z543⟩,⟨Z1300,(R Z4808 u78 78),Z1300,Z1300⟩,⟨Z2032,Z5487,Z2032,Z2032⟩,⟨(R u53 Z2818 53),Z6030,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4040 u78 78),Z7221,(R u79 Z737 79)⟩,⟨Z1471,(R (R Z4894 u78 78) u120 120),Z1471,Z1471⟩,⟨Z2258,(R (R Z5666 u106 106) u114 114),Z2258,Z2258⟩,⟨Z3072,Z6298,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3422,Z6646,(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R (R Z4576 u106 106) u120 120),Z7455,(R u68 Z1008 68)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5248 u106 106),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2454,(R Z5771 u106 106),Z2454,Z2454⟩⟩,⟨⟨(R u68 Z378 68),Z3641,Z6830,(R u68 Z378 68)⟩,⟨Z1160,Z4730,Z7676,Z1160⟩,⟨(R u117 Z1900 117),Z5387,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2716 u114 114),Z5844,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u68 Z583 68),Z3839,Z7072,(R u68 Z583 68)⟩,⟨(R Z1336 u122 122),(R (R Z4843 u78 78) u114 114),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2079 u120 120),Z5525,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 Z2873 64),Z6110,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z758,(R Z4176 u120 120),Z7293,Z758⟩,⟨(R u32 Z1504 32),Z5072,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2294 u106 106),Z5686,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3174 64),Z6362,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3207 u122 122) u128 128),Z6382,(R u1 Z8 1)⟩,⟨(R Z780 u15 15),Z4198,Z7298,(R Z780 u15 15)⟩,⟨Z1509,Z5087,Z1509,Z1509⟩,⟨Z2320,Z5691,Z2320,Z2320⟩⟩,⟨⟨(R u1 Z181 1),Z3430,Z6674,(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),(R Z4587 u106 106),Z7463,(R u68 Z1016 68)⟩,⟨(R u65 Z1689 65),(R Z5258 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2469,(R (R Z5776 u106 106) u114 114),Z2469,Z2469⟩⟩,⟨⟨(R u1 Z392 1),Z3651,Z6843,(R u1 Z392 1)⟩,⟨Z1166,(R Z4753 u78 78),Z7699,Z1166⟩,⟨(R u117 Z1911 117),Z5394,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),(R Z5849 u120 120),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3866,Z7078,(R u68 Z592 68)⟩,⟨Z1341,(R Z4848 u78 78),Z1341,Z1341⟩,⟨(R u57 Z2086 57),(R Z5538 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2882,Z6123,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3275 64),Z6455,(R u65 Z29 65)⟩,⟨Z882,Z4286,Z7349,Z882⟩,⟨(R (R Z1549 u78 78) u96 96),Z5141,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2355,(R (R Z5713 u106 106) u120 120),Z2355,Z2355⟩⟩,⟨⟨Z249,Z3488,Z6742,Z249⟩,⟨Z1076,Z4648,Z7527,Z1076⟩,⟨(R (R Z1762 u106 106) u114 114),Z5282,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R Z2506 u128 128),Z5795,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z446,Z3713,Z6897,Z446⟩,⟨Z1205,(R (R Z4774 u78 78) u106 106),Z7806,Z1205⟩,⟨Z1964,(R Z5412 u120 120),Z1964,Z1964⟩,⟨(R u117 Z2745 117),(R Z5865 u120 120),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z654,(R Z3980 u78 78),Z7118,Z654⟩,⟨Z1378,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1378,Z1378⟩,⟨Z2151,Z5564,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z6187,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3331,Z6514,(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,Z4374,Z7402,Z940⟩,⟨(R u79 Z1591 79),(R Z5174 u120 120),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2388,(R (R Z5739 u114 114) u120 120),Z2388,Z2388⟩⟩,⟨⟨(R Z306 u15 15),Z3540,Z6774,(R Z306 u15 15)⟩,⟨Z1108,(R (R Z4678 u114 114) u120 120),Z7619,Z1108⟩,⟨Z1817,Z5313,Z1817,Z1817⟩,⟨Z2623,(R Z5812 u120 120),Z2623,Z2623⟩⟩,⟨⟨(R Z514 u15 15),Z3756,Z6978,(R Z514 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z4793 u78 78) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2003 u47 47),(R (R Z5467 u106 106) u114 114),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2762 53),Z5978,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z670,(R Z4016 u78 78),Z7168,Z670⟩,⟨(R Z1441 u96 96),(R Z4882 u78 78),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2224,Z5585,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6254,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3384,Z6582,(R u68 Z162 68)⟩,⟨(R u4 Z980 4),Z4509,Z7436,(R u4 Z980 4)⟩,⟨(R u32 Z1614 32),Z5207,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2438 111),(R Z5759 u106 106),(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u4 Z351 4),Z3591,Z6806,(R u4 Z351 4)⟩,⟨Z1128,(R Z4716 u120 120),Z7654,Z1128⟩,⟨(R u68 Z1857 68),Z5372,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,(R Z5832 u120 120),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z555 4),Z3801,Z7059,(R u4 Z555 4)⟩,⟨Z1311,(R Z4818 u78 78),Z1311,Z1311⟩,⟨Z2044,(R Z5494 u114 114),Z2044,Z2044⟩,⟨(R u117 Z2843 117),Z6054,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4048 u78 78),Z7233,(R u79 Z742 79)⟩,⟨Z1479,(R (R Z4899 u78 78) u120 120),Z1479,Z1479⟩,⟨Z2274,(R Z5671 u106 106),Z2274,Z2274⟩,⟨(R (R Z3102 u122 122) u123 123),Z6314,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u111 Z3257 111),Z6406,(R u1 Z14 1)⟩,⟨Z833,Z4226,Z7303,Z833⟩,⟨(R u32 Z1513 32),Z5101,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 Z2325 111),(R Z5698 u120 120),(R u111 Z2325 111),(R u111 Z2325 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3451,Z6719,(R u65 Z202 65)⟩,⟨(R u53 Z1033 53),(R Z4606 u120 120),Z7474,(R u53 Z1033 53)⟩,⟨(R u65 Z1700 65),Z5263,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2473 64),(R Z5780 u106 106),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u1 Z402 1),Z3677,Z6852,(R u1 Z402 1)⟩,⟨Z1177,(R Z4759 u78 78),Z7719,Z1177⟩,⟨Z1937,(R Z5399 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2729 53),(R (R Z5853 u114 114) u120 120),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z619,Z3876,Z7087,Z619⟩,⟨Z1348,(R Z4852 u78 78),Z1348,Z1348⟩,⟨(R u57 Z2095 57),(R Z5544 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z6134,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 (R u32 Z3279 32) 64),Z6466,(R u65 Z33 65)⟩,⟨Z895,Z4306,Z7358,Z895⟩,⟨Z1553,(R Z5149 u106 106),Z1553,Z1553⟩,⟨Z2359,(R Z5721 u120 120),Z2359,Z2359⟩⟩,⟨⟨Z264,Z3495,Z6749,Z264⟩,⟨Z1088,Z4656,Z7568,Z1088⟩,⟨Z1776,Z5291,Z1776,Z1776⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5799,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z456,Z3722,Z6920,Z456⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4778 u78 78) u114 114),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1970,Z5417,Z1970,Z1970⟩,⟨(R u117 Z2750 117),(R Z5869 u120 120),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z658,(R Z3988 u78 78),Z7132,Z658⟩,⟨(R Z1392 u123 123),(R Z4868 u78 78),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2160,(R Z5568 u120 120),Z2160,Z2160⟩,⟨(R u57 Z2950 57),Z6202,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3341,Z6536,(R u68 (R u65 Z116 65) 68)⟩,⟨Z956,Z4418,Z7417,Z956⟩,⟨(R u79 Z1595 79),(R (R Z5179 u114 114) u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5747 u120 120),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨(R u79 Z321 79),Z3566,Z6780,(R u79 Z321 79)⟩,⟨Z1115,(R Z4686 u114 114),Z7637,Z1115⟩,⟨(R u4 Z1827 4),Z5326,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,(R Z5817 u114 114),Z2646,Z2646⟩⟩,⟨⟨(R u79 Z520 79),Z3780,Z7005,(R u79 Z520 79)⟩,⟨(R u121 Z1277 121),(R Z4797 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2011 111),Z5474,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2789 117),Z5994,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z676,(R (R Z4026 u78 78) u114 114),Z7186,Z676⟩,⟨(R Z1445 u96 96),(R Z4886 u78 78),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2242,Z5655,Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z6266,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3390,Z6606,(R u68 Z166 68)⟩,⟨(R u4 Z987 4),Z4522,Z7444,(R u4 Z987 4)⟩,⟨(R u32 Z1618 32),(R Z5218 u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z5763 u106 106),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩⟩,⟨⟨(R u68 Z365 68),Z3596,Z6820,(R u68 Z365 68)⟩,⟨Z1137,(R Z4720 u120 120),Z7661,Z1137⟩,⟨(R u68 Z1863 68),(R Z5377 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2691,Z5837,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z563 4),Z3823,Z7063,(R u4 Z563 4)⟩,⟨Z1316,(R Z4824 u78 78),Z1316,Z1316⟩,⟨Z2055,Z5502,Z2055,Z2055⟩,⟨(R u117 Z2847 117),Z6074,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4134,Z7248,(R u111 (R u79 Z746 79) 111)⟩,⟨Z1497,(R Z4903 u78 78),Z1497,Z1497⟩,⟨Z2285,Z5677,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6330,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3267 64),Z6422,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4238 u120 120),Z7333,(R u65 Z849 65)⟩,⟨Z1517,Z5114,Z1517,Z1517⟩,⟨Z2346,(R Z5703 u120 120),Z2346,Z2346⟩⟩,⟨⟨(R u65 Z212 65),Z3456,Z6733,(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),Z4622,Z7484,(R u117 Z1056 117)⟩,⟨Z1718,(R Z5269 u106 106),Z1718,Z1718⟩,⟨(R u111 Z2484 111),(R (R Z5785 u106 106) u120 120),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u65 Z422 65),Z3684,Z6870,(R u65 Z422 65)⟩,⟨Z1181,(R (R Z4764 u78 78) u120 120),Z7737,Z1181⟩,⟨Z1948,(R Z5403 u114 114),Z1948,Z1948⟩,⟨(R u53 Z2736 53),(R (R Z5857 u114 114) u120 120),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z638 79),Z3881,Z7101,(R u79 Z638 79)⟩,⟨Z1361,(R Z4856 u78 78),Z1361,Z1361⟩,⟨(R u121 Z2126 121),(R Z5550 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),Z6150,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 (R u32 Z3283 32) 64),Z6480,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z914 u114 114),Z4312,Z7383,(R Z914 u114 114)⟩,⟨(R u32 Z1558 32),(R Z5156 u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2363,(R Z5728 u120 120),Z2363,Z2363⟩⟩,⟨⟨Z277,Z3503,Z6764,Z277⟩,⟨Z1097,Z4666,Z7576,Z1097⟩,⟨Z1789,Z5296,Z1789,Z1789⟩,⟨Z2573,(R (R Z5803 u114 114) u120 120),Z2573,Z2573⟩⟩,⟨⟨Z464,Z3729,Z6937,Z464⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4782 u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1974,Z5429,Z1974,Z1974⟩,⟨(R u53 Z2754 53),Z5895,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z662,(R Z3996 u78 78),Z7140,Z662⟩,⟨(R u32 Z1401 32),(R (R Z4872 u78 78) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2191,(R (R Z5573 u114 114) u120 120),Z2191,Z2191⟩,⟨(R u57 Z2954 57),Z6218,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3355,Z6548,(R u4 Z152 4)⟩,⟨Z966,Z4478,Z7426,Z966⟩,⟨(R u79 Z1599 79),(R Z5188 u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 Z2430 111),Z5751,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨Z334,Z3574,Z6784,Z334⟩,⟨Z1120,(R Z4696 u120 120),Z7644,Z1120⟩,⟨(R u4 Z1834 4),Z5356,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2663 u123 123),Z5821,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u79 Z531 79),Z3786,Z7042,(R u79 Z531 79)⟩,⟨Z1288,(R Z4804 u78 78),Z1288,Z1288⟩,⟨(R u111 Z2021 111),Z5481,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2809 53),Z6010,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4034 u78 78) u120 120),Z7197,(R u79 Z734 79)⟩,⟨Z1458,(R (R Z4891 u78 78) u114 114),Z1458,Z1458⟩,⟨Z2248,(R Z5663 u106 106),Z2248,Z2248⟩,⟨(R u64 Z3069 64),Z6280,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3417,Z6630,(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R Z4570 u106 106),Z7451,(R u68 Z1002 68)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5231 u120 120),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z5767 u106 106),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨(R u68 Z372 68),Z3633,Z6825,(R u68 Z372 68)⟩,⟨Z1153,Z4726,Z7667,Z1153⟩,⟨(R u53 Z1879 53),(R Z5381 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z5841 u114 114),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3833,Z7069,(R u68 Z577 68)⟩,⟨Z1326,(R Z4840 u78 78),Z1326,Z1326⟩,⟨Z2065,Z5507,Z2065,Z2065⟩,⟨Z2865,Z6094,Z2865,Z2865⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4162,Z7261,(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1501 32),Z5065,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2291 u106 106),(R Z5683 u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6350,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u32 Z3271 32) 64),Z6442,(R u65 Z23 65)⟩,⟨Z873,Z4250,Z7339,Z873⟩,⟨Z1533,Z5131,Z1533,Z1533⟩,⟨Z2351,Z5707,Z2351,Z2351⟩⟩,⟨⟨Z228,Z3471,Z6737,Z228⟩,⟨(R u117 Z1064 117),(R Z4634 u120 120),Z7508,(R u117 Z1064 117)⟩,⟨Z1735,(R Z5276 u106 106),Z1735,Z1735⟩,⟨Z2491,Z5789,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z430 65),Z3696,Z6886,(R u65 Z430 65)⟩,⟨(R u32 Z1190 32),(R Z4769 u78 78),Z7783,(R u32 Z1190 32)⟩,⟨Z1955,(R Z5408 u120 120),Z1955,Z1955⟩,⟨(R u117 Z2740 117),(R Z5861 u114 114),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z644,Z3885,Z7110,Z644⟩,⟨Z1370,(R (R Z4860 u78 78) u106 106),Z1370,Z1370⟩,⟨Z2145,Z5557,Z2145,Z2145⟩,⟨(R u121 Z2940 121),Z6174,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3321,Z6498,(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,Z4358,Z7393,Z922⟩,⟨Z1566,Z5165,Z1566,Z1566⟩,⟨Z2367,(R Z5734 u120 120),Z2367,Z2367⟩⟩,⟨⟨Z291,Z3531,Z6769,Z291⟩,⟨Z1102,Z4671,Z7593,Z1102⟩,⟨Z1813,(R Z5308 u120 120),Z1813,Z1813⟩,⟨Z2582,Z5808,Z2582,Z2582⟩⟩,⟨⟨(R Z490 u106 106),Z3737,Z6967,(R Z490 u106 106)⟩,⟨(R u57 Z1248 57),(R Z4787 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1981,(R Z5450 u120 120),Z1981,Z1981⟩,⟨(R u53 Z2758 53),Z5966,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z666,(R (R Z4010 u78 78) u106 106),Z7158,Z666⟩,⟨Z1429,(R (R Z4877 u78 78) u114 114),Z1429,Z1429⟩,⟨(R Z2215 u47 47),Z5580,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3001 57),Z6238,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3375,Z6562,(R u4 Z157 4)⟩,⟨Z970,(R Z4498 u120 120),Z7430,Z970⟩,⟨(R u32 Z1609 32),Z5200,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 (R u79 Z2434 79) 111),(R (R Z5755 u106 106) u114 114),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩⟩,⟨⟨(R u4 Z341 4),Z3581,Z6791,(R u4 Z341 4)⟩,⟨Z1124,Z4708,Z7648,Z1124⟩,⟨(R u68 Z1848 68),Z5364,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,(R Z5825 u114 114),Z2668,Z2668⟩⟩,⟨⟨Z546,Z3792,Z7055,Z546⟩,⟨Z1302,(R (R Z4809 u78 78) u120 120),Z1302,Z1302⟩,⟨Z2033,(R Z5490 u120 120),Z2033,Z2033⟩,⟨(R u53 Z2819 53),Z6034,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4042 u78 78),Z7228,(R u111 (R u79 Z738 79) 111)⟩,⟨Z1472,(R Z4895 u78 78),Z1472,Z1472⟩,⟨Z2264,(R Z5667 u106 106),Z2264,Z2264⟩,⟨Z3098,Z6302,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3424,Z6654,(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R Z4578 u106 106),Z7456,(R u68 Z1010 68)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5250,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2465,(R Z5772 u106 106),Z2465,Z2465⟩⟩,⟨⟨(R u68 Z379 68),Z3642,Z6835,(R u68 Z379 68)⟩,⟨Z1161,Z4731,Z7683,Z1161⟩,⟨(R u117 Z1903 117),Z5389,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2717 u120 120),Z5845,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z586 68),Z3840,Z7073,(R u68 Z586 68)⟩,⟨(R Z1337 u122 122),(R Z4844 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2080 u120 120),(R Z5528 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 Z2876 64),Z6114,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u32 Z770 32),Z4178,Z7294,(R u32 Z770 32)⟩,⟨Z1505,Z5074,Z1505,Z1505⟩,⟨Z2295,(R Z5687 u114 114),Z2295,Z2295⟩,⟨Z3183,Z6366,Z3183,Z3183⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38431 ok38431)
