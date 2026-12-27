import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7986798679) (lf 6051171644292049518604) (lf 90117)) (node (lf 8412526037914533249156) (lf 1089626) (lf 118760409858116) (lf 8412526037914533249156)) (node (lf 12819243169) (lf 13825163342) (lf 12819243169) (lf 12819243169)) (node (lf 1567305452923551820) (lf 1135020364117262414) (lf 1567305452923551820) (lf 1567305452923551820))) (node (node (lf 1384601) (lf 3514795) (lf 8191201123528620867598) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 1026919677798285319) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 8264952087519248678956) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644037) (lf 1144052852273938522) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14027202705) (lf 3408183) (lf 127553416003606) (lf 14027202705)) (node (lf 132503030833297) (lf 126452763508820) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781587041621250719886) (lf 9298122879135705120814) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811051) (lf 1022407285433204758) (lf 811051) (lf 811051))) (node (node (lf 10805797015) (lf 3424615) (lf 101166210285606) (lf 10805797015)) (node (lf 8120639513) (lf 112161729380396) (lf 8120639513) (lf 8120639513)) (node (lf 52232641372183) (lf 1026922976333430842) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510795824) (lf 1022420481317765168) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1204363) (lf 136905775456473) (lf 7231862344203410636812) (lf 1204363)) (node (lf 1035923583015338118) (lf 16912449543) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624729795) (lf 17046683732) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 1026943867054456916) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3260687) (lf 6789122476433113088020) (lf 13624270987)) (node (lf 1433647) (lf 963872583764852794) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 1080958476085788716) (lf 13893197963) (lf 13893197963)) (node (lf 135805189808295) (lf 9298240003512342544486) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 103364830920736) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 1117010363385823239) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573325) (lf 8264979113515059462196) (lf 123709085573325) (lf 123709085573325)) (node (lf 1663147) (lf 1022408385213284378) (lf 1663147) (lf 1663147))) (node (node (lf 12819030159) (lf 3482023) (lf 8191183127821809025072) (lf 12819030159)) (node (lf 94905178115550791936065562) (lf 11677630510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061571270) (lf 9372026955618059157562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974947) (lf 1044959920468590648) (lf 974947) (lf 974947)))) (node (node (node (lf 122887) (lf 1007675) (lf 104463000387596) (lf 122887)) (node (lf 12416524453) (lf 1116987274514333740) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 126458870415456) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 1144050653250650196) (lf 6510288977) (lf 6510288977))) (node (node (lf 9961448974183116652550) (lf 3195163) (lf 8191183112428646236180) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 112159112249420) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 9372026947921477763116) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500738601) (lf 1022421578413490188) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1253401) (lf 3211601) (lf 91270471270436) (lf 1253401)) (node (lf 134702859493557) (lf 138546787336199) (lf 134702859493557) (lf 134702859493557)) (node (lf 8265082710607389065360) (lf 1080962874132299828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175177901) (lf 16845635616) (lf 16175177901) (lf 16175177901))) (node (node (lf 1297089471455625232) (lf 3391869) (lf 7969876246530466807864) (lf 1297089471455625232)) (node (lf 1423205656064065580) (lf 123157382692916) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 103972048106303450790821912) (lf 1008918473160212556) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056403) (lf 1022431477373730878) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598033) (lf 14093884496544902529086) (lf 7969714093854136991758) (lf 598033)) (node (lf 11745452171) (lf 1080959577006932014) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 139654083887216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827491) (lf 9372081014206750490710) (lf 827491) (lf 827491))) (node (node (lf 5435957263) (lf 3309863) (lf 84672461881366) (lf 5435957263)) (node (lf 62125695688749) (lf 1026933973798649934) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364581849158054887438) (lf 837765193840148526) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 136904835899593) (lf 9530269710) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12416393365) (lf 3195229) (lf 104464611000356) (lf 12416393365)) (node (lf 4228325399) (lf 1080990363332509798) (lf 4228325399) (lf 4228325399)) (node (lf 5704933445) (lf 9372026952319524274228) (lf 5704933445) (lf 5704933445)) (node (lf 8523735087) (lf 1022421580158320678) (lf 8523735087) (lf 8523735087))) (node (node (lf 8338730055520019054755) (lf 11678031918) (lf 127555966140476) (lf 8338730055520019054755)) (node (lf 8523341871) (lf 136351925076026) (lf 8523341871) (lf 8523341871)) (node (lf 6376087627) (lf 9150666036628746534988) (lf 6376087627) (lf 6376087627)) (node (lf 7852433461) (lf 1022439175163199568) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 155659) (lf 16712130791) (lf 78074720927756) (lf 155659)) (node (lf 3154452519) (lf 15301927012) (lf 8560226107782356140102) (lf 3154452519)) (node (lf 12416589985) (lf 131955220676686) (lf 12416589985) (lf 12416589985)) (node (lf 69825498701915) (lf 9371981930616901648462) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1138699) (lf 3211529) (lf 104463134605326) (lf 1138699)) (node (lf 103915728511141) (lf 1080962875541815348) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 837764094328520748) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229092) (lf 9371972933313251541088) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3422724115) (lf 3211577) (lf 96767358402586) (lf 3422724115)) (node (lf 1466419) (lf 136347495596039) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 8412724199592309817390) (lf 1712209) (lf 1712209)) (node (lf 1941731) (lf 1022420479572934678) (lf 1941731) (lf 1941731))) (node (node (lf 10805764239) (lf 3211625) (lf 103365233573926) (lf 10805764239)) (node (lf 12416622745) (lf 11543461932) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 9298122885732774887482) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856721) (lf 11812167728) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597587) (lf 136905641238713) (lf 6936723446222775697420) (lf 1597587)) (node (lf 3825541159) (lf 783720902088310828) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 131955757547606) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579599) (lf 1080989262411497556) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1155085) (lf 3195157) (lf 6936714443421567451156) (lf 1155085)) (node (lf 26941189316623) (lf 1035930177802911802) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167996997) (lf 1008900880974168108) (lf 5167996997) (lf 5167996997)) (node (lf 9076843046387410583718) (lf 9372081023002843512934) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980840614172431630340) (lf 3260741) (lf 7969930276531855818784) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 1144031962157006934) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595529) (lf 9371783757939645825076) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389533805) (lf 1022431474957811738) (lf 8389533805) (lf 8389533805))) (node (node (lf 855771900466610318) (lf 3473779) (lf 103365904662576) (lf 855771900466610318)) (node (lf 103916399583387) (lf 125356003328046) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061472918) (lf 8412643151291691417676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 679987) (lf 1022421581634715708) (lf 679987) (lf 679987)))) (node (node (node (lf 1171591) (lf 2072701) (lf 108861046964236) (lf 1171591)) (node (lf 15637881001) (lf 1144008872412823596) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 139653010145376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738332016672) (lf 1035945568885227606) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11745239183) (lf 3211553) (lf 8191210134026410508308) (lf 11745239183)) (node (lf 96218744414351) (lf 1117004865827602437) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 6862999539014284247086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404901) (lf 1022439170599796748) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5972893719) (lf 3424597) (lf 8191147092427720228900) (lf 5972893719)) (node (lf 103915996881045) (lf 1117015860944044039) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609772716176) (lf 8855401024664405458996) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980484301) (lf 1022421580024102948) (lf 16980484301) (lf 16980484301))) (node (node (lf 15100813457) (lf 3539325) (lf 114361557975096) (lf 15100813457)) (node (lf 103916399665325) (lf 136351522422836) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904298930391) (lf 8412724216084984234060) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 12751495230) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1106053) (lf 1148555360443678942) (lf 8191093037137563779086) (lf 1106053)) (node (lf 1417261) (lf 1135002772669693998) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 6641611587432091074604) (lf 4899528773) (lf 4899528773)) (node (lf 1876195) (lf 1135030259721961562) (lf 1876195) (lf 1876195))) (node (node (lf 3288604689) (lf 3522861) (lf 90170020102166) (lf 3288604689)) (node (lf 11879702701) (lf 1135020364855738446) (lf 11879702701) (lf 11879702701)) (node (lf 122609573945543) (lf 9297996778346138517550) (lf 122609573945543) (lf 122609573945543)) (node (lf 9150666052579048063144) (lf 1022405086275698708) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14564139161) (lf 3244383) (lf 8560181053094384680996) (lf 14564139161)) (node (lf 4228276247) (lf 1144040758115811430) (lf 4228276247) (lf 4228276247)) (node (lf 5973385237) (lf 918836584605384762) (lf 5973385237) (lf 5973385237)) (node (lf 16175194319) (lf 1130512369261789222) (lf 16175194319) (lf 16175194319))) (node (node (lf 55528894341157) (lf 12483338298) (lf 108864402407486) (lf 55528894341157)) (node (lf 17114325179) (lf 13690896460) (lf 17114325179) (lf 17114325179)) (node (lf 50033349713947) (lf 113255738146894) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549861) (lf 1022439175700070488) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1138821) (lf 16577781975) (lf 82472767504396) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 16107217008) (lf 127556637229126) (lf 88859811084653856798556166)) (node (lf 104466222547104) (lf 14362001492) (lf 104466222547104) (lf 104466222547104)) (node (lf 52232909938767) (lf 1135024762163740756) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 2885902347) (lf 3326217) (lf 114358739402766) (lf 2885902347)) (node (lf 130304812916909) (lf 1135006071070359604) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 9297996777246626889772) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 9372081019704308629600) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3391803) (lf 114359544709146) (lf 10403094675)) (node (lf 12550840499) (lf 138547525812308) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412361) (lf 9298194936729743179822) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958115) (lf 1022435872735952918) (lf 1958115) (lf 1958115))) (node (node (lf 14966595727) (lf 3441003) (lf 8191237165519779430438) (lf 14966595727)) (node (lf 16711622825) (lf 131952938975276) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 1144016568389943354) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 1022421581366280248) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 106501) (lf 1121531563521933496) (lf 7231916387398939181068) (lf 106501)) (node (lf 3825606697) (lf 94566926155820) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115943860034904068) (lf 15033172058) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144037465621446862) (lf 1080990361923141716) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 774698310208405636) (lf 3326229) (lf 7010510426915794632724) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 1116994971095728186) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 8412724198492798189612) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 1022395190134030348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 98966046916740) (lf 3227975) (lf 118757993938976) (lf 98966046916740)) (node (lf 93091568025198314593337364) (lf 125353386082394) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 9371864822732938641460) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693645) (lf 1022418281220735008) (lf 7315693645) (lf 7315693645))) (node (node (lf 999903581619536014) (lf 3408249) (lf 108863462883376) (lf 999903581619536014)) (node (lf 9224218816401005428890) (lf 138550143057966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426882133) (lf 9371873843126332932172) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 1022435875286089788) (lf 2007267) (lf 2007267)))) (node (node (node (lf 57349) (lf 1139548161054703804) (lf 127552744914956) (lf 57349)) (node (lf 3959791659) (lf 927837189676056622) (lf 3959791659) (lf 3959791659)) (node (lf 118211393167559) (lf 138553766936676) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709622460577) (lf 1144031961552732246) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13892706443) (lf 3178789) (lf 107762072190996) (lf 13892706443)) (node (lf 131404458745999) (lf 113258623828046) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 7896017207143898185774) (lf 1695823) (lf 1695823)) (node (lf 136905372803303) (lf 16845471756) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3825475609) (lf 3490135) (lf 7231952429390097743908) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 1080989263820882020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 8412724202890844700724) (lf 6107619411) (lf 6107619411)) (node (lf 7584211047) (lf 1022431475628900388) (lf 7584211047) (lf 7584211047))) (node (node (lf 1335331) (lf 3441023) (lf 8191210156016643063868) (lf 1335331)) (node (lf 16980091061) (lf 113262180548666) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930377) (lf 9371954907919625748556) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131109) (lf 15235317828) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1646727) (lf 9408965512754617893054) (lf 8560036925811680657422) (lf 1646727)) (node (lf 33538393350181) (lf 918833288956182580) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416069) (lf 783720899202629676) (lf 5436416069) (lf 5436416069)) (node (lf 1876069) (lf 1144039658134208602) (lf 1876069) (lf 1876069))) (node (node (lf 10805715087) (lf 3457327) (lf 101165136543766) (lf 10805715087)) (node (lf 132503030849705) (lf 117653516222471) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609573945487) (lf 9298077843139431333934) (lf 122609573945487) (lf 122609573945487)) (node (lf 9150666052578913616040) (lf 1022431474555158548) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 50031738707979) (lf 3514795) (lf 8191327236412815376420) (lf 50031738707979)) (node (lf 11437512784544570687510) (lf 1144050653720461432) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1761367) (lf 9298077849736501100602) (lf 1761367) (lf 1761367)) (node (lf 16040911023) (lf 1022439172344627238) (lf 16040911023) (lf 16040911023))) (node (node (lf 88255274414894044026257412) (lf 13825515598) (lf 118760007204926) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 125358016593996) (lf 12819325103) (lf 12819325103)) (node (lf 8389402715) (lf 963883575995449422) (lf 8389402715) (lf 8389402715)) (node (lf 2023543) (lf 16846094424) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138823) (lf 13872496543863466164280) (lf 7674566187574735667212) (lf 1138823)) (node (lf 783718705347707014) (lf 16643981319) (lf 122060286967896) (lf 783718705347707014)) (node (lf 4765294659) (lf 15435874388) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756520526) (lf 126450683035732) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 11476770955) (lf 3326221) (lf 5903633724897170210836) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1144013270459334708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 8265069181109560524844) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563297027211302) (lf 9372026978707803340900) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013723795) (lf 3522875) (lf 91270202834976) (lf 12013723795)) (node (lf 12550824083) (lf 1008923970718318599) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 9372080992216517935150) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859787) (lf 15234940950) (lf 1859787) (lf 1859787))) (node (node (lf 14966546583) (lf 3375473) (lf 122056931524646) (lf 14966546583)) (node (lf 34638710399003) (lf 98967723868206) (lf 34638710399003) (lf 34638710399003)) (node (lf 118211661586583) (lf 8486529196882861523002) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367650955440) (lf 1022431476971077688) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1155205) (lf 2056315) (lf 101164465455116) (lf 1155205)) (node (lf 11879653543) (lf 1035922481221517356) (lf 11879653543) (lf 11879653543)) (node (lf 8412634141899923931268) (lf 16643981402) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338081) (lf 1117024657037197396) (lf 6510338081) (lf 6510338081))) (node (node (lf 918828891648401540) (lf 3277079) (lf 8191147083631627206676) (lf 918828891648401540)) (node (lf 105015240155307) (lf 1144016568860000314) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082829) (lf 9298185928430976794668) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642341) (lf 1022405085738827788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10256777027746147745798) (lf 3408207) (lf 6936723459416915230756) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 136347495645189) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579089) (lf 98962086985780) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315497005) (lf 1130525562998865952) (lf 7315497005) (lf 7315497005))) (node (node (lf 1297089471455625232) (lf 3539321) (lf 127555160834096) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 113261777895476) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526963769429) (lf 1135019264605585484) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023651) (lf 15235252284) (lf 2023651) (lf 2023651)))) (node (node (node (lf 598023) (lf 2089087) (lf 82472901722126) (lf 598023)) (node (lf 12550774955) (lf 1008901982968873006) (lf 12550774955) (lf 12550774955)) (node (lf 127008023044291) (lf 138553901154406) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709957996704) (lf 8486529212276024311894) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1187857) (lf 3309861) (lf 118757188632596) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1008919572671741957) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784527) (lf 8486313017503677579310) (lf 52232238784527) (lf 52232238784527)) (node (lf 136904835915945) (lf 1022420479036063758) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805780631) (lf 3342681) (lf 7231970443788607258660) (lf 10805780631)) (node (lf 4228325427) (lf 1135032459349426276) (lf 4228325427) (lf 4228325427)) (node (lf 117661905731730) (lf 9298185932829023305780) (lf 117661905731730) (lf 117661905731730)) (node (lf 8523735143) (lf 16845668388) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476967587) (lf 8926167047) (lf 108864268189756) (lf 11476967587)) (node (lf 1564735) (lf 123157785346106) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570648) (lf 9371972922318135263308) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389566549) (lf 1044959921408114758) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1646725) (lf 3260675) (lf 96766553096206) (lf 1646725)) (node (lf 33538124849165) (lf 963869285229969460) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047094345) (lf 6862999537914772619308) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280644) (lf 1144040757645852762) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879456909) (lf 3375413) (lf 108861718052886) (lf 11879456909)) (node (lf 11879686313) (lf 123151745449991) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 1026916379263664174) (lf 122609439662223) (lf 122609439662223)) (node (lf 892971) (lf 1044959918052671508) (lf 892971) (lf 892971))) (node (node (lf 1270064576834265098) (lf 3457381) (lf 96768163708966) (lf 1270064576834265098)) (node (lf 3825639465) (lf 1144052852877934716) (lf 3825639465) (lf 3825639465)) (node (lf 52232775720983) (lf 9298086856935755857978) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 15235072038) (lf 1974385) (lf 1974385))) (node (node (lf 125906229469349) (lf 688135) (lf 8560181070686570725444) (lf 125906229469349)) (node (lf 12819341489) (lf 138552156323916) (lf 12819341489) (lf 12819341489)) (node (lf 6510256205) (lf 9298122896727891165262) (lf 6510256205) (lf 6510256205)) (node (lf 991351) (lf 16846143582) (lf 991351) (lf 991351)))))) (node (node (node (node (node (lf 155653) (lf 974951) (lf 6493893502061884063756) (lf 155653)) (node (lf 8412526040113556504708) (lf 1106010) (lf 8560289157077627813956) (lf 8412526040113556504708)) (node (lf 12685090993) (lf 123159127523406) (lf 12685090993) (lf 12685090993)) (node (lf 1826911) (lf 1144027563506221134) (lf 1826911) (lf 1826911))) (node (node (lf 1646745) (lf 3547567) (lf 8560136005003482988558) (lf 1646745)) (node (lf 97318390292645) (lf 1026919680147488820) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012103) (lf 8412526040109193527340) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 8486529217773582450784) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1204243) (lf 3424567) (lf 87971265249306) (lf 1204243)) (node (lf 16174686377) (lf 131950321729620) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 1008901980485795886) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 614443) (lf 1022408384944848918) (lf 614443) (lf 614443))) (node (node (lf 10805797007) (lf 3457383) (lf 7010609516003201613862) (lf 10805797007)) (node (lf 66524279119897) (lf 113261241024556) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038939215151174) (lf 1080966172667183162) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074449) (lf 1130525564072607792) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1335435) (lf 136905775456441) (lf 7674584201973245181964) (lf 1335435)) (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 14362034262) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862863) (lf 1035951066443415636) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 11476885643) (lf 3293455) (lf 8191075026037589147668) (lf 11476885643)) (node (lf 26941189349415) (lf 102263507599418) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 1135001672419541036) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 9372026979807314968678) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1220629) (lf 3547567) (lf 7969876233336327274528) (lf 1220629)) (node (lf 29140480991253) (lf 1135024762768031830) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 8412553066105004310580) (lf 132505178595533) (lf 132505178595533)) (node (lf 9224444023323630321834) (lf 1022420479841370138) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14966513807) (lf 3359091) (lf 101166881374256) (lf 14966513807)) (node (lf 94905178124557991190806554) (lf 117659421818926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191327264458147414166) (lf 9298276008120105762874) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974899) (lf 12348842040) (lf 974899) (lf 974899)))) (node (node (node (lf 188423) (lf 2072827) (lf 8560172032700990390284) (lf 188423)) (node (lf 15637749925) (lf 1135001673023848492) (lf 15637749925) (lf 15637749925)) (node (lf 47834058006599) (lf 131956428636256) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510288929) (lf 1144052852273938516) (lf 6510288929) (lf 6510288929))) (node (node (lf 9961593089371192508422) (lf 3244315) (lf 101165002326036) (lf 9961593089371192508422)) (node (lf 105015240155279) (lf 1026932874152804428) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 9298276000423524368428) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 1022425976460066828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1677910037) (lf 3244369) (lf 6789194542823244169252) (lf 1677910037)) (node (lf 101716973625493) (lf 138547525812314) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855378520966094717072) (lf 1135006070466052148) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980484325) (lf 1022408385884373028) (lf 16980484325) (lf 16980484325))) (node (node (lf 1319065) (lf 3416479) (lf 8191237175415384080440) (lf 1319065)) (node (lf 12685107381) (lf 125356405981236) (lf 12685107381) (lf 12685107381)) (node (lf 103972048137830297584074776) (lf 1026932871938129996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056371) (lf 972881979761164350) (lf 2056371) (lf 2056371)))) (node (node (node (lf 598041) (lf 14093884496544902398014) (lf 87970459942926) (lf 598041)) (node (lf 12550758563) (lf 1116988374025961518) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 138555109113976) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 843875) (lf 1026943867054456922) (lf 843875) (lf 843875))) (node (node (lf 2214731789) (lf 3375405) (lf 6789122477532624715798) (lf 2214731789)) (node (lf 62125695688721) (lf 1080977169192976462) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858300615) (lf 837765194242801710) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803273) (lf 15234875406) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14563877013) (lf 3277149) (lf 7674728330355460833316) (lf 14563877013)) (node (lf 3825524759) (lf 1117019160351539302) (lf 3825524759) (lf 3825524759)) (node (lf 5704933397) (lf 9372080995515052818484) (lf 5704933397) (lf 5704933397)) (node (lf 7449731119) (lf 1130507971215212582) (lf 7449731119) (lf 7449731119))) (node (node (lf 1351717) (lf 11678048302) (lf 7969876249829001691198) (lf 1351717)) (node (lf 1432213954964701230) (lf 138550948364346) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 6376087579) (lf 9372026965513663807564) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 1044959922079203408) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 286731) (lf 16712130775) (lf 6051198665889813790732) (lf 286731)) (node (lf 6912548903) (lf 15436128358) (lf 114362497499206) (lf 6912548903)) (node (lf 855787295642878112) (lf 136353267253326) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690001999) (lf 9372062995410194464846) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1006739467) (lf 3227913) (lf 107761669537806) (lf 1006739467)) (node (lf 97318390243469) (lf 1116991671687872517) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335817) (lf 837764094731173932) (lf 14564335817) (lf 14564335817)) (node (lf 8707908163813707907236) (lf 8855473106447699329120) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5570207763) (lf 3227961) (lf 101165404979226) (lf 5570207763)) (node (lf 434227) (lf 138546787287045) (lf 434227) (lf 434227)) (node (lf 44535523156041) (lf 9298167915131978907694) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056429) (lf 1022425977131155478) (lf 2056429) (lf 2056429))) (node (node (lf 12819112087) (lf 3228009) (lf 7231979452087373643814) (lf 12819112087)) (node (lf 16711622837) (lf 123156845821996) (lf 16711622837) (lf 16711622837)) (node (lf 122610110881991) (lf 1008908577555562554) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 16845766704) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597603) (lf 136905641107641) (lf 7010510422517748121612) (lf 1597603)) (node (lf 7046766631) (lf 810742499852582956) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 136353804124246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038159) (lf 1117018059967332436) (lf 14967038159) (lf 14967038159))) (node (node (lf 9887652990688889487364) (lf 3227925) (lf 7969732111551181389844) (lf 9887652990688889487364)) (node (lf 34637904994319) (lf 1035930177937129530) (lf 34637904994319) (lf 34637904994319)) (node (lf 42336231399437) (lf 1080958476085837868) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 9298276037806919712880) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 810731505810817156) (lf 3342661) (lf 8191291205416773091360) (lf 810731505810817156)) (node (lf 33538661720085) (lf 123154228576346) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353743) (lf 918833285667848244) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194637) (lf 1022439171539320858) (lf 7584194637) (lf 7584194637))) (node (node (lf 999887088542466190) (lf 3539315) (lf 104465416306736) (lf 999887088542466190)) (node (lf 9224227824150620029098) (lf 126455514972206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798001593970114710) (lf 8486430127586663841868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 1022424880169648188) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1237127) (lf 14020088513050675347516) (lf 114358605185036) (lf 1237127)) (node (lf 8560118009301034123428) (lf 810743599364210734) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 126459138850916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 1080981565830021206) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13892722831) (lf 3244321) (lf 104463537258516) (lf 13892722831)) (node (lf 105015105904783) (lf 1135019265209892940) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062963875027697804) (lf 7527082325669036064814) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136904835916005) (lf 1130525561656688652) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214797333) (lf 3408215) (lf 96768029491236) (lf 2214797333)) (node (lf 134702322458773) (lf 1135030260460388448) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1008905279020679220) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 1130507971080994852) (lf 16980484269) (lf 16980484269))) (node (node (lf 1843361) (lf 3359103) (lf 118759604551736) (lf 1843361)) (node (lf 139100906021045) (lf 138550545711156) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622509721) (lf 8486511192379956658252) (lf 123709622509721) (lf 123709622509721)) (node (lf 9224480056518695862450) (lf 15235268670) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1187975) (lf 1148555360443678910) (lf 8560027918612425900046) (lf 1187975)) (node (lf 26941055131685) (lf 1144009971790233646) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416071) (lf 6862972516317008347180) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 1144037459110920282) (lf 1892579) (lf 1892579))) (node (node (lf 5436088337) (lf 3359023) (lf 8560036930209727168534) (lf 5436088337)) (node (lf 97318524526737) (lf 1144027563976278094) (lf 97318524526737) (lf 97318524526737)) (node (lf 131405666967751) (lf 9371783754641110941742) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855486620552901755048) (lf 1022407285298987028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7969822190145161576596) (lf 3277151) (lf 108862657576996) (lf 7969822190145161576596)) (node (lf 4228177943) (lf 1144040758250029158) (lf 4228177943) (lf 4228177943)) (node (lf 48933972254741) (lf 8265060181606887161914) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 936839988602601510) (lf 16175194287) (lf 16175194287))) (node (node (lf 88253503491431971867082756) (lf 12483354682) (lf 114361960628286) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 117661435084876) (lf 1564847) (lf 1564847)) (node (lf 104576584825607806998102042) (lf 1008919572671791182) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549813) (lf 1044959922616074328) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 6493947545257412608012) (lf 1204357)) (node (lf 96218610196643) (lf 16107044871) (lf 118761215164496) (lf 96218610196643)) (node (lf 104465954111648) (lf 737364) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364451415) (lf 1144031961552699476) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5033385995) (lf 3195149) (lf 118756785979406) (lf 5033385995)) (node (lf 130304007577741) (lf 1135006071204577332) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 9371783753541599313964) (lf 5302231115) (lf 5302231115)) (node (lf 57731273252903) (lf 9298194966416557129828) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013707411) (lf 3440955) (lf 122056126218266) (lf 12013707411)) (node (lf 12148170915) (lf 139646903238740) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192783) (lf 9371981913024715604014) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056431) (lf 1022439171270885398) (lf 2056431) (lf 2056431))) (node (node (lf 14966841505) (lf 3457387) (lf 107763280150566) (lf 14966841505)) (node (lf 16711622809) (lf 136350985551916) (lf 16711622809) (lf 16711622809)) (node (lf 119311441649815) (lf 8412724206189379584058) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587504) (lf 882806688678707256) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 172037) (lf 1121531563521802424) (lf 7674638245168773726220) (lf 172037)) (node (lf 7046832169) (lf 94566926204972) (lf 7046832169) (lf 7046832169)) (node (lf 125907840311491) (lf 15301640282) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1117019159478976596) (lf 1843297) (lf 1843297))) (node (node (lf 918813498284261508) (lf 3162391) (lf 91269397528596) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 1116994970222804999) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448781) (lf 8486511174787770613804) (lf 5436448781) (lf 5436448781)) (node (lf 57731273498697) (lf 1022398488668962828) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 98966248267908) (lf 3260743) (lf 122056528871456) (lf 98966248267908)) (node (lf 93091568025196665124454420) (lf 126450683035655) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178579145) (lf 8265069185507607035956) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315693613) (lf 1022420480244023328) (lf 7315693613) (lf 7315693613))) (node (node (lf 999903581216882830) (lf 3424633) (lf 114361021104176) (lf 999903581216882830)) (node (lf 9224227823600260169882) (lf 139649654702126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348809) (lf 112156226519116) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007251) (lf 1022439173821022268) (lf 2007251) (lf 2007251)))) (node (node (node (lf 139271) (lf 139105000128700) (lf 8191020979543525720078) (lf 139271)) (node (lf 3959808043) (lf 927837189810274350) (lf 3959808043) (lf 3959808043)) (node (lf 127008023060679) (lf 139653278580836) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709958062288) (lf 8412724221582542372950) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 113811198697611) (lf 3195173) (lf 8560181044298291658772) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 963883578881130574) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139599) (lf 810743596478529582) (lf 44535523139599) (lf 44535523139599)) (node (lf 132506789404873) (lf 1130485979371716622) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5972959257) (lf 3178841) (lf 8191183121224739258404) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 1117018059967332357) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151171) (lf 8486511179185817124916) (lf 5839151171) (lf 5839151171)) (node (lf 8523751535) (lf 1022439172210409508) (lf 8523751535) (lf 8523751535))) (node (node (lf 2617548835) (lf 3473791) (lf 104466221613116) (lf 2617548835)) (node (lf 16980091053) (lf 12482936890) (lf 16980091053) (lf 16980091053)) (node (lf 136904298930329) (lf 8486529206778466173004) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131093) (lf 16845930564) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1187973) (lf 3162371) (lf 91268994875406) (lf 1187973)) (node (lf 26941055082509) (lf 927840488210939956) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286981) (lf 8264925065921484406828) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 1080990361923141722) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456911) (lf 3522863) (lf 103364159832086) (lf 11879456911)) (node (lf 11879702673) (lf 8926216276) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967695) (lf 9371864819434403758126) (lf 131405666967695) (lf 131405666967695)) (node (lf 909421) (lf 1022435872601735188) (lf 909421) (lf 909421))) (node (node (lf 1270046982567772170) (lf 3375461) (lf 122056797306916) (lf 1270046982567772170)) (node (lf 11437512781245633052694) (lf 1144050653250650119) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 52232775721043) (lf 9371864826031473524794) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114718415) (lf 1130525563401519142) (lf 17114718415) (lf 17114718415))) (node (node (lf 125906229436579) (lf 13825531982) (lf 122058542137406) (lf 125906229436579)) (node (lf 140200551866543) (lf 126457528238156) (lf 140200551866543) (lf 140200551866543)) (node (lf 6107603021) (lf 8265105228598277226574) (lf 6107603021) (lf 6107603021)) (node (lf 8523817079) (lf 1044959923018727518) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1204359) (lf 13872496543863466033208) (lf 7969714092754625363980) (lf 1204359)) (node (lf 8486285992611741450374) (lf 16644104312) (lf 127557845188696) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 16107044948) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357932669026382) (lf 131948912263252) (lf 12913288357932669026382) (lf 12913288357932669026382))) (node (node (lf 13624254603) (lf 3162383) (lf 6789077440436839301140) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 918836587491065914) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 9298086849239174463532) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777063) (lf 9298276031209849946212) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161207443) (lf 3244349) (lf 7674638256163890004000) (lf 14161207443)) (node (lf 837768498751226002) (lf 1026938369496236039) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 101553310987325458780586000) (lf 7527109350565335220276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859755) (lf 16845553686) (lf 1859755) (lf 1859755))) (node (node (lf 12819062927) (lf 3408241) (lf 127554489745446) (lf 12819062927)) (node (lf 33539064422427) (lf 102266258800686) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976533143) (lf 9371972912422530613306) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085497268139327664) (lf 1022435875017654328) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1220741) (lf 1024123) (lf 8191201122429109239820) (lf 1220741)) (node (lf 12416524455) (lf 1035922481355735084) (lf 12416524455) (lf 12416524455)) (node (lf 1026930679425286276) (lf 16912449626) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690018385) (lf 1135039055815114836) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1171471) (lf 3293463) (lf 96766955749396) (lf 1171471)) (node (lf 97318524510351) (lf 1144016568994218042) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 9371972904725949218860) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227529) (lf 1022407284762116108) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14429659287) (lf 3440975) (lf 7010510435711887654948) (lf 14429659287)) (node (lf 99517816152213) (lf 136348368306266) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 1008905279020630068) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177957) (lf 1044959918857977888) (lf 16175177957) (lf 16175177957))) (node (node (lf 158336117121048) (lf 3187075) (lf 7231970454783723536440) (lf 158336117121048)) (node (lf 68723570860077) (lf 12080283700) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426865737) (lf 1144026463994544204) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023635) (lf 12617474108) (lf 2023635) (lf 2023635)))) (node (node (node (lf 139269) (lf 69826975096895) (lf 84671925010446) (lf 139269)) (node (lf 11611234443) (lf 1026916381478387758) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 139653412798566) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976446263456) (lf 9298194958719975735382) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1140973581) (lf 3162407) (lf 8560289130689348747284) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 1008919575154917454) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 9297969756748374245422) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803301) (lf 936826794463068174) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12416393367) (lf 3359067) (lf 8191201135623248773156) (lf 12416393367)) (node (lf 3825623079) (lf 1135032459483644004) (lf 3825623079) (lf 3825623079)) (node (lf 5973385299) (lf 9371972909123995729972) (lf 5973385299) (lf 5973385299)) (node (lf 7449927759) (lf 1022413883576811558) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013838499) (lf 136348368306183) (lf 114361826410556) (lf 12013838499)) (node (lf 4228341807) (lf 125356808634426) (lf 4228341807) (lf 4228341807)) (node (lf 1117012018962432152) (lf 8855473095452583051340) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389566517) (lf 15235334214) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1253521) (lf 3293443) (lf 8191183109130111352846) (lf 1253521)) (node (lf 59927477723149) (lf 98964972716084) (lf 59927477723149) (lf 59927477723149)) (node (lf 7047159881) (lf 7527082324569524437036) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280612) (lf 1135039055815114842) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14026940557) (lf 3424565) (lf 114359276273686) (lf 14026940557)) (node (lf 132503030833321) (lf 123154362794068) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405532684431) (lf 1135002771931168814) (lf 131405532684431) (lf 131405532684431)) (node (lf 909411) (lf 15234924564) (lf 909411) (lf 909411))) (node (node (lf 12550627475) (lf 3539301) (lf 7010591501604692099110) (lf 12550627475)) (node (lf 3825639449) (lf 95669054717996) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 963872580610719802) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 11141079078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 125906229502117) (lf 1106004) (lf 8191291225207982391364) (lf 125906229502117)) (node (lf 12819341473) (lf 139651667968076) (lf 12819341473) (lf 12819341473)) (node (lf 8389402709) (lf 9371909873022863589454) (lf 8389402709) (lf 8389402709)) (node (lf 8523800679) (lf 15571116136) (lf 8523800679) (lf 8523800679)))))) (node (node (node (node (node (lf 155655) (lf 974935) (lf 6936615359831718608908) (lf 155655)) (node (lf 8412526040113757855876) (lf 15033171975) (lf 122058944790596) (lf 8412526040113757855876)) (node (lf 12685090977) (lf 125358150811726) (lf 12685090977) (lf 12685090977)) (node (lf 53332690034775) (lf 8412724217184495861838) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1646761) (lf 3383707) (lf 103363622961166) (lf 1646761)) (node (lf 103915728511147) (lf 1035926879268028468) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399365) (lf 9371756731943835041836) (lf 14027399365) (lf 14027399365)) (node (lf 134705543946405) (lf 8855464099248444571744) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1543675923) (lf 3473719) (lf 90170288537626) (lf 1543675923)) (node (lf 16174686353) (lf 136347495596037) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 1135002771931217966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 109412288176133264657432618) (lf 1130494776001740822) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12819112091) (lf 3506535) (lf 7231970444888118886438) (lf 12819112091)) (node (lf 11511308765289616048152) (lf 11543412780) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511432038939215151126) (lf 1135009369000935482) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 11811971120) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1597579) (lf 136905775325369) (lf 8560027917512914272268) (lf 1597579)) (node (lf 2751782949) (lf 17046741118) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 123159664394326) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 1135030259721961556) (lf 15101321423) (lf 15101321423))) (node (node (lf 13624369291) (lf 3326223) (lf 87970862596116) (lf 13624369291)) (node (lf 26941189349391) (lf 1026922978548154426) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436448843) (lf 1144008871808499756) (lf 5436448843) (lf 5436448843)) (node (lf 9076870068535266394278) (lf 9298276032309361573990) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10182836929063844724740) (lf 3195205) (lf 107762877497376) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 1135024762902249558) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 8855274923874838855732) (lf 114912858316945) (lf 114912858316945)) (node (lf 1941613) (lf 1022421579353014298) (lf 1941613) (lf 1941613))) (node (node (lf 14966841495) (lf 3391859) (lf 7231970450385677025328) (lf 14966841495)) (node (lf 105016045559963) (lf 11677679662) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002144061571222) (lf 9372080998813587701818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007667) (lf 15235219512) (lf 1007667) (lf 1007667)))) (node (node (node (lf 319495) (lf 2089211) (lf 107761535320076) (lf 319495)) (node (lf 12416589993) (lf 1135001673158066220) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 136354475212896) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510223393) (lf 1008923970718351446) (lf 6510223393) (lf 6510223393))) (node (node (lf 9961593105863934074886) (lf 3277083) (lf 103364025614356) (lf 9961593105863934074886)) (node (lf 131404458762415) (lf 1035940073407561804) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062963875027697860) (lf 9372062976718496792620) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 108807751456828358694338600) (lf 1022431474018287628) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214797335) (lf 3260753) (lf 6936768495413189017636) (lf 2214797335)) (node (lf 134702591025317) (lf 1026943867054456839) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609906966672) (lf 1144013269855010868) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906676941) (lf 1022420480512458788) (lf 15906676941) (lf 15906676941))) (node (node (lf 15100813465) (lf 3441021) (lf 107764488110136) (lf 15100813465)) (node (lf 12685107373) (lf 126455917625396) (lf 12685107373) (lf 12685107373)) (node (lf 103972048137830297449857048) (lf 1080976068271882316) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1859795) (lf 1022435875420307518) (lf 1859795) (lf 1859795)))) (node (node (node (lf 598057) (lf 14093884496544365527102) (lf 6125057700878335901710) (lf 598057)) (node (lf 12550758539) (lf 1116988373152940039) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 139654620758136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811075) (lf 1035951066443415642) (lf 811075) (lf 811075))) (node (node (lf 3288473613) (lf 3440941) (lf 87970996813846) (lf 3288473613)) (node (lf 62125695672361) (lf 1080977169327194190) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609573945547) (lf 8264979110216524578862) (lf 122609573945547) (lf 122609573945547)) (node (lf 136905372803241) (lf 16845488142) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12416458905) (lf 3162463) (lf 8560172045895129923620) (lf 12416458905)) (node (lf 7986421783) (lf 1135033558861054054) (lf 7986421783) (lf 7986421783)) (node (lf 46734814781461) (lf 7600977394952135344186) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 1022424878693253158) (lf 16175194343) (lf 16175194343))) (node (node (lf 29140078370853) (lf 12080685108) (lf 8560172060188781084734) (lf 29140078370853)) (node (lf 12819325103) (lf 139650460008506) (lf 12819325103) (lf 12819325103)) (node (lf 6107586587) (lf 9372062994310682837068) (lf 6107586587) (lf 6107586587)) (node (lf 16712114405) (lf 15235416144) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 548875) (lf 17114783975) (lf 7674512144379207122956) (lf 548875)) (node (lf 3154436131) (lf 15436144742) (lf 118760544075846) (lf 3154436131)) (node (lf 104466222612656) (lf 138552290541646) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825498701911) (lf 9372081009808703979598) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1812045835) (lf 3260681) (lf 8560181040999756775438) (lf 1812045835)) (node (lf 130304007577765) (lf 1116991672560844852) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 8412553061706957799468) (lf 15638077641) (lf 15638077641)) (node (lf 9003056068993060733092) (lf 9298194964217533874272) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812127763) (lf 3309881) (lf 103364428267546) (lf 1812127763)) (node (lf 3959857203) (lf 138547391594580) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 9371954891426951331886) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941707) (lf 1130512368188047382) (lf 1941707) (lf 1941707))) (node (node (lf 14966595735) (lf 3359083) (lf 8560145025396877279270) (lf 14966595735)) (node (lf 136901614280873) (lf 125355869110316) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653084887) (lf 1080966172667232314) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057660081) (lf 1022420481854636088) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 7158066364012550996100) (lf 136904835801273) (lf 91268860657676) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 837764097616855084) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 138552827412566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587351) (lf 1135032458745249876) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887797105876965343236) (lf 3277077) (lf 90169885884436) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 1080966174076698682) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996941) (lf 1135001672419590188) (lf 5167996941) (lf 5167996941)) (node (lf 1908841) (lf 9372081028500401651824) (lf 1908841) (lf 1908841))) (node (node (lf 83572884127876) (lf 3162439) (lf 114359947362336) (lf 83572884127876)) (node (lf 64325524299797) (lf 123154362794074) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085573265) (lf 8265060178308352278580) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584194605) (lf 1044959918455324698) (lf 7584194605) (lf 7584194605))) (node (node (lf 999903581619568790) (lf 3252619) (lf 7674728336952530599984) (lf 999903581619568790)) (node (lf 9224227824150620029082) (lf 131953073193006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 8855365009061525962828) (lf 1777753) (lf 1777753)) (node (lf 2023669) (lf 1022425979681292348) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1368199) (lf 139104664527037) (lf 118756651761676) (lf 1368199)) (node (lf 1400875) (lf 837765197128482862) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 131956697071716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 1117010363385856086) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 113811198713999) (lf 3277089) (lf 7674728321559367811092) (lf 113811198713999)) (node (lf 105015105872015) (lf 1135019265344110668) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062962225558880396) (lf 7600869301964008489006) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 128108608659657) (lf 1044959917515800588) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3825410069) (lf 3424599) (lf 6936804524210208047140) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 1035953267547095140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1135006070466101300) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 1022424878559035428) (lf 15906480301) (lf 15906480301))) (node (node (lf 15100813465) (lf 3383707) (lf 122058139484216) (lf 15100813465)) (node (lf 139100906021037) (lf 139650057355316) (lf 139100906021037) (lf 139100906021037)) (node (lf 136903762043081) (lf 8855446073854818779212) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 16845881406) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1253511) (lf 1148555360443547838) (lf 90169483231246) (lf 1253511)) (node (lf 26941055131661) (lf 1144009971924451374) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286983) (lf 7527055302971760164908) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 1035953265466703962) (lf 1859779) (lf 1859779))) (node (node (lf 5436219409) (lf 3408175) (lf 91269531746326) (lf 5436219409)) (node (lf 132503030849709) (lf 1144027564110495822) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858267791) (lf 7600977388355065577518) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150634525732254580904) (lf 1022408384810631188) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1269787) (lf 3318163) (lf 8560226089090658467876) (lf 1269787)) (node (lf 7986274327) (lf 1135039056419192944) (lf 7986274327) (lf 7986274327)) (node (lf 5704818709) (lf 8412634134196832010298) (lf 5704818709) (lf 5704818709)) (node (lf 17114718439) (lf 1022431475763118118) (lf 17114718439) (lf 17114718439))) (node (node (lf 88255274378863047984037892) (lf 13690830853) (lf 8191327250706466537534) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 13690945612) (lf 17114325167) (lf 17114325167)) (node (lf 6510305365) (lf 1135020364117213262) (lf 6510305365) (lf 6510305365)) (node (lf 16443547829) (lf 14496325720) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335429) (lf 66527500640313) (lf 84671790792716) (lf 1335429)) (node (lf 127005338443943) (lf 16643981317) (lf 122059750096976) (lf 127005338443943)) (node (lf 103366442483872) (lf 15033172052) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364451407) (lf 123151745499220) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9597722763) (lf 3244301) (lf 122055320911886) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1144013269854748677) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 8265060173910305767468) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798918) (lf 9371981942711529554020) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161191059) (lf 3473723) (lf 127553684439066) (lf 14161191059)) (node (lf 12148170899) (lf 117656670388310) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434513) (lf 9372026949020989390894) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958091) (lf 1130525562327777302) (lf 1958091) (lf 1958091))) (node (node (lf 10403111055) (lf 3539307) (lf 114360350015526) (lf 10403111055)) (node (lf 1116994424494424216) (lf 138550008840236) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135804250415255) (lf 9298167921729048674362) (lf 135804250415255) (lf 135804250415255)) (node (lf 8892402629997261095088) (lf 1022425979412856888) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 303109) (lf 1121531562716496056) (lf 96766418878476) (lf 303109)) (node (lf 7046897705) (lf 1008900883457245228) (lf 7046897705) (lf 7046897705)) (node (lf 125907840344261) (lf 15435874394) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338137) (lf 1135033558256894036) (lf 6510338137) (lf 6510338137))) (node (node (lf 7527046280383705464964) (lf 3211543) (lf 6789194534027151147028) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 1135009369605242938) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5167947789) (lf 9298167914032467279916) (lf 5167947789) (lf 5167947789)) (node (lf 66528037642343) (lf 1022399588180606988) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1237015) (lf 3293511) (lf 127554087092256) (lf 1237015)) (node (lf 103916265447603) (lf 131950321729626) (lf 103916265447603) (lf 103916265447603)) (node (lf 132506252353741) (lf 8855364995867386429492) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389501005) (lf 1022424878290599968) (lf 8389501005) (lf 8389501005))) (node (node (lf 1318945) (lf 3449251) (lf 118759067680816) (lf 1318945)) (node (lf 1548349) (lf 102266661453876) (lf 1548349) (lf 1548349)) (node (lf 66526963769431) (lf 1008918473160163404) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007219) (lf 1044959920737026108) (lf 2007219) (lf 2007219)))) (node (node (node (lf 204807) (lf 139105000063164) (lf 8559955861018387841038) (lf 204807)) (node (lf 11745468587) (lf 95666437783598) (lf 11745468587) (lf 11745468587)) (node (lf 118211393151171) (lf 131956831289446) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013431976446263456) (lf 9298167937122211463254) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 13892968591) (lf 3227941) (lf 114359142055956) (lf 13892968591)) (node (lf 8781505959783715651750) (lf 963883579015348302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784583) (lf 8264952088618760306734) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506789404841) (lf 1022408384407977998) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5973155865) (lf 3227993) (lf 101166076067876) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 1117018060839911524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 9371954894725486215220) (lf 14430134467) (lf 14430134467)) (node (lf 7584211023) (lf 1044959919126413348) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885984291) (lf 3539327) (lf 8560172059089269456956) (lf 2885984291)) (node (lf 139100905971885) (lf 117660227125306) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117015867454570696) (lf 8855464088253328293964) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131061) (lf 1022435875957178438) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1253509) (lf 3195139) (lf 7674638246268285353998) (lf 1253509)) (node (lf 33538393350157) (lf 98964972666932) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028805) (lf 8855220876281263800364) (lf 7047028805) (lf 7047028805)) (node (lf 64328745918533) (lf 1117019159478976602) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 14026940559) (lf 3178801) (lf 104463671476246) (lf 14026940559)) (node (lf 16174686383) (lf 9060434004) (lf 16174686383) (lf 16174686383)) (node (lf 122609439695047) (lf 9298086850338686091310) (lf 122609439695047) (lf 122609439695047)) (node (lf 893027) (lf 1022439171136667668) (lf 893027) (lf 893027))) (node (node (lf 1270064574753816586) (lf 3391845) (lf 127554355527716) (lf 1270064574753816586)) (node (lf 11437512784544167936022) (lf 1144050653854679160) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 48934106587159) (lf 927843783457488954) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114718383) (lf 1044959919260631078) (lf 17114718383) (lf 17114718383))) (node (node (lf 99517413531813) (lf 688133) (lf 127556100358206) (lf 99517413531813)) (node (lf 17114325167) (lf 131955086458956) (lf 17114325167) (lf 17114325167)) (node (lf 8389353557) (lf 8412679181188222074958) (lf 8389353557) (lf 8389353557)) (node (lf 8121147495) (lf 14898978910) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 1335431) (lf 113643491687329514818043960) (lf 87970325725196) (lf 1335431)) (node (lf 1035920284480454790) (lf 16912449541) (lf 127558247841886) (lf 1035920284480454790)) (node (lf 13624713411) (lf 16643981396) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 138546787336276) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 10403045515) (lf 3211535) (lf 82473304375316) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 927843786745823290) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1008900880974118956) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 9372063007504822370404) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 3277117) (lf 96767761055776) (lf 12013756563)) (node (lf 1482805) (lf 1026938371845161046) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 837768492375031860) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056395) (lf 1022405086678351898) (lf 2056395) (lf 2056395))) (node (node (lf 14966546575) (lf 3441009) (lf 6936804530807277813808) (lf 14966546575)) (node (lf 34638576115739) (lf 112161863598126) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068439) (lf 9298194943326812946490) (lf 135804653068439) (lf 135804653068439)) (node (lf 974965) (lf 1022439173552586808) (lf 974965) (lf 974965)))) (node (node (node (lf 1351813) (lf 1040507) (lf 103363488743436) (lf 1351813)) (node (lf 15637749927) (lf 1080958477495304236) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878448541828) (lf 17046683738) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690018337) (lf 1144046255204073556) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 43433863553039) (lf 3326231) (lf 7231952420594004721684) (lf 43433863553039)) (node (lf 105015240155303) (lf 927853682350473292) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 9298194935630231552044) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454227497) (lf 1022408384273760268) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14429642899) (lf 3457359) (lf 7305658340891777351716) (lf 14429642899)) (node (lf 103916265447589) (lf 138546787336197) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353681) (lf 1026919677798547508) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980517101) (lf 10738229280) (lf 16980517101) (lf 16980517101))) (node (node (lf 158336117121040) (lf 3219847) (lf 103366441533496) (lf 158336117121040)) (node (lf 68723570810925) (lf 117659824472116) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526426865689) (lf 8265105227498765598796) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023603) (lf 16845865020) (lf 2023603) (lf 2023603)))) (node (node (node (lf 204817) (lf 69826438225983) (lf 6493974567954688507918) (lf 204817)) (node (lf 11745452195) (lf 1026916381612605486) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 136355548954736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709555343520) (lf 9371981935014948159574) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 2214731791) (lf 3211559) (lf 122055723565076) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 1008919572671741959) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104501263) (lf 9371756733043346669614) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789388489) (lf 1022431474152505358) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14563877015) (lf 3391835) (lf 103365099356196) (lf 14563877015)) (node (lf 3825623063) (lf 1144039658604183652) (lf 3825623063) (lf 3825623063)) (node (lf 48933972369477) (lf 9298194940028278063156) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449927727) (lf 1022418281623388198) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476983971) (lf 138547391594503) (lf 118759872987196) (lf 11476983971)) (node (lf 8523341883) (lf 126456320278586) (lf 8523341883) (lf 8523341883)) (node (lf 9150593986187843141784) (lf 9150621000632472748108) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564565) (lf 16845946950) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1384593) (lf 3416479) (lf 8560117990604973473806) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1008905281503756340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 810742496564248620) (lf 13490512069) (lf 13490512069)) (node (lf 107598678058756990325784612) (lf 1144046255204073562) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 11879587985) (lf 3473717) (lf 118757322850326) (lf 11879587985)) (node (lf 11879686289) (lf 125353251864660) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 1144009971320127534) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909387) (lf 16845537300) (lf 909387) (lf 909387))) (node (node (lf 12550627467) (lf 3359079) (lf 7231952430489609371686) (lf 12550627467)) (node (lf 8120639541) (lf 98967589650476) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 102260621869114) (lf 52232641470535) (lf 52232641470535)) (node (lf 13577312605488510992464) (lf 16845684774) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6641602578041397330052) (lf 14362402902) (lf 8560226106682844512324) (lf 6641602578041397330052)) (node (lf 12819308721) (lf 13825114190) (lf 12819308721) (lf 12819308721)) (node (lf 8389402701) (lf 1008919572671840334) (lf 8389402701) (lf 8389402701)) (node (lf 8523800663) (lf 16846225512) (lf 8523800663) (lf 8523800663)))))) (node (node (node (node (node (lf 548871) (lf 17114800375) (lf 7674485122781442850828) (lf 548871)) (node (lf 1368103) (lf 15301910628) (lf 127556503011396) (lf 1368103)) (node (lf 12685025441) (lf 126457662455886) (lf 12685025441) (lf 12685025441)) (node (lf 53332690034767) (lf 9371954909019137376334) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 7379454317793767374980) (lf 3178761) (lf 8560145012202737745934) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 1035926879402246196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 7527109346167288709164) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229124) (lf 9298185957018279116896) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812111379) (lf 3522871) (lf 91269800181786) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 136348368306260) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781650092016033906830) (lf 1144009971320176686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958125) (lf 1130500273559961622) (lf 1958125) (lf 1958125))) (node (node (lf 14966595739) (lf 3539303) (lf 8191201136722760400934) (lf 14966595739)) (node (lf 12416622761) (lf 117659287601196) (lf 12416622761) (lf 12416622761)) (node (lf 122610110882003) (lf 963872580879171642) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507191877809) (lf 15235153968) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335443) (lf 136905641238745) (lf 90169349013516) (lf 1335443)) (node (lf 3288670247) (lf 17046757502) (lf 3288670247) (lf 3288670247)) (node (lf 55531042054213) (lf 125358687682646) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114603743) (lf 1144037459110920276) (lf 17114603743) (lf 17114603743))) (node (node (lf 7453250302387237781643) (lf 3178773) (lf 6493992585651732906004) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1026922978682372154) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388921869) (lf 8265105209906579554348) (lf 44535388921869) (lf 44535388921869)) (node (lf 8781695141208057757862) (lf 9372063008604333998182) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10182981044251920580612) (lf 3227973) (lf 108862389141536) (lf 10182981044251920580612)) (node (lf 33538930286613) (lf 1144031962022789206) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573321) (lf 9297996781644673400884) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584194661) (lf 1022425977399590938) (lf 7584194661) (lf 7584194661))) (node (node (lf 14966841487) (lf 3424627) (lf 8191201142220318539824) (lf 14966841487)) (node (lf 103916399648923) (lf 123156980039726) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076770979996205891734) (lf 8265069198701746569292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811059) (lf 16845832248) (lf 811059) (lf 811059)))) (node (node (node (lf 581639) (lf 2056379) (lf 8560181039900245147660) (lf 581639)) (node (lf 15637815465) (lf 1144008872278605868) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 138553498501216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332287299617) (lf 1026938369496268886) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9961593105863866925062) (lf 3178785) (lf 7231979442191768993812) (lf 9961593105863866925062)) (node (lf 131403519221903) (lf 1080976069681348684) (lf 131403519221903) (lf 131403519221903)) (node (lf 936861435992506508) (lf 9372080991117006307372) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 108807751488355205353373736) (lf 1022435872064864268) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3825410071) (lf 3342673) (lf 7231916400593078714404) (lf 3825410071)) (node (lf 134702591025301) (lf 1117015861816655968) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609906933904) (lf 8265105214304626065460) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 15906676909) (lf 1130506871569350692) (lf 15906676909) (lf 15906676909))) (node (node (lf 1319057) (lf 3473789) (lf 108863999754296) (lf 1319057)) (node (lf 16980091067) (lf 131953475846196) (lf 16980091067) (lf 16980091067)) (node (lf 123709622509769) (lf 1135019264605634636) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859763) (lf 1044959920871243838) (lf 1859763) (lf 1859763)))) (node (node (node (lf 79791760605869320014184452) (lf 115457101795695841518534718) (lf 6936714440123032567822) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 1135002772535476270) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 139654889193596) (lf 1646665) (lf 1646665)) (node (lf 811043) (lf 1080987063388209242) (lf 811043) (lf 811043))) (node (node (lf 5435957261) (lf 3457325) (lf 6936714444521079078934) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 1117005965339246599) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858300559) (lf 8412553062806469427246) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052579048063176) (lf 1022399588717477908) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14563942553) (lf 3211615) (lf 107763145932836) (lf 14563942553)) (node (lf 4228276263) (lf 1135033558995271782) (lf 4228276263) (lf 4228276263)) (node (lf 5973385285) (lf 918836584202731578) (lf 5973385285) (lf 5973385285)) (node (lf 17114734831) (lf 1022425978204897318) (lf 17114734831) (lf 17114734831))) (node (node (lf 55528894308389) (lf 12080701492) (lf 107764890763326) (lf 55528894308389)) (node (lf 1564859) (lf 113263388508236) (lf 1564859) (lf 1564859)) (node (lf 6107521051) (lf 9372081008709192351820) (lf 6107521051) (lf 6107521051)) (node (lf 16712114357) (lf 16846028880) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114783959) (lf 81373255860236) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 16107044869) (lf 122059079008326) (lf 6912598055)) (node (lf 104466222612640) (lf 139651802185806) (lf 104466222612640) (lf 104466222612640)) (node (lf 69825498701903) (lf 1080981565829988436) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1812062219) (lf 3293449) (lf 108861181181966) (lf 1812062219)) (node (lf 103915728511117) (lf 1116991671687872519) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143177) (lf 9150422824656682041388) (lf 15638143177) (lf 15638143177)) (node (lf 9003074083391570215076) (lf 9371981940512506298464) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10134659219) (lf 3359035) (lf 104463939911706) (lf 10134659219)) (node (lf 483379) (lf 138546787287047) (lf 483379) (lf 483379)) (node (lf 62127843434573) (lf 9371972905825460846638) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941675) (lf 1022431474689376278) (lf 1941675) (lf 1941675))) (node (node (lf 12819112079) (lf 3391851) (lf 104464745218086) (lf 12819112079)) (node (lf 136901614280857) (lf 126455380754476) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610110881943) (lf 1135009369000984634) (lf 122610110881943) (lf 122610110881943)) (node (lf 132506789224625) (lf 855785090914435128) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1089541) (lf 1121531563521933528) (lf 6789194529629104635916) (lf 1089541)) (node (lf 7046766629) (lf 918828890909671468) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 139652339056726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587343) (lf 1144039658134208596) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552868493) (lf 3293461) (lf 6936723450620822208532) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 1116994970222804997) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436448837) (lf 1144008871808548908) (lf 5436448837) (lf 5436448837)) (node (lf 62129454243941) (lf 127558583541864) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 810731505810817156) (lf 3211591) (lf 8191327234213792120864) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 125353251864666) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595473) (lf 8855355988668131672116) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389501029) (lf 738678306463055904) (lf 8389501029) (lf 8389501029))) (node (node (lf 999903581619568782) (lf 3375481) (lf 107763951239216) (lf 999903581619568782)) (node (lf 9224227824150619963546) (lf 136351119769646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348821) (lf 9150512914241415659596) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056437) (lf 1022431477239513148) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1630343) (lf 139105000128748) (lf 122055186694156) (lf 1630343)) (node (lf 3154485291) (lf 918829990421299246) (lf 3154485291) (lf 3154485291)) (node (lf 127007083520195) (lf 136354743648356) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025113761) (lf 1135024762163773526) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11745222795) (lf 3326241) (lf 8191237155624174780436) (lf 11745222795)) (node (lf 131403384938639) (lf 1144026464464650316) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027648652) (lf 810743596075876398) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 128108608659625) (lf 15234859020) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5972893717) (lf 3473751) (lf 7010591500505180471332) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 1035953267681312868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 1144013269855060020) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 1022425978070679588) (lf 1957999) (lf 1957999))) (node (node (lf 15100813457) (lf 3408255) (lf 127555697705016) (lf 15100813457)) (node (lf 12685058221) (lf 112162668904506) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043033) (lf 9298167931624653324364) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389599349) (lf 1022425980218163268) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1384583) (lf 1148555359906676926) (lf 7674593210272011567118) (lf 1384583)) (node (lf 33538124898317) (lf 837768495663366196) (lf 33538124898317) (lf 33538124898317)) (node (lf 7047028807) (lf 783720898799976492) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 1135032458745249882) (lf 1859747) (lf 1859747))) (node (node (lf 9731956877) (lf 3440943) (lf 96767089967126) (lf 9731956877)) (node (lf 11879702697) (lf 117656670355540) (lf 11879702697) (lf 11879702697)) (node (lf 131406606508239) (lf 8412634127599762243630) (lf 131406606508239) (lf 131406606508239)) (node (lf 9150666052579047833768) (lf 1022425976996937748) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 50031738707987) (lf 3375457) (lf 114360215797796) (lf 50031738707987)) (node (lf 11437512784544570687526) (lf 1135043454465704056) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 102762974708232082422267924) (lf 8855355991966666555450) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040911055) (lf 1022435873809694758) (lf 16040911055) (lf 16040911055))) (node (node (lf 88255274414891845003001860) (lf 13691297868) (lf 8560262132181328658494) (lf 88255274414891845003001860)) (node (lf 2089151) (lf 123158993305676) (lf 2089151) (lf 2089151)) (node (lf 6510305357) (lf 1144027563506171982) (lf 6510305357) (lf 6510305357)) (node (lf 1135043461982748852) (lf 15235481688) (lf 1135043461982748852) (lf 1135043461982748852))))) (node (node (node (node (lf 1597573) (lf 13872496543863466164312) (lf 6493974566855176880140) (lf 1597573)) (node (lf 127005338427555) (lf 16644087928) (lf 127557308317776) (lf 127005338427555)) (node (lf 1597507) (lf 15301640276) (lf 1597507) (lf 1597507)) (node (lf 69825364418639) (lf 125351037190228) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10403029131) (lf 3260685) (lf 127552879132686) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 1144013270325116980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 9371864818334892130348) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798886) (lf 9298240002412830916708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403111059) (lf 3506491) (lf 90170691190816) (lf 10403111059)) (node (lf 12550824099) (lf 117656804606038) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 9372062977818008420398) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958059) (lf 1044959918186889238) (lf 1958059) (lf 1958059))) (node (node (lf 12819062935) (lf 3285391) (lf 118758396592166) (lf 12819062935)) (node (lf 1531963) (lf 139649520484396) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 9371954898024021098554) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919390896) (lf 1130512370469748792) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 565253) (lf 1121530463204868280) (lf 7231952416195958210572) (lf 565253)) (node (lf 11342766245) (lf 1026915281966759980) (lf 11342766245) (lf 11342766245)) (node (lf 918844288368394372) (lf 16107044954) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510338129) (lf 1144040757645852756) (lf 6510338129) (lf 6510338129))) (node (node (lf 918828891447050372) (lf 3227927) (lf 6936768486617095995412) (lf 918828891447050372)) (node (lf 97318524510375) (lf 1135009369739460666) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 9371954890327439704108) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243881) (lf 1022401787203895308) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5838675991) (lf 3342663) (lf 6789149506826970382372) (lf 5838675991)) (node (lf 101716973740197) (lf 131948912263175) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 9298086853637220974644) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389500973) (lf 1022435873407041568) (lf 8389500973) (lf 8389500973))) (node (node (lf 158331889188880) (lf 3473785) (lf 122057602613296) (lf 158331889188880)) (node (lf 33539064504365) (lf 112162266251316) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287332425) (lf 1026932871938080844) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056439) (lf 12617277500) (lf 2056439) (lf 2056439)))) (node (node (node (lf 335879) (lf 1139548161054703804) (lf 81373390077966) (lf 335879)) (node (lf 11611234467) (lf 963865986829303854) (lf 11611234467) (lf 11611234467)) (node (lf 127007486173379) (lf 136354877866086) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709958062240) (lf 9371954913417183887446) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7600842263877932630150) (lf 3260709) (lf 8191327227616722354196) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 113258623877198) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 8412526041208705155118) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835915977) (lf 1130494775464869902) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893333) (lf 3277145) (lf 7010609514903689986084) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 1117018059967332359) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 8486529193584326639668) (lf 14430134419) (lf 14430134419)) (node (lf 7584210991) (lf 15235055652) (lf 7584210991) (lf 7584210991))) (node (node (lf 11208532131) (lf 1089543) (lf 107764756545596) (lf 11208532131)) (node (lf 1135011022429913260) (lf 12482986042) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1008925627905540248) (lf 9298185946023162839116) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566565) (lf 1022439174492110918) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1384581) (lf 3227907) (lf 8560081961807954444302) (lf 1384581)) (node (lf 59926672416781) (lf 98961684070407) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973352521) (lf 9371729710346070769708) (lf 5973352521) (lf 5973352521)) (node (lf 64328208785445) (lf 1135033558256894042) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10805715085) (lf 3309873) (lf 107762206408726) (lf 10805715085)) (node (lf 132503030849681) (lf 123154228576340) (lf 132503030849681) (lf 132503030849681)) (node (lf 113813078204559) (lf 9371873826633658515502) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007725) (lf 1130525562193559572) (lf 1007725) (lf 1007725))) (node (node (lf 1270064576834265106) (lf 3424613) (lf 7010555472807673069606) (lf 1270064576834265106)) (node (lf 1515577) (lf 1144052852743716988) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 7896134307331279798330) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040714415) (lf 11140882470) (lf 16040714415) (lf 16040714415))) (node (node (lf 125905692598437) (lf 1089620) (lf 7674737355146901635140) (lf 125905692598437)) (node (lf 12819341497) (lf 136353133035596) (lf 12819341497) (lf 12819341497)) (node (lf 8389353549) (lf 9150548944137946316878) (lf 8389353549) (lf 8389353549)) (node (lf 8121147479) (lf 15235530846) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 1597575) (lf 13872496542763149099064) (lf 6789140486433576091660) (lf 1597575)) (node (lf 1035923583082487942) (lf 16912523388) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14161584323) (lf 16912449620) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862871) (lf 139646433181780) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 11476787339) (lf 3244303) (lf 84672327663636) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 102263507550266) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 1026915279752036396) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 9372081021903331885156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3162431) (lf 101165807632416) (lf 14161240211)) (node (lf 31339638579237) (lf 1080981567239487574) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901350691461164236816) (lf 837768492777685044) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056363) (lf 1022407285701640218) (lf 2056363) (lf 2056363))) (node (node (lf 14966841499) (lf 3457393) (lf 7231952435987167510576) (lf 14966841499)) (node (lf 94905178124558541550665770) (lf 113261375242286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804116066455) (lf 9298239979323086733370) (lf 135804116066455) (lf 135804116066455)) (node (lf 958515) (lf 1130525564609478712) (lf 958515) (lf 958515)))) (node (node (node (lf 1613957) (lf 1007707) (lf 8191210129628363997196) (lf 1613957)) (node (lf 11879653541) (lf 1116987273641295877) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878649892996) (lf 125359358771296) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332689952801) (lf 1135043453861691476) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 43433863536651) (lf 3162395) (lf 7969822183543728963604) (lf 43433863536651)) (node (lf 97318524477583) (lf 112159112200268) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 9371981911925203976236) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500738633) (lf 1022420478901846028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 963853893275631750) (lf 3178833) (lf 7674593222366639472676) (lf 963853893275631750)) (node (lf 103916265447573) (lf 138547391594586) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609906966728) (lf 1035926877187506228) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177933) (lf 15235022880) (lf 16175177933) (lf 16175177933))) (node (node (lf 1297089471455625232) (lf 3375485) (lf 104465953177656) (lf 1297089471455625232)) (node (lf 1423171021246464044) (lf 12080332852) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 103971162662587912732344344) (lf 9298122895628379537484) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056419) (lf 1022425979815510078) (lf 2056419) (lf 2056419)))) (node (node (node (lf 335889) (lf 14093884496544902529118) (lf 7674566188674247294990) (lf 335889)) (node (lf 12550791339) (lf 1035923580733145134) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 138554572243056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859683) (lf 9372062999808240975958) (lf 1859683) (lf 1859683))) (node (node (lf 3288473615) (lf 3227943) (lf 127553281785876) (lf 3288473615)) (node (lf 1450033) (lf 1026933973664432206) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 7527109347266800336942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789388457) (lf 1044959917650018318) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805780629) (lf 3490139) (lf 8191210142822503530532) (lf 10805780629)) (node (lf 4228325415) (lf 1144039658738401380) (lf 4228325415) (lf 4228325415)) (node (lf 48933972369429) (lf 9371981916323250487348) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735119) (lf 1022420480646676518) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013854883) (lf 11543814188) (lf 122058407919676) (lf 12013854883)) (node (lf 69823216705583) (lf 131953878499386) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117015867454455960) (lf 9371981929517390020684) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7852564533) (lf 1022435876628267088) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1646737) (lf 3482023) (lf 101164599672846) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 1026919680013271092) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 810742496966901804) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076771388835266596) (lf 1144050653250650202) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14027071633) (lf 3522869) (lf 122055857782806) (lf 14027071633)) (node (lf 16174686381) (lf 125351037140999) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 963865983809404974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909355) (lf 1022401787874983958) (lf 909355) (lf 909355))) (node (node (lf 102264984453258) (lf 3408231) (lf 8560118003799113007142) (lf 102264984453258)) (node (lf 8120639529) (lf 102266124582956) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 1008908577555513402) (lf 47834326425623) (lf 47834326425623)) (node (lf 13577312605488510992432) (lf 1022418282294476848) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 8412490009117514285188) (lf 737285) (lf 114362363281476) (lf 8412490009117514285188)) (node (lf 12819308705) (lf 117661569302606) (lf 12819308705) (lf 12819308705)) (node (lf 8389304397) (lf 1117005965339344974) (lf 8389304397) (lf 8389304397)) (node (lf 1040503) (lf 5903597691702104670220) (lf 1040503) (lf 1040503)))))))
set_option maxRecDepth 524288 in
private def p37759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c7f38b1d0b924d3258ed3410e3a1c4c6db8087250201245a78b1d1fba14042228ae09b6f03e47688fe70e3a132c2598dc30bea36da723c6e30dca2cbe9a285f50bf64d245974b3196621ebc3db8a5d10621b443718833266e314403a806d0ba6173c0ae81631e363bf49a78e470a4610fc7e9856d268b4d142f88e169c8f211431884631ff23f746fa85811c8d4d3e7f3934d8c8a398c2fa8e209663211499b87af0f6e297441886e50dc639c44198c51166217c47444b5f8c623fe2598c84516be2d7438985d326724cb429e8796965f2cc459780869beb184c30a8df4a6972a9c552932ca67f234c444526da462240252ed33f105a3fc436886e304924cdc628871f0e260fdc202840307263f347a087971f16190c9a4926d14ba3df416a82a714b5297642283932672211c930933b154e0f7c52e53498a7214f46e485f71cc54d1e2fa8c32a68b385c71085f70a6a36da9a1c88b135a250a9a0cfe70e3a00fc01c84c91fa63b442588ac2a67f1c4c99ec4030f254cee38f87132516021c02482dc91ab26b446a533996ba2d7c04353378f6e1c4c3d786db0f26100c418533581ea021a999c9d326424c5a998c169010d4cbe30a8df8a65b0c141818086a6571dac16c532986320c5c97052e9908a1dd49745309908a20343b6886aa5f721041ee92faa5ab4c24435494d936a25324c6c7050efa4b544c649398eaa143c382893909bd4c9e0808086a64b248c48c5323920a4c864d08982a447189c91152bb8e0a4aec48a52b990820f7495c49cb9396243c430c83d10c21e8c1cf52f78a124bda98fd251137d4936423924ca63b0f1c429531b888a3f6a960c66325814c663fd875910bd4c5e2228694a49b49341d548518e7a214298ac49909894916244808690a7211c42988550f6a4912989c8c7117f26ec45f5311919a22364468066921726b44854939931e270c49c490d92da2432987c84707e621ba986c69d0dd94c2e39f8790a6131ef41d553078ea6217a982c76b0f2d264e4c98704a6071d9c43449c1901e21a243ec87d1381221644289bf10954c06423825f07ca0eba97fc25f0e454bf606a850292b727344ad4865907a219242bc84710ad4bee3ff88628bb31d4c3ff885e8bab175404185d8a5f3211c40783e910d94bde16f8780a5eb256c44289990f0116a60e581b08b4716a43dd85a2a5e71d8441e87ff07c22182978c4a1093e00b2977c8f325db20f43fd875910c11a663318698a5d719ac3b7845b10221aaa974c3f310d54b9e11e82370d114b96335866f04354b8e442898d0e09257e310865a910322044af495d93862572970c49d093600b22a2c54512b94b7e96389d0a5bb19b4337802ca5b71ff430b885ea5b31d2442a52d7a43e2662475c72d25861dfc47592d5939a2662948c74d25214b4e3a992d1907a2182967c6690fd21d0c34452cd81aa097c1f882d8a597097c16c52c985c21e02479d2b3139523b63318705131e21f4476897f139e0ad434c84dd10cd21fe3318911122a21f443f88ed12fe264c15a869909b61c12441c88311e523be47792c7936a2602962c253055d4b0e12782e1055d48969128704a583111434c52bf930626844a752bd90ce4abe95782aea57726844c952b9861e0e7a95bc54d0b05217e41e885ea56b14243be52b3939a26fa159c83d10ce4abc15952b1934223c2957c8f11342274a956c2190ee20872955c04d04321dc4938488d932e2232954c41b08bd1a6e026869b0582086a1abc03d046e075c100434d869a1ed41ab52a7809a08e415e8218816300e414780b0a54b052c083812503764a8e4548179937a23220bbc179001205da950c0e3036d045608a81130f954a7e18883aaa53b1ef43e485a0a537161c2c687ca8ab3047c2ac52998076058404352858d3a120c942529783ae07fa94ac239046e0a5a27ac4f508421172949c47d08fe1312948c84704b21c8a947c169091e4a2a946c4990e454a160269284a517013411d80868257044409552898016000411681eaa50f04440b0812aa50b08740158460a50711fc2748546a503013c2418086a4ff44d43bd912ca4fb00e40888343025549ee93b80b324f31d3414b5277807202c293ac3ff081246aa3d2c7a70f4a1e8c3828697131e270c4bf48d3937a234a935c04d24d549c611b9270a4e7002c00081eb0e6607ba938c04d03ae0872937c2bd24d149b6026823b24d7087400a8086a4d3013411c821e925b26ec4965267908a201c932c77507da21aa931c8430e861fa4428526187220e4c043525f891a021a37ac6f50df21eac1cf925d934e26d4489525b87ce492292cc10f0261495e03d85d6a4ab15342d78582a4a71ddc2835251939a243a927c83d061e1ffc1d1923310c1151643e89ce8a7f14fc03f8544a49b1ed4428524b88aa00b2924c84704b20f141d7522b8cc21f7c399922aa48f211c1e383e710a2491638783aaa4870c441aa52418cd21a1a42bc3ad075e1ed43878856a47f0b7c13e523d890e20ba4b7d21f12dd48ee3f192399086214a91bc7db0e6e0ef44255235907a218c432879d0de6212a919c9cf2463270c488522f861a0e7a916c84310ad48ae0f4867ea453226c4dd893ea44f20f43b0824f10c21c144e792259386263a911c84507de21ba910c41b08fa1f9421d521f939a272a374c42108c91b9e37380850dd1) (ReplayFast.packedGroup 6 0xd8c18e83291efa0d5c7ac4c9b9c2a17fc6e04c918bee17d46da4b5b8a462d6c598c04d00962cc25b3c3631ef92d7e082813896b7211404385cf15c318c47fc884515c22c9659286050c0e18246fd4b25964a381c3088e56964b184c30a8df295c321145708e6b15d337f430b8e4495c321145228a939ca2182c7014a458c1a183c6f8491194761b4437286ad14ba2a0c3898ae10f2e24445224a6994d22a4c6e785f31c492a4e2f685ef1b7129a67348dc70bf23872522ca9307d61edc3d788330e261c7c41c8845148a29a455b8b2515d203d404381410b9e059c0b18b5b16be18e47a04b5f908a3a4473486131ca92d6e5ad84f11ff12d6e07a884501ae15043188089012a128c7c18f391dee3b2c0748033015a224e0db817982f2224a592cab71a0a342c2f68cfa95d31edc3d788330e261c7c41c8845148a29a410f8f7d1dca0aa47c54ab78ba62aae29e808694d31984024804d16862de45b382d715561d643fd8a691696083c3048b250d2d2a4e3db87af10663f34522c3d9148a2a4c043816708252a4e1ec80ff082524463898ae10f2e2a0c4888a4507b21c7c3898a9305b203d49304a93908a211c5498da507c233a2549c3dd07b63462522c845108e2de41ee8ab6922328ec416871315c21e5c36886e50d5a29743388a830e3e0e2c1c98911148a49849458049003a2d9c16b820114d20a5c10783f71ec5291638987970e3e03ec14d83f71f99244633882051222211c55b8a451c8e2a4a488c671040a198442288390f821edc043853d0a5e2d6c2318b5f122204d464d8c911ac62ba46ae4c9b997a2ba46634b5f908a2d7c6488cad198e185464d4c919c8e349a5afc8451ac6353430a8d3696b71f043db8b5f026a244430185a116b524461bb88451072211c6488d271c8e358c6ae87fb1221391e1db81e91e8e0fdc7a54d27908e349c0f48f5892230c3c128884510720dc448089071386248c48889d5073e0edc6b1875910cd32466488cbd198e1ffc187875910ce0dc4721c9d1120726d44814b5f908a1f043db8b5e9c1b1f7c4d3c9b5134e1eaa5afc5a716b62d7a6f3c89f1baf26b44aa4dc3918e36de4dd889a9b2b06e46acc955191b26b44654b5b908a2d3c7408e0d0c2239825a7cb4f265e393a5a7c6130c2e3802570ca3b14ba2a0c3db87af169e20cc1c98ae095d31fec3ac85a715d21692592d2df10cd2ba6301844110ce4b7c34a4ae18dca1b443db87af106632343c786ad0cc220e43e0871d0e262b8417b933b010e4a041ec82c300962d9c2d385010eb21fec5ad8ae916492b8636887b70f5e20cc646884707fa4cb49348ab716ce29a41ef8ae099734c8448a4c8d908a2de41c9932c969f2d3c6468cb89a4720042c192bf0d2932e64228e811c8617b47484c8d950628ec3728845169e2de43c785d3010e390c07c88451d021c7426585f31bcd2d3e51d878f0da21b943568a5d0ce21984541871d0e261de45a786330ba617245ad8c8d19721ff441c871d0e26211c024804f156e2d9c1ee85010eb22ba6433933315d132e604380d901f203cc265843f1fce3b447728fd3006212cc04584710a3e02b44a0c941196b26f44494c8d964a4cb25adc60316b6184c30a8b251bf2021c079850296b7180c5a18e4f010e185c07985031c012d3e51d878f0dca2a0c38e8713108e2d6c7348d8f16862d3c301860f0c1a380472785030b9e03cc0434b5b94761b445418b5b1d1a32342e78e550c261fec3ac88471b2a0b7c41c82ff05ea32d4685825107be083c95e4c8d96964cb25adc8470c122d3c2f68d84969f28ec7fc86d1169e0bd49344b4f905a0f747e681a516633e9c597cf7d06c63c6a58ec167159b03f40434aa78bda2c4251dca5d15061efc3db87130f5e1e4c3c88831163a09140808a3b154e021c945804f0d4a2cbc5b34aab8a6a2b342f98b10947728ec553c03d007e3ff47ac86731fa52a1e1dd83b9145528ee08087af0f6e20c41228b1d108a1efc3898847010e4a2c00e804f0d4a0e2c20182ff07fa2a9c5978aab16d62a1c51d81e907720f748ab4b2f9ffa3df43498fdc95c3083c7b14a5d95061efc3db87130f5e2cbc52e86db0f261e4434388310d120914080803f010e0074553c24507160bfc0fe4a5d95061c4c5988a5d048a1b943c94a838f6e1c4c3d786e30f22122c4174a5d96622cbc52e8aa7169e211c7de830515052a9e5988b2f14ba1c7c38988470f2e2d6c7de8a8301f60a6c1c58aa715c2348a553c3b917852a0e1c58a8324c22a941dc8a7e95072a9c1dc8a8296b739bc5ac8b5b010e14f429c8e870bde375a641c0ff010d2cc65978a5d0f6e1ebc41886e50dc62cc25a7cb5916b64cb2598cfa71f7a320c5a783b707720c9c65c8b311df9320e3898847154e2a949a58c83010d2d3e3e187130f5e2f0c1a8803b169e2d6c043932d19071e5c07f8414969f0eec5c68b3180761c4c17f8797082a03fc5048086965f29743e187b7108e1ebc58e86db1f7a0e4c4198fa702ce058c1a88efd064e3564691841507760bfc6414b1d8f6e1ebc417816910612b861de8c8c94bb1edc3d78a5d10662c7457081671e812b8658e87af0f6e297441886e30dca4cdc6288f41165e1c7438987971fce4d0407e8087250201247ee85011dca135c5704b1d8f5e1edc52e88310da21b8c3728833266e31443898b311c8e)) (q (ReplayFast.packedGroup 6 0x1dc00a87b7143e25e4858821915c20f6441d803f0d0e3fc439b833314b62a945a6824f1e0e198c10788030eba245443f89a115be136e47889830ed20abc7a586968667287c3db897921623fc418583d9107607a426d8a4d04a20e7c48789cd0666295226dc7b7143e25e48588ff103d2198400a80110e6e1f6c034807704322b841ec883b00e600e400b803d007e01e41278e031e0e243c4e6897311c63d6433f82810e2a1d9c3b484b501ae117c2668ac5157a136c5674e0383d22b8401e8e0315513fc60348077002a086457083d912f220ec01f86871fe2296c5528a37169a3c1c17f8663041e200c3ae8915197a268435689830d2d3fc64f083d912f200e401e83ef1d0f3a1c7f882ff053209343b0872f0fb6272c4f450e7841e1a5a858c039007a0ed48328a8714de0ef4516506585fe0a7a815c761139720ec4e54ffd953617fc54f4ff18fb620ec01f8687145228b451b8f070e5e22127eec7b30b1220ca743c03f0d0e2d7452382ff197a3b4c3568e8716d125e64bc87e7062228ea4bcc06900ee005410c8ae1007a00e47b4803f0d0e0f9c7b189791fba0ef45258a97150a0f84107913b04f240aa7eec03b007a28a45238a2b14720f84107913b065642c24bcc06900ee005410c8039007a00fc4ef8a250ffe25e45258a7f150a1d8412783e10cc2083c8c5913b205619cc13986971fa723bc157497980d201dc00a8219007600e401e897914b62d341f0820f2276460c81590b104e60ca48bb840322f525e639b81e906161f6c3ff806900ee005410c803d1f3e0f844bc832f06be45024bcc661107623f447f89a1124625e44d5867f0f56158452a4f9f807a45827cbc66112e623e433d832f0d5a0ddc41843338fae1cbc330897311f219fc2b683329f071f5c7b9c72f109720ec4254ae18cd62b827b4c2ff04b20a627b1c8071a153d66330897311c619ec13e8f4b8d5a0b7c3c94f47a29a439c1b191389e8323f4473c9a111cd3ce68ae90c5065246f278ac039007e14d42674f0d888a3f5a783c253245d2b86368880915c10a1614287229e0b3b4c1038efd85be0aba77bc1e922b93b5e3b4852b0f2d3b4e3688ed18eca1e4a765c1e92295272e42592b3139524f64d0893c9d1b184c42f4e878e5e19843ed883b007200fc55c8e8714d6094c186839f0922243c4e689730cf212a42668ace910b22144874e87957229ac129830d073e1d7495d4a3b807600f451d4e6f86361f2a734c84104a60f6c1cf4e6193aa4bb272bc3eb082539561978e5192f2268447e4e47807200f417682550531380e10791409bfb09f46fdc977136a23926f8c69719720e7a6e7c7170f2d371e95889149b6b49743d54d5d85760b0c1d94d37807e481a693c7690a561e42685c76710d532f601c803d0f261c5c14c44db849e1ccc0f484da96cf07a489c4af3807a00fc89b917f0ce645f2570c7650d492b5631693029507202c2e4882e91db1dac17a879289b71fec3af883d07c2083c832913d09b623b2343c6690d0d26064c089b512751a1e3f286db0d0d24468f3867322c11ede3db8039007e1c74266891094770e2c1a949119476244459f85f3161924462ff891094bb26844bc4a3b9596255656085f512232afc484c5f715e5233e312865a913701044dd889b0185228e3ac8694911726b444580669073251c0dc8921119d1efe28e934300cd1ede57087af150628ec372871311461e5c52e891112121b44356867110721f0c3df871f0ef21edc4168305010e05740b18ad505fe0bd4102895524d20782598c067267e07aa56ac7d70e5e19841a9835103c60ed433d884b12ee26d44e249559e363e9c10d8b668f6f3f9c3d787b715aa3d04075881310663fc423b81530c8e14744a1893f135a26ec4aa889b0b8a170c2b88b3108c200a420d8fd30ad63bf40b0812c96633f74023857b1e36056c04380f901e63b44772808b01852b862688a3b114624243898797150621143db87af060a4cb493088330b9e174c5704ad5963a295c419495392a622ce4dd88b2959b174c0434a5782ca2b32484c7130e3a01240278501166220b44848ad514ad26964e189a50f552b567f38fdd09ae3b9252bc7c10096013c3db85a715aa3fc42bd8fdc9213012c78d48a394ba244451d8a8312121edc3d788a310661e3c52b9260992306e4646cc8d116d295e7f88f8b0f821edc38f871300960124026804f1e363b947be82d71fba169c154857b14ad22a64de88a892132a0c52e8a3b1222228c07d80ff0a7a14e44844b5b990a0ee46494b1788e61712484c6711fe23d044848ed094a7232c0e04909887e3f4c2b384b50c8636d2451c78f0da21b943388779105a242403580d901f603fc29e80f50a5e14e4529843f11463fe47e98f411da212d431c8c911b81228e451858b1fb9228e0238fa71f163b4477282310116228c15082a9043e3df255bc5f11921294e4228ae091470b9c06088f712da228a484c82d0f1e1b9438f87131212174c325852b0b922adc940804b0092013416b8b5b162e3c1c78a8ed31e1a0aa426e8a52962f2d6c65e8b1706c63e7a58bc581162d32f61b18f96962f211456a8b290c2a2c5a5adc04d0092012c76b8f051ed23dcc2c084dd15a92426338881316b610fc7d38f8b1fa62cc41188037010e05040ae81631e363bf4082856d024e22a44de8909070a) (q (ReplayFast.packedGroup 6 0x10c5af48a38cc6228a4cbc84515a926563a0906493171d047b4497d848a295a2c3c757258504ce01c81328ab3161c2ac46798cc219e2092c03302491a56331869483e300d40f841ed806a07b20f7c03503dd07ae01a81ea885b00dc216442b806e10aa217c037085d02ae01880aa815b00c40564139808604e2094c0330251030602080c08187010406140c78082031a062c041018908460228210886300dc21841278066049a224c0470891112e023844a888f011c223444d808e1132431c83d10c51a5e331869692eb270c4ba4891939a22424b8c9cd12f9003e4cb800e9253265c49448d7932e235a44bc997112d22864cb88a0928b265c4a24933932e24ca43bc9ad10ed24c64d6898a924f26b449348df935a237a45bc9ad116d22ae4d688aa924726b449849079246241a47fc92311fd23a649188e892a325c44a849939342264a4bbc9a1133d25b64da89b291f726d447d4949936a2522495c9b512ed2486490892a92b324844ac49479242251a49bc921126d23de4b688f691c325b447048d992da236243ac9bd10e925864de8960924b26f449248c1937a2302439c9bb10e525964dd8964923f26ec48f48db9376236a3d5c9ab0f5526464d487aa9123268c3d54705932a1c12447c9910e09019e44880669113223c03348879112019a43cc88700cd003e43c800e90f721ec007487790ee003a43ac875001d4ab64ea8866873f21041cf43a390820e8a1d0c8410741219e41e88668bd720fc2f5467b8cc219ea33ec6610cf919fe330867e8843013c2104f63908a3d8a685c8451a1528ee3f38a3a9c07148c70149198e7e246278ac73f1e291ede42187b690a3210c42852ab8eea4c3a4e0c84513811a6e11c869aa55308dc955529f809a4ab2058c0f901614a5e33492e6a50f013c95452858eee4b3293ec84325b149963af92daa4bb211c94f44f5809e13d292cc237252d48de01d9286a45f08f4942412b807604aa910c16124f9462e42292648433013410c421b809a086a10ec04d04390886026822088c3013c2304465809e119222fc04f08bd1176027845c88c7013c23146e9809e1ba2436c84510d921ae422886a90df21144374869908a21a2438c84510e1087e026821e83ff00f40ff43b3908e0eca05bc039016d02ce01c80b283c319bc0f044238cda108a098c03b026104b601d812c81af012406b46ab8cd61aaa8c1c03b24b104fe025813e816b00e405a40b9807202e2097c03b025d45fe01d81328d1319a4344468d8cd21a32354c66b0d511a9e33586a68d4b19ac35246a38cd61a8a0fec03d03f9081601e8204840300f41004203807a080a21cc03f087110de01f8436887b00fc21e443b807e10ea21fc03f087d0eae42383aa875b211c1d643af908e0eba1d8c847076145f641d92368d1719a4345468f8cd21a3a42ac84310a9213e421884e9fe320ec7f84e8190763a02343c73b0d0d391e3a08e46a2f701349725177807e48828abc27504e2409a439c873001d44f624c84ca81430284391513b8e36099413187cb0aaf15542ab802ca26f44848ed864723b9439e3ac869689c7095407a80fb05ae49c414c442189c6108422f50b18f621ee4417502b8092013416b4ff1907e21046c74f9f8e6607a413e4e81907e20f47404f73809e168a7acc66f0e36080414c4f4ba1120aa48c74ed3901616943d988329d0f1d843ac8d10906f18247004835906a1eb441b4e618cba2b362e88acc9307260c5fc4e038ed212642814df18b9e168a5aec65d030e194a4c1cc1f0be630ea48cc7690a461e5a487c7690a5e1e5a199c07900ee00f401d807300ea287c19988ed0da2243c48c83b5216225e61c5834c923301e403b807300ea0ccc47686d1121e499c7238a1f007e1a1c4bc8983154a2d345ae825107ba4ae448c89231cc1260e39b92671306094451292b90fae221641d8884930701e403b807300ea243c4f44979807e1a1c51c8a2d146e291c3eb83dd25de00fc3438f73146d243e17a876b04be0f9493582d48667287c01f8687007601a400a803d00ee1edc4bc83330fce0e2c51d834d06121ef410c83b5079e20c457086ad13060f647b18adf121e0f6c1ee8a6a95bf28a41ed8a2c930720ec478890f04a20e7c48a89a11306278456f8b4d131f198c4c74adf8cc2282c4c7c75d1006439a487c737107600e401f8aa5149a2aa433087d7049e083c3ae88030d2e25f44bf89cd138625cc4c78adf0cf123c651c8a29145a198c3ae8803041e094c6f843338f6e287c4bc803f0d0e42c41998f6311e2292c53f8a6f152e1cbc3eb8253157923c63db83331ec6287c4bc90b1007e1a1c3ed88f10e6e243c52d8aa516ba093c55ec3df2055243e50f87b712f242c419988f11ec607a44878a4d14d60f747cf490f921e2af256fc705092212a42668a9a957b00f40f4916091e33d8c4bc883b007e1a1c4788a5b154a28dc5ae82ff197a0f7c3b08ed30d5a3c1c5a689150cc61fec4d0898321cd23c63ed8f6312f200e40348015007a01dc397821915c223c45148a4d14d6297c17f829907ba1d6412689ca91e325e4478890f87b60f8455c48f192f200e401e8e8689b7072c2094333943e1edc4bc90b1107600fc3438069002a01dc1ec821915c20ccc5258a7f14de2a14330872f04a60c3c1cf820f10061d7448a887f1342136c539433380d2) (ReplayFast.packedGroup 6 0x527e3128658a62b148498a549d8f7a0d3aa46d48d13a5526e1889243069e0584096549983f61d1c14b549792ea266aa0cd41913a1525635c867b29222062a49c6b90cf152464ba89b0a91f1df43208816a7cf29749f3548d92ee1dfaa45d21f10bd52263ed83b91095521e96b885ea76f1d1c9db5485a5ae1df29adc6d926b61aaaa41c6e50666021aa40c53f0a9203d4283547f8a8e1b44231547d8232046ca3dc82710421f2aa3cc0dd036d51de19481eaa8eb056c415882528e704fca38c11b02321f2a452c9371149133e3b882d4898f133c38684c6907303ac41c851aa8df0c5c13183b0a8a311a420c812728a210aaa36c15f025951ae3498210a8d31d1c344546782b608ec1ca528d887610dc3a2928ca8cb1c3c39084caa8c7009c011817e8f0712342a487890f061c8aa30c343025d512e416848f0dda1a3c416944b0e761bb2a2fc7ed0d1d141649b88bc89ff13fc282545d8eda21c2a2dc6472431516604085dca8af04042a4545581f6151aa29c7070e2a132a9e7c74d279d514649088b0a89f1dec90e544d810a01f42a3544b905a1bba44dc08f11355126237888aa88f1c343908296a7b31d2c9ec544589721304391544389da035aa20d321132150fe20d8436a87b1a0c21d411d823a1f2aa1dc105024d50e611b8218a86f164c09f5435822204b2a19c82d072950c62e4813ea7db4fb4093542f820e049aa16c4e90b36117246dc0970165234646d88d0915f2364457542b8116030c0569429996a2272a13c12527ea04e2461c10d02ea04e445b88c290c3487c9288860a84b2104a118993122a274c43054238f421e9ca10d2d1283f48cc1cf5407813203ec059524b8aae501c2d0813d2495507611f8200a8370514a07810d113e22dc09c5245807e4912a0cc96d1031505e3e887f3103226dc4d78a5d243e19e437992d0a82b36d44d054139036504644889ae8f471e8c1cf511b81be037488d540f811e030aa06c0eb01c24172a05c569024d502639b87d91095501e2ab85a4a80b094c1584a5788fa295aa01c96d13a150060e981eaa7ff0a2c0ff53fd807e00e426453fb82c645fa9fcc259075d4fde07b80b8a7eb22a445a53f381de02e29f8c22f11194ba61f9825f25d21ef41d953ef875a0ebc3de871710d54f2e39893caa7db225c456539387e64e4a89dd13b07554fae3a593e987a648b2271c76109c54f9e0f1867aa7cb1dbc408845b0d454f8e24786f0a7c307a43ef867aa7bf0c2c4d347038e060e8a9eec7a310cd4f6e1dc89a0a7030f149c053d98fd648b29ccc3e9078e4e5c9cc922ca7af1fd44d353d58fd60f4491653d384aa0a6a9e8c25505b14f3e12a8722a79b07a419753cb885219fa1d3c3a70f954f262e493bca72b21b443787bd27294f1e29093c589324dee3b7937aa7871fb4920536b8fca4daa9e0c80710d94e2e3ba938aa6cb1f949b253bf90124ee29d1c3e527454ef640593b8a777201c9dc45858b621612692c30f1a494ee63f3838b10654ede0fd8688a76b4b7c4c753b390221a929d8c803275f083c4c79323a6460dba9d6c6631006269a9d5c31107592d7e3b18b5ea75309941d753a78d5a1a929d2c24f25c54e8e12f93789157246c4558124a6234c440db53a18cc21f5c4d3539f810a02042ef539d841e463a692c30b1a494e6e11d821ea7331c1c3878844a72f1eb43da886b272b1c5c1d553938eea097c42253918df6217a22bc45700594e3e03d8548a71b0c441a8538b87da21c29c4c1fb270f1d1c347538580f6177a9c1c74508754e0612c83aaa6ff09649bc537d813249da9b5c80926d54dee22d84fca6f30f0c92e4869901a1db4434537787ca4cda9bac7e1134d4dce1c58830a6e311042c1536f80460c6a9b6c6ad08821a8a9b5c6cb26c71a8c35487070ee24a5c9b18218a6d31ab42d6881691e723cc42553678ee21a8a9b2c8090d9620bc41885ad0722160c22086a30d521c1c94f936383ae1a229b0c41b08b9449e896912709ae418a9afc92f124a10b29aec23d04314d6e0ef8218a6b30ce40975357888213f29aac42b1242019a9a9c9b326a3205c4b8c971135d4d3e89891270af6439221ac745086a4902987c743261d4d363f18fdd091e20ca9a5c87d13614d26014845ea68b092437553438fa21ac440c534184921bba99fc2d905b6097410e533b82c204ba99bc25f07554cce0f489bc91ef222447b82e6a65f1ac46aec7311ab92b5656a921ca62f21d444e530f8fd24902981c80710d14b9e40089d325ce2742977c2f305de021a973d321129a228c2c186ad0b5a20d2972c77513814b6e1f692d98eea21ba96ac80f23154b361e39262a5871d2491652bf8ee6270295ec749109d4aee2c585dca5670f1c91c527ba4622682927c7e90e86213a873c1b50825419611f82049fbb1f8c4184f97848e1baa7b4c2fd05f2021a7acc7d30b72205a783c7e3109d357621486789a47201c3b98868927724ec4a6858296bf093c4c944ff8e2a13fa56ad1cd102a486252bc41b08c127364398878938716c440b49bd8fbe3e5a478cadf11e121fe3b1887e9273124c49c44e3907a4af2175c2eb09c526ee3348f58936b198c69148eb85c223aa159c76105651bde01c927a8deb1bdc37a49b390024c5a422c84525a926b61ee924e9357198c87349a98f763f724d1c8471ab926864208f06933f)))) (q (q (ReplayFast.packedGroup 6 0x27640028a77000e1664338835720da19cc194909720fe20a4a334007809618f431d90632122056407f8087251608dc83f832920d900162b58571000e001402a8059063a1fac0948b0f115a22c44948959085617f42df49578d3e011c84780510b26424c02b804520e6460c1a583470fce1fb4836907f0d42422c4ab909713af08f49864957902a19cc5ab46a1883610ea34fc047211e01442c990930b3642542b88057008a41cc0428453090611fc23e9271043a425c848908b20da009c31d86730b3215ac82b918328da1fb432d8b448b33001c02a80590b7e10bc1a2c92912ad014602b804520e6011c8478051245e425c2cc9093068a020c042847d027e422c0138117021e087482d90570d3e15ac5848af1102a16d483f8af928ce072c18e92a520c50d162cc9093008e423c0229073245e425c1a2813f02ae056c82b907f106a20542b48b08868b015c023908f0052009c087846120ae1a7c34287ed0876422c2b58b0915fe2054339907f068a41b2342c057008a41cca33907f102a2c24547856b0652422c836868508751a7e023908f008a41cc34f87ad0fce45dc3f29515211641b42b5867315fd1666023908f008a41cc917909700ae0574240813f0bb6043c3f3917710561f9482b908b20fe0d5c83683290ce62a0202bc04520e6011c8478ee51dc6015c0ae8593090204fc01494710d42118202bc04520e6166411d823d106a41fc8499097102a08e4023908f00ae418c0c5908913ae167c2cd909510da2dcc0e583dd07c22d245598a650c1e4a1457349d7808a41cc2cc823b047a20d483f9093212e2054584805720c62c840e585af163116667718ee5008e423c022907300ae418c0ac89db20fe166409f802728e21a8410e4599808a41cc0ac8047211e3b94771859903be087422981c713ae4a2a4edc05720c6071c02b906302b201148398047211e3b9477189db043a009c0ef8599027d276e849804520e6011c847804b1dca3b8c34e86a12a36425ca388815027e276c22980868b3316642cf87ca80af06d40229073008e423c7728ee300ae16642cf87cb03be2c6c10e8221047208ec72b4b1b808e423c7718ee50b3e16643e58571212650b40229073000a014c02a869d2a36425c58d881520fe519c18e833920ae54860df88c91152049258dc05300aa01646ca85c280af424c0229073008e423c58d86910d3a1a84a8d90971dc63b94a38942d008a41cc023908f00a6015402c80572a4241fc40a8b09027e020c0ab9057037e15ac465908b1262106c3628671087554860ad9467027e0c5408d87ca9637424c0229073008e423c52b908b2a4249c4917906d0d1a425c3398aff163616c45ab5521a45e54840ad8834aa4304fc9178027106a547e11d821c9633424c0229073008e423c58c8af90b622d24a8d8a57211615ac82b951d821e055c09f551b8d3a1a84417542d808a41cc023908f1dca3b8c31986470c7a424484a847f09d250b42cd84f508c600a4015869d0d3e04fc040807b04324a0c2a0873f0f260adca85551983ae07f2a8bc0f924ed5456100835704861a92a89c31704c60eaaa88c6ab26ba1a8aa87c68f04864902a86c74508661a3aa49c74d0539505e3e89492a2b7201ca0b503b81fe04042084cf9a076456c13991a698df31bc67c81e9199d542e3c687870e45542602580490365541e2a885eaaa0b1e642048834aa07498404386e5106954063ff92d0a9ff1264291937aa917522c4d754fd8b5605742ef54fb804e0802a7cc7650da21e425d4cba9174153de45088c4a9eb1d9ca0b54f38e7a2152a78c8f310bd1e6e99687998f361c1c3cc54ef8e7e14d43c849b38cc626caa76c7e310a153ae2da837d239553a6311886ea9cf0c2ca72c8051121538e407886ca9c3533c3be53538eaa198c35a9352a9bf271c4bb877ca9bb0f9c1d554db88b620442d054d98396195a746c7fd1d19294e4458a52a9af0b7c20a54c18e8e0a6aa5dcba117322e92a5ac6b9102d5296192867aa5671f8c959541787d221aa5d6c9d112da205a5d5d32513aa4b425d4c5fb174d2e6ea48867a973317d42f68ba70cfa2ec25bdd491102d19f65d594b50fc62ebc3f58b9917421fa45d4927d173a10a433e8b9b10aa214c39e83d9175a1ae49cc8bb306fa505a33ed4b50fd62e6418687e917522e845d5927d173a10a43f18baf29821984a5288550e961cf45bd8bad03d21ae4a6b89730cf92eaea5a87e9175219843f18baf0fd62e645d094a5076a2134a6083d3078e52ec5bd8b9b0e6609440f494d712e6238c33d827d0d5a1ae435882df175a3b445d554d790825294448854f1749535696886ff073d534e47d896d134e0cc42af881aa9a32064a67c96d1339533640886a2a9971cf442754c98a121e42a63c6c90eca1e42a62c1c50b96196a4e0c7671381530e0f4899114ba19eaa60c7f517561fdc3f98ba3176652fe30f8868a97b264c4c854bb87a20f1c5cc830d173552e6a0192d0a96f188c434523d887e122491e54b5a57a2e845ce85f3174952ce1218204a963122421f54ad86162242a52c7cd294a2ea43eb87df176252b45cc54af891210e2a52d4a517621f645d054a58e8652945d054ad87a248e2a55c7530e5614643be54a984a20e7aa53c74927a952963f093d51731528e35682df0efd52163a987f30d72521496854a18396) (q (ReplayFast.packedGroup 6 0x5e4950562b8ada552ab14c09711b649dc948817e92c712d4a154897912e258aa3fc4e90b1651fc2ee56238bc6588ab13c7070e2e0a5ab12c03f01f612fc043801f0871588e31c8c30a4bf03d406b40a5848e497a051c0a501461c8ab10c101048e1e3c183561f81fe152214fc0fb053d5876189802cac3700ac0ff543983ae50e2b0cc0f50a81585e3b484990e7e1c8a641c159190549b6187837524da0e7a1a2c345085558564078d0aac271f8c95e56118f661eec41949a98b46202c4d485a0ac1f11fc22f42db8482101414a42d385b61c5c169560d8eae0ac2b05d2390fc61fac5e45609a4ba1fac387922cac0f1b4441a496f92de57ba9c1d383099557beaf78c3092df57bcafb96068c934c1c4b78648ac0f57bc609532b85ea4caab02d5ef1c39580e07b9601812e49daafcc1cb2bf257beaf785ed0be2307aafcc1cb2bf230c29a9c8010b624d4aaffc7cf29e157f612989acabf71eec3d9882eabf3304cafbc5fb187557d622286b1136957ce0ba95f1917e229aaf7cc470bea3052af6c47108321354acc543b828650eaaf5c73b0d11047608f811cabd312ccaf3c08b01b602b2af2c7450d11578e20c95aeabc31354ad755df8c6e178c30c55dda88a02caaedc03708e22232aecc01b0026058c2458086aa37546c05655d78902021aaeac08f2add560e01880eb028a560aae9c4b328555746412882b0229573e23f84ed08b90a7e25f80b2852b0a54387829eab9b141422555cb82ce5592ae4c69104390d161a285bea86705a4a1955c78d3a0872ae2c4890875570e2418460ab8305a4416848f0bb556fe07b80b2ab7b0494951d2a3036d56ee07b9276ab73106c23e8436ab6f12fc2a055b5890e175aad9c0e7096202b2ad8c08d015956860a595a0ab5f11ac2234c91828a324409c55ad8492021aad5c0db09621364a1555a98116036c06155a78db6569639d8792ab47120422e55a1820a552aacfc4af0855567608b813eab37025407780b2ab331604223559784864a02acac10f00a1564e65a89252b1d56463b9886eab1f12d4215800d0159563604b86f6a893011ca24558b8026006c0434019802200640435589822a04b2ac3c46b09aa146aac2c4b50159560e0219310ab03107421c557f808e10649aa4337866e0802abec2490dd90ce60978339068e1f2aabdc52d1599295e20d8a5708ba1dbc352533b867e4ceaa17c14b285d55e619f92368137026404d8722aaef122c0ae858f0bad55d63418438aae71364061543d891250f2ab8c2ad0181546611b9518aadf135c061556d85520302a9dc033029e11dca9d556b97b62f0c1dc8c50aad31064349844896e71d045b9556781de49daab2c03901ee021a273c4e709e61c8a9ecc77310e14afe3e7884a8c5318a495f4db387aa4f6255bc41f087929a655b8a6899371cec6934a6994d2326c2fd85fd1b652ade55b8a689307260c16395630bfe2fb2ab1cc13058f17d42fb8be885770aec1638722aac315ec09c555f81f612e404d80b4aabb041c1948124aab70204041869d0ddd55662b48d59837235642df5557806a0524021847b27e1495e03f9256aaab08940e981eeaaa74fd4093555181d2294aaa7c5470a82553639f84cc813f027c15d80d6aa9706e49518126aa9311f427c9360a4bf040492f5547806e11cc4465545811e03029f4c74b0f624fa2aa1c57b1e2d25d633d897512fd550604e92dcaa7f2a0461f541b81ba506a76ec0dd1db938ae774814f1e6d3786193814d02493776335953f1c5610a46f086af1bb954fe35c86b11bb610a4718553d86565002779c15302963bcaa9dc88d115a049aa9cc03d00720a72a9bc0e32a6b0234055541d8cd219bca0e553382ae043c0964f4d806e00d47a64ec581c603ac762406b803201ac0594fe98f6248b27f0c09501ad2d262408b489fbf3fa47ef863d1fc13fa6323863f1fd154c60b484810bbd54be45c8138aa5b1e3c9a2548595e23fea71cc72729092bc6334866b15e138ce0af917e9c5719a43358e391c561abc719552b829215e4a94c13912a616fa84ac11102612bc657890952a4f1ad435c8c4aaa4b036c44655239b6e0302a8dc17903715456334866f13b550dea168e830d723a2aa16c6b10d6a3a129dbc14502714c360598021025d45de3dc87c50cd619b42d385a509d2117a84ac6690cd6422e62a86b11899415e06585029f4319a4337824304013cd67e8856b1fdd3b9679a856b1e6d2dce180879696af19a4336843a937701cc03e80fb020226ea5a4c66b0cda162c2304b45996a02aa590c9e513ce021a58dc9e113c6021a58ccfef1fca191c79f4b09890a10e257fc2fb04921e4a414c03b10512be67aa8ef906523e82578c6690cd62ba66278c5d0d5e315a573c16122fd2ace334866b183630643578c16951f121407d84bf0a912a0662086af188529de07d854094cb1b8c3c849db848208024ecc7df0ce60cba4ebc859164a2ba24abcfd71fd215ec78948298222025c96e469f8202151a342c7530fe64b42340c7ed276d166624189d6800b010c002905880b31c1c38782d880af077c18d40558e8e4902028c15d286d001e0ae85930902176a002c057008e423c028859321261a7c4ab9057000a422c8bb841b0d421fb43408685212d00164ab90570d3e011c84780510b26424c2cd90950ae2015c02290730ad6) (ReplayFast.packedGroup 6 0x1484b74573586225aeab99ccbb0d5e32fab98c76313255cbe26a8694ae5b205c2ae9416ae57013402786aaae3f5c7c52d4ea58ea23a92b94c8c102e55c9e3fc830b23815c962fa8c36ae47083c2c349419282146a34bc7510d6a1fd434b572194ba5c3ab8fc7470d155c76061971b9b8606e2a8dc08d01c6546ab8cc10702495486083814b2a415c5e4a1892708595c0e33197029cdf00a40158e6eae2b1ccc33c5713801e22e2b88c75b25c55bfe01584332a1d270e3e989c2ad9f1f4cb6754918fa65bfa40fc7d32e220cc42b4856d2922207ab88c7d311fa23fc52e89b9282e159c40f570f8852505ab86c0210259270e3fb89c2ae17020cb84c0810de15c1e3aa86b90e4e10a42879417292f525c3be570584760b4ab81c801134d4e9e9588977055e1dfc10393a6ae0324ac44756ff8cc61fd4b5f54d38eda203435251c18fa6534a21bc487086d42fe8e090be853b1c34390829cadfb00f401c8294a9235244a0b44a7894e1e02b7dd45f2df61a222c2c7f70b095bee2448436adf310a4b774f8f9f1e24029efc7f927bd5bde2af8890adeb03e405a51c18ad215b48e050bfa17a159c85f56f382c250d2b78cc5f18c61ad462c4eab841e5b02752c6b50efd3a8612f83ae9d2f3aac74b86b11d41130e35c8ea4897712ec2618722a92b1c9ca4a56ef8e4e1ae4a0b96eda92e1dfab75c89112e55ba624c92fcadcf03e405c56e58e0e5b8e38a84c4adc3107421e56df890e10eab6ec7570efd5b6e40486a483e707cc01656d9883a10dab6bc3f12d515b5604d9516ada7019c4a3851aada31a24346847d08361d1421b56cf8fee16c440d56cd809e116401656cb810a176ab64c0fb2c015b1e3578ea8ad8b142426356c38d6a3a5273cc29b2b364f4272fc04b009206c2705ce7f1c16184472f4e5d9cf239743088e08ad831fd43a886b50d2e25c440c56bf907e153c4d253538fa64d4aa87c68f2a1e07f2b5ec73f0ed2126470184fd2ace1a8426452fd8eee4bf2b5dc25f07e20eca923c7eb0622491a9f3c6b90fa21c9ca46868505be274c9f38296ad730bfcb5bc7410f2d5ad6129830f2d67083c482c36f055e4ac448256b1a2c209e4820549d8f5a5272b57ca5d12ee19ec138877ead5b1dc416a94a30d495aae356877ead53097c92e56a7819613fa972c61f25c95a963b582ed0e821e4c14b86ad03c65a8e39787d70cf55a8639386b914ba25dca0b84af0ef95a7e1dd8b84ad3b096414b569b8d7259f6a0c86849fa7083c7e9967cad330924378548d8ea61c9c34286b929195a5e403886aa647083c99196958d62263a782cf0515c15a4e12a87410e455a463ef86b92ced5a3e3ab87611c795a3638387ad10d55346208840f05be0ddca68877ead171ccc3ef86b92cee52449f056898e96096492656878d725a1a4bac7270d5e25d4b3e568787c259dcb42d4030d095a0e1de824f05c245f47cf968191d22722479c8f325a12aae29d8aaaacff522498f93daacfb1abc4c7567b83960fac20854a9861a0edca54567986ee1032b3bc37d0ff22062a41c6e32905492e315924aa277211c89d56758e525992b15c14b2c5551fe325947e868b11cc1a2557f88d255fa19cc1610671552e0a5954aa6b71ef49ad54758cd651d249cc72b12712eae3ff8baaac6711ecb19496381b6258a648c10d192157fe3f995feaba70384ae9559381c6564ab39c6392b4155b6047956cace305140dc566f82a251e2a25c249289550fe242943ea8471beca1148eb8eae23aa952c033254959a61879668accf1db4b33565f8ea65402b28c15d2ca158f6123963cac6300f4b185625890a5892641c04b19050b6e12282daaabb0534aae55d581c25752ab7c0e12add55ce0709572aad311d4ab44a5788fa295aab0c1492ac154f6112953c95ff1d0457f542b81b650aaa35c22b28d551de1169476a98b1884a6253438fea4d0ab29c80d2cbd58d60ae9652ac13090cb1a55c78796582219bc241066d55de3259576aaeb058ca1a5433849250caa91c4892ae9531e11e95c6a8030894a0049bb8e1226eaa0bc727282d51860b0946093671d6c4d9540d8e76531a9ffc23f27fd446e070911a935703b4a06499f8ff626aa4cbc143133d228e3fd88a291eb203c4cb413382be04ca2acc41f0ab10b9e06f82e72a4623d2ab3c0952acd59b60af9434800b010400246a188fa1a827f0c0ef1fc15176406945ca7131fb49c4536188fa4d82210c47f08411ede38587b6a553075c954528788fa4a1a92cc03d24b159ae3bb80d505b92eae1ee8bab257159a612883dd073d599e4069510ac3b0c54b0e566591e654029e9c2ed27a5598eadc86a2908b0fa44225661a49e3882379c6f30df25082b2fc62d28b9597624785dea6630914998565b8ee21a9ab2cc23f03f9595e246878f2cab091c37856538b2a04fa480c9a512020dbab28c589027d579621b95e50875593e07d80b8ac9b122c2ed564b924a2622b24c47f09d2118ab23c8110d51591604280830432009c09f56438086052444553c383fa4f0c0ff5641845619cc0e981ecac7f1f94344409f81e6035c04f80a0ac7b1e2c1468306ac7718ac2d1563984c20b3c05056378e1a140ab1ac6830401502e083814f281558ce11a8155111558c692c95190fda10d2b17c0f92c0148a6914851aac5b1c5c390850680030004001817482f3))) (q (ReplayFast.packedGroup 6 0x47bc7328fc386be20727c7cd211cd63a2e40797589be706f47334d218fe62f64af787d307ba37cc1da83d11aa234826f9d5ef24c62f6418783dd037a34ca6a9d79b0d0935461be83dd061e1fcc420976328465c9a6a3ce851b9a4cbc7454d33988630fc659d72d0d0906f6af7873d037a342c56cc7ad109d26e639994c2837b3124af7924f17b20f7418787f3102657bc64c81bd0e7a4f543e98ad91966598c4dc4cb39aa6352c6a88d2d1902153c399849504a252f256ccbd907ba1fcc40995ef193206f439e93d519660df44dc82f50ed623b448c879729662b64299854f2afa398c65481e9229d32ce18787f310b21cf49ea87d31aa6352c6998d51292224644bf82f52d2a3352658c2511755326639e93d507a60bfc208840d02ca0e5456ec2412c4e2bfa4dcc37d061e26e47418cb11a1252a456dc20f1226240c1b749b986fa0c3c4208661137252a41db9772937332cc9918c72837b4c240de8c488a531ab447641bdabde493c0de8ca72bde4c244dc8bd907ba0c3c3f987650e7a4f5442087d3193230c44d3891315b652a456e85290a5e148c64a83d327d60bfcb7e8411081a1eb40b28aff2e56021a64ac5f319292b7665395ef0e7a5ae43c886ad15b92b6e56d85f305ea24646964ca78a9e15347224add97b20f7464c837d061e1fcc56e8c309933204c2ea86611f8616c47294add90821f4cb5f89a71362244c40e94a9194d2b6e40985d50fe6351c6a58cd52f76184c3b089d110cd26e640985d517b20f743f995ef0e7a1f4c31889d723da16c472297d51be514e621491e6837b2f641ee830f0fe61d94af7873d27aa21043e98813102206f49f2845b0c561ab435594ff040e14e41be836f120e26e440e85ad0b4258ec2a594671f1d14e66a585f31a5906f640887f32bde4c2439e93d517b21f4c4098d330a7206f456d97c88a7357bc92787d32bde2f6439e93d526121fcc699853915b70bfcbae8ad98fe657bc39e877917b21f4c61897d515b22b7464c4539abde1cf43b288112e561e4c3cb86d30daa14e456d975d8a9e30c2699c3dd061e5d7469997b91a953266702979f19315f263b287930f2e1b4c36a97c90a812b6e3f995ef0e7a4f543bc8bd90fa630c4bea8ad915b62b746998e05010e5e7c0e18c9907a61042beac3dd061e1854bdc57c980f603fc1ca8412acc71cf417a876b0f261e5cb3197c9091a03542a057cd8c560354be6566380fa032499f41bd8e7a1fa4b3141bb837601740de574b8cc65d2abe9c73b0d9223b2be8c52326155f3e1ac8818af9b1ddc9f2845b24a658b427f849905b2123417a9456ae971ad4ba557cb91da5f26169823d267d5f1e1de88f2af8b056c09f57998e765e62be1c48d0a81156e2ad89a6af771f4cbdd57c184aa5262bdfc2510776502498f839e96f71ae45bd9416af7b42540988319075916164d3858506ba5b3abddc54d0b623f0c4d357b98a9e1d7c43389cf0f4e0ed442a532f8fa64cba15ac8ef05695ede11e821eaf6b083c34b57b38fe64c1a2a2c5451d195e2e356978aaf630bfc48c56bd8a465af2ba5c7d30a9a5d2abd7c66b0dce3feabd6d0c5212a4432bd5c72705c24f846fdcdfb1f3d56fe04b95beaf530b7c1bb8412ae7f1da4291973f0d421312bd3c2f526095e964e78866af470c343f9942187be1d841299420863f1ae4393875313a60c7c4bb8c8119aa0b843bf431f8d721c9c3f987d3063d5e86170948c863f274c4e8972d14ba25b433d831f10315e7e1db8382ae5b1ae433087f3107a1f4c4e989d114ba25b4b9689a6a97b20f4331875929790e0e18682510fe620f4330873303d226443d58a5d11ce23fc99293e11f3e0a04197839f0d821afc072838307be23dabced25112e55e6e4e7923129515e663648792af2f1d8c24992e2ae63125cb98579581aa06c2bc9c73b24815e463a08298af1f5b342198422a6d34f949b494daa74b12549d2578d8d624f82bc5cc0327ca3102bc4c7590d312af61dd82510e6e2af2bc3c3df2ed55e1635c8e82a6db1fdc2d8854d129a25b42c1936d13855e0e4b687d30fea1ad49eb855b102d50261dd9408af031c9c4c9577f84720c1a732ce670d2e3992bbed1dd23c220548de577b8fd21a22bbccbef085230fa0f9d6fb03e55dde24284fcaeeb00f401d8354aee75c9c489577188b620443b79510acc71d94364966324815dbea58843f090a1e4273cc2550e820bb473c4d219a42352c187976d8a9e5d9641e97648f4f210491887a6aed71d84968573f8a465cfcbaa57698ea61ca447957678d72505c2b38816aec7244cbb15765a8461eac4d393252ec72744a6a5761a5da52444e754238e02508abafc1b1035a027406b575d9a96355430a8d32a5ff1dac97f56938ed65a4abadc7b30b555c4633184972e215d66316886caeaf47044e24ca78b62329a3d3c7a713494ff603c803f007201ccaa793fcaeab1cfc291913caea7148c24c84c8aea3121421f53d98c5e4f62ba7d6cd2a215c26b2e848f2e1152b63fc94acae9b1db4351574b8fee50444e15749890e10fab89d71302715d1e317945cadf700fc01e868e83e707ccb7d574582ba16aaba1c54d0b095d0640b85670cf14f5e33193d6ae7f559c28056e98c4a5ba2b9ec54d2e051e9e38087a7073d5cee23c8a52a863174ca18550f8fca543ab9cc47911155cde2fa8c3cadd3) (q (ReplayFast.packedGroup 6 0x1bca2bac7d50ae9327e39e8ed698fb238446c8211268607b2509c3b50ff20c3ca10838307a60f4450987d10faa34f463e8ccf04a22eac3a987591a825f4c69f4c6f87d65f32509c38314260f441e983b507ba0c3c3fc976312da23eca10838306fa59dc19786ad03c631bc96783dd19a2327cb488ca099a3354c0f48e2898df078c39e8b832ef631ba2bac3b50ff20f7418797652ec625b448188fb07060df4b3b833110360dc4082814308f615d4a944a1387a22eea37dc45b0b550e0e1da87d32eba0f743fc830f2eca153c37d838314260f3c9eb4a138df6284a1c1c6fb070606f43fc87d30b720ed41ee830f2ec625b440b86ad2eca15342a7975d19a20f3c66c8cad1c9e09449f28bab0eb239da66dc7692fa133663fc87d307ba0c3cbb2854f2eba32b470082510ebe2eaa668c6fb070606f43fc87d30b720ed41ee830f2ec625b440b86ad2eba336cafe8ccd8e8223b237dc383037a1fe43e985b9076a0f74187976312da205c35697650a9a153c6a8942107a60f4437d8b83199a33444e792312cd231fa668c68525da35249f28c54999b35441ee87f9199a273c918966916f9333634292d10ebe34d25c1c73d11d91bee6348cd104a22eac3ac875f19b24f946664383876a1f4cbae83dd0ff20c3c1c186fb17060f3cbb693d7995a39ec701c2512e1d2e0e1c18a13876a1f4c1ee87f9061e5db43e9975d1aa2353237dc383076a1f4cbae83dd0ff20c3c4208a1318762e54701854f2cd2273c48989a727ae198437d8c5918a2219ca0686150a563032509c3b505fe1d0461d8ed70a9e30343d3875f0c2a5e92507c53513050e0e3e983b507ba1fe41e983d11706380c4e78685186e284c5078bc71722153c1c1924f1899380e1ee830f24621e9cb34854f1711349e3af861510cd2e0e1e887d3076a0f743fc873d170614ac76b8d272f4e0b7c20386ad0cfa1d8412992b9122a244c9928a5d25624c844b689d5280a263c43380bb0c06380c32d85ad2e7e2074a06837d17892e0e39e83d107a61f4c1da87f9061e21045c19669122623ec4b6976706fa0cc419781e303d25dcc3f492bd0d121ab4364881d0abe4f5c5f985f318695dce60297d518655d9e5dc97d5177d2e0e5c497d517055d763fc86f2ae7f1f4c3fc881d06fa2edc6ae8bc2ae5b1d7c30b8866abfb0e5c1eb4cdb8ff20c3ca108d5119b5453eb5c87930daa2aaa7e1c7612bf91bce18783dd0de6212c7e1914eae4f095416b5663acc605a432b570f8ea62eaab78c70d0e2a1e4ab57c8110ee21a92b44c07d00f60e52b3ec73f2f4d598e32b964d0cb10a36141828d0e4557f63af8cf4aafb1ab43cc54d783961052367c6cf26d9326620a92a7081d1b3e3678c991875533629a87988d9f1fe40de86cf18760c3c1ee97bf2e4a2e2417f87411dae30043af92d113a64c842ff8bed0a6a5e9c3cc96b9174a1ab43b2898f186951063319441131d531631094c50b96195aa62c3031556530e31094c50cb6171c99646d38da620443b284530d45530629a8658a97b0bd4b3d46cf87ba0c3c41e87f9037a1f4c659868513a230ecbdf87292f061a144e989770ea6280c6198b89130630d434087470d9e1b34356877d0efe52f428482df039a5594a32829aa97b1a144e989770ea659f43bf837729ad326664c8bbea85b06ac0d683eb1fc1508e4098bcb2de259da9fec7612bf94f1e30e93c6a6db4cbc2fa8be2a65f4c8c6c74d9f8bea367a991c5f517ad47be2ab92e12f1e00b28f3c74525c2479c01651ed84b253028f3c433098907ce39d87ed03e5453e37988f29f8726fc37f9251257123ae35a820f11d52e9e24c973e837b06f45d383ef18913a161e88e678fd648e2699c2ff29312e9e0de83e72bde1fe40de8e6717b20c3c1f581bd07b22e9c6998e8528413e3e3b894cc9d0b0ed49314e67abde1cf49ea87f9037a0fac5d38ca713a225b473387f92bde1cf49ea81bd07d62e9c65389d112da1fe40de83d90fa62f646188bc1061e5d84bea978b2ced399e6128bc106fa5b3a732c76510221b243514e638fa65d9a729c8c7037539163a087929be71d94bcc4b7b8fa610a45bd4dbd8e9621526a5c7532ce9335635c96ae995323ec1974c998772354218fc73f063d32563b2936c863f00fc01c975327f906f60de831f273257ba18fc31f1891320603d830698e70c441aa811129350c7e0de95ef078e5a240de95ef1a960f1c9318813037a320464a8c43063e3354639968b1a110c7e3fc8ca7063e30fa64ac1bd078e204c64093770f6a310c9618ca9192a17cc696968b1b9132061e395130e7a32644289263249a1ed4101826504be0eb484a94bb07c2474c8b090cb06563204b5882712a2e46aa6a5c1bd2b8e57ba654ce631a96399cb458ca89a8f11542114d21939e329e1f0976a95b30ba4be041bdabde493c5ec830f0ff234840de87d31026329c6f985d515b23a247428e53261216c43738e83285a52448f7897f13623f0c34b4ad99be6329c2a78bd9061e1fe469081bd108257bc3e988130cc25afc448897f136225cc62493090dce351c3a48c430d7247d41ed8ad923162e626a3c8130dce17543fc87d31a8e1ae4b878dbd1b9616c434b8fc323dd37ce6908e8b1891329e5ec830f0ff234840de88410fa6204c6f98f8f0baa39ac7318ca71c8a4c2433086b9134a16c4373897f1362) (ReplayFast.packedGroup 6 0xed43d6918b174733343e987f9184e19849c2830f1082269c489891d1745508e666816f185d3f0e7e18e8513053f0ea118ba58bf606f42fa816f2e6e189c6668c230a9a1f4c3fc830f108221a496d8c35174a5d2ca208fc3186d508ea53896f2846189c66694a7185a508c43492db0a9a1f4c3fc830f108231645d8974b2882317c7e1c6ad1f85508e0b794a718cd34860418d20a7cf50e4b6853858a9a153c6668c22a6f71dd49115371847e10527e1c76729dd3cf640688692e9a180c9b84f2f8e865bea743c6c90d1539a62b390d09c2b01fc9c24db981aa494a699c6b92686533c6594d2180f6150a4aec7510d6a2572667c3ef1a1533364e0881f82de207c61e4cb38eaa144c3be481f8bea05bc40f85f30bda319c5fd81bd0e9249f49ea924f0aea0f4c5e68c5317322e5c1ed94b4994f0f6c66e481f82de0c3c2f98c6718c22fec3a4927d249e4f541da8c53179a1ae41be881e99471d0c9ea42b5841e0ad4b4a4a21811e230a4fcc3ef2ca525c64b88f589383203c1f7975892bb53847ac491d861e39a248bc61f138121ee0829426906f094c1cf46fb90221bea3a7c02902591c0e12b82188e03106c21c46cfa462257438146678d5a33322f4c7530ef914a6071931082df05bc3198cb312dd0f062f88c36870717c45df416f82de06f460a42c7829254a20f8c681294652620b7c3dd0a521a144e7887d07061b3cbae83c10bea1ca4a4482c717761d340b78ba104aa2b649f38c1682df14a4367975d07821ca41ee8685139e21f4a4487f90f9e17d45dd89f913ea09a49fe85e902e205bc33086650cce21dc43d81cb182e232c46c81fb037607c479743c199660f043e98c1e878332cc3a7831d04d2307c1ee8685139e1d4c65987f9061e153cb5f9765144228741e087010cca199c48e89ad02e205bc007474f97961f541ee86851796307c1be89d112da59dc356874f07ba1a144e88903061e1fe41b7820712da1de4b67942317625abc616474f93a225b448189cf07ba1fe418793fd179605c40b78c1f144228741be96bf2d9e19949bd46cf87ba14a434289cf0ea632cc1c187f9061e0e5c3a787d30d9e17d4b5f8a21143a1c043328667039626b40b8816f10e6231c0dd8f3c8e9f0f7460f87cf2d3e352a2f4c30f1082329c9fe89d30bd22742381c7030bd517a64d385e929b514a66678c1b199e20dc2948d21182a32cc1c187f9122e17dc3a7491787ba0c3c651891705fe27446f989031c6a34cc1b7837729ad34ce10794bd19f534866678529196659f4712970f0e9d245e1ee92d1297a245a667c837196617d462f81bd106e0f7418785f52ec214a4659970f18b22fe429a940c922f3f0c48b8e86906f14a46598383072e1b3c70a88370e9f32cc1c183dd0ff2306c69096a50e2e1d3c3b2876b25a2274c9908db9199e0ee4b4f8d33177536e66518db91c6a33ec17f85352afa263a690ccb32cfa307a41bc4a319660e0c60d873b1c3a333c1dc969f177607ec41b45299a425d74b718c17183614a4b9f87d10cc20f743fc830f10821d3c3b592d113a2269c2f293fd17413486bae85f51a415d766598383072e1b3c609573fad4a3052b89ce352d2a33eab52ccb32e26333cb4f96a517d15c4e6518db92d4b14d4b5c47318e823b5a294d6e3182e305439887d10cc232cc1c183dd0ff221042948ccf2d3e306c17f87411dae2ff43af849325a2274c52e899329b60934b528ba08a531cc433084a3194638ec17f8741106e3b5c0f18ded0ebe124c96889d314ba536c33d852919f55b8eb71967d1966307c690ccb307061fe418787d3037a317c6288661297a5afc6908bb0ae1f128c6598982adc759f46598383072e1b3c70e567d8776333aafec7150999536e420876104a6264aa5ac7d1061e0df40f494a9076e32a448954078c56536a9ebc7d52ced4dee3fc836f06e2206c10681492e2532ce1c1926326f632cc73383dd0d0a27444b68bbb2d22305a659c38324c649f41ee830f196630cc2f98bf0a6f70e0c1ee87f9061e53cc42a92390e961f343f58c6f2eca4dec88685e5186d4dee1c192390f9a1fe41ee830f10aa1d2ca7987eb18de5d940b697ad0ac6306a9a1c7d12969354e28985191b5135462fc8bf49a9b14aca4f4d498e7e14d424784872dc653ba69fc3571be649c2668c389155531be5c883b7178d20de17f82952c4e20da509c255052d20de14b94072d710e0e1da8383199e284c41b8c6f1a7e182466892fa98df0ed41ee830f0ff20e0cbb1896d120623eca10837d0faa59dc198832f06e20dbc40d822b0b6a31bc45d899698fb03541f582e90eee4f42637c1d318f920de1da8383199e1fe418794210c66284c128966917564c943ac875f13aa4bec3068609106e393c6828c6f1ced350e23d888a9a7f35341e78cac99a3273c9188cd1179534d617a8cd987d6136a64dc2550ed60bb416a49178d92326a440d32513aa245c44085510c26219c37ec6fd0bd533461da9669079e2e522bac5352cf915ce1f582d48707284c1c183b50aea333c71285731c761d4c5d58251079e328a2b9ca1307060ed43fc830f2842333c67d83dd2ec625b41e782f519460944b348bab264a1d643af89d51c6a37b497d8df30a563b5c3018e2d0f321c343e886ad26f65d9440b85731c21333e3fc8cce8aeb284c1c183b50ff215d46a18ccf8f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc3f987ed0fce1f343d987ad0b5a1684350826b102a159c33c920312e6166490f919106be218a135d78d268e1f3440c91c30ad619cc860834b22a5075641e978d268e19843f687e70fd60c743e685bb161e2c2c2de8ded0ebe387424b8b3d1c7e38ecbd987272f5e50644e989cf244a055452e8977282e19ec3be877f08e608b413581d50a2a2cc259ec5bb0fd616f46f68e1d161a5ee4bc687f3268e1ed43d68b3d0b5a5d8c4e99321167e38942da8e1102de36141f393a32ec24de413282632e2605ecbc74b3f839614d432e4b3daf721cfc2dd87eb0b7a37b470e84970ebe5e343f993470f9a1eb4bb189d313a224f44b688170d5a1ac471a87650d461104a6484de8b7b13443f585bb16162c3cbdc84a32f1a1fcc9a387ed0fce1f342de8e3f1c765ecc39387532f5e50644e989d102aa29744bb896d282e19ec3be877f08e608b4076888b1286523c28d45bdaf7216ecbc687ed0fd61ec43d79617167a5eea2ddd7b92f1a1fb43f587b10f5e5b542dd85bd1c02585c59e816f1b1d2cf639f8259174d16f62dd96d5268e5e342de81bd0fe61d7c42f89d112da3d6435886ad0fd61ed43d68b3f1cee1d9464a86a31c9e05bc6c783e72ec24de4132826302f65b322ded7b92f1a1fac0e58535167e2d0c2de8e4f29860d040b783e71b1d16f6bdc87eb0aea341429a875f0e7e5e343f9883d268e1f342d8854d2bea39dc3b297d32d722e943568cad060a16f44a789b713a65d0c40e836110cd16f639986610f9a1ec43d78a5d16be5c5424884250e464df426445bbadaa5e349a387eb0f9a1ecc3d690db0ebe4f1c31981cb16822cf473d97b30e4e1ae4bd7941913a616b42dd85bd0b6229744bb8e4f282e19ec3bf86210b4a15ac1169551027604f409690a2a78f5e349a387eb278d436eb6a978d268e1fac86d93c7afaa5ebc73d50dbadaa5ee4bc693470fda1f9c3f587b30f5a39ec70097b30d725ebc31289d30b5a16c452e8e4f282e4f1c2d2856b0dce436ab6ad78d268e1facb6a975918bd436ea9990daadab5b54bdc978d0fd617b40de96bd18195b56bdc978d268e1facb6a95f90bda06f4bac8c5f0a6a19643108c2c8683072c1a084daadab4d1cbc685b12f5e153c3af95f52f721fb43f587b10f5e57e42f681bd143e288c62c8c5f0eca1cfc6688ba52daa3332bebd2df2d295f562dc81bc9a231ccc5af4cf599ea34049e38d10aeb35d64bd957d18e5e1fcc35897d126315f4e3b294ee9ad3338c6b485751b195f464e989d114ba25b4ba057cd8c3a4da28a7c7650e825bf48a757c98bea2e22be0c3bb17a55eee0b78d84af731fac4c156058fd65812bdad3a329755ebe3f997b328064d0abd6cc1d0bda30e2bd3c7fd18555af6bd896bcaf4b0eec37956bd8fda1894b5e4bafa5e62eba3d1c86510c61bfc3d1579f85be0b62bcdc2532e6133463a082ff079e3342bccc7b30f5a18842d553dd907a1d7c2498993122a274c9ee839e9b6b20f41878db525715e36bc687e718710d061a08410af1f1c5cba7578d8fce30742fa87e70fd6318abc5c75310c95836170960c9bcb17cc6f2572fae5e1df2bc4c1072b7b052cade575d87de5d72bc1c7ff0de54d1e3f69347182d4da63e687b326d15dee2ff8bf0aee717ec0de478b8f161c8a9cec3e127395db61f493790e2e21c2bb0c3c307594e5e1f483c3272d4d1ebb087ed268d5d9e1a08412a6a31fd49a8899e8f2b1dac17a8794aec71d7c30a885eaec31fac3f68c50aebb189c436575993a6274452e896d1cc55bbe39386b92ddd50663f994192f655d4e40f8d9a99ef1d543ab8cf6addf1dfcb77899d0ace25b49a14e3f9c7638fc35c8e2cae9b207c5eb4e9b8d6a1abc74d4e638fe6398aba5c48108c156b624695ac9a4718bc691573f8c1a1ff49834f6387de3d8ab96c3ef27815c463b39222ae1f1fcc42f56ff86161f844d256e382ce021c24096d1891613fab65c48d26894bde20892f70cb15abe11c81dd056e0862b52c08b01815a7e147962eacfb46d485d856b235d04ae0af812aacef126429184c4995332a44e24ba58e7e2e92b29d2cf2a321a9256ec2fb15b95946399978caafb19a4bd7556d907e5c4297fc84725fd54a63a296fea9c3037cab64ad9879e2b62a6dc7fd2e590c7e78a831ea7971f749e554d78ff65e22a67c73f2ea535763ee8d5ca7c31ccc9f054b58236594219bc73d27a9076e0ed8336a9474a04043804909fd284e1748a129cab1ccc9f081e91ca9526639f8792a84f1ac474c5423aebe03cc0d853ad923a32e4bda4adb861e2b6c48e5385a75a223a668c4150f2e0e1c6684fed827e008408b80d7035d3f0e383922c9e7b2034ba64ccd8a6a132c263945309365714a774ba58a6a1e5a5d1cbb70bfe2f2a40fcfc3103e210418787f9199a2e8c5d2837d19a72edc2f98bbe974b16c42a687d310262e925d1c81f199a2e8c0de85f917d52e8e40f8ccd174630b42ff8bea974733347e18bbd19a6493ca11937b1745334e1da83b710aa1d2c5c3481f9f8633343e987f910260c3c42093850a9a16c440f837d174b5b3c4d889a51f463fb40b496cb0729207e5d28fc317964e142d8854d103e3f0c3e987f9061e2104927927d257a0ed43d6918b19a60f6c48e87a71226252c4d89703134e270c33086ad1e7a355a669cb9919a54e165d28ccd185a207c927927d257a) (ReplayFast.packedGroup 6 0x1bb23cec9cb0f3a1e7ca0f479da5a21e744e549f9877659a24b8c3dd2cbd256e394884a92931ffca6a486387b624741078dc7055d211612181fe902b0c5c13183b28fdb026c05847eb83d23d2237ed21f12b6154430986fd1d191f9e3ad92c08f531d9c42246c1812e00b235fc3d31b7919fe0d6809d036119e60df803d00760d4a316cb251525115e364936327ce1a920dfc1bf07de1eb4667978d0cfe5d740de845727b21fdc2d893470fd617ec36087271a6617b47004457af1a19fc33c97732f1a19fc40f8457037e1eb4316976d08ae06fc9a3978d0cfe1afc33c81bd0f521fac4fc8d9c8f531fe435889712d291b062f68e7a879309641e4927888af115cbc6867f0f521facbc6867f08ae1b023d4c81f0bea361a35fc6bf0cfe06fcbc687eb0f5a462c40f939719d11b0640f8d888d7f1afcbc6867f2ee619fc0df978d0f5a462c67f861f103e5db467146bf8bea19fa354c767261519fe33f8679182a17c4609467fac0a19e60df85e18f5a5d7222bd397037f06fc22b8c208b7b1884a6c45bb8906117a2ccc6611a2116163a093d28adf076413344578fd606fc22b8c668ac3188432b4515a35e19cc8a54457837e5cda1a3d34b257d0ace3f982b286834ad497e42b58c1a3622159d685268507562fa8c22837f5e340b787eb05660ad40df8d8f274634120dfc2b5056607540df978d0fd6182430a8613037a0d041a38457274633d467844578be607521a3c2b3056a5e340ea81bf0c1206f430987eb068e34045a796e90be636fa1a3c347268e5e3435881d50fe619843e6881726a226c44d796bf243e0d9c97643478eb24d1cbc686b103aa06fc30187f30cc21f343d987ad0b5a1684220869512fe4b1c99096bf13a226dc3f997cf25d90d06bc681d5037e18240de86150fd633a46bc96e90be635c215ac1d50bea0acc0ea978d268e0ad4495896d0bfe17ec73185bb03790ad615a82b319c60facbc693470e5e07540df86030fd626744e285fb0bfe3e0c0de95f9076a35a43a992f6856b4e8ca5d82b383aa06fc3f582b306820ad41ec932f0c2a184c2fa8d791b121d84bc687f3268e4b444e989d1264225b4b4a97cd17b90ad615a8341856607540df978d0fd606f430485fb1b1d0ad615981d50fd60ad499781cb0ec20754bc687f3268e1fac6cf834105be5e349a386b90e4e1f34bb394d086831d843f996ee856b1fac0df81d5056a180c0e58e5f068235341a38615153a53146bb434783962a8ca628d86856b184c99742b3854207540df86032f1a1ed41e183e7075a4dfc0bd82b30ae218340de81cb056a0d1a1a5d21f25e50ad60e58341081e35341c4813f28450ace1a581bf0c061ed41f383c3075a05eca89817d26f21c5c15981cb1cbe0ad40ea978d0fe64d1c3f587cd07c2115c28a840b06ee5a6cb928e7a8a2b0b7ca468c3688af072c1f38341140253121a5c3c307ce1ed4a8983ad02f605f49bc87170566072c0df86031cbe0ad430a834b068253146a689f087030f84479434b837e0f0c1f3937f0566072c30182a1068f103c2088387060e40ec32c42b583aa5e349a387eb18460ad42fa8e5b2fae4bca15ac1bf0c2a0a840ea87eb0f5a54442fa8b2308ae37e2159c1d5037e5e343f581bd0c1257da0eac1bf03aa182460941d5af1a05bc159978d056a4d1c39781bf0c061fcc33092f313a62744990896d2d2a0d1c6be81d50c2a184c6ba93691af50d1e3b0883d07ce4de412689930bc2304a159c2b317410ad615987eb1c3a1facbc6816f1b0a0f0c67d83e10ec22c4458681bf0c064d1c3da87ad0c2a184c6f68e1107ce5d849bc951302f605f412687172e9e00b471a8455056a02ecb1642b3af1a1fac15993a32f750acebc682b3274609aa159d78d02de06fc9d18d7d0c2a35d4b7485f71acd09ae0b78d7e83ab05bc5ee41bfaf7209ac0df978d03aa4d1c39787f30cc21f341a38bd318260f9c9d1937f17422e143b083e125e6489caff89d3092e3354159434782de5e32159cbfd2d7a306a135c7eb12dd06febc693472eb25ee413581bf03aa5e343f985f50f9a4d1cbe8872f0cc20acc42f89d313a229744b697410d5a0d1c72497d31c950d1e4b6894d0fe620f42a6858485675ee4135978d02de07542fa84a30ec216ea135d78d2ee607520dfd78d03aa5dccbc693470f9a06fc1bb826b0d725062135c1bf068e0ddc31097b92f1a05bc0ea87f30bea128c3e682b3103626bc90f826a85671fb43d987ad0b5a159c2b485a10d42433a0dfd7b92f1a05bc0ea85f5094606fc4d7921f2f6609ae97985ba837f18843d997b92f1a05bc0ea87f30bea1f349a397d10e5e128c3f687ad04d65ebc40b881b0d5a1afc36083810a2a0acc01f84250d425e642d0804b026a04ec2e385bb0ec20f8497995ff13a627441da8a5d1292240c33f81e3006a0d340df812301b215bc04387a906ea081c354824b060639ca159d78d268e1b0435f86ad2f5e18849028673056645c41a5856d21ad0ace01b97b90f9a4d1cbc681d52fa21fcc2fa8515070218840b784a30cc206fc2b0859901c203b41594561806e5ee43e693472f1a0754be887f30bea14541c0863302de128c330955101ba0ace2b085bb107a0f8497982b313a20d6c4d345bbaf6a35a20dfc6331116232c4a181bf0a3e166690a86512265145659b97d3166509aebc681d5268e)) (q (ReplayFast.packedGroup 6 0x1c2414b8e771cc60ef47c04e8980ce3fec6b18e8907ee100c03392331a263de47d58fca9d1f21147564e6385c239da689c6690cd6344c68a86af1a1d16ee03387b90f6220bc2dd8e629a2f3a9c1078d169d131c4438d840307ee0b5265bc7110e361f1c9bb83e508060b522ddc66f0cd2019c38487110f260c0c17f81ff0f8e48cc38d83fd07561ec442887910f7220bc7ab8ffb21b62b9c7dc82791d9e32dc86083892c4a16ea731ce371ff5397e334866d0f624af421e4e379c2619a43358c5d284e3a8a6b1c66b0cde547a6aacc2118ce17ec6244cb7aea63a72653cfcf0ce63d3a573c6690cd6435c71748458cd219ac74f47bf9dca3ba219fc33f15cd16ee7fd8fd10ce63d5a033c66b108a019c41686690b764d1424687bf080a1972422cca700ce0e2c7d086690cd616ec9a2848d0f7e20b438d87090f6248b414b8cb7108a3ee2663ce991cc63582422c669108932de38d87c707560ffc32e4ca78b76019c334866b268a12343df882d081219725b5cca71a512ca63348d191ac636941748cc68b77019c41687090f6216ec58c8b2907260c1493c8f4c96531ee438887190f8a19ac0258049009e2dac28085a715da4c6c59449bb841e38da2ddc0670dc61efc416866b0cde092410e87110e121e5c76b85bb137632dc335804b16d629b48bb820f16523dbc781857b1ecd32de03386e30f7e1c4438487970a7a289493049bb8f7e1c4438480670f2e14f4335866f0492087438d87b120560b541c983f71e991efe72f83d90cd226ec74487bf00ce1ab438d870907160ff41fb83e51f4235546cb8297157632da72fc7110f7e1c6c335866f0492087416a89bb0cd23a2403386ad06ee1f1c38487b10716100c1748d55245a0eac65b830b0fbe3a445ad8e54963319a43358b18937726ec3df4b19891a54b24ddc067105a19ac3378249043a1c4438d86690e121ec41c989bb07fa0fdc1ff902b05ae48b458c80f5091a520c9a249bb8cd619bc124821d0e221c6c33482d513760bd4b6547bf80ce20b4335866f049208743348e5f07160e4c7d08e8f137612349a28ebf0f7e3ec47e547bf8cd2343c53587bf1ead3ec6334866b091a4d143c78fab854e3e1a7a6d22d29053afe335866f049208747bc4e8f8f8e19a43358e8f1d1234346aa820f1ec23d0c1ed81e91b2e4e0465b4e5f80ce1ab41bb871b0cd21c243d8838b07fa0fdc7d0922d052e397c75f8e891aaa3a4465b830b0fbe0ef472a4ebf80ce0e2c7d083ff072620b4335866f049208743348b191ef23d5c246820f268a343c53587be9cbf19a43358e951abe397c65f49bb80ce0e2c7d0882d0e361f1c33487090f622c642028409245a0eac14b8fb9108b43047ab47bf99ba29b40f49503137631da033c66b0cd21b9c1248e250dda020c93c8395066e123c24184670ef23eac337821d0e221c6c3e387092d721e5c422840907fa2c641d58067044b2e5c9628be480cf3d347998fb11f5e3d147af8fad02a603ac022822500ce1efc4a384d70a3e3b64ab38ebea58b0eec63352c191d20a0255dd3e12f3a52a254cca991cb62aea00cc01924ed272e24789caa57f092471249cb848e272a86dc6690cd6436c65d52b58cd219bc73952798e221c242018796a4671c44384933ca1832d6c8608d6296b72d6c902c3bd077634a27d5c6690cd609249024ebf9d7e3eac2588faea40b12243764f359e6a3bea1a3c3471031480e11e821aa387123c4e550cf8cd2470c6d290c1219d470e334917d077a26fc7a2925103d252a46cd51918f721ec44195171879e10528a9c4bf08713d967a186731ec9436e66286b1197d2dd65b586b116e9435e71b86b11c813a7eb638e9e998f430466390cf876e3d12860ce9f03d2331a7a0c6690cd63d02851c7570ea2344a7a0cd5b0d5e357a704c7510eaa382273dc07f00fa1baa2ddc66b0cda16ea709c66b1c2539de334866b2e65387e2438b569c27384c35c86af1d4d384e334866b2d863a726f7ce131bde184470f4e73847e07fa731c1e91981397e0f48f569cb70c343ef825103d23e7c7a0832e9c971c6433487090cda1214724c4cb087938fe419848f1f2d38ee08b95409c6b385424585469b8f371c6224e27849e5eaa712c48d1395387638787170f25384630f886c9c03316c63286b518c137e60718ded829606da6e3c1bd1c4d36fe24593349b7b4c6496f94d69b3f445c80e8273223936760de8c449b0f46cc8b782732095361638396369afb06f457b4d7b877a2c826bbc7470d9658fa6bac6450c86484a6b4c6e30dca021a699c4dd241534463af970e9a0b1abc5ee4d0187da188c96c4cff807a565a44bc569015a225c3004ae5890201442c9802908b92b8e5728ae3005933ee185837d238133d6174829899e309ec0554ce98aee15ec87f4cd581165c72656c0b301721d0404d4c95809e575a5d3c3112ec12d7e3ae8862969f0eec12883df11031d843ce46ff848a0c1a367c7372f8d0f363a583cd10a90e8e309855111021b3c1d189cf0dfe219a5a0c3db061e4b1448e836f05be0ed4b3c4b3f88fe118259ec79f10951f9e40087e6966f15343fe976496670ed41db960a96631fec4334adb90062b6a588d4a9161f48cca6d4b0b8a9e4dd202bc66b1022116c3b786fb0f961aaca388056952712840688506910b1984bc043a1910a0e824e5c66b0cd2) (q (ReplayFast.packedGroup 6 0x357c70f87b90f6224fc4178af09abf3f8c26b8fd89a3305bc5da4a1b93d605bc50d4d1787ba019a4a3c14310f514064a38fd11a0a19a43368fd12b8a02ec38887191a2e14047ec87110cd21c243358c071a32301268bc7110e321c2433592870a062d243c890b12909251e7e889471fca19a433684850872128ca158d169187178c2c088c29a2f29147674d138cd219ac3c78f96928f11042358fd11a2e251c38c84410e2202ec28485011fa219a4384866b0cda30146038d13099610e45f3848909663b3468cc6af0f223022689cfd10e32110438880bb0a1214046898c010cd6301c3348c050cda10f4ae28bfd1e5a17d43588c0d2c26302a689c0f70e32110438880bb0a023f443dc87c52c061b0446d93e9181a346468785a717fa2ffc2fd8c031a2653bc2bd90b115e23faa68cce1f1fa1251e38c8711017614242808f1d128e27cc4148e1f1dd23cdc2b48bfc928f038428487190cd21c2433684cb1d7210e404584b3015a121c44c8f37128e190428d4d178e32110438880bb0a12140468b8d190be2300268cc71908821c4405d85090a02346268bc71908821c4405d85090a02345c6ad8e5f1819356e2fb8c009a2f11ac0708d169a331c243d8884f181924fe38887090f21226e28d889b127d345e91495d4948b19a4336848522a5275e52289d69a2b3f947fb863b1fdd255e4ab8d150aee15e47854d159faa160478846c18096045c3604d1396ae01c472586c1022e3c62687c6690cda5712682c48516ad33fea7b817499bb043409c4cc7880a4642173c2ab05cd32fe334866b286d32de08792dc96f35c3493b4b758c7259c254ac04915292cfe335866d167d16fe2df97d50b851b06337866d00721b025adc239057e45ea594c9b1102d2bb604580aa95cf0f745ee4a4981d606e23f5c095016115ce11e8e2486eb390c1ba42cd86fa323a14bc6ad1061019e0338fa5052e0d7c335866f14920a5c1ec80670fd63fec388871b0cd219ac2b982d505ea23dc3734297859a0a5c1fc8fca91ef1ee4334866b0f6238fc4184297852e0fac3f588f6952b00ec337866d013a044401648f78e221c6c16a85731f8d1fae03387b90e121ec435688ed106238da14bc297176516ee38487b1109d15ce335866f06f708f410e42cd852e1fac2b98fa900ce3e342dd87c70f620b34784837b0cf20d44087818b03424b747998ed901120544359c0dd01832114060437b86f60fac66e42cd86f6019c7c687c70cd219ac33787b100860d8c0a38f5f043a0884166926f24e2088c11e8ed91f020d3c7da80df152a356c7a086b311ed0dee335866f06f63d7c1f5822086f7019c7c6837b06c63c240cb818b03423c8c7998ed915330374aa288459b6e231c0db45bb8096013442245738ae60a5c3e385bb17664ddc536cbcd1377319c1dc8be48ae70a5c3e3857317ca4ddc5d948639e063c5c3498f0a8ae715cc43187b10e1248b4633486387762e5a2b9c66b0f62019c3e3834f24e2078c388871b10c615cc5d94863a7d219a433582df05d20bfc6878d191a2a344c39790a32dda5a8a3f5c66b18b516ee3848fe8852f0a5c15085bb041e0f9c3f545bb8cd619bc5244297852e19ac33782a1044216ec7bc48459e120d8c7af47eb8cd619a474a871b0f8e19bc9bc93811abe32fc10187ea852f2114187866b0cd20a5c1da8837122a4c9499089c9131e3a5454c870927d24f5453642978f721ec403389bb106220cc24783970cd619bc15082210e1248b44318415081a059c0c781c703260a5c1078c5a852f1c4438c82971daa3dc401e8cff04863d9c283808709ba2bb2431c7b10e1248b43dc8067137620c4419848f108a094c1cb866b0cde0a8411087c70cd20b7c7cb82ff256a0d3c536875d041e218c8608f4294db19a43358e95197e2aec6af49bb8cd629b41508d17103e26ea54ccf831d5129b6335866f054229261108f78852f3d0c033871b0f8e19a438487b11ebe0a5c1a790c0908b19ac33782a104423de43dc87b100ce1ab441882a10cd6345c40f8ae68b772f741078cea80cf019c7fd8e891ac6019c388871b0cd21c24335884514da16ec3c98e371d460e2c10795151e860a5c66345bb94da211474483770e361f1c33582df07fa0eac59485bb1d463684401875d07b65ad22ddc2450b7605a41ca87c71d121c6c1fe83ab05be1ec4384922d00ce0ddc38886690f220bfc182833309164cb499c8b791492481454c4b29848a3a242dd816900ce1c443e386690e1219ac3d8838b2eea38dc3c8830509164cb45ba933894db211474485bb02d2019c38887c70e121ec45ad824516520e2cbba8e370f2223b4182848b14da021a594c7c71d121c6c1fe83ab048a0b7c3d88709245a16ec0b483770cd250745948395196e3a6468a8da11ac20ba41dc8e5b198132de3d887091d1248b42dd80670e221e4447683050666122c536926096b721143d887091d1248b46b180670e221c6c334866f0f2638dc7478d1507220e2c65b82011ac2368414b83b9198e3d12422c7b10e123a249168d630e221c6c334866f0ef2384c1c8838b04023d046828d13196e211416a829707b2433c73b48458f621c24916884505d22d6a682ce1307163d043378669072208043d887091d1248b4422871b0f8e19ac73183fd07563a441dc8d051b353a467448fb896b72d6c7dc4e638e36) (ReplayFast.packedGroup 6 0x14c7618501084a1c642c0857b1d923b1c278864b0916553a0f6c50100a63b0c20c8a95033a3acc764858102e357344cb412181c6002c73b8ec516323b3406e8eb116b63af40298ec30d2605c40248e3b024105c628086690cd600f45a686731d750486071800b1cee03747588b5b1d7a3b1458c8ecd00a63b0c34987b90e221c6c3e3866b03423b041d98bdd034621c468b400b9cee03ac28084250cd219ac33787b100724ffc0058d5f0fd63d44024809516b63ebc7b681710ce63f8c0f6839d1e52048465b81a11de23f0419592a506be068c7cc944b1fbd0e76337866927fe3d444148ef12a7a09a4b17412181d6002c7878e770a0219bc33493ff1ea205c43398fe31abe2d6c7b680490072025496e80d90f8a1f1c090839d06d63f021cec24700721ee43e2866b0cda0b0c68781a72b864a040b185a483db03ac005866f1cee19a49ff8f511abe2d6c7b680490072025496e81030fd6017446b88ad03da3c3c1b583631f820ff47cc41ed9f5e00e41ce417181d619bc73b866927fe002c7a88d5f16b63db40248039012a4b7408187eb1f5e01740b88fc103da235c456836b1e1e0e7665b8ef1065604920f6c1d300be07b4134951682e339dc1fe800b01d639dc6af8b5b1eda1fac7d7866f0cd24ffc7a887c70cd61ec47cc834f064a355c1af820f1f820b0c66b409180ba0184744400b81ba3b8c005805389da019a005c7091cee002cb4f87b1245a140402488290f8a0674360816d0072025496e810316b62c64337866927fe037402e87b90cd616ac02984d1012205c47738ef51dd63bb477786730d26160472c417180ba018428086690ada049c45388ad125a24a40b88e171c5a17dc21841718a02109465395691ec9024678b8f551cbe3be47da8fd90b020cac43d40539cee025406c80d705d258ba005c0490072025496e8e7716b62c64337866927fe014c06c87c712ae024406b82a113460e74033817100163d5a0b8c1030a0219ac77f8f011e063c2c43181d3083251ac5ee817111b9019e335866d2c1d002e280839d0ce6025406c809101ae39dc024803925ba2d6c3dc86690cd632dc0d1813d27162cfc033800b1dea3bb42be8eee801702543dc80d901ae4e2c03385010ce6012401c92dd02062d6c334866b00160cac3f58fb31ebe3eb42becdf50d2639b2005c05d00be19a409288a7115a22fc46b955503de3c847b8800b1bea05d21cece7716323fea048c957009200e404a92dd020639dc5ad8b190cde19a49ff805300ba018402f8501006e1ee4388865f09a213c42768d1311c23f6478b8f751e5a3d547578419196e06840e98ef910e23f1c033885b10ba24d409288a7115a24b445f887311ae111c049809124e655542be8613132619dc0bb839d132124d677c866f0cd24ffc7aa832b15f2100c7da48e18cde39dc33493ff12ae134427884ed1b322d6c28087b90e221c6c3e3866b1e423c7c77f8f272ad2074c0d08693126a21c41d98f2517ba238403383df28d536663378e770cd24ffc58c8095009200e496e810312ae134427884ed1a262d6c74881a11b313a4628086690cd63c0443186730bc639b26ccc66f1cee19a49ff8095009200e496e810309a213c427687c70f722d6c0da805d0a021094388871b10e206b41d98067196e36647778f671e9e329c74c88d7115a0494aae832b1d213a66aaa832b06523a467d684031f2936660248039012a4b740818e7716b619bc33493ff00a63de428084190cd61a4cab48bdd125e05c41ee8f4882e3140401b86690cd6074c339887502e239b2689c7c71cee2d6c0298501006e1c6c334866b1ee23d4c7958f131fae3fcc0e984190ce61a4cab48e6d125e068443a83b302e2366258cc48d1a25255e73b8095009200e496e810316b6017403080d90a022c6406b84d109e213b44ab8f711ece10642c08e899d1204e24abc7c50f8e04d409081031cee036474893b712ae0d8caec82451f3a16047ca4e919cee018445c88b31266231c7488fd71d2b18e40dd4e91826a140420c84472ad216044ab8ff30916344a747c419088d2c6673b8095009200e496e87c50f8e04d40908b5b05420b0c74888bb1d1e238458c8f209d23040c73b8b5b009203649db8571167e3a441b583631f7e3e44ab0824502c236fc7e24e9182063d847b383612ac23d747b782452bb13a3e73b82c305420254058804900724b740818b5b00c2140445d88b5116623844608925118e2c647b08f5f073206ec0bb81730bde17b4006842a963319bc33493ff0072017c06c836b06c63d247c881d3048a2c640b08211010e3f1c23f86931f7d3a2645c8933088d39de0748f869cc7390ca174e5f9e5a3b7c0ce8ff29cb7041caa54e4b88d62232724c46f1119390e4548e3f919206ea280cfd11c3e1402682c887196a56c2280cfd11a0a1402522c643037114067e886690cda1c2428087191c9114067e88501148a06d432e8e249c6f316460c85f51869389638487b1109e25ba65bc04b196d384e0a88f9a9ac35c6caa24d5f81d63b7268ace230d623882687c7110e323f840d384fc997f3facaa18fd8927f05bc5ea41d583aa30b2329c10d058d14062808f3f1fa224fc70f8cbf0ca606447714cbf9a1e3b8c0c887090e221e448588ffb1a2a32fc622493f9a0a3f42280c5011fa22d5c242866b09a24a1c33686692b8a)))) (q (q (ReplayFast.packedGroup 6 0x4e8c556857513050dce01d803f0abe1574868435ba2fa0ef41be830b2ead0cc649483f513462cec3e787f3107a01d401f80770ab627144b68a9d072a0d6c57e8a7f06fa0ef4198881a86b70fd459d816f153a156c4df921f138a25b4481835b07ea268c59d87cf007a00fc364868d0d161eb43d987070e761d141b98a7914e217cc53d4a798ab627144b683f513462cec3e787f314f20df440d4a79934624a41de807700ea2a741ca855b138a0fd459d87cf0fe620f401f833191f60df418591c1066215ac7c943738fe62c0453a8b030d4a0df418597b3040e206c30183730b5a04d42bc85a515dd1b2654e855b138a25b41fa89a316761f3c3f986ad102e1b242d893d714e91b262ad89c512da268c59d87cf07ea1fcc356881906fa156c4e2896d13462cec3e783f50fe61ab440b85ad153a26fc90f89c712ee0d6c4948737002a2a145378a790ee21b2412f83e510222a243a9877f2f665ab416f8603298e0b6494e85a3032a5aea54ec55b138a25b44e38977134624a439b83f516761f3c3f9803d007e01dc03c81bf2746267ca2f868d0e761d1435686ef1032205c1bb85ad0cf21f240b78a9f155a2a6c2d887530efa2a8428794071539267e57e881f1549156e4d189290e6e2cec3e7803d007e38321adc9a312521cdc1fa8b3b0f9e1fcc41e803b007a198c6fa89d313a2273c990896d10fa45f442583b5077637ec67d899f1032205c1bb834d14ea0d6c2ad4df5934624a439b8b3b0f9e00f401f8df51c1b45f442583bb1bf638349d1945f0e8a3ff2706c9a316761f3c4948737109637f603a807300ee01e46bd4dfb94fe4e8c5524df587ea268c59d92ed07b201cc03b807500f21a4493589290fe620f44e28df50d6a33ec5a88afd0ed60bd440f82d504be2a9267dc663007a00fc35686b50d161a3439d81bf16062a241de8cfa9beb27144b689c726420fd44d18b3b25da1f3c3f9881906be267a494cb3b07ea24a45188b1302de2a7a494c9291626277a494cb3b07ea37ec1da89291be937ee4d18b3b0f9e00e401e8dfb145a095472382e9155a0a644ad874d0e8e271c54d9721154937ee1fa816f16772cec4d185f5160d37d60b78a2c99eb09543a68cf49347268c50f4d5f8ffe36d24d1c9a31abd367693e8a709abf357c93e89ee9abf285c1fa83c71a2f05bc4f449a3943e367450b88dd1a2e10a403a803b007a00fc03b89a3103e28b49d183c7072a28ac1be90bd22a20cac8dd49a39a2e10a447083f5007200fc03b8079103e268c9d1833707a22ab437887530d7237d24d1cd17103e10a447083f500ea00e401f807700f20e546af8a6f07ca0f1c99b87b510a21bc454489a30ea637d6b7c904304ea47526afc03d007e0df46af4d9d943e36664708a069abf07a48a84d57807200f401f9151206e09cc8cf4d1787ea2c1c0b78a9f274629d41fa816f153e238457e8b13078e28c49bb968b0f6a21445814d13a7462a8a4d1ca7f0d722a224a0c8591282268a688c37d06160cba554c441040e2aa24ecc9d92455343e3078d1099af1ad45a64cb7877a57fa1a3c7cf06560ca41a34ca787a225e25adc6611c192c4e1e2892887eb0fd49338a2495ef1ab455d48dd87a62372568c7e5270d2ae626684c70932151a1facb1307ea2ae2554c0d52c5a59aa1facb1300ea005c03c8aa9160e4dec2ef8af725aa0fd496d8aef261218bc2da8b0108c2335c5684aa995522d6c9bd8c4496b72aa49bd81bc955301d403c86330bbe2d6c6538cb7103e01e400b857108ba16e454e83ed26122aa466bc445241932de40f92d51541329e31792da96b717b459d4b3f954a238455a4b1396262892593c72f0e6e28da589d2ab16264ba258aca7b06fa2cea589c0770eea0fcc12f8015033a0b74984821c95f32a441be8b6e95732c4c5b8881f15712bae2e4865695af198497188e31f3d2b4e54b8a7d0c1229ea4abc03d007e1d144ab4a95a7c20edc6fd49a3962a185c56b49419282184c3088aea928325045934957adf61a2c3f286ee92831854569493583d2459a494c2e92df923863f48f2e91bb09543a59538915f579c26b894090f70214041842d0ce253ec097487381e65dfa431c0f510c51c0623e870090e305ec18c96ba90c711fc276854290bb00c4020952490b751dc457955c90534a7c9e882188fdf0384aed47eda7f606fcac447eb991a06da38dcd9d18291b060b78c628cef18245eb466f8bf22f3a32fcbd90afb17c45eb412197ae04845ec85ed17a510c64019440873b17cc5e741218f5a0484bae8be4824304845f087e317c609b69918bd2824304845e941ed8d721d4c39787f3260e274caff941914ba5292090c26d102606fc5da86710fde07b435f8bdf16fe048439987690ed61d945e8867d17ba2f5c12796512ada25ca136cbdb0fd24db20f6c6b90d7e2dfc9f08a5d136e4f5a090c7e917b61afc5bf8733037e2ed40f4883d0e7a19845e987b10f5e04843cb87931dae2e9429e86ad29662f445e7976f195a35743af8493085225cc810914704da4b8a090c7e917b61afc5bf8733037e2ed40f4873d10aa0ed45e987b10f5e0b7c3f682f5199a19f45e7824f1bfa4f2a033c4e900cd014e38c87090999002e03080d90a02038c06e8e7700163b147588b1916b63b3475e80531d86106434981211d6a07b475b810d073a112c28293b6873b) (q (ReplayFast.packedGroup 6 0x508418683cf15210f2e1e983cb0e7a0ed446e876114560f1c51683df04a60c344d09421122a1fcc3fd92b114823c1451c43cb876a23743b083d5079628b41adc253175507ce3f193ea80d301a42ae81f305c20fd20f9c55d03e60d6c256833114e629322aec33113c207cc1ad84ad00d21d4c01c803d07c20fd4b3a82df076a0a54516816f12f22902256c7cd0fb21f5c3478afc87eb0d6c03487290ea600e401f92f313a625dcb62878083e70d6c1fa833114f2277c2568a4b077a07ca256c06906b60fd453c89df0e521d4c2568a750ffe0f8457544ad80d21de41ad83f513be0b842568073066201dc183803b007e157485b856d234915761ad83f514f237f44ef44ad94f20ed40f9c331095a295453a87db03e512b6198807500e601dc03c87d9163607ce03481f312b512a619892f314510fd601c803d04b20f14a49435b92aa17fc484429d87be2202034c069053a0c7e2fb8b3485030ef439a866103d20a0491584a9096a4b043824281877a1cd44b9897b25c623a4256828080d30cc44f0831f13be01a41ad8a7522fa07ce1a589be80d30c7c14e84a3066201a453c81f3162a28a20f9c31f053a128c0348a790e6a1d840f98a37154a093c1dd879c83e70a74251806914f20fd43eb8abd13d101a603480130022005c0f9431f84d20c7c01f938907e90c7e01c803d063e0ed44ca431f86b6157446e8761063e0a7439a96648abb1f6c53a429d86b62b4c51a8b23157e0a7478a855c853b0a7418fc8dd07be0c7c4f448dd8662278218fc039007a262a14ec8dd066200f401f829d0e5e295457e868b12821ab458093b525d90a7614e8f1514fa17c453d429d807200f43ed8af7150e273c43e884b076a0a7418f4af790921fcc57b4b2386b62c0a57bc8dd06662c1a51acad3007a00fc57b88dd28be0fd22aeca330be228d21fac33114f20fd41da83cf0aba2c9c5148adf1103094c44043f5807600f41fa4af795a600ec01e8a3d079e0fd61a6838b07e92b4e1ad8af715a51e761ef879c962b296c52687d714e52c4e1dd879c95ef06fc1988a55157e1a3c57e87d714f22af454f4ad38e6e0d6c19887ff15a6298454483e10ec22bae3ed97c695a7212456983330e7e2afa569c33115a645f44df921f25e62952569c73710b20cc403a807300ee01e45258a8d14e21d8478a8ad31af657fa565c7cf0fb62a32560c73b12812a1e1988039007e5dac9688a4f0ebe533c5284979807600f41da8979150d2a7601e803f0e761a2c4a086ad131e2d8a53cc03b007a06fc1e19242928300f401f8e8691bb1cfc3a08a2e8de700fc3438ae116990fd60df803b007200f41fa816f0aba490c5168995155915761e783c314590fd601c803d18ba29041e7899486b717d450043318de60cc44ef8ac1007200f467a433187ea1ffc1ad8ac111ba27dc54e835b0e6e15741de8ac114f227dc3ec833107ea1d4ca78860315962cacb7481cb15d625022aec35b0aba27da568c30b16b52b2e4fb85f506b52b061ad89f70bea0d6c4fb85ff15812a762fa8b3491bb0d6c42488dd066129e61ad89298bf627da379c03d06620e2c01d834d079e0ed49d189f706b61f641fa87ff12521bcc516492993ee0d6c3ec83f514e624a249ac7e50d1d24a69d189e891bb1cfc199435b943e2384503835b1626277c9d183c706621f8c916874913de01d4039807700f22c844fb8429007a00fc49a435b93d20cc446e8a9d06b624a452194ed147924a64fb89290fba198456883f50ffe00ec01e825115962a441db81e91b6a29e42b290a895972b444fb8331007a00fc3f1922d10a21d245448ac7076e07a4214915892530cc41b988e10fc621445a8435b953a0fd41ee88dd06620ed44949669264a2754565837311c22d441ad92ed16992b2e1da83f52cd2245452e8913061e0f743ff89f7066220f433087dd134e15342a78af716da2c8c40583330e7e2b2c2148d5d14f21ab40df937295ef0cc42af8b3514f62bdc5c14929953a23744948a3c953b2a7446e89df15a20fd44b883f507ba01d4039807700f2273c91894a916412b46198803b007a25e254ec3f50ea623741da8a9d07a232c45214a9d876a0fd43a988dd153a32c4550ca4311c228da54ec3b506620fd454e8aa115a2584c5214ad19c060fd2550c753196228ba54ec3b507ea1d4c5508973153a32c45154aa193ee1f74330830f07ea1ffc41e9251112259a42a78a32953b27dc214922b13bd29e65218a912cd25e7491548dd91ba287a539c7ff2f491a3e01e803f0e8a1a3a4d1c7530efd24a61988e4714861b2639e8f068cf300f401f8ad08abf00ec01e8ca68ab7081c5704373807e2d643438b6c86b71b445c14359947a2b8451c433187ea268c59d87cf12520cc41ac816f153e4e8c53a917d077a07a41be830b19510d6649489a300ea01cc03b807906b235ec9d18b3b1a2e0fd21acc3f5107a268c59d87f3066219840b787cf1f0627141b98359134e153c68989a316761f3c1fa87f30662198441e8f83138a0dcc1ac89a70a9e2c521accb3b06ee0cc44d183f5107a1fcc494866106b61cdc3e78849007200fc18483590cf2352c4798a890ebe29cca678ba286e72cec19889a307ea3e0c4e2896d107a1fcc494866106b605bc3e7881910361ae4bea8373134e0c242ad86790abb17d453d455b9346212403a8077072a) (ReplayFast.packedGroup 6 0xcc45318ab116aa247465c8a9c8abb1f6c185837d0ff2156c2ae4565901a333a2aec331007a00fc57e8a9f14aa1cec560868b07b62c0435693ae8ab71fe42568ff1066200f401f881f133e2934551873b15821a2c5ee854f0d5a5102264c359095a17841eb87670ce20cc40398039002a005c01e803f00ee01e43a096b905fe32f414c86ed0e422034a88886909d2117448b954e895301dc03a802f152e12a41ca8a8d0662005410c8a4b002613242ad8a6f07d24c24b0a8a85027e083c2ae8a7f0e765bea2aec07700f219c435886ed21d62bcc1b0918c8ab7207c53a44a9805e156a1acc02f09520d642adcf63152d0d6625683330e0e00e401e8995005e0d642ad8b771486456c1db8ab48ab700bc4bc83bd145a456c52342819076093c3ae828086b301dc198801504322b8401f8687007200f44ca84ad06b2299c5218b5916ca083c5b34359861601dc198801504322b8425683330e0e00fc3438039007a26543bc802f1076156c5238a2906b228dc8ad820f11e244e433991848ab701dc1988015043212b41998707007e1a1c017807500e600e401e80790ab64ce43798a5b22b6083c5529029227209cc430455b807a3bda254c039007a2654256802f066201d4009801500ee12a45b88a8d14822dbc1de8acb04320e54185855b16aa07a47a389c1027d156e2568b6f10760cc4531803b007a00fc39d8ac10d162c1c5b186ad1006083ca2091850aca42ba254c039007a265403a807709520e5451584ad152200bc54b807500e601dc03c8d7b00ee0cc400a8219237a46241af83ef23a512a603b8075072a12a403b8075072a0df48de44c98f5a00bc6678a96895b3a14157855d00ea00f403b831d095a13242ad915d06520e548de455b895a0c742ad44c9895a0c742ae8075007601dc26490c4895b157491d44a9895a12a2470d1a9206a09e48a5455d87a2157246ecd7d168d2206198801500ee0864a69486184a62d7a426caad18ba207c581479d8ad6335a3b6c7df279915762f0855d07de17843a5c8070fc621ac383884e8abf0cc41298251145115761e985e10e961eb442682af199e15740398039007e01e455c855e8e9701d4039807700f2213ca6587491642157e03980790aba152403b88e10de228446cc855f0d72285a2afc039007a00fc2af9165204a45b425889ee8abf07a4518855f145d17de10787e68abb27dc2ae85e1805e28922aec55d0be628022b5c6b90d622d822afc4291a6d15764f785e125790fd639e87670f250dce1988015002e01e4a5b82678eda2034434861f08ba5442034c73315ad00be133802f03e601a450b402f93be2374017855f07ea15ac1338d99049e1ccc0f483730ab915ae54482e114550fd62af89e500e600bc1988077060e099c01d803d07ea452c85d83290656468c8d483f7078e2b7c8d543f5805e099c6cc8073066201dc183803d1d9501a62af826711c200bc46e833100ea01cc01c803d00ee204c1ca8069060e15ac1e383f516a228dc53f82e106fa46748a18279205d0fd601788dd0fa20fd42fb82e12d0e28aa2fbc07700ea204c1ca8039007a2a2451e81e906fa453413a901e87eb01cc017833100ee0c1c46e92f313a225b403a8813072a0f843f9948d151228f41be83f480d305bc46e83e104ce01a43a583d32dfa54e416f82590bee523459f45f7805e28422afc2671b6629e42af856b805e237403483e102de2ab451697a1167d157e133855f142d0f2e01e803f2df61a3439296aa84ef12cc8d6402f80d2287c01783cb11ba01a401d8039066e0dcc13b8273207a403c1e3856b03d20ca459f903907be0fdc820456b91ba1d846588a6e84ef0f2c0178373066e23741278039007a409c13b89e50abb00f48ae83c711c223743b08a0713d215741ef830d10c212ac3f187f11379157646e89e92f46285a1b9c039007a455a017c02f06e60ed413394ed066e156e03a8077099312b41ca84a8895b00ec01e8325064e42b2254c03b007a455419590c286e7099c19b82af80ea01cc03b80791641099e0348a1e805f23741e5824f0ef201a42548267005e0dcc5ac8ac1055e2d92255c30d28410abe0348b6f0fe62a443b08af907c20c2cb59402f80d2099c2548a9113ba23741e5824f007600e4017803d03d23e7c472892b24564f8423a82af229642b48138403080e455488b814d046a14a2157c03d22b9099e25483cb007600f401f88e104ce53b44288fb722ba43148eb87cd055e07a453a84291b390abe41e8a7f16aa2bf419483230fe615ac2b2941284cf23743b083cb049e12a44708069078e099c53f8b3f07be52a4186891528424ac43f987fb055e2d542ad8b4c84cf20f446e87610796093c25483c7007200f401f873304ce12b44f281e915ae409c255916684cf0cc400a8011079609a441e88dd0ec2093c254873d078e099c42189e50e6600e401e803f03d22b5c8a58f570922542c26444ad91ba093c3b08a7115363e7c1ef886111c512a619b88dd0796093c3b0806914f22eac55a43f58fa200f46ab91430ce620621e5c039007a0f2c4ca84ad14821fcc0348aa10cc20f2c1fa8337145620f425489cf146228cc2a796fe87eb00e401e83f4895b0f2c0348039007a53b41fac99514850f2e03483cb14861d041fa833316dd0fd60348039007a0fd44c58ab487eb1fcc1da88dd00d2))) (q (ReplayFast.packedGroup 6 0x1d1e3f1922c8e6b1cd42f88aa68e6b2bd42fd8b428de715b4082814328a11bbe320912a8dd7074c42d4353837e0d4a355cd950b7d1a660a98a448d1f1b54768467980224982339c0112b5917862c08c908aff11bc03c456b806234122afc0dd1ac1157645089330186003422344e1883211a421744c982c24d62256c163090e177c2eb882b104a20b4ae8833928c21554af244a9ac9e02cc149809a879701fc03e86ee86e71fdc3aa84450d6a0d6634a83479302137a198c0110eee204422d86ab1b722a4c10b92f10aae04f42d5432381c656c218fc47108f247e2157c1630fd90a9617493d105a64aa4b1342a38e5a093c170827c852f15fc34c428186160df43b64267804a00a40bf40d381ea510a05fc473085502f604e817e80f300d49f84077829204e203ac26101a6029a01fc7e30d5a1abc417880917b900f600880872662091c418403b8e761b6cb1f402f8b2601440148460802b15b42b390aa8027014457284ed022e13a40d74011807e27dc008881f142d00460178a2500220e2c51d87bd00761de40098671037e0cc403a801500ee01e49dd88310dd6599c1b988690b16175a01dc33113c201dc1988015002208640df838b14761ef4418803b15c2284201dc03d002200ec1c5834d076a00fc3568a0b00e7263c65c891c807f02f44f4403987de4c22009c0bd0026004455281bf0d1e3ff42704013802200bc198807500e600ec01c8015007a00fc03b8079050202fc9c49339079e004c10c834d132a0b7c1ed837707165a645a894d30eae13245a640bf93be099c14084e100220eec1528a3b061202fc3ab82e1052e0a8c4cd4297802228ec3de838b037e0a5c3bf40bf89c20eec14083db123a5efc99289c9109602fc57e42a589c20eec1408331002a01dc10c82a313360a941ed891d264a272442587cf017e2d52152c011037e00bc03a807300ee01e43bc875705c21dfc1e586ad26722d54a69879c854748c448e4281802206fc198803d007e296ca2f868d27121c1c392873b1452157c27083bb0662298418786ad005e29ac03b80790502271c4df897724a20e7c1ec92232d2e29643778cb32e8e2942140c4e10662502452a426789c2004401e803f0e4a517c59340bf807a00fc00881bf0d1a1ab4a2f873b09c21e7c3e7883718ba24543659321131e2d8205eca790021004e00883cf2df9004615185e1055e12b4198803b007a004c05e930905020a94133801114ce293c52f8729017e298c3fa90df068e45d2152c03d007e1a34b46868a80230a0400a80770662178405e930904360c7c00842818bc202f49848281002a00fc03b80790dd61bbc15296970e0e543a18fd1f5055a466a133c5e1017a4c2400982a305021e7413380bf16c61abc5aa40bf817a02fc2f04267958a1abc5614011817a004403983310952035c843801500ee0cc42f080bd2612086c00880730952035c157803b007a41c48359055054e0cac19490772106100c83e40bd87de1782009c013050202f42ae8b510bc21ab4440856b18ba0a8c56380bf807200fcb4b80178e0e57f2009c331050229842f080bd0d5a22045b0820f100612b45b6855d16a21cbc41d80150022004c254801715c60abc1ec83e9155a094c43f93da817b0a042568b6d0aba2d4433080150022004c254801715c60cc453085e100ee01e418f863304ce117c3758b6106b2317405e89c1163d02f63fa82af0fb620ec151801100e60cc425480d7007600e401e89b3088a4c8482390d3211a45a44db8323017e02f4194881d1322154444b43598bc20d6418fc281095201cc03c8547063d15761518281158e178403b8079126a255c98483e910990c7e01f803905460a042638ac6854b00f401f807700f219e43a386ef0d150a8e25489f100e601e414084a90946150c1988039007a01dc1518a610a1e0a941838d8714510a961988281054629842878755095a299c39a849300e601e425484a30a8617841578015007a01dc18f86030ce60a944e3893d12ee137c3be84410d5a157479e821b14be1a4c89f4673807e47fa152c7350fb6212c25a82a48abb0cc401e803f0d5a19ccb8f431f86620a041518a610a1e01cc03c84a90946150c2f0801710d2117c18f8d3324290c7e198801100e612a406b909085470a8c14084ad063e2db2151c2a309c312b450f42a38a1e1cac0398079050212a42518543055e00ec01e803f10761f6c151884b054a12d48b1832b21990a9601d8039007a403419590228547143c3958763092601cc03c82810952128c2a185e100220cc406b801500ee271c4df893d12ee1e043be86ad054a138476d84412f2e3cf4151821b20dd0a96287872b0662005403b82a505525e5c10c8f6a895312a42f0455b87b659fa254c3ef0ee653a49ec8807095224a446e44c990065ad2254c281095a2db41988a67055e0fbc31793c128ba2dbc57c8b650faa3aaa1acc8072eb9099e1988015002e01e41334333a95207a492889bc8503132425683330e821cfc383803f0d0e12a41ac802f066201d4039801500ee01e410c8ae107ae456c5358b77148e4ce4567828116d113260178a250952132403b8075072a0fa4b0a971111ba156c03c80750bb62c1ca758aee8ab701e403a85db00ee0e54256803b007e42fc2fd8af8899313242548359076a12b418586f30faa156c2ae8b0c8de7) (q (ReplayFast.packedGroup 6 0x1b2c1b7c7ff06dd1b2e1e68d7324ce337a151cacf05461b2c1e68ad715b6348c6b94adb83e60c743b78adb10121f8c18683b72952494456f8d231bb12b5e3658acf15c60c3456b4ae3879a1b246b98d6f17ba499c66f82e1049e493c4aa8d6c95af1b2c56786c90fc60edca54925115ae377c6ed88070e5a4ccc9278dd295af1b2c15186c915ae348c6f14ad7959e1b2c1518d2315ae2b863578aba95af493c6ec46cb85462b3c36481f30d960c341db94a924a22b5c6e6872d15c24bb46e54ae1863a1f8c404876f26662b6c6e44ad7a95249441db830d063a1b240f987e315ae3714304875918aa20243b78adb1baa2b7e399933295b720245714ad7876e380a365c7ff0d924b4c6b783c70d924b4c6b78acf063a07cc56b42a3959e0a8c6d386cb0ffe349c6e046cb8d92373439687e3079a37446b58807061a0edca5492512666493c6e442a38d9214fc567831d0fc62b6c18683b704a252a448a925111ce2b7c6d6872d15c236c4933880719da4ccc17082a31b52078c96786cb16be36aa570c6c91c0636b256fcacf063a1b2429f8adb15be2b84575c6c917e92b865fd85130eaa499c5708b9c95c71b2cb294ae18e5a52a448a897725912b6e3648adb15be0f346b78d730a260fbc8f54adf8ebe183c4324adb83e635941e38ad787ce080a569cc9724ce31b2567c1f3170127661868abb29521ab448a8913106a297447d837713b12b360ae81a88c5b2c943164acb805200ac18d4ac9810a02042eb49d78ebe2192316c9d70c5a39aa563c30b1a352b161858d1c95870f6c63b4ac18bde32ba55fc7db07725e0a51ec7e1166d14ee0e181c714c5073e18981fe839b073c0e6853b14c61744328879a8a77073c0e68a3d14c614eca824abd8d5e4f821e6d24714fe0f349cc8d4f1a6217cc6a24ab9863205ec1d643cd878e498c1e64a0186fa1fe440d43cda5660f32474c219047608f441843cd879a4e644748cbb273232bc41f8661198a0f1ca798cc10d7232942a78a0091d34e644748e7114fe37642f98e2e91d30f1c9cc8ab911d2215472087491bc923a655c83c729e64e6447488551c7a1d242f98de291d31ae49f08973107e1ccc33083c729e64e64429885507ca1d2455e854f11d12af641f8dbb19fa5a3c9d24ab9878e53cc9cc8e7d2d1639fa55ac083271d2ac61868b5a955f13a4318441f8912107c21d4aad96d60f741f08cc88e0709543814aab869e0c4c10c4aa7820a3782552c09b2bb9254e32181530689129e3958977094e264a2e1c1490b86254c03b49398cc6111449c46f987721be2551c7531d1a2a86b5089d2953f2f6c1dd8c50953b04340ba4a9b8cd21f943e54a9794865c1254ac1632b692a4e086857902712a46206823f069d2a3640486cb0fca20c2545c47f09da5862544d03f04f2457a543c3d1178d2a165c98bc929522f823acc759166129fe1e3927c94fb5ca444e4a7b8e7a1e5a297c52f20ad29e604d80b494eb12342a44a73838e070c0434a7185c25b72471c2a30696238a537c807106528fe07d8542943b4044826857b209127d62428542839307140e48086936726cc96f926492f725ec4fa8a1c93ff03e418347e787c21f9a4fac9f50bea27fa4f6c3e726fd25ee0188035006e27b45388b5314de2b24a53927d0d7e2a2c1da83c7147e48ac557873312f609449604a6f93da29ba538c7e9257a2b24537cb050be62ce24f6c9ed13fe17cc4fa49edac2627b2535c10d02e5042e0858563024d299e10f8221010a00ac22f493b900211143ad8611092e154449d84de802300446df4a63802235a2530c01119291e6e008879a94bf0044b714a5b8022334252cc0112945295600891ee94a30044a614a4f8022479a526c0112d99292e0088aaa948f00446414a4580225872521c01126612906008957a814b00440524a3d8022540a51dc011249528e6008913a8aaf00442ab4a3780224bba51ac0111ed128ce0088e60946300445664a2f80222c724bec01112f928b60089328945700449964a2980224bc2512c01125c1287e008928a942f00449474a1180224a02016c0110059021e008808684ef284425a8276942340cc25790308fcf083c3f34a0b84ea09c48004a07a07a09cc8ae4a01a7ae23a44d747e78fce4b7ca6d49f78022122c99349f185fe453a22bc76508ad1e76023879c93df20fc58549e981c62dd21d1c7fd074518b6319862c84d706f413549e5907e5e6a4f0d73718cd15fe023857e895b387c25643318c560cc23f7c0410fdd277e1288a9493bb0f6c56d4125828604924cfc1071bc1266e2348e8e80eb128403a402f890200ba439c2bf10e5265606e95449323203c70845558aaa351a4c5c75319ed260606d96a492f306fc9c6434f837e0d3a1aac1bf06a90d460df83508f5f1ebc3d887b30f5a0ce24aec7f512b9255e39f8ccc92ab1d447e9494181ee58a249ac0e32b1d24ae5ab928c92531f7c72a4909837e31ca478c83f2e6123a63ea94ac91cb1f549ef48dd8fa2525244bc48d28fd220601b957e90ff3774280484d837e526a40ec011091e091c58e47edaae618fcb8d4125820a04923cfc28b2c5d1e760758e4a8eff12c4191477d828604142c0855d2a5d080e101927d073b2f5c1ce8bd28407474c931951304064584b588271235658bc42b4773877a2f3237cc87d24620c34a4486f9073d) (ReplayFast.packedGroup 6 0x35b43578c8693b31b2c10146af8d5e24a2365d23b07ee1f8c42787072d2e493c1bb83d1078e0ed40f985870cde2b145da466f87ba0c3c6298b9715022f32101c7e3105e202491d83f7109e1c1cb4b924f06ee18a41e883c7076a1b240f982030cde2eec5c28bd313b2305a337c6cb17862f1c5e284290cdd1b2e3658ac596fe2f6c1858a8188522bf2365c7e1122227643658b9092232e346298c4b184e09443318b268d9727642148b8f0cdf1abc8f242038fc6213c3a4924f24760f441e386c903e62edc5fa8bcf17e62fc45708b80807f00fc2fc8b56807f18cc91d83f70fc6213c383969707220f440f9924f040a1d241bb83c7076a1b2461082030cde1b2c6448ac51b02360c01f89288d972cd44888b548cdf350468e89111a79080e91d83d1040634aa151cbfb07ba2f3a00ad23b07ee1f8c42787072d2e0e441e881f3249e08143a4833f078e0a8c5af8b610cde07a400a86ca93bb48ec1fb87e3109e1c1cb4b85f90b0d238e91d83f70fc6213c38396970e92161c2fc8bfb07c22e72365cc2107ba359a337d23b07ee1f8c42787072d2e1d24927837707a20f1c1da82a316be2d8457e830d158d161e91d83c718420f745e9443d8fc6213c38787072476100c1fb8391249e1d2421e802b043a0b54202843f090a19740f9969706ee0f441e383b50d92161c56789dd0d962c6c5408b508b0f48ec20283930c52493c3f1884f0e9210f4014813f078e099c1fb81ad0c061c3c3838403072200ac10e82d5087e121432e969703e619bc56d8ad317ca238c2c34adb96b22c7a556d0ff06c247322c3d23b07a20f1c2c383dd1a35238e91d83d1078e2ab41da86c917ba2b6c57a81e90bde238a56dd23b078e1b2456d8d9b0d5e2d9a5acc3db16b12c7e91d83d1078e0f6c5b0858719e52b066128613186119be91d83c7076a1b240f9866f16d22b042f78b1f19160d6c6384b698cde48ec1e38b690bde2f5c91d83b50d9259a499289d52f1630da5b4c66f16c717bc61e4b51876a2d445b194a91576245461f8c4d18a625dca554b67a4760f441e383b50d9207cc6948c931b3633ac7138ada91c7363467188e31b2127767418d0913ba364a5b2c3b516a224a461f4b4790462d1a5b1d4bb17be2dfc7138bda96c334c468d83df19952d7e6b68dd907be33ba5acc3dd0bde341a569cad3192519be91d83d1078e0ed436481f30cdd2d5e91d83d104062eda52cd6a714b12cc659881a9019618c2365d23b07a20f1c6968dd10d9635aa0b5c1c302d52c7607980868cff047458e417f8cfe05fa5a9c68329652d461da8a87176a2f347018b7c8cdf080c63d866f1a352d361c9882328e52d1e21294af0a0239ba314cb4316a227045a68629101648ec1e883b50d9207cc3f18b5307ee493c5a38c2113333054251923d166a2d541ee8911922226625aace0317192cd66508d411c521ce41ee8b3496a727043148c2110163f743568b510c5248ec1e881f316a6327469d966107ba2aea5a9c6290d92306c4058fdd0d5a2d445a68999a956266490f897096a318a491d83c717a517665ec8bdf17ae52ac30492d70bb12d36b09862917d12d0e2e485bc966354240d981ad01e2021a541c021063519be5988d2e8c5348ec1e896130c5219bc54189c11a612a0e36496130c5248ec1e8866f1a5e0f1c68d8a8316770ed4701466f8bf22cea314cb3b0bf2202c9278b47168619bc5418b3b0c66584c3648bf103d22d3431486cb17f52d36319853f17ce144c8b74b47a4760f440f9820529660e447ee4b439676584c3648d508cdf2cecb09923b078e19ba59fd24f17b52cee405923b0fc62cec2e48833080a158259dd61317de17cc6184b39809a08f40434b3781aa4cfa541d24f1672202c91d83c703e61f8c5bf8841061a2cec95e8a830b922e04356883307ee0cfc4c88b9707ba1ffc59b4b3b83e62e2c2f68b88967348ec1e881f30fc64af463d85f318fd2cde5c6923d0cc21f742148d5d218e478cb7b8972966b07a4a548333122a4c943f88a5d13aa4f2c9698c1a9663380c6984b2b8e025ddc21f4b278a9a357a591c8091fb92c863c092d725a52c7e3a9876118e90cce18683b706652c769b7817e8a5b066c0c184108a4f14b4293808696372e045c28af98be62e22544d0c923a2457c5448af8962b184c30a8bfe93b30edc4ec4b0da8b64852585c5190a1a3022583cc4317de143c6014b05871652741a682af27712c0e1f094ba960330f41ee8bd695fb1db4728922a95f30cac5be4af7971a0edc5e14af587c2339a579c07f010a0c1a577ccf922ae46da575d10922221dec88a4a0b9416419c139900495c7035402c4adb879a368256bd125203a56ac8314ad387c231aa561c3dd15852b3e5678d9707b63432567c3dd07c233922c3c5870d970f741014587a4760f1c5e742a387b207cc151931d190d0a8e0f983dd07b62b4a101c2a3139e080c0f9923129522e02101c30b03e6080c9598c8684070a8c1018aeb13a629749598bdd157a493c6b642038546274448189d314ba1b243f18809249e080c6b78dd5079a0f1c9f0922d0d5a1c1c7ee86a506ee081c1b742038e5a202415189d3063a07cc3f185871ada0f341e38753245a080c38383e519de0b8412793a68b0f202415189d11206274c9588a5d243e1f8c56f93e1076a1ab49168fdd0e0e0ddc35282070b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f9413b8be10ff223a45ef89eb0d5a0cd424785d917c60f444af8bd90e4a2524bd9495f8b9628dcb3d45d9960217d45e94335862224dc4748bdf04ee2f8496a8be50ea61fe44f583d90f6a17645f187290f9e0cd44718bd88e4b4b5433b8be4866b1ab43e487bd03961884a6885a50cb60cd409d80a519b117663568bdf17c21d4c3fc83d12586328c9168bcf17b61c943e894d1039617624a4c9d112da3d645e9465f827605aa13bc311126e00545f1838b13d61ef43da88312772123c13b865e91d324dc18883d90f7a342c5f283e1297623a45ec833711c62f8a49bc7bd126e462c49b87bd2eba0f64435870727aa25241ed8ba892930f6c5d8493787ba25241e8893692930f744a4895e926f319c49b8c490622238a4a4c3dd126e312491d831111c6319a49bc3dd07b2072c49b894912bf319440f8c2092930e2c207493787ba0f44488cc672e6e3082474cd35066a52f2471c5f1160122662e88276904717244af47a781f21bfa311c6232b210e7e1dd82510e6e2cf41cf474b944a4a4237ac16501fe19ca36bc25116251abe928921f061e0f744a4469b8ea61a6a352c737169d1a6e12883bb175519fe9da92f280230124008467d890a515a337c46b2b3118a60ec81fc8b87043423b86532faa170a2c3c4192b3d152e11a8033029a512229cc4d72baa229422441f78d06586ca91406b897e03ec242815f053e593c0358087004a07dc584443d81f61214adb439182a63562199c4712e2e146a18dc93711310a36080878f091a150a0f9c1d70d360134244868324b20a345129580819b04149db403f82ce175a00ec0811901005600a83ef0e96005621e831b019a0054314923b078e0ed40f9801d007e0ccc1c88333249e10f40f9923b078e18a400a80cd0636007401f830d1082153429c87fd17162e34b9f8b5b13a114e6199831b03e648ec1e38629002a033421e801d167600fa199d24f03e648ec1e38629002a033418d843d003a00fc3f087e3172e30bc629872d0a9a14e462d880910663f749a683330bae1ab41ec816713be0b7c20945398cc20c3442088012dd62af21c8ce03170d00fe5f28b7f17aa2f6441e854d0ffa5cfc4e989cf14ba0e445ed8a8d17ba198cb7f401d863648ec1e3801d0fc64af401f8bce803b1f8c95e831b03e6007457c8b80803b10f418688410fc64af418d87e10c52493c00e8bfb185e314c214854d0cc248aca728972803b493c12880cd0e5a10f442087e3257a0c6c3148753003a309c5f5866103d24f2c4b992e3092a308a00ec7fd063615340668753249e094421e87e1002a18a491d83d1078e0ed40f987e32cd20f746af9325162219844ea8c05003a282443388090c0620cc7ee81cb0cb21b64520443d819a18a491d83d1078e0ed40f98bcd0ea62ed45be8bbd0ffa59a41ee932513aa219c3098bbe87234f8455e86ad16462f7218dc0cd184248ec0f98b85078e2cec5e942778ba628dc66c40cda4760f1c3648bdf24761b240668a86823b19846af40cd8d9218a461486c918c220140f986c924760ed43148015078e0f4469280cd0a9a1f841ee87a7139e047462a86630eb2357c30982511955047640287e10a9a0f7437a8809151a2e441ee87e306663132066c7e3194238f4b34932524a227540668e3110122a3456f8e28819b0f7470787590c26386a05bc777166d00fe2f98bd6802b48ec1fb83770c520f441e383b503e61f8c427924f0e0e1c943a49697002a152c3dd803f0546161c3378be5176a2f545bf8bdb107a1f840f4830b0ffa198444889bc807f48ec1e881f3249e1f8c4278749002a2adc3dd83f70e0e5a5c3928629078e0ed401f80b718a62f6c5e18c27061e28f205bc539016e2f3a01fcbbb170a2f4c1998c16803b2f6c5e187e11221005691d83f70fc6213c383969707220f440f9924f040a1d24384839306ee18a41e383b50d92210c00a8825105a1f2c00e803f0d4a2d5c2fc8c2113322f4a00ed23b03e61f8c4278749078e0f444218709002a20943e58acb0722493c41683f70e0e1c94387840508060e4c1bb8629076a1b242e880cd04060b54352867d003a1abc5f880b7976e0ccc5c0401d8f9610f4ba4811d027e0c6c00e80b7002219fc0d440b7816e09da08ec7cb087a02dcba4801b28e204740d4801104ef09dc58d82e10d97306c2f98c368d4b48ec3f1884f0e920f1c1fb87072d2e1b2c151443d80462a0a066c7070d4a1a8c0ef8a1f08ba23a4066805886f72b0c569403f8612175c24086a3007d080e0ef821c807f54fc1bd4015a4760fdc3f1884f0e0e5a5c3a48709249e1014201839307220ddc31483d1078e1b240f9884304061ab45a388230f960c24565843d002a00fc1bdcb65171500fe3f1884f0e9200fa00ac6c90c520e441c9923b07ee100c20287e3109e493c10188430e12208c3e583c707a22b2c21e8b4d0e0e5a5c38789d9002a238c16a81df06f50056364923b078e0f44314839107260fdc20184050fc6213c38396970406208c4218709169a493c3e58acb087a276436b972b0cf22a044ee80149503032402c49d990861f8c42787090f961c3c3838acf05aa077c10e831b0dae0474598958a887b208c383865d091a4d14b9586730a4e03d422e805926b5080e91d83f70fc6213c38396970e920f1c4178809087a080c4ec82a28d5f346c5ee8d6f158e) (ReplayFast.packedGroup 6 0x300e6248c030c2a30c254ed207196646ba495c08f15391c2e89e94530e1624aa66ad1a3223a0544570903520f246dc88e863919a931ce6508c72949319145244cf7891e20842ed4cf5865245ca679d215289e46da644d1eb23920d8487d449ba49e121c24d974891c3320c4708c888d8b11e4362467ba92e19ea677c6f10dce01f411e84cf01ad286e50d8a26962b33bc58a8c010c2e308a677cc2f187a18446074ced9c1633b430a86131bed33b66ff86171c9933ae96992d713450b56383870f05a9339e39495fe958354740d5439d873a312455b8c2e873b2b0455b839c99cb30e461e83e719bf05bc5eb4313a8720884189834e8def521c3c04205839e08120eec02303ba1bda66bd24926fa0eba668c38b0829333e1f78412999b2ff460685f51801331607080ed20f1030684b80c120a12e0e07180ac81cb039407391b28bab33145c192db0baa2fcc1f7862303965d7c0ae8fec96470fbcac8466f89aa19ba570cae116452b5e8968ad72265332e0a58145213933260a58151218533165c1972c9987122c2634c05881e09145f84b9d980a2e72660c6290e4532f6522835496632cf45988a529977037407190089953103cb4f84129707189c6544b6d863e294c5c18b6c9973447c8728363223132ce3bd91fe8937131c3a4924f0996126c21d4caf83aa3042655c1dd043132a62ea8ca7802a25ba589cb132371301660290b5064a429a570c0e915c132965c485f117290a6e3a6829a994305140a890f0962745e434991b0935726ac5894c9786d60d8c8df4c95a1ea43b41af90f0991f143c6ad403d81f200f2644d03520a21dec8254c8795d2485a641d0bb21be1dec86a4c818e123c1c4c14c7f84624c4263dd0bb0ada46ba147c28f2dcd145628a91b898ef122c2a44c75a62605d2639d04b01824242638c01514d12a36546927098db49fc88e492b898e519424c84871256106c27e4097812e02d2635c4c7004a12749c14c558c8a5cea625d27104060d4a614c7090e3213120e7c1cf06a12526a898ab91291073e0e7834c984f29141a84c05973a0cac193914297070c7c5c18a52852302141484bf380fe01ec2ed42918102176a142c29105092fc60b4839497b30214a2c4bb1848e2c725d5cc6317c20ee45e44b4d850e0a4c3914b379aa638146a9850f1b912ca63ea89a516512ba63bc8ae896172cdc5a64b078ef22c1c585851317cd2ba6a938ae8975312042314ba3ab3a06c25cdc7270fa22e6c9a14b9f8ea638225ced145233a0ca485b4b8b804e08825c3ccc30772323a49ec93d18892e0e23a846f23ed2dde0ae959c96eb1ca4a6f8b7089873a6c2618e9296e31f6c4ad4b6f8476080a5b6d20908d247f25a6cb4d2132051c8504b6b806600d4018900a96d305a4120839496cf120495d4b65811e21125b0c0eb2e750c7e07581b911962334445879d063d2d1601b80eb16c126ae07489aa8eeb51743ba933e96272c4c4d54b3782962cda589c0ed1625030604592a1018223241708b4496c311c45294b5f895e37225acc04d0472021a5abd5a9281e404a5aac199221126664cc85a696a31c3c12e825527852c9e5938c44969f022cab94b3181d62cc25a6c14d0296050c8714b1d80922c723bfd109206a1dfc8d74b47809a021a59ecb3d242e11bc9054b3d88f211ac9084a299452494a591cb2320ba036c80b4b3b96762cf407380e11ffd2cf680c80db20bd2cee07180eb01ba401a59bc151028a426a59ac04901de021a598c0dd212126ae88d89ab20e92c9e35a97849647038c06e9002963f19148d940a184c2028416b4b1381be417a588c04f08fa021a57ec10d2a552be6010813e95eb191490b4aef840649c41aa4adb809a2b6a570c0df01ca3ffa56fc15b2b392b4e0748ad295b7291401681d706a9211642280c295a7037c8314acf808e3922565c08f02e92b1e07d8548958b17c461e4ac38e7e59da55ec8ed05ea016255bc60d0c0a30f2548c14b254650ba543c99727ea50ea541c4810b2605742ee4a81806e4d52520ca411fcd29761c38a90949b2bbc1bd4a418c6e3fe2452c4d72baa22944cd4a3d81ce21e44458db7112a56a428680ac867706fc19d87ca944b0a2cb7a4a09a54e4462503c1d7254d27aea2280b48d831b045f149dd82ba29824ecc2352e7126f6530848f26cd26660cc85a092e70afc4afc239043125269d4802c927b317428c85131b5d24de1f3951291d30c341db89df2f5224a23bec46b09aa1df2470c56d096a2fa2435c86b096612bc822486ba3fe12d482547c7a0f2135c8d84743845a08c48a5472591c217668ab8a0689bf05bc6304441980e263c5cf439d8c12308a198c31106622f8c3da8335a57a0e72198c31104d909de33f8bdc814f0c441ec8937014e52ec1f08be504ee2f8c5eb87bd2eba17c45ec42778f7a1ed41e88fc310d5029e49b831117a624dc18887b511d22f7c13b8be10ff2029c5ea936d07a24b0c5e98ca3179e16c45bd8bda814f24dc18880a717c64b542ec40a7866a0c4449b88e917be09dc5f092d517ca1d4c3da83d1014e2f649618bd32cf6328c5e782df2df22f6a053c311126e23a45ef92d517ca1d4c3fc89eb06260c543e387bd0f861c94bd989d3129224f435c86b517b62f743a1877126ce0cc4526844117a2033c130809b0146144c053849109bd0cd6188893725aa)) (q (ReplayFast.packedGroup 6 0x13be06e8105064e56f2272cd450c6213c427784e509a2180c4b794f3002a210c42986a31a6e19f442b94f3002a498c3218e670d7e337cbd68d411a61214e2848ce48d4725bc421926329e618c46a284e509de067c00a965709e22abc2688d370d4619f66a39061203634cc4b184a30cfa448a351d4f3002a498c3218e6724721afc66f921b10a631bc3d686a29a6f040469b4d4b846a51226a2cd451619351ebd685b98b7216d46084d3581f634d4b274d4592de142467284109a8334acbd78c6e99cb53cc93183e707b2005467284df0bda5eb46618e39182d34f605383509a77037419397889a6f12a45a68d35a6fa511253cc78d05fe29e2699d01b28564182698caf717b534be5f18bcb076e2e52351c6ad0d4534b604183949a572f945cb83b7179931be6378bde9a530f745bf4d278e521cb45ca477398ce1dcc5cb4d25978e317c1dc8bde908b03744224d2384be0f949954d1d8fce2f72211c48508fe108a24dc73709350b5e10b82d69a3708ec6554d1787762382689c3bb077a2ed259bcbe3166e318a40cc7f3291620622f5cfef0c863cfa2a2c7530a8a17aa558c66110820c34b75922a871f2104558438d871e0e32685ca63105d1bbe68586ee9a1b076411f93c284af095c0164d0784662232586cd752262190489646ef961a1bbc8974cf999f2341a685c6350c7218dc8944d099142503a5b2c0dd16c929e607d8a789a0f44cc321921899f318d431c913099bf477466ac6432241330e5938c6489bf137c62e4c9daa9a29a226fc4df17bd321e5db85ef177d2e8666f8c38971b0d5c7329270966f05bc6334b279842207c5f249eb81f627aa538d0f922021a4c87649dfa41e4874349919893571dacbe5493da0b20aa4876490f82c6121c2ef4301891e122c3cc42f7890e330a178c2f105ee021a17dc2fb0602021a297c52f0e1a243a1c6c38d010d23de5e98ba10d4a2e1224dc72f17190a163af873904a252a49ee93250f424ab2029c053050a19a43358779080623dc574957c850b126c4b7828500a60b7c3bc840707a600541e883c7249e29c49f2893d0c561f8a49ecc45037a2c9c7108d7f1a76277c64e449b92de33e42c6849b00a61de41e980152316335224dc96f19f2162c2c78603050a014c3bc840707f20f4c00a924f19aa5c247c78d050ef2493cb8485ad0936321c3bc893d13565ebc59b4d05ad3e559c0d44cf992de0a140298407002a1f8c38d4c8dabce50a44c049ab991a26ac2898db099eb0d848614cd595e600742ef47e38fc644b431c92148fc718dc3229132893b1f8c2ef42858ef2014c245869f28ae101c1fc849d12de00542ef80810c56210c24c8101036213cc06a8285060d1276245815d0939323628c89aa99073d2c15382ab20e531de8778c7386c246aa29cc46b0a7131b66078c0b02de2f425bcc41908d2112a5a5c63f03712cb645988c71bf12bd6ab3960103652bae4cb855d11712b860a281b695af04343f58138953b04349db4a93a49e25ba351c6a315d1126e24d84c694e34f8c373823d25d522be06e81b88fdb03ac3f640e788d6039a189d39b062514be3b4852e8aab054c54944c98e5a29c2089c113099107de12181f6893f127c2aa40578c56015a1acc75b06b115ae071856a81cf039c45741ed8faa07b24d5ce070a1e3742385d01504e644121d2d04f04e645ca060c3a50825014e029833f00a610140298169194e59742ef953108ce122c6418c6d0066052c38d8645163e2bd490580e90466030224ecca70bbd0f560d084128183011c988405392de014c42185bb01820f54157880b1c2903064e085bb1086014c00a8e150182059c2ef83d30916121c9be927727ee5b9424e87490e45030600a924f00a61de4060959b0e92213c3d687b30e16395c7f0862b0932131424386a129f91c2e245945509da177c315974481831de492780152e120304570870b1c6a2bac6418c6d13563394548871d8bda1c6a385c62b15ae06aa281c0150bbd0f560b193fb07aa2de2029c05314d21c2c1e893fa80a7140c38584c7090e014c4b747138e261c7428340539086058c2ef880b055e387c02948e1972605bc5bf470b92de140c3bc924f0936131c00a970911c22a72281c7790a06104c07f8c770916059c2ef96132bf1140e596862b0ef2140c06581a118ee1c2c4b7450381822cb41fd862b0ef206ac56b850312dd2cb63bc8cf91c692bee31584ff0b2606ca39ac73515f62d2c2fa8b2c960f03fc2a34ae18352163c0d740c18182060c0cd84128e171c2c3a484ed109e297e3d6975a8f07437467a91cc818327046538e150182580435f896e8183329c70a87830c5603040b385df00e2021452f40c1994e1e0c0608ad78c5604ec2c996d10bbd03063c1862b194e25bcaba8b0b15c213443bc924f2e124f9466a8ae9018244d23c1c779194e25bc92797092aea38d424d84c70f06061c4708c03160e47ea3c1ccfd0f0509ae622826b1b8d1e0e57087791c6a126c26395750ae21e0c6468ad7160e31ca3c1c19f0825140e40588431fba493c78396130e0e1c24386870f0a06141c3c1845b1cf533f60cb8412991b46dc8779035217644740668c8d13d133ee8d590ef06c2468a67cc53f2c2625ba533c69d14cd32ce2c6859503610e9e42383a68007000c9db4c03980632cc6078609180132ce303860f1879) (q (ReplayFast.packedGroup 6 0x21ea0f3c1cb14a1055604289bc80cf1cdc36b401b8ace254a005ce251b8e002c28084251852194429a873480173cfc00d806700161ec44b794cb15e1002e2808425041630a40aa848b0946019c00d800b02c6177a005c00b003614049cf85df03ce057477c8f170ada59cc3798ff316923f62105c0670b7629a20f3c01b23850556033801b0cd619a40aa85eb1a2905560aa806700363cec213871a82ab019c00d8501084a19a4335866d0dce079c2518c290a662b0c58c92bf0ae6117c2f58155099a31140de8e231bd63f6c20c8881088a002c1a28f3683cf0cfc033c5bb03ce019c5078501084a1c64384866b0cda130c98a8dcd0c961ee400d85010f8a082c2b68efb02c65934a9985aa83cf079c38887090f2214042128c290987006c261957c83cf006c03387110cd21c2433589cb03cd130e00d86690cd6130c559887f2ef51cd62808c410417006c39a40678cae197403386210e8e54cc507801b0cd219ac3738af1041632fc0ea4747941e1d1a4f3c1010916290a266c4cd1eb608c47ae47bf97ba2e3c1dd8c588e8f006c28084251e6a1cd6559957c83cf1e5c373401b80362f040f3401b8f621ee4419874700da006c0f38405071654544f3812f0e691d1e3a381e7190219443df87091bc132068c881e70e8e03fc640848b0cf132060f381650e8e03fc33990b09883159c7f747bf83ce1efc5e0c1671b221d1c328848b0bad1efe66381e68e6b3ee477d832b1ead079e3848f0712de079c3a387110c964c0c3848f070cd619b46c8974b0e691d1e28084251852320239ac66b130638dc6578521162a3c3466641e783ce4642266c229044e3dfa0f3cddf0a02109438c870903ce133419fc5eb1bf1079e38481e7067e1d1c3df80fb02c2377c3dc87b1105e1cd433947bf9bbe378a213c6431fd5082e6088ab3197d079e2f58de51bbe140401b86690cd6305461f8a0518821efc213800b0716358c52995151782082c0f38f429bf314043349779182937de310951c82ab05547098f369beb159c58b4de59de638aa3dfc501084a1efa6f1c501084a1c247838c2914d137863a3896e82ab05540a98f309bbf1c2478387b90e2219a433587b1105e1974419848d16324d145d289829b8f16ec4c14d15988a06f468a4273a082458413991aa8f171e143c54c95992a0d846e34ddd8ae218c26edc14702a243926afc1bf1abd37662ce951c9bab0c1438b870f14561b743c884852f25374e07f9282992f463c64b90f48c83477432091da9ba3020c042839480ab1ed402a81da9b9f01f4040930c9b9b4a4c22f4949929205f40164dcb8fe652e440d4d918b92329a595cb2b1b2134b61158ace8de3092469686f09b9308b411a91749b8f0dac8c04d939352284441a4a5fa47236ac6c98a5e9a8b32ec6a2901c82ff05fc0d64dc5914a46ca6e0c5212b350ac63b082b09b7f013c0e381c3142229cc23f87989b7b320c8d59179055a41e26ddc80b2c22169a6dcc5c91da5127624e884e914b46c483c91af114a442224ecdab060212726dac70f1b9d36c60e58ca69b5f1a749014829847620a2552c0fb154928b6a3284cb145a0eca0eed35d287207722d2c5a30b4a204422f4dadad76097c16987a504051156a848949075e1154b164dab8f5a1ecc2d24da989b2503a001c043118e232c45980031115369e07a8da69a67008c93b43cb9a661a741e54da789da151a6d0c5cf0b9a021a6cec0f5035136660eb81dc9b2f08ec94f4d958c8e170a2a3c47f0a8d364e9cf8a60998352cc1218745198136360b485d69b0f11fcb0f4d398ed639e268fcd39103e347a333c6671365360e1f3931c94031f5450047e5a342452419490b88e4f46648e6836321fd1b863f286e1086919ee393867a8a8b15442a24461805611826c0c7550d6a5cba6bfc5350e7e132a6bec2ed0ed62e923d2c77105b110c612787a5086109fe39682e1049e09fa69fc81f1bfd2e6e35c8b9a9657207c73f48e984a60f7ca1242d78d7223a212ec25d05ad130e2618e9695c7247499289d525e51b6610a86d92db5270e57189c295535b84595415b82b651ca34ac7510d6a1a5c5548694993715346be42998ed60f5c3a0825519364f44acd8d3f053135f6420830d0fc250526bdc7f32ed535de0438a2b0d1d2d061f78b4096534a4c2314b238c4e072c2ea8656934f0c34594466583f635da317c62f1645154e3328553134d35d623c889a9ae71dbcb6d4d6f8f7a20ca44dc0e1113535b635c93e099b74774879857923bd0e063ed838086b311141ac4ae38d5a336a14bc75d041e2454489926d26420a5cb8149ab81aa2b8c4d54d6b888a36f233fc6ad0cfd35a61f597949acf0f9c5d34d65900a0c3c4d34d618ed60bb4b5b4d5f8f7a51ca6aec215099d35664128412803303e4145801897472e8c0d741e184c60c5c0f04d57974e0e526a9c58123b11c5638687150f2135460df83511a9f1ef44184d4780b24c12577c23b15de0e526a2ccbb01b6418a6a0c2ff1c8934ce241955b16711b7e12081fc8dbb1b7c36e80869a6307647394cf9890a5b62672c08d011e4022173c08f05cd2c2629187692b4a2c2266fd1a721020aa48c34aaf820e57ccb8c4a798f0e29e242bc92b29ee503a272c4e50f621c24916896e89cb1394429c96f1087005438d46a39b86503a33ec56d21b1139667c84e51619) (ReplayFast.packedGroup 6 0x50ec4028c9a8e730e64535445f81160104071803108be294a399c2ab0d651c76839836320b11c2610791988ddb13a4b0746e7847232fa2a1c65d0cae1234278854284fb1cdc65b968104f91b66207841507b23bf234bc04b1ee516e698c88a30c064d5a2d8c5d5277507e60fc803a8ae7202c6c888328a3321244b744898f9e1fccbb443f5a57a14d45d287e912ae5b943cc87652b8a122401286ed00fa49da1e6d4031eb10cd600a8335078e0f3453f92cd248e0fd460e8c1117d2305c6098aa329e6306a1faca7f002a0fd424acbf7086317cc61c43f594fe0fd45f585f318450fd61fa8a7f19a50fd62d887d306fa0f3498e83d907ca52ec3b08dca866b0fd4090833487eb00541f687f7072e330c40086f307ea137c19b84570dd22f24218924f189d10c62a68841072e0fb400a8ad10862274447094db05fe327c636445787da0e5c00a816f198510c61868841072e2d6c2b98913085252a43d8857516050fd600a839707da330c1fa86f2823b047462743f58ea60e5c00a83ed0fee05bc61c87090dd217cc43387b1139e529c93e923107a62a121f6c03907da10c400a8cc087db10c400a83ed07ea52ec8c587ad27d62e4c40f8b8487eb0fb4218830f07ea00541ed845718ba2e4c1e993eb1b66498c3e68bc915d2313c4c793b112ea25fc192927a88af083c3ae8803103e115c34b897f130e48c444189071681115e1fa8c1a87db200c331843110820fd400a825107da52ec3ae820f07b6146422b87390b7223ac36c8705092a30da36cc883120e4c945a045b987b6094462e82e110c225541da9263189d14661fa8015294e146462e8bc905c20edc4304519903e306c5dd83b72759115e1078bf517ee1a5c477972287db10c412888032732005496a845707da304c40092d50aa24dec218884107ea005428c94a71836307438d85b90db22eea28cc43110820fd400a8bf517ee2fbc2ea85b50d6a486c36c86e719462eda1f6d2d5086209441f68c2307ea10c461b83f510824b6c96a871d1862128c30180150baa146449c862f181614fc2da92128e3b4b6c30192d507ea34046118c37127230021f6c73925b6180c96a83ed04a20c3c42083f5002a17bc38e87930e6615449bd8c248f271d6c3a88c090c46310a399c4950cc6223c60388e50fa23a149278bc28e3b31746158c45127234046054457a5b6180c8c587ad25aa0fb442083f52732005440f880118ba4af45fb89391816188c38e8c3888630fd49cc801502422f845ee8bdf27d62dfc3968bd308621c6c4ae85130c5e2f42218d39917ba00545f08bd30fa60fd45ef812127d62dfc39686b50ea24af45eb8bcf107e153c24a8431297634049728bc1100110c6107843087eb331c19b873d273200545c78cc1101a4c248c583d92976094c22b87e90d7e1ccc67786ad07ea0fe442a4733989e2f245c98a85076e2aec39981e9122a1ab4473923f07e9115e00a8cc7171e330498483d9101a462c19b873d0ece4fac428845707f21e4c3568cef17922e4c55d8c4e99df33bc40f8c1699df207c5dd8abb17092e3e66383370e7a1d9c9cc801502422f845da8bdd27d62144185837d101a4c245bf83b52316115c1fc8bdb171e1e4a663c0150ece331c911871a998f4e6466381212995331e00a97ad103e0c3c19b8bbb06fa53cc35f924f076a2e1460b86b11251330662b881f1831263633086b9131932fea1c8aaa96930e2c5a44c83990646aa624d309034a21a25b1cb63189132de39b884a8a8b125c2a247f78dae30bc3fb8c648e6b1d4c65b45cf837e202c1c593b91062173c531425784b6095a25ec7351a5d12de25e84b70e4532b607084d70ab932060a48105132e15a4aa94c418f32570420a4c29ae4a306a5d9cb0317660f6c5f24c078cc64e125ead51d06a12f065ef8bd317c22f749a98bd0919f14ac46747b18f622f3a5c7c6ad12512d3604e925e900330ac608881f17a90d66400835896930bfc8b84b31985e303c2fb8c5a96530ff420183aa8183030420a478b87861042005c00b0f152a960058aa49633002c6af4b09801633020adc00b02b50cee005833a94f3002c53c4b05801634da578c00b16992b0e0058d3493d7002c4f543a780160e9a559c00b28e51d2e005874a8143002c05041f3801607ca558c00b160912ee00584ba8953002c25442af80160aba54bc00b1959294600592fe8147002c0514a3d80165a4a4ebc00b2c71027e005809e9397002cb0b49418016250204dc00b0135139e00584e68577002c15d49bd8016562219cc00b0671269e005950a92f3002c9e74953801651f24a4c00b28f523a60059444822b002c08a487f80164a6a391c00b0e451f2e00587ca90f70e1c1c48a4a8fbf3084379c6f318391aa635686a88f8b1cfca7c444b8832112a3dcc16f18711ec60b78bf68eb31c3c38b879086e7125c1b94747878625e2384c70918711cd66898b7f07722df238cc9d70eb2301a388d51312911c263098c2a8de705bc5e946e987ba2f8236cc6630d6a269a36bc7f32f4d1aae3a9875f181119b63da8d6e8cd736e465345458c261512334c76111d117ae3748b288b772c243cc45738fbe2ac219fc085067d0556041815484bb1dc412e45338ee21b62280c4b719f113361418d3089870014598445f808228f2213d65519dd0d160a986aa867f01bc54b420b88ce)))) (q (q (ReplayFast.packedGroup 6 0x592423f877109ea566c4bc9566816b447432b8659013a02d203cc1ef2371000688e833f223a05148d986590c0618cc0b68793000240d42f385e505a201e483c42d181d632444028571021a051452488c9124a231c45f8db70b5a3e247c295d5011e157ca0791b10b0605cc3b1825309a212049b0845d129e252c18791af082e264c4d284af08e219d42164079a23a05148d98a49119a03ac32c8043026a01240778697034e46ac67d836b22f208ec50b8a3317e246e42088079067a452a000d11d028a02d48d98a491192258446388bf0c6644240758793206a233432c8043125600040bb9079072e01240778697111a088c519959b0c4e069c25191ab0c020f7459540b5a212043488e864b236e178c05a903513d2023463a40b58c9604d47c580b50a420b2e0d681ab1fc20b2c16888e8816b4474884864b236e0fdc07d848b028a18cc2bf852b09e602d401280892b46230c8d844f38c664474884848b0c9646dc2bf852b0bc60fdc07d814509e61c640dc85e1118e46c445f804f14c24d8423181771462058c63d88691bde05bc6764719a23a0374acd907889e7192c884911d026a13cc0d6457f8bc628fc268857f0bc2215c8d884ed20f115fe086814501ba41e443191b10b02230c006809089e7192c8db86330a561d043478ba9236217842c080dd09e62fac83c81ef1c890fde3198571153a22cc729438d8c860e3481a84bf013a442408b91b108da15ec3298beb0bfe17ccba8924f1c9d0e36190833f813a4422190c1530c86038c0dc88c9021646bc45488c71166502c85d8df721de043464895610ae246c408bc4e926c1042e23985672b2502761a5809d022e18e48db8199033a43bc83c80dd021648dc85d81052b79042e08b8b1f0c7246dc085848b0c660d2c0b48f8b037e067c8d580a710fe175a08bc10b013a214c08b81990c9643bc8d981451492232445481252aea42ea08bc34b0afe06d41a5809d0216214c32c91b7071a0fdc8778117032e2b7c0ca94312356538c1909689179a0cfc58143f7813a390c092438d8296042c245834b02d202741fb8adf21de251c0928581115246c4464804f037203641b4838d05210fde0df8f8b0ae2251c87781970b1216548d580a70f95042e1a591b5021643bc1fb91b70af232042bfd6f321750fde08590ef236a190c0a9809d069606d40cf819d20f203740dc88c91152049485d95790821042e8da8643036a1c6204ec34b036a0c7491b90bb013a46d4321856903762324454943b0e8643ba04ec10b01ba41e40cd8195013a43ba085c10b0ae20d2c18e92372176052c01981b7118e2334459899721de164c8d88d910642088c1248acf23710c865f8834a82170d2c0b4831d246e42ec0a5803306ee3e247c28adf21de02741ec83f723520cb4190832b229609041b481b7118e232446688b3115250ec0858c7b090e265c40289012b82176c41291b9040e08ac52b8acf23610da607580dd2366004483c409d869605a418e923721760ddc0da91ab082202741da8997100a0dac1b4943322f208ec1ca882b0afe03640758a1f091646ca2bfd1b92176052c7c48f85036e232446688a92876042c3f08c7b0f56121c47f832f03c615fcaf2841b23611d0e60a81990cad1c660cc835d8cae214a04ed0bb029622d445988a9118e50ec5248c7b23660d748db843f13d241e481a809d053d0d760ce947920f10d2e87391a3032e43bc1a5831d07d60d8c8bc943922960ca484a90ba8697439c8d1815102da06d406084150336067c66783eb20f246dca5d843f1192232c454890b06ba065c8778125069642ea1aecbb527fa2f321a5c3b5079e0f441a48743070a0d744098b3706960e864708b968697093c3e78737196e0e844df834b17c91b2623a91b88d2f11dc2358471236a46c48d784f90b164d822a1c0dd0a7b068c83c44f381d603748d9907909e60b447f044c59f1603ec25f8a96896b33146d4443f8c7222ba0f7c4a3048e07bc8d784b50a7907be2518085098a07bc338843e8a7b566c81a44c5848e09248d182432296020403e806f010a235c46c88ad087e1b74262853d21760ca4aae812522120654877453d81021d3c21b44c5848e09248d181510486452c01a823d22f20114111807d036a46d42a18a75236611dc0758888883f068c8db41ef848e09248d18243229608f48bc81d3044602040f7831d065245fc85d42fb845208ac8e742f18ede4bac3919297195502be3b58a4b05e21e5a038c78f0cb900f629e8b7280771b2400cc9830a6a006437286e30076172441186210d2e072201dcf630076006437186e50db61ab429a87c52c261edc17d85d31042209c416806d00e228c40e4803d015e2e9458a876b29765b9420f89490612310426d83b507b20f9c1eb8331106e2454992932113aa1c6459842fb8a6a01b403881c90cb901c650689f3144e26cc4fe406d8e7e12643b4891901362bc4a8b403b80321b6c4ab401f98ce30b460687e718b1006601d81cd299a14d438a8d7f0e7e1314038801f003258fc21d401980da01bc03880188077533429a87151afe1cfc262865d0ba6174417d806f003e5b7c00c803a85f7533429a865d0ba6174417d87151afe1cfc26280f9146208fcb1f843b004a545a3c9c4b32a35018603081b88ebb023c08288c7119236dc45988bf115255144cb8173024a) (q (ReplayFast.packedGroup 6 0x6c04b82d1162646cc075914b006a45e402280011f162c7c529814502a6052c87791b52176043c25687af0a2a5b9434686a71d050b468d980eb04920844120914b006a01f40428081143e45e4022822300023e2c58f8a53028a054c0a590ef236a42ec08784ad0f5e46bc28a868d16bd025e8d18447223a006c8d980eb0492018c1088241229600d403e80850102287c8bc80450446025c44688cd1491025e0a28153029643bc8da95952175006e8d1824900c60844223911d0482452c01a807d010a020450f9179008a088c000831b235e145404b8a7728aa128c260877929321a3c3b58fe120f20374168960f0bd6105c2b8842d003624948da88870b26051487742d1a37246c458984190d86592c2164097a34609041248063063614548d78211088e44748dc807d010a020450f91790002134404b854909460b448d8841926be55a2168d1a30492018c18d8241010a01f40008447223a025c2a484c10d16145494191b70c7230fa04bc4d10482092428a91af0422452c01a807d010a020450f9179008a46e411180010ef224643b48aff012e0b449f9910920f2503c44f89231262222cab486c7028a054c8d8881321de2a0c8da431b800210f45478769098908468dc800108f211d423791b3235e46c421e8a8f083616ea031d1a3088e4474120914b006a01f40428081143e45e40228249237240d41088063063646dc0d2819f034e43bc8849079087611e423d847508de46cc8da91af2362162c08b443b81c6088c03e8085000221e4ac1856b1b6e46cc25195a909a2150218dd1a3088e44741208085049246e4000831b08ea11bc8d791b1083610ec96786392bdd0c6e11191a3049201f40428081143e45e40228241229600d4223911d206a038c108931100c744740008f8b00c605140a9814b21de46d485d81a5032e068408784ad236e4424a8e805120f246bc2b891b11626140c26e831b08990846223911d206a038c120914b006a01f40428081143e45e40e98045049246e411180011f1646ac10890790a3e43bc0d18195236e442429e91b50abe150c0a590bb095a46bc28a8503112a2354aaa831d2305157e23c847508de46cc8d791b109da106c2c995a28a87038c8bc8045262114f60a9847b0c7a294a28fc07d010a020450f917906d646aa281d035011a038cac2421181c645e402291b901160ab4ab8889f11be08441b58691162643bc01791b509e3054c6a14447802643bc03e80850102287c8bc836b24e90e462f18aae8643004c8778081010a03fc0a7cb3906c645e2009c1592a66004c8d98001030206340c49079236e42ec8848107029e0c8428195f8864342ec8848107011e46d4a0595f10641053e85d84670916121423f91b5235e59f48d8814f083213742bb8447125e22a40934321a21246dc025c5e302e9004ea9990bb002610148d1814d07f646ac0c091090066056402581c7031a06248db800520f2331426c940f113e27648dc8321047a0d7c8bc4321810e4914508848f114a46c42bb91b48027062ca9990bb030244248d4810723560e640c4818d20f233148db808f09b229f4a0740018002004c8da815303964472000c013000243bc7c581cb223a05440a591a32176043c0bb80130396447400090ef029642ec0878141027d05de2ca85890671027604e911c80270e4488e833f0722447400090ef064246d431984f10c9646dc2f1801309e641e40d091ab0a3e14f40dc88c7117e25940bb83dd0c35147e3198391223a0c848da84f10c9646dc00984f320f2178c28f85710b9218646f489671a7e23040bb453da23a038c6e0903489e7037435188ae8027134419091b509e2192c8db85e309160e4400090ef02ba012c7c58f891f0a13cc0d080f52356004c28f85950b92162409e841306ee19cc50f83391626591c8bc90bb1cea1fe470c83670fa6206c2b194108a3f00048778321236a0e44278864b236e004c0d091ab01ea122c0ae804b027e008492f937b10e2104c3398a1f1626596c5738e5c8027068400944f389a20c848da84f10c9646dc00090ef20f2137457291b089e30e4488e8321236a00048778633236619640758a490b1e231c46488cd1b6e24944a284f109a206940d191ab20f21f1caa295a326c20a84156802b082e46bc8bc84af0fde11c42168daf0a3e1af48dc44f1872244748d98a49118e36dc0758659000243bca07853c87230c848da800121de194432691b3236e0e442c991b109aa06040c4818b15f644242f18c0087230c848da864d236e19448d9800121de060488485e3072242ec083818920f2331404784d907ef33fc061439180025474877438dad7652ea190c1cb000243bc2d68657064237dc85d433d891a2ce2190c5ad000243bc31985690642447432b85432a96041c5aa4321867a46dc00090ef03024424a0581070bc6229c45f818906410cf6000818d21dd0c86565907885a3038c06e903527e641e2000c1cb000107be042822308ba105c540410ba7da57a205ac4bf2b7d000688e80b50002192c08591b5235e18841c6400180021972085c037016a44740a280430c66192c8da856708e607bc83c80dd2b4206e41c88a5321762324465857b0446042c6eb91b1206a2c5c027847f01f64a641bf91a283df02d432591b5223a18cc7c5819d09e244241908653206a15c42bd8fe12362) (ReplayFast.packedGroup 6 0x1a742304049801a46dc0c39109032241e4047801321de04340c991ab009246d403b88b91142013c8d98cc52baa55c4aa280c3236245e415084d114ce00348db81872212004c877810d009246d403b88b91142064483c804f236633140c991ab011e55c48bc9545054246e4031d5572872452a027c01321de00348db81872212043402491b500ee22e4499819120f2023c0218003009e119c246848508fe46bc8d880370832112c00786911626074410e404f801a46dc07f81932356064483c8003038629cc5a3917905a60ab44f14049802643bc00691b7030e064c8d581910006059c0a7804901fe02ca024c00d236e061c0c8814f000601240278a72809300348db81912366331400990ef030e064c8d5907900023e2c8d88dc500c611ac57590bb06c212b48d1400d802643bc001801b236a059c0699109001a41e402480f10022298404391b32362121c2c091af2bda248c4b48096801b006c8da8167002643bc001800101ca16048d88a6101fe0032072c0bb01a6006c8da80e5029f122c24384811b8903960018a7301a6004c30180bb036643bc884810d009e46c426e80e511720f541ff91a281cb228449995a92baa266c81a91b3063646ba069c0d32cda42ea069c18320f2034c8d98cc5003646d400990ef00061df48d8804f090229ca069c1852356006c8da8167002643bc00180ff091602ce5a3836b22f1024626e899a80df15e431d85c28037000431a8852801b46cc31b8852800700340019109030a004c059400d8006442400d837706964472001c00110a6000c88e801321de043400d8147001a3e2c0378571027222d44548091236e18d48da859101660fec8d4899f055e42ea059cc7700350246009842d003501be001911d0026006c1bb806f236a18d420f91b680df0004564400380de000c006807d010a000404884c10132190c31c91b5236e13a4941858b0d1e118a04cc00110a502460008b1f10a501e604a84b91b4e28f4069406f8006128c00d903500de44740a88179064501be0378079003501be81a808d0062000c251800d0036088c002907901b601bc88e801321de051c048888b112a02b2048c01321de020403e8085012246cc23c814f237102460008091235e2a4c350409186421b22037d079000a40d400184a3001a006c111808100fa021400081512856546c2b584d10a2246cc2a3873f0d1e4a1c23191af11ea11d42398c03237246d444b91b68007003400d807d010a00040379079013244740a880030a82134427491b70c7213ca001d11d01ba0544111807d010a46cc04880b300061344a078db7118e2922059d11d08be40d2001d1b3223a054404780010166009422e8571000643bc2cd8593236e46d437795731bce16fa001c0dd02a2000cb37409980de41e4002816d001a006c111807d010a00047c5801321de051c08680e5206a4fdc0598025013208448d98cc5059611742b881391172576cadc91ae8597006c00990ef06ee0d8c67d917903260fec6c2929484232b1c53b84eb152d039600d801321de051c03e8001001a088c042803101b603948d9854109a256e4ad491af113e0c84364888a81cb036c05480310036004c8778147001a088c04888791b6e2d5c1b084d9059646aa048c00108e246bc380924f14d101be00d806f223a01e6009821080df00340008a8b2366566c81a801b0446020403e806f012218fc8db81a300f10246acd815100022a2c81a80e5006246cca8d81b9140a12c44658a5313b246bc28b91b90e021b746214079a1de1a5cac1400d803601f404280011f1646c40068091221201e488e801321de04341ea88b9114210ec81a841b032241e4aea91b3158e29dc3b48a96883746c40068091221201e488e8013087640d4acd841a8877006c8d88079223a0244884801321de051c21d91b7011a230a21dc01b00f24474009842d86ee107e0c98cfa87ab004c877814706c204e48d585810597064c8db4079859640d407180310122006c0a89109001a46c4111808100fa01bc042800100f241e416891b30a821524268940f12c6227c8d7944923721b74a584079859640d40489109011a006c0a891b100f243bc4618361236e069c8d54079859640d407180310122006c0a891092362011c11181a3236e18e4988951b08de01e2165c00d05950b465248dc32ba90b2e03e82cb0d7e02e2165c00114d1024600d8377012210b404e40918026006c1bb819721ce4472006d1b100360ddc0068013012233f488440918026447400d815109460ddc1118091059618e43218b1f236e55dc8da42cb80264474a8d81b9206a231c4668db7128a0b2c8d7831b23665754ac3841f20f10b2e023803708d2294a048c013223a03741ea9078801b128c8d8801b1f1643bc0a382d1223a0274884810d087646dc31c85811186546c2f0800d206a03ac04891b309a20b2a21dc01b06ee128c8778147223a0274884843b20f2069c209443ba1de088c00080dd08762a74a0d8a21192222d42688b1f0bda32d44408323235e10f481a443ba1de00042b8857b159246d2168c01b06ee0b44884842d830a33ea168d1b105a243bc00d841b032631ca20dd079011e006c8778147118646da168c01b04230ddc0c78cfa812f577c031d1b10f8e13540c891b68037088c040807d010a468c50f82410492111c88e80630422))) (q (ReplayFast.packedGroup 6 0x5e604e867882ef43f4872864721f5053e15783508247202c6c893b8822b1d4c37b4113a43233a490740e5a312034e1b191bc817b144c90b40bb8c2215442c140b3af661fcc1e6409d813a288c00a83ed01660f9c50d40b3813a288c05983ed002a286a059c09d263a288a04eca030bea27ea04cc7f3175a1a1202bc09d01661bec0ae93e52cba20443b7972b27ca123c975823d01661bec0ae80870da2209c04c96a70a4a004491e94810e26127c25089531292026c016831700ad02ce9f280b31b225972059c5890f661dbc05984fd278a1c3405d40b39be21ecc9f280b329fe1e2405dc84f14d102ce3e087b327ca4bac3b7970b156a12643a285070e460b24178409da7ca123c975823d10221dbcb9585cb0a4e296204dc1bf148a1f2a04cc45b26d5025e0df825b04ae045461340758d2a4b1c4ce80d500ea3a94126979e80eb198c3a886b50d2a25fc9639225133a12441a0406f8fc25cf2031c8a12a89018623f9454809b026c03a4049821e05dc09f401b86865462007d3091751003645988c72541000e45e88b312b2231c03085be8003003488e833f001e41e403191b3001a4474001903501c6013465a8049236a006c87781450002043419184a3151646c43f5956080c7000c0268cb5009246d400d90ef001e41e4006911d0002018c884877f1b2a01bc2b8857b236e55248d84063809246d423b800d223a191c001903501c6006c877800f20f200040ce91b70af20d12001c049236a003488e80032366191c04c4003801e41e40018571009246d400d90ef0af246dc2bd91b12a9246bc026892500022a2cae784a3082e159c05f4003800622f44ac8049236a003488e801b21de05140008063221236548d9831b235e11cc32185be8007003c83c80ef009246d400d90ef001a4474001809d00ee265c54e91ab19f60dac08190bb221245e499d92212b1a1c0cab3404d809246d400d90ef001e41e4006911d116a025c077804d016601dc4cb8a9d020642ec88488db246e488405e83c92acd02ce45a809d2356006c877836b22f2025c4648049236a003488e8145001e41e40008f8b0af215ec8db91b109f23f8416482cf016646cc0758647037102ce4748a8a809b22d4026809d809246d400d90ef001e41e4006911d0336069c8848555236d025e464800d223a40d4071800d223a006c57090ee80930264006911d163e026400d800f20f2000c008816919f6003c83c800d223a069c31c91b6802732d4009401b801e41e4006911d0006068c8db80492176055c00d8369002246cc31f809701de2cd45308467090e123c8d891af09aa106425783330a3620e428a894302a2249c8d183430415025e0079079034646dc0ca9109001a012485d801b223a055c0018011236618fc81a84b3064632d471f401ba36a003c83c81a3003646da024c00f20f2068c8db800d223a0004091804901d6038c8d990350636025c8da967d0c7a305204bc00d223a000c0ae8368809301240068ded223901260079079032a442446488a90092003c83c800d223a068c8db80030002057400891b30c7e214a031c00d0139003e006911d067e0034031816d017606ac0078001012e02cc26883ef0c6102ce006911d00c643bc0a28b64812f003403190ef223a051406e857115ad018e00781a5236e003488e80012c45003e007816d017600347c581af035201346ec810f2f8a165c19c404d801a104a007c00d223a037485d800f008322a4009c8c91bd9003e85d800d223a052c5b2800d223a42ec06e8ded09a242ec006911d285e05b400790ef0176004c1ec81af00821f1c8d995770093502c8da40418002166c318936118922ea4b3e4013811e42ec08388c7117e05d400790ef235606942f191b6801f42ec083800d223a052c019816d0026023c06e804101763e1409a81a907b2012446388c9119a36dc45988bf1152030c54e81730ec620143ae830f001e094c4cf8904809342ec006911d01ba37b2007c57109a20824106888d001e119c221841708ba46c2009c00d223a26546db88c7002643bc0a294788027003488e89951b6e231c7c58013009206948db804d2346044c03191b502a618f44574063821e1ebca5a96350f9501366db88c7001a44740a8843e8093004c006911d132a36dc463816d01ba02ec0d78049234605440db4049821e003488e97c50b1e1a648da4013801a44744ca8db7118e03746f690ba801b00348db8191032641e48d5801322f20b4c15694ba802701242b8801321de00348db8187221204340c9819120f2010c001804d00c602cc01581d104ba075c05b914b08ca00d48d8857b236a025c53940b3809a000c53980630542012400990ef001a46dc0c39109032241e40c980430006119c05991b50af646c423f848308fa46cc8dc91af198a00dcaa2889f2c66590c8d1822f1b2e452c5a882d8816700348db81910006061c88490790916121c24091b3235e46c420c95c90a71025e047848b090e46cc8d795d508324c5a031c063236a059c026800d236e064483c81872212000c10f8691038e29cc530848b090e46c48d991af083214e2031c00d236e061c884819120f2023c00990ef032646ac03188c506c2468c20287392351018e0248571002643bc2bd91b1009e46e400691b70322000c04b847f236633140314097809a29ca027c4831b5e) (q (ReplayFast.packedGroup 6 0x192c8ed847908d647848ec858b2b81147e0b485d70bbe162c41691d908de478228dc64d007d0a9e11d9189010a082c000807d07fe05e48e982a729760b541698a1303060644ab3930125b61c941d04315862a0d3a28bc38726e20d3a234c41908d210aa0fbc4a303ed145665a8988842308fc1084511897e566a287c48b0ca200fa282c8091022176a27ed5610a0a13f2281c5d71016177a27ec57b16f113e60758b4a883708e4108429b8472107a0ecc48707aa58245a982430056076420d829b2a4512662d693be88b317d4610443193822c8a186c62710a50b5e14284a313050a161f68069802a01a42188c1c80d301a427e84f9061a498c74292390d7e360c090828515ee0b5a186c06924c613f442484990bf21d546108c171542343a142c84109261d543959707131a09445c24069876a005427e84930eaa13e41f683c707a60f44142924f00d20b5c5bf8bb508b22f6a16bc4930eaa1cac186866905ae52ea186c841172e2f3462982510cc25c046b642d787d6072c0b78b97179a0b5c629406997c22e4c5e48c4f10820944186888500d223f416f82e10eda52ec1bb8cd8850b210c1e883d3078e0fb41da84fd1806128c5b185ef190e2e245eb8b01050913f66ad8c0d09fa204c2818c6d1ab6360c60645039ab60fb460644f9991e143c60684f909fb005460544f98a1e303427c88591026360c63644f98a1e0fb460744999086311a24ac0eb18a9072641888330486174c0e4825b08290fd62f88c38873f17c45c4436786ce30941fa8b23185d0d9e1b3839e87eb0fd46574489add22c5222cc7d50d7207a433d436787da0d9a213cab90959025ea4e871f012d0fd600a8c2b1b0624fa1cfcc2d0be2308a1b3cc2f127e0054615434b9b36493c6d2434185da0954bc8433192220ace6c18c2113c20054661414f87ca4c72057c9190bde35c204ccce11732338a041d533055e45fc09885a701064d22033cdb50922387201ec067007a02bc04c89e10c3e4be204cc0af0132283c0a780990b96171c3f980670fa602bc2d6834b0d5a205c4d7921f130615d497994ba81330acc2e480af029e1fcc03387d3007a211c2e585c70b5a30dc04c83311036205c1bb86b5186a2044157874714022efa198cc01187630dc39487f3136e26c44d7932112ee21f490f895b2f661a144c183b51b020f6449b8ab9186a12b4408802508b22c0c1a082c904be4d9c21387a4813330ec39487f300ce1f4c2d6861d00ae30d435a8099102e4d444c189b7135e148424c932112ee487c2dc8ea50eee0a9ca5d42b3815e053c3f980670fa616b41598c5f0662187402b8c590d6a026440b935113620d9ca48433180ce053c3f987d3015e00f442385ad181a5d8c4e8896d1036205c1bb86b518b22044157874714022f2a159c5f500cd053e2e480af18c6019c2fa8c38815f360c01ec14f297e1724661803d09be1d4c3ff80af18da0acc2d68e85249e1afc4708331073e5ebc5cd861503d2347a1cfcbdb15ee32c2198cbe1166632c2159c5c9029e52fc0338b370bea5d3461c40af8c3a015a01ec14f0b96171c1048765174a00f4347873d130500f605794bb0b96171c104814f0eca2e9448b80670b92021c199803d14f60cc45fd8bcf17021a945fc40af8b96171c104814f0eca2e9448b80670b920acc057873d19861ec4198c5ff166d0ace3b286d5042a4eca0a7c2b3029e245c03385c90c42072c661974d0be653043d842b3829e172415985c90b96171c1048067187217d463186bf07e9053e03385c9029e31745f083311872153c1cf85f518c50e7e4208c570cc60fb4a5392bd18ca493c35f8bc90f9a1fec6278ae917260c344dc43318b92053c159c49500cd053e033814f103e2f7a0a7c067029e207c2d6812117c62f743fa92bd179e2dec59f414f80ce4c8c40f806780ce270461040678b9230743f985ad09f2140c60f87cf05662e141cf881710361ab41bb851118361d4c24486b509fa019c1da97c118322eec19888471022053a1cfc9b1135e48c443e921f22fa0e7c6bd8bbb2f6a2f4a288c5cb0b8e08242818511183d0ace2e48c1d0a06307c3e784f90fe6172c2e385ad04b60acc60d87411dae2ff43af92d113a225b440b86ad0a231e6429a956285671f3c3a982b30132372c60b86ad0d020df45dd45038b5a172460e84f90a060cdc6518c1b0566305a281c5c903961bcc1f383c7180a104227ec7d50fe61b3a27cc5c9183a1fcc2e585c70b5a1bcc58182c9250a4e8c6098bfd17765d8ca018a0080af116c02b40d781ae068c27e409d82ba107a04dc09d0135025e04e8096839302740e440af813a02ba275c09d0b9d131604e887a895b027438844a1813a279a24fc09d1ba9124604e86f488cb02745164461813a368222fc09d14e5113604e8d76889702746854447813a32f2221c09d145110fe04e874a8877027444c41cd813a0732216c09d0a75107e04e89f688370274ae543d5813a20721e6c09d0ce50f2604e8a6286d302744f8434b813a1e6a1a1c09d14b50d0604e8a5483cf02740f3433f813a293a199c09d14950c8e04e8a4286430274ab240a5813a029218dc09d14750bc604e8a38859702742ab42c9813a28da12dc09d1469095e04e8a32847b02745184211813a28ba105c09d12f9082604e8a2a835f027494c402d813a00b2043c09d010d) (ReplayFast.packedGroup 6 0x18cc0778c91037215c42bd88c9119623348ec8cb5124a375c32e811708fe475c23985671bea24d4aa3837f207a088c8de80fb035d046604d912123ba190c42940e580925bcc0cf840e8137058c02491211f7a046432591db0136475caba82af221a121c0778633000e43cc64885710bb6204c0a2804319ee20948f0897b03e6125204dc0491f7a039402481190c96476c2578471006e109489080ef0c66058c00390f3028a010c7de812d055e00a40138cf7008e47845b691d9107208cc11584d7013504664298fbd02c6448432291db09160312081cfbd01cb16341574049a242477c31c8048818b140c157404990a60d7400390f3224203bc02485712aea32448864049a24203bc1ae91df02c6001c87991211f7a04b4aba82af0052443402385e123b1011e24085052e9500d600390f32b8248bc07240078576054c00380c502064484a8e8b77218a398c88640078206448401a91df0c7203141218103224205648ee815d000e495c56485d713ba121c245848f23b2475c8ed91e1008e00dc5bb813f00924434013831f09e608cc115809ba10a46a44b99188800f05648ee8103224203bc0ca800709020574062810322423ef4a8e8b77027e2b9401790c5221a00a401081190236254c2828d732a422a6ca3a809b06ae3ce20cac103224203bc0ac91dd02ba031412191d9008e06548ed846b2a3a2ddc09f8049218a443401481b9107200cc27988c7119a128c5299085125a251421b82230a3a475c20c84b1089240f435b8b35091e47820cac103224203bc0ac91dd009205648ee80c5020644840dc88c7117e54745bb829a81df03ac07791da82b30314a8e814b8ad24312062c03523be040c89080c523ba18f40a5885281eb448425184bf170640f2062c103224200d48ef80490c720312074c0e30a4e40f2062c14b182a06f462285cd0486040c890815923b6065488684f3210a03d40d080c501d246a4191840e818b056406291da832b05648ed81032242065484280dd018905662b88593054e47620a5c10322420a4c862814b006a056432d859323b2476c3198571054f11ac1218103224200d48ef84f91072231c251892d2bc656bc8eb8417086d0a4e0ac80350206196c2ca828d9f7a0aba0acc103006a195c081912101de18cc062c15d0b2647642b880c50093057408191211f7a05440a591bd00924312077c0e901c603740ac91a9207a421429080ee818b090c0819121006a477c0dc88c7119a36dc4b286190bc644340cb819523a642142ae80c508de0aac8f080a52351090e0819121006a477c2689533218a052c1468633055a0a4c0ac82bb0b26476412184dd037242144638195054d0aee081828d006a195a156c4d1006a477c1568195210a136426e91db23b211fc2318c4916290ab6146863302064484a9990c5029613448868107052605640dc954b118e0a9e45f829ba18a4434083803523be15b42f191d702ea0224046829f20790a4e081828d09a200d48ef91db0cb61354149428d82a6214a121d533218a13440819121006a477c2c9829b23b2421426a819523b6443472d81599f7a03a407180dd235240f4842959b1fc212e426082ba82a7040c89080350c72477a081c181221a00d48ef85e30206477431a81530396062c8e994e31cd60f741f08d8b1d42340a0a9c181221a040c8ee803523be0624842808f2a3a443486281072816178caf941038396040c2458a4701fe05640c5828d23a646f42068b5906be4622081c181221a040c2c991d90ae200d48ef91db08d613540c49085195a25acaef410382b204fc0c0910d02a640f40468103006a477c0c4818b1572421406d8242853700d48ef84d109ba0a4e57291d88487214c1b3860b0c0a0fda0a9c0210302443401a91df0312062c55c91d30bc656ec5eb82a507b652ea01ac18d2242054c01a864323b900d60d18199221a4484842808f006a476415690c50296090c0d291d30e6646a425082d123b5090e01a91d903324434842815d05360a9a01ac15d02a618cc01a84810bad054e01a9121068a090c8ec8199221a054c0d190850672052c14943398372231c6db940f09a22b92121c339237a054c0cc910d055a4314890814b0066057402383452a4206e479c88c7119636dc2a5957723c2476c247824308d657540438c7f210a03cc8d4433982a6066488682ad218a44840a5803302ba00d41a281b9118e23346db95772b82476c8f095d50f3a34b41199085044646248d48b1d057e5912156c0352a390a6e0479121237a05445b286b30e66135c15691a923b60a6c8c44153806a54748ee912102a60d148628199221a06e446482ed9152502a0f9d1bd045a07cc8ae4035806a163c8ee859b23b244841a28643218a4774236912102a615c4aac4035821e165c2ce8fbd22420d1401a833905d900d67de803522ba0cec8c1434581ba068c84242ed82ae46f42c791dd0b36476423680472242054c2b88621068a31fc89b91a9014a4c4411a91e0854f06948e94293aa3a4312146c241054d03be9f98269012a03bc7de8a25050e0a4c8ae84e71fc20a3415082ed057e47844fa88632312475c8ec81d32c822344a3545279f7a03ac07480dd23b646a4842959b2ace1d3425c828709ce0aec7f041f3a37a3ef41148231046a46248d491e103e600a4a1e452581b60644842451f8a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c444695db08f2475c0ec91e0808300948ed91210c8a214a012c48b004a443400390f3001e43140a180412242214c074863923be011c8de83611126474c0d39085011e01242b685ed0bf2475c42b95b101ea134453b903c8093009488680412242003c0748a912189011e02091210916009400788530c72477c074910d218a05a425085df000220b48f08233008e03ec81e8a910c72477c00390f3001e43140a180430bf2147c2b540478466001c879800f218a04140a180330086287c043918904820dac8ae91d303a6069c842808f29c20aa444f94bb289221dc29991d9082e1bb2020c16709160094886800721e6003c86281430bbe01048e9818f032642148ef85e3144215c42874041891603fc0bc8007008243ca012c04900b6475c05a903d008e00942b8800721e6003c8628105028629a42518139116a32d4af3810280b700942b8800f218a001c879856d150d01260128571001e431400390f322422a1c024805b207a12fc02ec56d23ad016e00390f3001e43140828143165a04e2024ca69008f48ec012857124c6122c00790c5000e43cc2ef939f02d2251c79c831d040224dca314025804a122c00390f3033e474c6c6804186c246f201bc041024d00968ef850f224218e4429400f801e476c012910d006e122c0724037806e0124012910d10a6061c8ef863523b900de0e58048804b001c879810d0092003c8ed805d004a143c024800f23b603fc02e815f000e43cc8ee80772ac2336c8ec864f08fe59242748dd30a821cfc22640298ca22a52012c02523ba012400791db00ba143a012c8b51182001c8798149004a421401491d708e622f44ac8925021a003c8ed8567006e123423f91e123b215ec27e84e10d62170201bc8b51182001c8798149004a421401491d708e6159c02d80371172012400791db01fe057c0218087008e088c446405b801e476c024800721e618cc3278afd23bd011e49288c1001e476c0248fbd008e40f4ab3959b00f2128c23491d8808f001c879810d011a14940ba85e323bd00a600390f3021a003c8ed80490a2240f404681750bc606448ef4025800e43cc0868049001e476c07f815f011e00a402d80db01be40f48d480a5008e475c24284bf053e021c9fb8dcf004a1a0421c4047801e476c024815f014a478445a800721e6011c8c4806b23b211fc10580d280d71a4c27e40478092003c8ed80ff02be001c87980431f7a2d6411c847f23b2106427e88750d22074410d82c1056e23a42544029811e001c87981491172228445a810d0092003c8ed80ff02be010caa282a1005246a405291e12aae457411f8087090a11fc8eb91d9006e106427e8d2d10ea1a448c481d1043500a600390f302922284024800f23b603fc0af804329c2462419e91e108f608ccaab954710ba45748eb806b2079003e02e8117221a003c06c804901fa0004078908501ee40f4018802923ba11dc02384d100fe135c8ec845d005601f405f954529c20a8410c9188817f012400780f7207a017408b910d01b203f400080f1210a00c401491dd08ee011c26884d723b24d848eb8ce5113a32d4ad94047800e43cc086940f113e22dcb2195610466089c8ec91e1245e4622014c049001e03dc81e80f1210a00a48ef84d92ba500a6024800f00fe017428d400f805242140708117221a001c879800f23be178c26c8856801f011c0149085022e443400780e1000e215c879404780ba02fc024864d152a475c2578471005242140708117221a001c879815f001e226ca0785ed113e249c0c9858723a647641b08b67090205e48de400f809202fc3268029210a017426884d70c6247640c9800e805302fc024819123be045c88685e300ba01240af800721e63ef4a368e33055e304c0148e67008e354c0ea40bf8a12190402481cb10a50176024966d00ba475c06291dd08e6001c879910d017e477c08d856715f9046e06291dd017e046631a91de817f01748eb80c523ba11cc05f86330ace046205fd10d017e476408d800721e6043402e91d7018a477423985710092057c163864101fe11fc6e980870322064c3bc8303044642148e982e70001046e06291dd00ba159c8eb40bfa21a01748eb80c523ba159c02e91d70832001c879810d018a477423981490ae2012403b82c709fa22d445c88bd124a24cc4ac80bf085e266c2e084a30d62134428691e123b603fcbe1410383064212072c0490256057c00390f301fe021c1c38185237a0d848e940c580ba475c2b88049000e43ccb36910d01ca120424591d923b6040c8ef80c52bd903967de82af009259b4886805d23ae15c40af800721e616342c8850323be4764328841923b619bc062c4d5124625a4aef405d8ae2012400390f301ca59b4886810d018a18cc328864d23b6477c08d859123b21354aef896912d6248c45b89452bc204e420b805d086e128cac3411b851a0392062cfbd00920394243815f0189039600380e5009236ac91c95f8822f59b402440e581ca40f48ee85710092045c00390f3021a023403b88b9114201240af8191032642148e980db130255c41559189235203f411c8b47162212148ec956f23b5039602480e50266399c31095ee823315c4024800721e6194c08bc1872219039631986410c5610f204dc11723ad0126024800721e644840a2804301364774072910d0232) (ReplayFast.packedGroup 6 0x1b8c22595fb0f6a031423f800b097a26641d640c590160c14181846101060e4c22587b502f21b8c1fe840305fe13ac01d8015000e1d641d584bd226e214a041c303060a118441a83c92c0e584440584eb0f6e031431580830cbd031609d8ed2817f005401b40b5951a496204dd39d17b9023655691f2800f001cafc4079966e00d42be407794ba021a003c0071c66101c733406b873a47ca027c68700490126052841f1069011e64a8c96800f1004204804900d632540c08407000e34f4023804f260249245818d830ee5013e9ca818727dd011e2048407009234f40358007008e100403b930907da12f417482ff297634941ed8121176a2f74027832d064e083cb608baa80ef101c2008bb305ea0ba463784bd00ee48b4961870f054659ac142406b8092101c00384012d5e01ac1d5809b1766101c00384012d5e01ac1d5809b0812012469e82e9097a48e403bc12107ba0172035c409080e01240238d3d01fa070c5ac84672d5e08e400381cb08021ef43e481df0406257c348930905d205540358ab9095a0ebc20b844f0302061c4cc839d241e044c0b890fe80d71ed491c84bc8093101c00381c3008e03f42048401237e0c9c0358239009206040c390f523e6251c2bc858123e229848f4404980d601240238407000e102420091bf064e072c8878853020e267c4538db7117e01e487a8365128e15c404d808d036647cc15f860d00ed023600381912112023c0b9839b0119026e11c840908024c241f6926918960ba425e408d8c06081c16f863109a2031c15084e300ed01e62048401237e101c003899f114e36dc0e58853064e05340c6818923e642240478aaf0c0a181c3048367018e270415080778dce2f32035c047080e001c2048401237e0c9c0a68c97030206340c4910f23e6422404783908093011c2038007081210048df832701fa1d1ca898049192e06049248cd72cb25ac45be404988121d1c2038401157212b4a8981c3039603f411c96af12be0afc024821d16b20ebc1d582e92726113c0c081870f7a1f245df960308862a242d58b24809f201c53783d51061011e023804f08120d7c8614047808e42ca02eccc3002a29b2023c4012196101c2048d3d0092101c00380470302427c1cc840921861004b5783af069a42b41928bb480b704845ed95eb17bd013e20090ca809350e41749518808f1004865909d081233d2020d60319ad00de25e800a806b2cdc68b822480670b5c3d84025839e04b40138e730629002e005800701d24482003c00b01b23ef4003908501c2036c06f91db207a46a4012870710aa57e2012cac309520a1c474400f8f0e2a5c25c8b04800f00948ee800721e6003c8628105030644340c88cdb00ee0bb445a400b804a002c320800b004a477408c800721e6003c8628105028600cc01a8037224100d60058633008200cc02391d908fe00948ee800721e6003c86281050286010c7de80ff1ba6150439f84a3006a15c42d9936108ba592427a91d7082e1d940f78a8108561c8c043892102ca22c48de8129046208d418e8f39235247841418b08808f00948ee800721e615ec01ac033006901060208007004a4774879804923b215ec2689085001e43140238aea8093002c01291dd09d20462023c00b004a477400790c5000e011c8794041804a477400580410231011e2d985b7150d0106005802523ba064466a400b804a477400790c5001615a401ac00721e6003c54390c4801700948ee800721e6003c86281050286010c2b88cdb0af647640198127115a002ca9d95470136476a005c00721e6003c8628105028600cc09388b112b200948ee857b23b2336c2b88fbd00ca17144098035224201048de977d046208a424191a9231213d402783cb056e002a020c223008247841198409235101060b2800721e6003c86281050286124424191db03220c8402e40358066001c879800f2b424312019c02523ba003c0a54025800e43cc00790c5020a050c7dd8fb7004a18cc020912101de00ccaa581b9118e232445988a9132e04942b8854d0fc20c2c1bc94e7237a23e4ae0832f045e4782019c025008244840778633000e43cc00790c5020a050c01980430372294c46380351166476c4cb864b0ae2477c2c0962b23b2475cadc852126c100d60128041224203bc319800721e6003c862814308d611e48ec91e10372231c45989970ae200d2020c1cb004b001c879804123be01ac8868047004a476c00790c5020a050c02d912102ce049c54388a7115a15c42c08db723b212042ee8049237a0d841b191d32312063c20d84b5210901ae00790c5000e43cc01291db008e01048ef805b2242060c84280e10efa4764240818523a6059c0828143024e177c4568361009246f202dc10501d618fcaa540418082016a02ed085021640f202dc047004a476c00790c5221a016c89080eb1521016e023802523b6443400390f3001e43140828143024e229c6db88bf0322064c84291d3011e016c1ed8a6a80b70384aa24041830e0102023c00f218a011c243805c808f00948ed800721e6003c8628105028601040b3803f0bbe15c44098139117622e44868049237a011c1b191890836000411883848093001c879800f218a050c0198043041620b400091e101da11e46834047863a001c879800f218a050c0198043237a3ce4108800101da)) (q (ReplayFast.packedGroup 6 0x10140c581cb1d1615cc135818b031a47cc20281bf0ae6062c74583cf07a206046b381890396001c0e38c03166e13440008fcd221e422404780df0186227465a804d208217f4af3404d874202e4add806d09be0b84a5d80590eee0132008c01100ce36d403e406780ee0044077806702c604ca033c0ff01b201dc188834f01de00440df80670762066c01281338cba2c3438d40ff80ee05841fe9435275501de18881bf06a20d54594838900cf127c266401181fe01dc00883e701b21314272800707fe019c92e412b87120e1c04340ff86220fa4a7a87a901b2297481d87bb0e420e240438423084d01de03b807d87ce497203bc3e704ca098c1658721084e108c188807d025603fc03b412b87ce099413182cb0e42109c211807d0412104203ec3e707120362008c3e7084e00440b1874e80230f9c92e87172a264dfc2458311037e0d441aa8169094209040438333002207fc07f95a70bba32cc17840338066137a020c07d000e10141ff804110a21cf4033924d024b05bc090404190b2204c03e81650396001c099840524c60ffc0008377072a5a243788241024a137c09580410bb22e42092c03924c6214c00587f322fe049460b85ed186504ce202926307fe00049ea8db3066e529cae383a127ee137c39282e124b20b54a5d41258d72237419590de80fb072c0038853080a0ffc000800b024a01f41208387025204ac0209157194904ae1ff84051572090492d82db2c4e511c4a041298072092412088130d8212f41dc8add02423494a34956b0cee07b2092c81302ca0e540e5840500160ffc003885310b20ddc09286c1025201e43e7800b102621641528ad918fa14b40c88c6d0bfa1d7c30787b123e6444c40c874d07321ab44768bdb0d72137a094c813039605940038395024a1b043e7837729762c0c3b08dcb024f5f54379412587fe359c9d19379030652ec68d8dbc82330b5c5fd410ba1960cac8b040fd85a636f4a5d40f7a01e0ca481340a184c202844eb82d880ab03f412c80550216046407b958d2b7e0f9ca89937f01b2276c370817882330ebc1d883ff0cd9042e92d80fd01ee0964ac681190215046e56a8cf318b904660b283ff04824dfc1ca405581fa03dc12c805502160ffc9fc937f16d2563202ac25929ba03f407b8259023220b40bc83ff090e4fe402a958c82331ef43da8015194e17440e4969d0e9a260a08bcbed17f62f9c2a28bf48227361c283853e81fb03f4085c3e701b1040e574908b18b903f612c91ed052a076ca6e402582c60824247848705fe0c0c003943527f654cc0d481bf07f20ff4bc9802481eb22ac1df40f18ad239a2076cbe10776318a057c489073900e65dd8bbf0bea334c5e58073176a00e45e69613015d016e039805a80af116c02b963a80e701cc6c18bca815f05bc5e4409b8be2214a039cbbf0bea2eea02dc0391a322f3201cc0390c5e2ee201cc05b0baa00e4429830d29b100e604d94bb00b62ef43058073178e144c3aa8039178a02bc24b8bbe815f11141a385f68137016c5de860b00e62f1c289918b100e20345e48bc506e62efa039c073013652ec8c587ad177e17c4a658bca813701cc02d8bbd0c5e2ee430588050aca2f1422285f7130a254492a8bba80e71d9c911885280b7016c42983ed07062f2a02dc80f2eb900de2a680e480530f5c01b401980320e2c06c804f082a07340df8f63002a0a8421683e7038e064c0c78835106213ac1808809293a214c22f831303ea0d9c55b8cdf0e121efa00cc0150032214c0148f63002a2b146334029809e0e2c1e18073037e20c44048123076a00a4ad3876915c60d9c68e8bd08053013c1c5802908260f641e18073037e20d40918853106220243f8830101d20f3c1da8f630ef2005404d834900b603c457180ed015e363a02dc76109360a7447987d700b5026e15083532872026c53440ed97ba36242fb8d788137246423186310c5a007c24d829d13be2f72014c2a107160f0c02780730f3206fc41a8123106220243f8830101d25bc41e783b51ec600541fd845f03f203b404d824b06a6088401480232b76327204dc76105420ed4a1c835b013503b61508bb306ce2f946338c5318b62104129891d061e1f5c14b407382460f0c1da838b009e10b420983d91ec61ab4368842d00e60d9c07687610542247448a93252642275443294db0c1a11046a6885280e72f940398c5a81e31d844bf92c72462274448e82b510c903be02783c319a103b613b8be4809f3d8c02740e98f6a353a072c8411ac903860038dbe801f040400740a38faa3442026c0a30099036e3e18b1880ff01fc0aa40d9881a001c20740d387ce355a063c62b08a903161f88dac817f11846c94083908e2aca038c71d20fd013e06983050606031c00380c500e2020c17f80bf02c62a5402793fa817f034c00380c5081e0f9c17f8303018a034c05f81cf0db63542069c0d3060a0c0c00380c500e231c2069c0d907f20c1418180c7000e0314038808305ea5d54069815d0c62508a06cc3f9018e001c06282ff19520a3cab38acd01a71cfc18182090092121cb728a64818f001c06288350f1e2c34182830310a601c611e8071106903161818305000e031412b8ca6817f0bfc05f40c58726100c0418303000e0ccc20f84e481070c0c17f8305002a13ac40584610106100c1fe81790726) (q (ReplayFast.packedGroup 6 0x566c18041005600543d8404b8056012c026814f179d01366c181212579012e22b8032805700cc020802b1b060492015d24f0096532c020885900d2128c01585f31835012e742804110b200cc00a804b0e3601346c194cb09bd013602d85f9182e1ae4a55899d12da5a42025d3eb109e1cf436587070066016c2518041066a18746c18aa9009605bc5ed8b7f0d7210a40f492072966459a025cd8300820054379404187da0aca019c0330e9221540198d83002a529c5e483b507a60fb460e8b9317c230e463287e10a9e094495e87e9023900ce0198015187100ce00a8c1d002a17cc5fb402b97da0b5c61b40238066046426f401b938200ac01181cb1b62006c06c819307ce0104393885300da330a020c02b003603640c98db10046072c0e181c714be00ac00d80d907d650e402083e70016070c25e81bf069e52741a687c313790106015801b01b20fac0c9818f030a001c00085710046072c42994bb008224f403880df055246648839181028e337451088b90c0e3422020c02b003603641f583e7032636c44e081cb000e071ca1c82952c4e07746cc8d410442086426f9771010a2c1c6018cf2803700ac00381c707fe010400d82a501fa20a4a1c8d990529006e02083ff1b6200ac0058007000227042b880230386071c07e804b143e09c4026818700a656ec9fb808900364584874906d220a1ce415580df00c6231200dd259003658c43668aee80a709d48ab90112a32006c18e8947201d0136000827501fa2bd4804915720820aac0eb94bb00fa547a020c02b138236c402680850386001c29680d30396214c02986bf166e0fd40208ac480a7072c0158db1000e14b40e189c1009a0214069800b10a602141ca8e8500f101360c8800b0396001c0e181c7010e04ac1208853009a015414a959b0e9a21545d5812914d901360e381c3010e09041ff8023000e2bd4392804b972e01045c9402b8396329c0e5896f00a6117c02581910c56180c0e5885307f63a2c20280070386071c0da83d107a60f1c01c800101fa015c01594bb043e1b4c719804d00ce0b841ef8b7e8057214c00080570056137c42997ad10a61fccbd989d112da0164093864880b3144c3bd8f5917f9015e61e85ed1841014e025819100a6071c0e1800707f600aca5d81cb080a008c000896f07a20f4c01c8e3300ce0aac82c836120fd014e00381cb07f63a2c000804b0c560214583860310a61014011804d1912144c3bd8c0b17fa02cc607404d986e17b460d404b8386001c0e5802307f61014335804b078e214c745804d0b46014c042845108a6120c23f847d01c231b498784df020602f2029c1c70386001c0e5802307f61014335804b07a6013474583c707422bd404380531d16330c37988530dd25f54036921880a709cc11b8046809b0f1c745805309be1cf424e404b800e1014011866b0396214c1fd8e8b009601348df8057078601cc6aa860906fa30e202bcb3700da2b12026c66b1d16013402c8bb3166e01fc41d873710a63a2c601806d00ae1ddc6328c5b13561fe403a8c6080b33a2c601928516063552026c3c5176631f4601404b880a008c1fd808c80570b4c0158abc8047001c0c4818b01fa062c0c4818d0396001c0e181c700461014026806b037e0f3c025951d027e036c0138353046e50e4954927103fe02d422f80590f4a37cc366843524821c840898b11090e141c316811a8097012c0c58189031a001c11b943900ee49c2025d533004601ac202804b014e0d4a03bc07d08bd01ae0e1818d0316008c0268405009606240c081cb000e071c01c918300d601dc9388783073a02840438213016e300a03bc0070312062c0e5818d0302012c0118405038601348c1806b0002071c10a87710f4a117c06293d10c524df403e807f073a0e92035c03928722ecca5d806b102a02e2026d2db28ba538c026406b80d60aac3f2406ba0f6414c194906880570cf46a3402383160634035802b004601ac025818b0302063400381c700ee086411d80d880ef50e46cc8815052a2932011c06b031606240c681cb0386071c01580232f6e1a7419e84ff180500aea2e939b01b1008e03594390316062400381c700460a546cc882901b1008e035804b031606240c081cb000e070c0e38ca7287201dc11d9467043200ac0119533088d02e61108c032ee20e7203bd439180601dc01c9183073a52ec5ce93e5018e0aac110837b1b32282a03bc07727ca0c4a05bc13d0eee110c16c85930b3e098418d40a1810a1dd403e80b7180501f63d2871f00f901fe6948b9680fb01643b8825d1022114c050807f0596168203bc0db17a901b63048ba08097001c0c4818b009601aca5d81c70386060464180d9047650e468d8219075e00ac01180271b32077c14a806d002a04b456d839480db00a4096835480d7062c06c81cb10a606240c0818d000e070c96d8ea105a6016411d82a500d600a41c583a102a603b4020822480d700549ea839480cf46fc865832922c25464169806a8097062c0c4818d000e070c02594e325b621a4035804d971604fa025c007039606340c08189031601348c1800123e6443c84490cb1806037c047810709a2503c44e88c100950136202818b0312063400381c3009a036c033886f25b654741a992a900d7320ca5d4067839601340c5818d00d501360c08d67037e) (ReplayFast.packedGroup 6 0x15441c7808d017a01bc9b280b8806f00e400c80db0186006400f80b312e22744187803702c901f633f80b8806f1ff43098625017a3fd44f7401f80320104035812305fe052400f97b10e62049405a401f817215c400f80b70cce52ea00cc0e50082030c55f8039071601ac1e783dd0ffa0064614875325a61ca44e989d112ee025c049807d1866304c330803680fb0f7404997830ffa4b4c4e98753061e21042fa83a30bce305c1cd888480330f3c3db80192976095403e4097837e07ec0f8950d012d024e3eb87d9182d01060618041297605649fe830f015e072c0a5806b07be1ff43b092d1139e048c09586f900720f3c4e8890313a625dc12988410002054c20a837707120dc41b78137021a089c154820f041a315c1b484df0e520b8c04985e90a12072c09180c3294219646368c39034e3b844f24093942a28643568681189e1f5c44286bb0aa6024c4e6415982de030a0a5c0c3008252ec1ef87fd0ec24b444e7812302561be401c80af0c66274c4bb806b05be0bfc26f872913461ab434089770ec21ca43c089a308f20f7c958940504a621040a5888509a6129444d93fc82a7072c208414b82de313a057c853018602bc2f887b88083048c095804100d61ff409180c3108231f4636861724ca05644e8803915b205bc1878c39189e15449d040418082214c057812311c50106091812b00821ba2090c1cb05d235f43b58d3906860482057c123025501ae0358b1b00d602bc05e80b50be6036a057c0bb01fe030c1dd86af137e50240a5406b824602bc09580bb015e02cc08e80ff0ea6030c0698251094601e4319806b09a20f744b889ad13a64ac44bb96e901860944a5d82e12c1a13246ba8780815f02ec07f80c3015e2e140a5c69b183502be05d80ff0ffa048c2b880c30fb217d461b8b890ea61ca435283bb29e202bca5d40bb81fe01e4061814b01ca15d4a5d80bb11ee1a94be440bb8aea52ec3fe83df2ed627444b6853501c202f44e180ba829700ec03c40ff82460cc2035c0c301a602dc1288153025202f406183dd29b627444a6825102a6185c3fe854d0296111405c936500d603fa0a9c3dd161e4ae205dc57529760f7c3fe80d3016e536c4e989d1129a036c42084970b3202340e5940d0cba02e42d684450175052e1c589d1129a15343fe92e7256e126405c414990120052091c0c3024605240a58807231652ecb96830d078215c439485b10ab600e20a5c3ef029a054c0a5812282931d9c09192230a31048e31780b707de053442993090172048c059851301b624ec2d780bc824718bc05b83ef261202e4222875b029a214c305812301c2036c2da8551127617bc4da85090d5202d2035c66100d5012e394804a8247201c00ac03b002a214c01fc16101b500567b1803b10a6030c00a94bb1766006401c86f90bf6273c9798c20802b00fc1b381230ed6013c3db81690dc61b9436880150e82358451e814905d610845c6817908c25c9c4d481a31b7505a63b58d41002900fe7b1803f00762b14429403f8ae200ec42980c30c1a013c97d8abf139e00e491893b913f20c04429803f16920e7a0b3c03d0ac1030e13680c28297052c04d804184da204c21880410bea1f7a0a5d74d182504960a5885281e303c41dc826c81e3059c09283ef01e10496409812482cf204c09580db029a059642981618bda02f20acc6f9139e0ee43d1931f246905565c480d30bea2e12010c02105c252ea076c0e1187217d460e402184d20554076816102b21de4010872d00022bcc00e86ff048a1e9c58e968926f23194a5d815f01de30e4126875307c2274c7e490412112129c478942a82c30ff40004155804205541da80210e5a0f0c63294bb01c21ffc5e487530701057e5d78c6482b300840aacc6501c21a6c5f040ed81b2002c1f380ec81bf0ef41db80de80d320f4127875705c21cb48be87db2d06271c479827d11ce4ac44bb87a10ff6079413f82b109921e0403495e70a2a1b12010c3ef0042054ebd68c44829f0fcc0a6d37b004101de164841280432644313886d0c46072c32b8659004201dc5d14021969a497c0d680212c69052e2f780da82931dac3a082551ac22a941a0414780ae214a0a1c3e7025104f611f828903fa02841fc88148267058c20f4029891e05a40434015802a00a2076c01501d900d600a8034803f005400f412b802a2cda094c0150979049e00a8772824b00543604121802a0a6208ec0151a4d046e00a8ccc823300546574113802a2eaa083c015170d03fe00a8a9e81f7005471b40f1802a26ea077c0151d01039600a898281c3005463140df802a368a06dc0151875034e00a8b94818f005461640c3802a2f8a05ec015183d02e600a8c58816f005460640b5802a2fe2059c01518bd029e00a8c66814300541eb408d802a3142016c3190059021611d8bf080ff195c20f865880230f0c008407d8ed63584474858480f300544b7407782ba06c203ac15d156501b62a6806b8fba0392034c24f11ce129c13f4067907a487c9c8889080c74724259903880b703ec02a405981e219f4900405597e61972029c00700a9013614589fe80971cbc626404182de30f2019c28b047e557c4ff8a79134e1e3425f8d0c80573f8418389cb27e5005601980150e9200ac9ea805a8057012ca5d803300821fcc01583b50956013400a402ba4fa)))) (q (q (ReplayFast.packedGroup 6 0xb0c0388019004a0d8c54c962f220d009600280071bb643b487d82291e3603740db86b3119a0224aed80eb21ed00666ed80251e360062012c3631efa0066359808913d5003e009800900060fe400583fd009a003c00c943900e200945978026804b0374003802b06c6465457088c911522a9c85980250cba465c3238852805700140038ddb21da08a40158177004a4274b1783272f124382015d0fb281a1cec338877903822d1446590f712621a0c880879108f21da4361928714e1003e02681a71fc24fcc00783e70a46290401b4027ac4200ca00cc0f91a6639ca009c00700120ff4006400f81f208fc015809507ce15ba006ca07197100260048003000e003c0069116801f000c1fc800b00260c9401c8009801e0fe400583ef07fa0d3c1888009009e00d4061401387d6004c8a08003004e003c0248af3000605441fc800b000e065c0d081a5220a00648368ac122e6023c5b287ed09a213748b7869f22d6164c32b404980060fe40058305060601440cb81a1034a0122028c0132282000c013c36321d1004e1f383f9057a0ff437382070026000c0a8800f00160fbc1ec82df1a561ffc013804f00a201bc04c87612ed6093c957405181be2f22013c239040e0b7c43989ff060e41b48138101011609bc8b786b30fda138a009c00f07f2002c1f783fd00c20e5c0368239057a2aac4af806f004e024402780a910e627fc8568cbb00260142048c107179101b68a0800302a20fe400583fd000e0d8c874819703420694882801920da2b048b9966f011e2d9406e87ed00da134426e916f01f245ac02485930606195ca264061801e000c1fc83ef07fa001c048914107ce0d8c87481511926065c0d081a5220a01848b98b650c2a322a048c3fd04720fe415e8aab040e000c0a8800f00160fbc1ec895f004e024485680a907ce0b3463c40a9809e00740974091864e03d46348c85020a042497987ff06e90186005906d064a0efc48d88d500c250040e88c9920e501b6464806d196a02ac813406d80160c944648cb511a60184944940103a202ac64c902c80c30c9411681ea809305448369105003245cc0478b6502ae1fb426e808722de11fc8b5400f85d20be400183f907fa001c030804919722aac0074051a0da2bb4813404980da000c030804905fe0ba417c83f907fa02440048050812343a40488363228102460888aab026101b603080490336000c1fc800b07fa0d3402890e920da13bc8564061832e012617f804900130fe41fe834f0f860022024c26900060fe400583fd000e012402890e906c6450464c802700720c9c09890ac80a3000c006c3f9001a002a007c00f0015012600183f9000e06848c180492206445c852885b0dd6074450440498016003400cd10520da34ec856400fa22e0036192803880130fbc558810c80070ff47d38007223e003481c80f907ce000c0cd819f032e41fc8e68ca121e203740db88c7116601248e38019276e033400490c3108a1fb426891c9008201442b0800f0a8d0146012803d00c1012606e81b7118e22cc26e8581108a00249db400380920ff4003911f2216000c87881a1034a41fc8e680dd011e01b40548845281e332444f8db7021e547449188c700a215c40dd91c70c66024448791c48153134426e8ae5238d01b61fe800321e2001c88f81a5239a472c035c6570c7a214a001c3fd22160f9c003911f028a000c0d3907f01ba06dc46388b300322a72001c3fd000e447c09a910b00920fac1f3800d20723e9c8e681ab285a000c03588c711662a742b88581238e13b427d84f723922bc431f803713fe01b45ec406b87fa001c74a911e8007473488f81452396195c2aa863d0af2000a006c3fd000e447c09291c9001a06ec4638db70152232465a88b307ce01aa054c1a1034a41fc5a791cc80d7447c071812904d202a4035800900c602b2035d0f1223e32840358138824b0ff41f583f90016001c88f80e3001a06ec4648cb5025209e48aa94392302011411f827b04d2231c6db88cb07ce00c47d38fa307de0f640809621060e473c17d878d0f0e00dc278809f239641fc099809d130256a4af390c3040a43c424981052b7a19c41b69227077a0edc1a5400d87fa001c88f83ef0c6618e48e681a7034a067c83f8ca121e2442c5b2800d09a2377454e404987fa001c88f83eb07f2002c02781252072038c02481b7199254cc6504049a23e40e407188c9196a04a41348279003a2bcc8aa823f00922c7483f80632bcd04a6a9a80ab2216022c0cd907e824b0ff400383e707f2002c092824705f203a428b8128824b03e403c83e7000e08f4091c5610081013611f804c821b0434095810d000e0b7c091800b0082330c3ef84df0ffe00d4394875305d252ecbc389d312ee1e042fd850910a600f432e4123818604364268909062a0ff45d3410b829a01e207fc01b008103ae25d96f4815f466402291cd226646648278151045200c429440978216002a049c38b0786036203ec0eb036e232465a808b108a1434af3406f82de34aa036c007293d010600c8366806f214c00c852b03ce0d9a00fc01906ce2c9c63293c9028d006607f804100d6006401b801f011a2b64340866500fa52ea00fc0190186007c059897113a202f4330806c806f0064061801f016625c44e8894d061e01043fe8841007200dc05b861701b6) (q (ReplayFast.packedGroup 6 0x1c03782d7001202241d484030786514c17b957526c22c2c0318005067e2fcc02182910089010e16e8217040e03ec08c83311ad6046a002cb3b000a419402f8b6b167a372426191272da500fe018862705be05b4020801f033e06743128155007e01bc17094bb2596514c02d9600807f0b7c015865d2b8200d2018c16d0c660c343128621008601bc298853700e200fc16f864f006205e406040318c4a010c16b80710c420664319830d033e00fc16f819d0c96193c301816d003e5b240aa8ad301fa01bc17282e10a6e14c4a5d825f0f4a59245cf80c1000a287c5b78141266e0ed40398a1d269e00c46468a53212611b484740438086039201fc5090c66180c0b6830d0c4a18840388087003e00fc044c7f7023a045461e8c0f185e125c3aa92f52a0d021e0008071033218cc186864b000e00642018835014a42540b54063a0fe018c81c80e7238d01fe019884a80fb00340a94029801e002c1f3800702a5007e007800b07ce00a400f40739856031c6738c2e80df0b5c0378bea80170f3c00540718c9e192c091400b878a002a02bd4310cad014e3a987ff164100fe006800080470054095400b807201044e0800b0c42214c02b803f157e030a005c04100e6010400580ff00720ed405080c3138201c403f94bb04aa0ba463e83eb025631b40118b710eaa26fc90f8079007a195429885090a6e01f45ba813b010e3574029950102de1ba2038c07f29760fac038801502561f6c061809b2f0630f203fc0c305422ecc4d093251392275403f801501860a845d989a1264a27540af97a31985005600a804080ff2dc4b2f80a680fb06b40bf8267023e1692005c00b008200e406183b901e20384039cb43194d0056405801480270f9c00940098ef2002200bc8cf002d01c60908016802b005400b40118022005a037c779022d008e3bc8022804f009c00b403b8076005a036c7791a410036006801680d71e5400b40659a46005a030c52f002d017e3bc9654803b1de400e405d8ef22bca02ac77910e5014e3bc8e0080a3294400b404f9be6005a015c02b002d01363bc9340809723d400b40498e76005a022c779060d010e29a8016806f14ac00b40358f32005a019c7cf0fb62f22016c317005900ae00684da80530f140294027801a5332012c2490051005e00b8c1a803f001c208401987ce024a00bd7250165004e0e581670081003e1f4810a8007000c0858006801321ac263811717d5001e003800902ce01e2004c009000601042138ab9001e004c17489ed00e64fe4a8980e5087e0cc4581809713b61e7c2198016802701e400180410012003ca898013071600e436f801906622c0c04b401987260914001800705e64cdc1648257047a1ed43de848d105d004e020800906ee003400387f72cc6002c301862500261bfcb6b8073024e1aac42f89d112da04640aa80ed077a5b3c05e4013800e040402a400f80062ae400697bd025a5aa44f6801c801b01e400c8013001e001c0b380410606000c0ae8209091e1d6400683b3063204fa00cc003000e059c02080130022003c17a804f06062fc406c801f01ca352400c401f85fe000c0038d0480331cfc26384cb08ca31ac4ab841d0e2a05eca06833f287a087c0f04013801e0bd41818003000e14ac325809d2845003e003865d0a6a0392006c15d033201fa004c0d9000700240018a07047e0fbc1fe83d905be0f9c0d2800d05fa0bfc020813b017e096c00781fb09be04ac025801f0ffe33ac356810308a6591a007c003034a002400683fd07f20f9c020813b047e0bf405f800b07de030c02e816f0225003600383e7000606940068009047e0274020803d0fc6214a006c3e707f2002c1f780c30082050c9de803480070064004800f05160ba4003800307fa004c6a2800d051609a45708027119232d4055808b287201c2009c0190012003c14582e90006009400980e3004d00960cd80190012003c14582e904d2000c1fe8007001a0094013c363287240b2012cae1119232d4a9b83632872441a00cc009001e0a2c13480070006376c872901101c606dc4648cb5015654dc04590e103364162007c003003200948768229008a001c872800f2022038c01883eb1bb6002411f83f9001606dc29488c91196119c65a88a9004e416404588452bce142c25190fb2c4244046a5847521f250fc87b4027a1ca066c58e81a721c243fc4cf909d02c601ac87e402587d650e4004401987d60024a1c8003003208a411a805f00260fac0078009233640b4b109195004a41cc570808b119232d4ad980ad03ee464a012c003003208a41f58235233658848ca8f7d00ca004c0078009047e0ff400380f3060e58f43c281a7013e0f9c057863f006d006600983eb001e000c004801924b239cc1b1902d01c63dec7bb8009047e0fe400583fd000e2b8446388c91b6e22cc65a802520e6022c4c095a92bce02ac6788763092609bc38288830db10096079819b060e51bc88380bb1539006600983eb001e001c0018009047e006400e8af3060e2c7408080431bb60d8ca1c902d232a41cc018807d168a2d848c9868323350066009804307d6003c00380031bb6002411f83f900160c141b19439205a00c40718ae10a52232423388a9010e2a9c8598163232e11dc23d91952c42466a007c0070006376c1fe8013001e0a8416282b9057a) (ReplayFast.packedGroup 5 0x260018001003e30e45c4917d077a27144df88fb12da487c14080a327ae4bcc61981e30d5a52ec024868b00a21404035400780020042002c003000200545d0400380020cc4001804b0081000e0078330800301e401e804107ce00f40208007003e0014000801d00ba072c001862500250006002803d0082007c0004007839600f402080052976000c0078625009a195c00585d30ba204740008ba317620b7c201805501a2032c0748d73008e00bc5bb83b30e2e1c8406b83310a120f840294005800600f402083e5000a072c312887100ae5e52002c005007a01049d18008800b000c01e80410c06072c94280d51ad2195c177809d0089000e01e804107ce072c00283c300061e2a002c03d0082003c58a81cb07ce001c00f82d70c6600e4026800900420004201801d0032001409e802923062be40d180b1007e00b41be911e805b06ec66488c9196a00b201fc0f7207100b6af3951b20b500a60e58005007a01041f380290351006601e8041003e017400e80138bb6195a004c03d00820f9c02683b5003e003c01c800901de072c08e87f70c660e5c150802d1fea47cc89981bb118e247c1f1875310be01cc4e889cf0aa221f4472807f01c1001e01e80411026004c0e5801900720134005800710e200b402b865700b601942e8803e800f00f4020800f023a000400383b502aa00f4020800f131652ec58a824f06621ffc581886700d23f244e980db11e202da014c03d0082003c01481a30002001c2018055008d0006a5d800105c20552026c00302a5010e00d85f102ce214a01ec079006300f42de402180422e4a016c05f039601041f8825f00620ebc1d987b5102a189416b86030c6621c4031801f0086033c0d19567019200b403284032676374436f800100b20b54267804d02aa1a246cf870b15d2332ca8d905080b3374400f8039001e097c42382cf010a287c32e806d096e54a402c8331183a305c0f680bc80cb104c15f804680c70104018825f07e20ecc3de87b5108e018c32e8833105e056c1c98d9d0799018e43883f12862174421d81a9007f03240bc40318c4a01041f8800f04be05b40188187000a06740378b5d0ba6174401f82c900ee0b646ac882b2dca15641d3405fa746010202dc04107e216a2022c04110e204fc040807b038a057412b8657008701041f886030082053c3fb825f003e211c00283b32e6a06a403287b50f7a00e4041811d00ea002404080c505be1974284811508b2029a01fc25f0006544c16c82d31b2e102a004c11d187a036c61c87351711001601886330c0619740cc8627007a00fc0cf819d0c4a010400f80012c5e05f40bd816d001a))) (q (ReplayFast.packedGroup 3 0x9432e850906b202e4027830b12520232004c00107ce01e401581cb001a189401b801700c2009401a40079382003c02040058002007c020804b0006007c0008022800701e400180050082007c0aa40038002001402083e700560ddc001807d076a002c0e5801100661b5c39b807f138a26fc4b6921f000e308c61c92650012206a003c0010006001402083e700fa0ed40e580110e6e002c03f89bf243e27144b6802b06ee00cc36b9763002630ac5ff80071035004e90f80050082000c2a886130dfa3a34033816d0ec20c241c6400b800200ea004cc01000f16b400b40058086000400d8005000e00e4004803b00f1) (q (ReplayFast.packedGroup 1 0x1e4000803b039600441f3802b2d121ab4001807901b6002405b8497039600040088039000e029c01880c70c260f9c015837700fa0ed4006800501a6) (ReplayFast.packedGroup 0 0x7000600040118003000201e406d8005004e02d42f980bc800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37759 : (runProg 6 (evenMask 217) (s37759,get4 s37759 0) p37759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h27 h46 h64 h78 h79 h91 h96 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3013 57),Z6717,(R u1 Z4 1)⟩,⟨Z914,(R (R (R Z4018 u14 14) u78 78) u109 109),(R (R Z7811 u64 64) u128 128),Z914⟩,⟨(R u96 Z1640 96),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z5730 u109 109),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩⟩,⟨⟨(R u68 Z171 68),Z3337,Z6998,(R u68 Z171 68)⟩,⟨Z1101,Z4291,Z1101,Z1101⟩,⟨(R u68 Z1853 68),Z5081,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2600,(R Z5837 u109 109),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z379 68),Z3574,(R (R Z7292 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1224,(R Z4570 u106 106),Z1224,Z1224⟩,⟨Z2026,Z5283,Z2026,Z2026⟩,⟨(R u53 Z2732 53),Z6178,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z732 79),Z3787,(R (R Z7587 u64 64) u128 128),(R u79 Z732 79)⟩,⟨(R u27 Z1404 27),(R (R Z4756 u14 14) u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2207,(R Z5545 u106 106),Z2207,Z2207⟩,⟨(R Z2883 u64 64),Z6454,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3086,Z6798,(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R Z4043 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u65 Z1698 65),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2434 79),(R Z5768 u106 106),(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u65 Z214 65),Z3386,Z7071,(R u65 Z214 65)⟩,⟨Z1129,Z4386,Z1129,Z1129⟩,⟨(R u117 Z1913 117),(R Z5153 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2659,Z5864,Z2659,Z2659⟩⟩,⟨⟨Z436,Z3613,(R (R Z7452 u64 64) u128 128),Z436⟩,⟨Z1294,Z4611,Z1294,Z1294⟩,⟨Z2058,Z5333,Z2058,Z2058⟩,⟨(R u117 Z2751 117),Z6242,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z748 79),Z3830,Z7640,(R u79 Z748 79)⟩,⟨Z1472,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1472,Z1472⟩,⟨Z2236,Z5583,Z2236,Z2236⟩,⟨(R u57 Z2920 57),Z6526,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 (R u53 Z3123 53) 57),(R (R Z6855 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),Z4178,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,(R (R Z4884 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u46 Z2465 46),(R Z5787 u106 106),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R Z302 u15 15),Z3443,Z7125,(R Z302 u15 15)⟩,⟨Z1162,(R Z4482 u109 109),Z1162,Z1162⟩,⟨Z1966,Z5189,Z1966,Z1966⟩,⟨Z2681,Z5994,Z2681,Z2681⟩⟩,⟨⟨Z546,Z3690,(R (R Z7500 u64 64) u128 128),Z546⟩,⟨Z1327,(R Z4643 u109 109),Z1327,Z1327⟩,⟨Z2078,(R Z5378 u106 106),Z2078,Z2078⟩,⟨(R u117 Z2783 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3874,Z7707,(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z4792 u14 14) u78 78),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2266,(R Z5680 u109 109),Z2266,Z2266⟩,⟨(R u121 Z2940 121),Z6578,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3233 u64 64),Z6941,(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z4238,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,(R (R Z4900 u14 14) u78 78),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5816,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3505,(R (R Z7187 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1186,Z4532,Z1186,Z1186⟩,⟨Z2000,(R Z5225 u106 106),Z2000,Z2000⟩,⟨Z2706,(R (R Z6097 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z586 68),Z3743,(R (R Z7538 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u27 Z1347 27),Z4694,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u46 Z2141 46),Z5414,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u53 Z2821 53),Z6414,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z859,(R (R Z3982 u14 14) u78 78),(R (R Z7768 u64 64) u128 128),Z859⟩,⟨(R u27 Z1571 27),(R (R Z4823 u14 14) u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u46 Z2297 46),Z5702,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u57 Z2956 57),Z6662,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3027 121),(R (R Z6730 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u27 Z922 27),(R (R Z4028 u14 14) u78 78),Z7821,(R u27 Z922 27)⟩,⟨(R u96 Z1649 96),(R (R Z4855 u14 14) u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2404,Z5746,Z2404,Z2404⟩⟩,⟨⟨Z175,Z3352,(R (R Z7008 u64 64) u128 128),Z175⟩,⟨Z1113,Z4298,Z1113,Z1113⟩,⟨(R u68 Z1860 68),(R Z5105 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2608,Z5842,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z395 1),Z3582,(R (R Z7342 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1235,(R Z4579 u106 106),Z1235,Z1235⟩,⟨Z2030,Z5292,Z2030,Z2030⟩,⟨(R u117 Z2738 117),Z6194,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z736 79),Z3794,(R (R Z7596 u64 64) u128 128),(R u79 Z736 79)⟩,⟨(R u96 Z1432 96),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2219,Z5557,Z2219,Z2219⟩,⟨Z2897,(R (R Z6491 u64 64) u128 128),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3093,Z6808,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),Z4122,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R (R Z4872 u14 14) u78 78),Z1729,Z1729⟩,⟨Z2444,(R Z5775 u106 106),Z2444,Z2444⟩⟩,⟨⟨Z228,Z3413,Z7085,Z228⟩,⟨Z1135,Z4402,Z1135,Z1135⟩,⟨(R u46 Z1929 46),(R Z5165 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2663,Z5868,Z2663,Z2663⟩⟩,⟨⟨Z464,Z3637,Z7474,Z464⟩,⟨Z1302,Z4620,Z1302,Z1302⟩,⟨Z2062,Z5339,Z2062,Z2062⟩,⟨(R u53 Z2755 53),Z6270,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z752 79),Z3839,(R (R Z7651 u64 64) u128 128),(R u79 Z752 79)⟩,⟨Z1481,(R (R Z4778 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2240,Z5657,Z2240,Z2240⟩,⟨(R u57 Z2928 57),Z6534,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3158,(R (R Z6868 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z4188,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,(R (R Z4888 u14 14) u78 78),Z1788,Z1788⟩,⟨(R Z2479 u64 64),(R Z5791 u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u79 Z315 79),Z3470,Z7142,(R u79 Z315 79)⟩,⟨Z1167,Z4501,Z1167,Z1167⟩,⟨Z1973,Z5194,Z1973,Z1973⟩,⟨Z2693,Z6018,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z555 4),Z3710,Z7509,(R u4 Z555 4)⟩,⟨Z1331,Z4663,Z1331,Z1331⟩,⟨Z2082,Z5386,Z2082,Z2082⟩,⟨(R u117 Z2787 117),Z6366,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z793 79),Z3879,(R (R Z7722 u64 64) u128 128),(R u79 Z793 79)⟩,⟨Z1531,(R (R Z4796 u14 14) u78 78),Z1531,Z1531⟩,⟨Z2274,Z5687,Z2274,Z2274⟩,⟨(R u121 Z2944 121),(R (R Z6597 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3258 u128 128),Z6956,(R u68 Z159 68)⟩,⟨Z1076,Z4248,Z1076,Z1076⟩,⟨(R u4 Z1822 4),Z5057,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5821 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3534,(R (R Z7214 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),Z4548,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2008,Z5233,Z2008,Z2008⟩,⟨Z2714,Z6110,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z592 68),Z3753,Z7550,(R u68 Z592 68)⟩,⟨(R u27 Z1353 27),Z4706,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u46 Z2149 46),(R Z5524 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u117 Z2835 117),Z6424,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z882,(R (R Z3994 u14 14) u78 78),(R (R Z7781 u64 64) u128 128),Z882⟩,⟨(R u96 Z1583 96),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2313,(R (R Z5709 u106 106) u109 109),Z2313,Z2313⟩,⟨(R u121 Z2977 121),Z6678,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z3039 121),(R (R Z6763 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z940,(R (R Z4034 u14 14) u78 78),(R (R Z7832 u64 64) u128 128),Z940⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z4859 u14 14) u78 78) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2412,(R Z5759 u106 106),Z2412,Z2412⟩⟩,⟨⟨(R u1 Z192 1),Z3359,(R (R Z7026 u64 64) u128 128),(R u1 Z192 1)⟩,⟨Z1117,Z4306,Z1117,Z1117⟩,⟨Z1871,Z5113,Z1871,Z1871⟩,⟨Z2613,Z5852,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z418 65),Z3591,(R (R Z7387 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z4584 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2035,Z5305,Z2035,Z2035⟩,⟨(R u117 Z2742 117),Z6214,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z740 79),Z3805,Z7609,(R u79 Z740 79)⟩,⟨(R u96 Z1438 96),(R (R Z4764 u14 14) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2223,(R Z5565 u109 109),Z2223,Z2223⟩,⟨(R Z2906 u128 128),Z6498,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3100 u128 128),Z6821,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R Z4150 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1738,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1738,Z1738⟩,⟨(R Z2448 u109 109),(R Z5779 u106 106),(R Z2448 u109 109),(R Z2448 u109 109)⟩⟩,⟨⟨(R Z275 u78 78),Z3420,Z7098,(R Z275 u78 78)⟩,⟨Z1153,Z4410,Z1153,Z1153⟩,⟨Z1937,Z5172,Z1937,Z1937⟩,⟨Z2668,Z5954,Z2668,Z2668⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3645,(R (R Z7482 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1311,(R Z4628 u109 109),Z1311,Z1311⟩,⟨Z2067,Z5362,Z2067,Z2067⟩,⟨(R u53 Z2759 53),Z6306,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z756 79),Z3859,(R (R Z7672 u64 64) u128 128),(R u79 Z756 79)⟩,⟨Z1498,(R (R Z4782 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2245,Z5662,Z2245,Z2245⟩,⟨(R u121 Z2932 121),Z6550,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z3206 u128 128),(R (R Z6883 u64 64) u128 128),(R u4 Z143 4)⟩,⟨(R u53 Z1032 53),Z4210,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1796,(R (R Z4892 u14 14) u78 78),Z1796,Z1796⟩,⟨Z2498,(R Z5795 u109 109),Z2498,Z2498⟩⟩,⟨⟨(R u79 Z322 79),Z3488,(R (R Z7151 u64 64) u128 128),(R u79 Z322 79)⟩,⟨Z1175,(R Z4514 u106 106),Z1175,Z1175⟩,⟨Z1977,Z5199,Z1977,Z1977⟩,⟨Z2697,(R (R Z6028 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z563 4),Z3722,Z7514,(R u4 Z563 4)⟩,⟨Z1337,Z4678,Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z5397,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2807 53),Z6378,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z811,Z3883,Z7738,Z811⟩,⟨(R u96 Z1539 96),(R (R Z4815 u14 14) u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2285,Z5692,Z2285,Z2285⟩,⟨(R u57 Z2948 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3263,Z6969,(R u68 Z163 68)⟩,⟨Z1087,Z4266,Z1087,Z1087⟩,⟨(R u4 Z1831 4),(R Z5065 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2560,(R Z5827 u109 109),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z365 68),Z3540,(R (R Z7247 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1215,(R Z4555 u106 106),Z1215,Z1215⟩,⟨Z2012,Z5256,Z2012,Z2012⟩,⟨Z2718,Z6146,Z2718,Z2718⟩⟩,⟨⟨Z619,Z3763,Z7558,Z619⟩,⟨(R u27 Z1364 27),Z4726,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2189,Z5530,Z2189,Z2189⟩,⟨(R u117 Z2845 117),Z6438,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z889,(R (R Z4006 u14 14) u78 78),(R (R Z7790 u64 64) u128 128),Z889⟩,⟨(R u79 Z1593 79),(R (R Z4843 u14 14) u78 78),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u46 Z2351 46),(R Z5717 u109 109),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z2999,(R (R Z6688 u64 64) u128 128),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3074 u64 64),Z6787,(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R Z4039 u14 14) u78 78),(R (R Z7847 u64 64) u128 128),(R Z964 u91 91)⟩,⟨(R u1 Z1663 1),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2423 u15 15),(R (R Z5763 u106 106) u109 109),(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨(R u65 Z207 65),Z3380,Z7038,(R u65 Z207 65)⟩,⟨Z1125,Z4312,Z1125,Z1125⟩,⟨(R u117 Z1900 117),Z5141,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2639,Z5859,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z427 65),Z3596,(R (R Z7422 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z4595,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,Z5312,Z2044,Z2044⟩,⟨(R u117 Z2747 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z744 79),Z3826,(R (R Z7631 u64 64) u128 128),(R u79 Z744 79)⟩,⟨Z1450,(R (R Z4768 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2230,Z5572,Z2230,Z2230⟩,⟨(R Z2910 u128 128),Z6510,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3105,(R (R Z6838 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4170,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1761,(R (R (R Z4880 u14 14) u78 78) u109 109),Z1761,Z1761⟩,⟨(R u46 Z2458 46),(R Z5783 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R Z280 u78 78),Z3427,Z7115,(R Z280 u78 78)⟩,⟨Z1157,Z4418,Z1157,Z1157⟩,⟨Z1954,Z5181,Z1954,Z1954⟩,⟨Z2677,Z5970,Z2677,Z2677⟩⟩,⟨⟨(R Z515 u15 15),Z3682,Z7491,(R Z515 u15 15)⟩,⟨Z1317,(R Z4637 u109 109),Z1317,Z1317⟩,⟨Z2072,(R (R Z5374 u106 106) u109 109),Z2072,Z2072⟩,⟨(R u53 Z2763 53),Z6340,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3864,(R (R Z7687 u64 64) u128 128),(R (R Z780 u14 14) u15 15)⟩,⟨Z1507,(R (R Z4788 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2254,(R Z5670 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2936 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3211,(R (R Z6916 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),Z4226,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1805,(R (R Z4896 u14 14) u78 78),Z1805,Z1805⟩,⟨(R (R Z2504 u110 110) u128 128),Z5802,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z334,Z3495,(R (R Z7166 u64 64) u128 128),Z334⟩,⟨Z1179,Z4525,Z1179,Z1179⟩,⟨Z1986,Z5203,Z1986,Z1986⟩,⟨Z2701,Z6062,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z577 68),Z3732,Z7523,(R u68 Z577 68)⟩,⟨(R u27 Z1342 27),Z4686,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5406,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u53 Z2817 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z843 65),(R Z3935 u106 106),(R (R Z7753 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1553,(R (R Z4819 u14 14) u78 78),Z1553,Z1553⟩,⟨(R Z2291 u106 106),Z5697,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2952 57),Z6646,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3323,(R (R Z6981 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1093,Z4278,Z1093,Z1093⟩,⟨(R u4 Z1837 4),Z5074,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,(R Z5831 u109 109),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z372 68),Z3563,(R (R Z7277 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u96 Z1219 96),(R Z4563 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2021,(R Z5271 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2725 53),Z6162,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3780,(R (R Z7577 u64 64) u128 128),(R (R Z623 u14 14) u15 15)⟩,⟨(R u27 Z1396 27),Z4732,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2196,Z5540,Z2196,Z2196⟩,⟨Z2859,(R (R Z6446 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z905,(R (R (R Z4011 u14 14) u78 78) u106 106),Z7801,Z905⟩,⟨(R u96 Z1634 96),(R (R Z4847 u14 14) u78 78),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u46 Z2359 46),Z5723,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6708 u64 64) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u27 Z3014 27) 57),Z6719,(R u1 Z5 1)⟩,⟨Z915,(R (R (R Z4020 u14 14) u78 78) u109 109),Z7815,Z915⟩,⟨(R u96 Z1643 96),(R (R Z4852 u14 14) u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,(R Z5731 u109 109),Z2401,Z2401⟩⟩,⟨⟨(R u68 Z172 68),Z3339,Z6999,(R u68 Z172 68)⟩,⟨Z1103,Z4292,Z1103,Z1103⟩,⟨(R u68 Z1854 68),Z5082,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2602,Z5838,Z2602,Z2602⟩⟩,⟨⟨Z387,Z3575,(R (R Z7306 u64 64) u128 128),Z387⟩,⟨(R u96 Z1226 96),(R Z4574 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2027,(R Z5285 u109 109),Z2027,Z2027⟩,⟨(R u53 Z2735 53),Z6182,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z733 79),Z3789,Z7588,(R u79 Z733 79)⟩,⟨Z1410,(R (R Z4757 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2210,(R Z5547 u106 106),Z2210,Z2210⟩,⟨Z2891,Z6484,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3087,Z6800,(R u65 Z29 65)⟩,⟨Z970,(R (R Z4044 u14 14) u78 78),Z970,Z970⟩,⟨Z1706,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1706,Z1706⟩,⟨Z2435,(R Z5769 u106 106),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z218 65),Z3388,Z7079,(R u65 Z218 65)⟩,⟨Z1130,(R Z4390 u109 109),Z1130,Z1130⟩,⟨Z1924,(R Z5155 u106 106),Z1924,Z1924⟩,⟨Z2660,Z5865,Z2660,Z2660⟩⟩,⟨⟨Z440,Z3620,Z7463,Z440⟩,⟨Z1296,Z4614,Z1296,Z1296⟩,⟨Z2059,Z5334,Z2059,Z2059⟩,⟨(R u117 Z2752 117),Z6254,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z749 79),Z3833,(R (R Z7642 u64 64) u128 128),(R u79 Z749 79)⟩,⟨Z1473,(R (R Z4775 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2237,Z5584,Z2237,Z2237⟩,⟨(R u57 Z2922 57),(R (R Z6529 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u121 (R u117 Z3136 117) 121),Z6861,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),Z4182,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1770,(R (R Z4885 u14 14) u78 78),Z1770,Z1770⟩,⟨(R u46 Z2467 46),(R Z5788 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R Z303 u15 15),Z3445,(R (R Z7127 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1163,Z4490,Z1163,Z1163⟩,⟨Z1969,Z5190,Z1969,Z1969⟩,⟨Z2689,Z6002,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z548 4),Z3691,Z7501,(R u4 Z548 4)⟩,⟨Z1328,(R Z4644 u109 109),Z1328,Z1328⟩,⟨Z2079,(R Z5380 u106 106),Z2079,Z2079⟩,⟨(R u117 Z2784 117),Z6350,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z3875,Z7709,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1527 96),(R (R Z4793 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2267,(R Z5681 u109 109),Z2267,Z2267⟩,⟨(R u121 Z2941 121),Z6581,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3234 u64 64),(R (R Z6945 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z4242,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,(R (R Z4901 u14 14) u78 78),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5817 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3527,Z7191,(R u4 Z345 4)⟩,⟨Z1192,Z4538,Z1192,Z1192⟩,⟨Z2004,(R Z5227 u109 109),Z2004,Z2004⟩,⟨Z2709,(R (R Z6098 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z587 68),Z3746,Z7540,(R u68 Z587 68)⟩,⟨(R u27 Z1349 27),Z4698,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u46 Z2143 46),Z5417,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u53 Z2822 53),Z6416,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z864,(R (R Z3984 u14 14) u78 78),Z7771,Z864⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z4824 u14 14) u78 78),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u46 Z2299 46),Z5704,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z2973 121),Z6666,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3028 121),Z6734,(R u1 Z13 1)⟩,⟨(R u27 Z926 27),(R (R Z4030 u14 14) u78 78),(R (R Z7822 u64 64) u128 128),(R u27 Z926 27)⟩,⟨(R u96 Z1653 96),(R (R Z4856 u14 14) u78 78),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2406,Z5751,Z2406,Z2406⟩⟩,⟨⟨(R u1 Z176 1),Z3353,(R (R Z7015 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1114,Z4301,Z1114,Z1114⟩,⟨(R u68 Z1862 68),(R Z5107 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2609,Z5843,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z396 1),Z3583,(R (R Z7352 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4581 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2031,Z5296,Z2031,Z2031⟩,⟨(R u117 Z2739 117),Z6206,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z737 79),Z3795,Z7597,(R u79 Z737 79)⟩,⟨(R u96 Z1433 96),(R (R Z4761 u14 14) u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2220,(R Z5559 u109 109),Z2220,Z2220⟩,⟨Z2898,(R (R Z6492 u64 64) u128 128),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3094,Z6809,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),Z4126,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,(R (R Z4873 u14 14) u78 78),Z1734,Z1734⟩,⟨(R u79 Z2445 79),(R Z5776 u106 106),(R u79 Z2445 79),(R u79 Z2445 79)⟩⟩,⟨⟨(R Z249 u14 14),Z3415,Z7090,(R Z249 u14 14)⟩,⟨Z1137,Z4404,Z1137,Z1137⟩,⟨Z1931,(R Z5168 u109 109),Z1931,Z1931⟩,⟨Z2665,Z5869,Z2665,Z2665⟩⟩,⟨⟨(R Z487 u78 78),Z3641,Z7476,(R Z487 u78 78)⟩,⟨Z1305,(R Z4622 u109 109),Z1305,Z1305⟩,⟨Z2064,(R Z5353 u106 106),Z2064,Z2064⟩,⟨(R u53 Z2756 53),Z6282,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z753 79),Z3841,(R (R Z7659 u64 64) u128 128),(R u79 Z753 79)⟩,⟨Z1495,(R (R Z4779 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2241,Z5658,Z2241,Z2241⟩,⟨(R u57 Z2929 57),Z6538,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3180 u64 64),(R (R Z6873 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,Z4190,Z1018,Z1018⟩,⟨Z1789,(R (R Z4889 u14 14) u78 78),Z1789,Z1789⟩,⟨Z2485,(R Z5792 u109 109),Z2485,Z2485⟩⟩,⟨⟨(R u79 Z316 79),Z3471,(R (R Z7144 u64 64) u128 128),(R u79 Z316 79)⟩,⟨Z1169,Z4506,Z1169,Z1169⟩,⟨(R Z1974 u110 110),Z5196,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2694,Z6020,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z557 4),Z3718,(R (R Z7511 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1334,Z4668,Z1334,Z1334⟩,⟨Z2083,(R Z5390 u109 109),Z2083,Z2083⟩,⟨(R u117 Z2788 117),Z6368,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z3880,(R (R Z7726 u64 64) u128 128),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1533,(R (R Z4797 u14 14) u78 78),Z1533,Z1533⟩,⟨Z2275,Z5688,Z2275,Z2275⟩,⟨(R u121 Z2945 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3259 u128 128),Z6957,(R u68 Z160 68)⟩,⟨Z1077,Z4250,Z1077,Z1077⟩,⟨(R u4 Z1825 4),Z5059,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5822 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3536,Z7225,(R u4 Z352 4)⟩,⟨Z1211,Z4550,Z1211,Z1211⟩,⟨Z2009,Z5234,Z2009,Z2009⟩,⟨Z2715,Z6114,Z2715,Z2715⟩⟩,⟨⟨Z595,Z3754,(R (R Z7551 u64 64) u128 128),Z595⟩,⟨(R u27 Z1358 27),Z4708,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2151,Z5525,Z2151,Z2151⟩,⟨(R u117 Z2836 117),Z6425,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z885,(R (R Z3996 u14 14) u78 78),(R (R Z7786 u64 64) u128 128),Z885⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z4840 u14 14) u78 78),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2321,(R Z5710 u106 106),Z2321,Z2321⟩,⟨(R u121 Z2979 121),Z6682,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,Z6767,(R u65 Z21 65)⟩,⟨Z944,(R (R Z4035 u14 14) u78 78),(R (R Z7836 u64 64) u128 128),Z944⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R (R Z4860 u14 14) u78 78) u106 106) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2413,(R Z5760 u106 106),Z2413,Z2413⟩⟩,⟨⟨(R u1 Z193 1),Z3373,(R (R Z7030 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1118,Z4308,Z1118,Z1118⟩,⟨(R u53 Z1874 53),Z5114,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2623,Z5855,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z421 65),Z3593,(R (R Z7396 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z4586 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2038,Z5306,Z2038,Z2038⟩,⟨(R u117 Z2743 117),Z6222,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z741 79),Z3806,(R (R Z7611 u64 64) u128 128),(R u79 Z741 79)⟩,⟨(R u96 Z1439 96),(R (R Z4765 u14 14) u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2224,Z5566,Z2224,Z2224⟩,⟨(R Z2907 u128 128),Z6501,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3101 u128 128),Z6823,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z4158 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1744,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1744,Z1744⟩,⟨Z2454,(R Z5780 u106 106),Z2454,Z2454⟩⟩,⟨⟨(R Z276 u78 78),Z3422,(R (R Z7106 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1154,Z4411,Z1154,Z1154⟩,⟨(R u46 Z1939 46),Z5173,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2669,Z5958,Z2669,Z2669⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3647,(R (R Z7487 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1313,(R Z4631 u109 109),Z1313,Z1313⟩,⟨Z2068,Z5366,Z2068,Z2068⟩,⟨(R u53 Z2760 53),Z6310,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z757 79),Z3860,(R (R Z7677 u64 64) u128 128),(R u79 Z757 79)⟩,⟨Z1499,(R (R Z4783 u14 14) u78 78),Z1499,Z1499⟩,⟨Z2247,(R (R Z5664 u106 106) u109 109),Z2247,Z2247⟩,⟨(R u121 Z2933 121),Z6558,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3207 u110 110) u128 128),Z6898,(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z4212,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1799,(R (R Z4893 u14 14) u78 78),Z1799,Z1799⟩,⟨(R (R Z2501 u110 110) u128 128),Z5796,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z323,Z3489,Z7156,Z323⟩,⟨Z1176,Z4518,Z1176,Z1176⟩,⟨Z1981,(R Z5200 u109 109),Z1981,Z1981⟩,⟨Z2698,Z6036,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z564 4),Z3725,Z7519,(R u4 Z564 4)⟩,⟨Z1338,Z4681,Z1338,Z1338⟩,⟨(R u57 Z2097 57),Z5398,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2808 53),Z6390,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z814 1),Z3884,(R (R Z7740 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u96 Z1541 96),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2287,Z5693,Z2287,Z2287⟩,⟨(R u57 Z2949 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3317,(R (R Z6970 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1088,Z4270,Z1088,Z1088⟩,⟨(R u4 Z1833 4),Z5066,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2576,(R Z5828 u109 109),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z366 68),Z3543,(R (R Z7256 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u96 Z1216 96),(R (R Z4558 u106 106) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2013,Z5257,Z2013,Z2013⟩,⟨(R u53 Z2721 53),Z6150,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3775,(R (R Z7565 u64 64) u128 128),(R (R Z620 u14 14) u15 15)⟩,⟨(R u27 Z1365 27),Z4727,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2190,Z5531,Z2190,Z2190⟩,⟨(R u117 Z2846 117),Z6440,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z899,(R (R Z4008 u14 14) u78 78),(R (R Z7795 u64 64) u128 128),Z899⟩,⟨Z1594,(R (R Z4844 u14 14) u78 78),Z1594,Z1594⟩,⟨(R u46 Z2353 46),Z5718,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3000 57),Z6702,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3075 u64 64),Z6788,(R u65 Z25 65)⟩,⟨Z966,(R (R Z4040 u14 14) u78 78),(R (R Z7848 u64 64) u128 128),Z966⟩,⟨(R u65 Z1689 65),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2425 u15 15),(R (R Z5764 u106 106) u109 109),(R Z2425 u15 15),(R Z2425 u15 15)⟩⟩,⟨⟨(R u65 Z208 65),Z3382,Z7042,(R u65 Z208 65)⟩,⟨Z1126,Z4374,Z1126,Z1126⟩,⟨(R u117 Z1903 117),Z5146,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2646,Z5860,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z428 65),Z3601,Z7428,(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),Z4599,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2052,Z5328,Z2052,Z2052⟩,⟨(R u117 Z2748 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z745 79),Z3827,(R (R Z7632 u64 64) u128 128),(R u79 Z745 79)⟩,⟨Z1455,(R (R Z4770 u14 14) u78 78),Z1455,Z1455⟩,⟨Z2233,Z5576,Z2233,Z2233⟩,⟨(R Z2911 u128 128),Z6514,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 (R u53 Z3110 53) 57),Z6845,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4172,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1762 u106 106),(R (R (R Z4881 u14 14) u78 78) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2459,(R Z5784 u106 106),Z2459,Z2459⟩⟩,⟨⟨Z281,Z3428,(R (R Z7117 u64 64) u128 128),Z281⟩,⟨Z1158,Z4420,Z1158,Z1158⟩,⟨Z1957,Z5182,Z1957,Z1957⟩,⟨Z2678,Z5974,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z526 79),Z3683,Z7492,(R u79 Z526 79)⟩,⟨Z1322,(R Z4638 u109 109),Z1322,Z1322⟩,⟨Z2073,(R Z5375 u106 106),Z2073,Z2073⟩,⟨(R u117 Z2780 117),Z6342,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3866,Z7689,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1509,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1509,Z1509⟩,⟨Z2256,(R Z5671 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2937 121),(R (R Z6567 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3230,(R (R Z6931 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u117 Z1059 117),Z4230,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,(R (R Z4897 u14 14) u78 78),Z1808,Z1808⟩,⟨(R Z2505 u128 128),Z5809,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3498,Z7170,(R u4 Z335 4)⟩,⟨Z1180,Z4526,Z1180,Z1180⟩,⟨Z1990,Z5206,Z1990,Z1990⟩,⟨Z2703,Z6077,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z580 68),Z3733,Z7528,(R u68 Z580 68)⟩,⟨(R u27 Z1343 27),Z4688,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u46 Z2137 46),Z5407,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u53 Z2818 53),Z6402,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z845 65),Z3963,(R (R Z7758 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u27 Z1564 27),(R (R Z4820 u14 14) u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2292 u106 106),Z5698,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2953 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3325,Z6989,(R u68 Z168 68)⟩,⟨Z1096,(R Z4282 u109 109),Z1096,Z1096⟩,⟨(R u4 Z1838 4),Z5076,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2582,(R Z5833 u109 109),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z373 68),Z3566,(R (R Z7282 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1221,(R Z4564 u106 106),Z1221,Z1221⟩,⟨Z2022,(R Z5275 u106 106),Z2022,Z2022⟩,⟨(R u53 Z2726 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z637 79),Z3783,Z7579,(R u79 Z637 79)⟩,⟨(R u27 Z1397 27),(R (R Z4751 u14 14) u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2198,(R Z5542 u106 106),Z2198,Z2198⟩,⟨Z2878,(R (R Z6447 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z908,(R (R (R Z4012 u14 14) u78 78) u106 106),Z7805,Z908⟩,⟨(R u96 Z1635 96),(R (R Z4848 u14 14) u78 78),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u46 Z2360 46),Z5724,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 Z3010 57),(R (R Z6710 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 (R u27 Z3015 27) 57),Z6721,(R u1 Z9 1)⟩,⟨Z916,(R (R Z4023 u14 14) u78 78),(R (R Z7816 u64 64) u128 128),Z916⟩,⟨(R u96 Z1644 96),(R (R Z4853 u14 14) u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2402,Z5732,Z2402,Z2402⟩⟩,⟨⟨(R u68 Z173 68),Z3341,(R (R Z7000 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1104,Z4294,Z1104,Z1104⟩,⟨(R u68 Z1857 68),Z5087,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2606,Z5839,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z389 1),Z3577,(R (R Z7319 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1228 96),(R Z4577 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2028,(R Z5290 u109 109),Z2028,Z2028⟩,⟨(R u53 Z2736 53),Z6184,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z734 79),Z3791,Z7589,(R u79 Z734 79)⟩,⟨(R Z1420 u32 32),(R (R (R Z4758 u14 14) u78 78) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2212,(R Z5549 u106 106),Z2212,Z2212⟩,⟨Z2892,(R (R Z6489 u64 64) u128 128),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3088,Z6804,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z4046 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R (R Z4869 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u79 Z2436 79),(R Z5772 u106 106),(R u79 Z2436 79),(R u79 Z2436 79)⟩⟩,⟨⟨(R u65 Z219 65),Z3390,(R (R Z7081 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1132,Z4398,Z1132,Z1132⟩,⟨(R u46 Z1926 46),(R Z5156 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2661,Z5866,Z2661,Z2661⟩⟩,⟨⟨(R Z461 u14 14),Z3633,(R (R Z7467 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1299,Z4616,Z1299,Z1299⟩,⟨Z2060,Z5336,Z2060,Z2060⟩,⟨Z2753,Z6258,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z750 79),Z3835,Z7644,(R u79 Z750 79)⟩,⟨Z1476,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1476,Z1476⟩,⟨Z2238,Z5586,Z2238,Z2238⟩,⟨(R u57 Z2925 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u121 (R u117 Z3142 117) 121),(R (R Z6862 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z4184,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R (R Z4886 u14 14) u78 78),Z1782,Z1782⟩,⟨(R u46 Z2469 46),(R Z5789 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z306 u15 15),Z3446,(R (R Z7136 u64 64) u128 128),(R Z306 u15 15)⟩,⟨Z1164,Z4494,Z1164,Z1164⟩,⟨(R Z1971 u110 110),Z5191,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2690,Z6006,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z551 4),Z3692,Z7502,(R u4 Z551 4)⟩,⟨Z1329,Z4651,Z1329,Z1329⟩,⟨Z2080,(R Z5381 u106 106),Z2080,Z2080⟩,⟨(R u117 Z2785 117),Z6362,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z791 79),Z3876,(R (R Z7711 u64 64) u128 128),(R u79 Z791 79)⟩,⟨(R u96 Z1528 96),(R (R Z4794 u14 14) u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2268,(R Z5683 u109 109),Z2268,Z2268⟩,⟨(R u121 Z2942 121),Z6582,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3235 u64 64),Z6946,(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z4243,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,(R (R Z4902 u14 14) u78 78),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5818 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3530,(R (R Z7201 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1195,Z4540,Z1195,Z1195⟩,⟨Z2005,Z5228,Z2005,Z2005⟩,⟨Z2710,(R (R Z6100 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z589 68),Z3750,Z7544,(R u68 Z589 68)⟩,⟨(R u27 Z1351 27),Z4702,(R u27 Z1351 27),(R u27 Z1351 27)⟩,⟨Z2145,Z5521,Z2145,Z2145⟩,⟨(R u117 Z2833 117),Z6418,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z875,(R (R Z3986 u14 14) u78 78),Z7774,Z875⟩,⟨(R u96 Z1581 96),(R (R Z4825 u14 14) u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u46 Z2302 46),Z5706,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z2974 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z3036 121),Z6742,(R u1 Z14 1)⟩,⟨(R u27 Z928 27),(R (R Z4032 u14 14) u78 78),(R (R Z7826 u64 64) u128 128),(R u27 Z928 27)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z4857 u14 14) u78 78),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2407,Z5752,Z2407,Z2407⟩⟩,⟨⟨(R u1 Z180 1),Z3355,Z7020,(R u1 Z180 1)⟩,⟨Z1115,Z4302,Z1115,Z1115⟩,⟨(R u68 Z1863 68),Z5109,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2610,Z5845,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z398 1),Z3586,(R (R Z7361 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z4582 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,Z5297,Z2032,Z2032⟩,⟨(R u117 Z2740 117),Z6208,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z738 79),Z3801,Z7603,(R u79 Z738 79)⟩,⟨Z1435,(R (R Z4762 u14 14) u78 78),Z1435,Z1435⟩,⟨Z2221,(R Z5562 u109 109),Z2221,Z2221⟩,⟨Z2901,Z6494,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3098,(R (R Z6817 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4134,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R (R Z4874 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u79 Z2446 79),(R Z5777 u106 106),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R Z250 u14 14),Z3417,(R (R Z7094 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1146,Z4406,Z1146,Z1146⟩,⟨(R u46 Z1933 46),(R Z5170 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2666,Z5871,Z2666,Z2666⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3642,(R (R Z7478 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1307,(R Z4624 u109 109),Z1307,Z1307⟩,⟨Z2065,Z5356,Z2065,Z2065⟩,⟨(R u53 Z2757 53),Z6286,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z754 79),Z3854,Z7661,(R u79 Z754 79)⟩,⟨Z1496,(R (R Z4780 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2242,Z5659,Z2242,Z2242⟩,⟨(R u121 Z2930 121),Z6542,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3202,(R (R Z6877 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4198,Z1023,Z1023⟩,⟨Z1790,(R (R Z4890 u14 14) u78 78),Z1790,Z1790⟩,⟨Z2487,(R Z5793 u109 109),Z2487,Z2487⟩⟩,⟨⟨Z317,Z3472,Z7146,Z317⟩,⟨Z1172,Z4508,Z1172,Z1172⟩,⟨(R Z1975 u110 110),Z5197,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2695,Z6022,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z560 4),Z3719,Z7512,(R u4 Z560 4)⟩,⟨Z1335,Z4674,Z1335,Z1335⟩,⟨(R u57 Z2086 57),(R Z5395 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2789 117),Z6370,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u96 Z803 96),Z3881,(R (R Z7731 u64 64) u128 128),(R u96 Z803 96)⟩,⟨Z1535,(R (R Z4798 u14 14) u78 78),Z1535,Z1535⟩,⟨Z2276,Z5689,Z2276,Z2276⟩,⟨Z2946,(R (R Z6600 u64 64) u128 128),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3260 u128 128),(R (R Z6958 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1079,Z4252,Z1079,Z1079⟩,⟨(R u4 Z1827 4),Z5061,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5823 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3538,(R (R Z7226 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1212,Z4552,Z1212,Z1212⟩,⟨Z2010,Z5247,Z2010,Z2010⟩,⟨Z2716,Z6118,Z2716,Z2716⟩⟩,⟨⟨Z599,Z3756,Z7555,Z599⟩,⟨(R u27 Z1361 27),Z4714,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u46 Z2154 46),Z5526,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 Z2843 117),Z6426,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z887,(R (R Z4001 u14 14) u78 78),Z7788,Z887⟩,⟨(R u96 Z1588 96),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u46 Z2349 46),(R Z5715 u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z2981 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3072,(R (R Z6778 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z950,(R (R Z4037 u14 14) u78 78),(R (R Z7841 u64 64) u128 128),Z950⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z4861 u14 14) u78 78) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2415,(R (R Z5761 u106 106) u109 109),Z2415,Z2415⟩⟩,⟨⟨(R u65 Z202 65),Z3375,(R (R Z7035 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1123,Z4309,Z1123,Z1123⟩,⟨(R u53 Z1879 53),Z5131,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2634,Z5856,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z422 65),Z3594,(R (R Z7397 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z4590 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2040,Z5309,Z2040,Z2040⟩,⟨(R u117 Z2744 117),Z6224,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z742 79),Z3809,(R (R Z7622 u64 64) u128 128),(R u79 Z742 79)⟩,⟨(R Z1444 u91 91),(R (R Z4766 u14 14) u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2225,Z5570,Z2225,Z2225⟩,⟨Z2908,Z6506,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3103 u128 128),(R (R Z6828 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4162,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1750,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1750,Z1750⟩,⟨(R u46 Z2455 46),(R Z5781 u106 106),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z277,Z3424,Z7107,Z277⟩,⟨Z1155,Z4414,Z1155,Z1155⟩,⟨(R u46 Z1942 46),Z5176,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2671,Z5962,Z2671,Z2671⟩⟩,⟨⟨Z493,Z3649,(R (R Z7488 u64 64) u128 128),Z493⟩,⟨Z1315,(R Z4634 u109 109),Z1315,Z1315⟩,⟨Z2070,Z5369,Z2070,Z2070⟩,⟨(R u53 Z2761 53),Z6318,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z758,Z3861,(R (R Z7681 u64 64) u128 128),Z758⟩,⟨Z1500,(R (R Z4785 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2248,(R Z5665 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2934 121),Z6562,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3208 u110 110) u128 128),Z6899,(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R Z4214 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1802,(R (R Z4894 u14 14) u78 78),Z1802,Z1802⟩,⟨(R Z2502 u110 110),Z5800,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u79 Z327 79),Z3491,(R (R Z7162 u64 64) u128 128),(R u79 Z327 79)⟩,⟨Z1177,Z4520,Z1177,Z1177⟩,⟨Z1982,Z5201,Z1982,Z1982⟩,⟨Z2699,Z6050,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z566 4),Z3727,(R (R Z7521 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1339,Z4682,Z1339,Z1339⟩,⟨(R u121 Z2123 121),Z5402,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2809 53),Z6394,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z817 1),Z3886,Z7746,(R u1 Z817 1)⟩,⟨Z1544,(R (R Z4817 u14 14) u78 78),Z1544,Z1544⟩,⟨(R Z2289 u106 106),Z5694,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2950 57),Z6634,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3319,Z6976,(R u68 Z165 68)⟩,⟨Z1090,(R Z4274 u106 106),Z1090,Z1090⟩,⟨(R u4 Z1834 4),Z5069,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2577,(R Z5829 u109 109),Z2577,Z2577⟩⟩,⟨⟨(R u68 Z367 68),Z3545,(R (R Z7264 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u96 Z1217 96),(R (R Z4560 u106 106) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2014,Z5266,Z2014,Z2014⟩,⟨(R u53 Z2722 53),Z6158,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3776,(R (R Z7566 u64 64) u128 128),(R (R Z621 u14 14) u15 15)⟩,⟨(R u27 Z1367 27),Z4728,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2193,(R Z5532 u106 106),Z2193,Z2193⟩,⟨(R u117 Z2847 117),Z6442,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z901,(R (R (R Z4009 u14 14) u78 78) u106 106),(R (R Z7796 u64 64) u128 128),Z901⟩,⟨(R u79 Z1599 79),(R (R Z4845 u14 14) u78 78),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u46 Z2354 46),Z5719,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3001 57),(R (R Z6705 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3076,(R (R Z6792 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R Z4041 u14 14) u78 78),(R (R Z7852 u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R u65 Z1692 65),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,(R (R Z5766 u106 106) u109 109),Z2432,Z2432⟩⟩,⟨⟨(R u65 Z212 65),Z3384,(R (R Z7052 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1127,Z4378,Z1127,Z1127⟩,⟨(R u117 Z1907 117),(R Z5150 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z5861,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),Z3602,(R (R Z7433 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1288,Z4600,Z1288,Z1288⟩,⟨Z2055,(R Z5330 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2749 117),Z6234,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z746 79),Z3828,Z7633,(R u79 Z746 79)⟩,⟨Z1459,(R (R Z4772 u14 14) u78 78),Z1459,Z1459⟩,⟨Z2234,Z5579,Z2234,Z2234⟩,⟨(R u57 Z2914 57),Z6522,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 (R u53 Z3116 53) 57),(R (R Z6847 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4174,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1763 u106 106),(R (R (R Z4882 u14 14) u78 78) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2461,(R Z5785 u106 106),Z2461,Z2461⟩⟩,⟨⟨Z291,Z3430,Z7120,Z291⟩,⟨Z1160,Z4470,Z1160,Z1160⟩,⟨Z1962,Z5185,Z1962,Z1962⟩,⟨Z2679,Z5978,Z2679,Z2679⟩⟩,⟨⟨(R u79 Z532 79),Z3684,Z7494,(R u79 Z532 79)⟩,⟨Z1325,(R Z4641 u109 109),Z1325,Z1325⟩,⟨Z2076,(R Z5376 u106 106),Z2076,Z2076⟩,⟨(R u117 Z2781 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3868,(R (R Z7696 u64 64) u128 128),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1518,(R (R Z4790 u14 14) u78 78),Z1518,Z1518⟩,⟨Z2258,Z5673,Z2258,Z2258⟩,⟨(R u121 Z2938 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3231,Z6934,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z4232,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,(R (R Z4898 u14 14) u78 78),Z1813,Z1813⟩,⟨(R (R Z2506 u110 110) u128 128),Z5810,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3500,(R (R Z7171 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1181,Z4527,Z1181,Z1181⟩,⟨Z1995,Z5207,Z1995,Z1995⟩,⟨Z2704,Z6078,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z581 68),Z3735,(R (R Z7530 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u27 Z1344 27),Z4690,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2138,Z5410,Z2138,Z2138⟩,⟨(R u53 Z2819 53),Z6406,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z849 65),Z3967,(R (R Z7762 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u27 Z1566 27),(R (R Z4821 u14 14) u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2293,Z5699,Z2293,Z2293⟩,⟨(R u57 Z2954 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3331,Z6990,(R u68 Z169 68)⟩,⟨Z1098,Z4286,Z1098,Z1098⟩,⟨(R u68 Z1848 68),(R Z5078 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2584,(R Z5834 u109 109),Z2584,Z2584⟩⟩,⟨⟨(R u68 Z377 68),Z3568,(R (R Z7286 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u96 Z1222 96),(R Z4566 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2024,(R Z5276 u106 106),Z2024,Z2024⟩,⟨(R u53 Z2728 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z639 79),Z3784,Z7580,(R u79 Z639 79)⟩,⟨(R u27 Z1398 27),(R (R Z4752 u14 14) u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2200,(R (R Z5543 u106 106) u109 109),Z2200,Z2200⟩,⟨(R Z2880 u64 64),(R (R Z6448 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z911,(R (R Z4016 u14 14) u78 78),Z7806,Z911⟩,⟨(R u96 Z1637 96),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u46 Z2362 46),(R Z5725 u109 109),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 Z3011 57),(R (R Z6712 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3026 121),Z6725,(R u1 Z11 1)⟩,⟨Z917,(R (R Z4026 u14 14) u78 78),(R (R Z7817 u64 64) u128 128),Z917⟩,⟨(R u96 Z1646 96),(R (R Z4854 u14 14) u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2403,Z5737,Z2403,Z2403⟩⟩,⟨⟨(R u68 Z174 68),Z3351,Z7007,(R u68 Z174 68)⟩,⟨Z1105,Z4296,Z1105,Z1105⟩,⟨(R u68 Z1859 68),Z5103,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2607,Z5841,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z392 1),Z3579,(R (R Z7331 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1231,(R Z4578 u106 106),Z1231,Z1231⟩,⟨Z2029,(R Z5291 u109 109),Z2029,Z2029⟩,⟨(R u117 Z2737 117),Z6188,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z735 79),Z3792,Z7594,(R u79 Z735 79)⟩,⟨(R u96 Z1431 96),(R (R Z4759 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2216,(R Z5551 u109 109),Z2216,Z2216⟩,⟨Z2895,(R (R Z6490 u64 64) u128 128),Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3092,(R (R Z6805 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z4048 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1726,(R (R Z4870 u14 14) u78 78),Z1726,Z1726⟩,⟨(R u79 Z2437 79),(R Z5773 u106 106),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨Z225,Z3412,Z7083,Z225⟩,⟨Z1134,Z4400,Z1134,Z1134⟩,⟨Z1928,Z5158,Z1928,Z1928⟩,⟨Z2662,Z5867,Z2662,Z2662⟩⟩,⟨⟨(R Z462 u14 14),Z3635,(R (R Z7473 u64 64) u128 128),(R Z462 u14 14)⟩,⟨Z1300,Z4618,Z1300,Z1300⟩,⟨Z2061,Z5338,Z2061,Z2061⟩,⟨(R u53 Z2754 53),Z6266,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z751 79),Z3837,Z7649,(R u79 Z751 79)⟩,⟨Z1479,(R (R Z4777 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2239,Z5656,Z2239,Z2239⟩,⟨(R u57 Z2927 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u121 (R u117 Z3149 117) 121),Z6867,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z4186,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R (R Z4887 u14 14) u78 78),Z1787,Z1787⟩,⟨Z2472,(R Z5790 u109 109),Z2472,Z2472⟩⟩,⟨⟨(R Z307 u15 15),Z3469,Z7137,(R Z307 u15 15)⟩,⟨Z1165,Z4498,Z1165,Z1165⟩,⟨(R Z1972 u110 110),Z5192,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2692,Z6010,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z554 4),Z3696,Z7504,(R u4 Z554 4)⟩,⟨Z1330,Z4662,Z1330,Z1330⟩,⟨Z2081,Z5383,Z2081,Z2081⟩,⟨(R u117 Z2786 117),Z6364,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z3877,(R (R Z7717 u64 64) u128 128),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1530 96),(R (R Z4795 u14 14) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2273,(R Z5685 u109 109),Z2273,Z2273⟩,⟨(R u121 Z2943 121),Z6594,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3237,Z6949,(R u4 Z158 4)⟩,⟨Z1070,Z4246,Z1070,Z1070⟩,⟨Z1818,(R (R Z4903 u14 14) u78 78),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5819 u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3531,Z7205,(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),Z4543,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2007,Z5229,Z2007,Z2007⟩,⟨Z2713,Z6102,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z590 68),Z3752,(R (R Z7545 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u27 Z1352 27),Z4704,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u46 Z2147 46),(R Z5522 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 Z2834 117),Z6422,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z879,(R (R Z3988 u14 14) u78 78),(R (R Z7775 u64 64) u128 128),Z879⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z4838 u14 14) u78 78),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u46 Z2304 46),Z5707,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z2976 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3037 121),(R (R Z6747 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u27 Z935 27),(R (R Z4033 u14 14) u78 78),(R (R Z7831 u64 64) u128 128),(R u27 Z935 27)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z4858 u14 14) u78 78),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2409,(R Z5757 u106 106),Z2409,Z2409⟩⟩,⟨⟨(R u1 Z186 1),Z3357,(R (R Z7021 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1116,Z4303,Z1116,Z1116⟩,⟨(R u68 Z1864 68),Z5112,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2611,Z5846,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z415 65),Z3589,(R (R Z7369 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4583 u106 106),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2033,Z5302,Z2033,Z2033⟩,⟨(R u117 Z2741 117),Z6210,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z739 79),Z3803,(R (R Z7604 u64 64) u128 128),(R u79 Z739 79)⟩,⟨Z1436,(R (R Z4763 u14 14) u78 78),Z1436,Z1436⟩,⟨Z2222,(R Z5564 u109 109),Z2222,Z2222⟩,⟨Z2904,Z6497,Z2904,Z2904⟩⟩⟩,⟨⟨⟨Z35,(R Z3099 u128 128),Z6818,Z35⟩,⟨(R u4 Z986 4),Z4142,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1736,(R (R Z4875 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u79 Z2447 79),(R Z5778 u106 106),(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨Z270,Z3418,Z7097,Z270⟩,⟨Z1151,Z4409,Z1151,Z1151⟩,⟨(R u46 Z1935 46),(R Z5171 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2667,Z5947,Z2667,Z2667⟩⟩,⟨⟨(R Z490 u106 106),Z3644,Z7480,(R Z490 u106 106)⟩,⟨Z1310,(R Z4626 u109 109),Z1310,Z1310⟩,⟨Z2066,Z5359,Z2066,Z2066⟩,⟨(R u53 Z2758 53),Z6293,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z755 79),Z3858,(R (R Z7666 u64 64) u128 128),(R u79 Z755 79)⟩,⟨Z1497,(R (R Z4781 u14 14) u78 78),Z1497,Z1497⟩,⟨Z2243,Z5660,Z2243,Z2243⟩,⟨(R u121 Z2931 121),Z6546,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3205 u110 110) u128 128),(R (R Z6882 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z4206,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1794,(R (R Z4891 u14 14) u78 78),Z1794,Z1794⟩,⟨Z2489,(R Z5794 u109 109),Z2489,Z2489⟩⟩,⟨⟨(R u79 Z321 79),Z3475,Z7149,(R u79 Z321 79)⟩,⟨Z1174,Z4510,Z1174,Z1174⟩,⟨(R Z1976 u110 110),(R Z5198 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2696,(R (R Z6026 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z561 4),Z3721,Z7513,(R u4 Z561 4)⟩,⟨Z1336,Z4676,Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R Z5396 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2806,Z6374,Z2806,Z2806⟩⟩,⟨⟨(R u96 Z804 96),Z3882,(R (R Z7732 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u96 Z1537 96),(R (R Z4814 u14 14) u78 78),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2278,Z5691,Z2278,Z2278⟩,⟨(R u57 Z2947 57),Z6602,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3261 u128 128),Z6965,(R u68 Z162 68)⟩,⟨Z1084,Z4258,Z1084,Z1084⟩,⟨(R u4 Z1828 4),(R Z5063 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5826 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3539,(R (R Z7237 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u96 Z1213 96),(R Z4554 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2011,Z5252,Z2011,Z2011⟩,⟨Z2717,Z6142,Z2717,Z2717⟩⟩,⟨⟨Z618,Z3758,(R (R Z7556 u64 64) u128 128),Z618⟩,⟨(R u27 Z1363 27),Z4722,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2160,Z5528,Z2160,Z2160⟩,⟨(R u117 Z2844 117),Z6430,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z888,(R (R Z4002 u14 14) u78 78),Z7789,Z888⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z4842 u14 14) u78 78),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u46 Z2350 46),(R Z5716 u106 106),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z2998 u106 106),(R (R Z6686 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3073 u64 64),Z6781,(R u65 Z23 65)⟩,⟨Z956,(R (R Z4038 u14 14) u78 78),(R (R Z7842 u64 64) u128 128),Z956⟩,⟨Z1659,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1659,Z1659⟩,⟨Z2418,(R (R Z5762 u106 106) u109 109),Z2418,Z2418⟩⟩,⟨⟨(R u65 Z206 65),Z3376,(R (R Z7036 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1124,Z4310,Z1124,Z1124⟩,⟨(R u53 Z1885 53),Z5137,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2635,Z5858,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z424 65),Z3595,(R (R Z7410 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z4592 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,Z5311,Z2042,Z2042⟩,⟨(R u117 Z2745 117),Z6226,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z743 79),Z3823,(R (R Z7626 u64 64) u128 128),(R u79 Z743 79)⟩,⟨Z1447,(R (R Z4767 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2228,Z5571,Z2228,Z2228⟩,⟨(R Z2909 u128 128),Z6508,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3104 u128 128),Z6831,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4166,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1760 u106 106),(R (R (R Z4879 u14 14) u78 78) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u46 Z2456 46),(R Z5782 u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R Z279 u78 78),Z3425,Z7108,(R Z279 u78 78)⟩,⟨Z1156,Z4416,Z1156,Z1156⟩,⟨Z1951,Z5177,Z1951,Z1951⟩,⟨Z2673,Z5966,Z2673,Z2673⟩⟩,⟨⟨(R u27 Z503 27),Z3651,Z7490,(R u27 Z503 27)⟩,⟨Z1316,(R Z4635 u109 109),Z1316,Z1316⟩,⟨Z2071,Z5371,Z2071,Z2071⟩,⟨(R u53 Z2762 53),Z6330,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3862,(R (R Z7686 u64 64) u128 128),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1505,(R (R Z4787 u14 14) u78 78),Z1505,Z1505⟩,⟨Z2253,(R Z5666 u106 106),Z2253,Z2253⟩,⟨(R u121 Z2935 121),(R (R Z6565 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3209 u110 110),(R (R Z6900 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),Z4220,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1803,(R (R Z4895 u14 14) u78 78),Z1803,Z1803⟩,⟨(R (R Z2503 u110 110) u128 128),Z5801,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z330,Z3493,Z7164,Z330⟩,⟨Z1178,(R Z4522 u109 109),Z1178,Z1178⟩,⟨Z1984,Z5202,Z1984,Z1984⟩,⟨Z2700,Z6052,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z574 68),Z3729,Z7522,(R u68 Z574 68)⟩,⟨Z1340,Z4683,Z1340,Z1340⟩,⟨(R u121 Z2125 121),Z5403,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2810 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z3895 u14 14) u78 78),(R (R Z7747 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R Z1551 u78 78),(R (R (R Z4818 u14 14) u78 78) u109 109),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2290 u106 106),Z5696,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2951 57),Z6642,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3321,Z6980,(R u68 Z166 68)⟩,⟨Z1092,(R Z4275 u106 106),Z1092,Z1092⟩,⟨(R u4 Z1836 4),Z5072,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2580,(R Z5830 u109 109),Z2580,Z2580⟩⟩,⟨⟨(R u68 Z371 68),Z3550,(R (R Z7271 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1218,(R Z4562 u106 106),Z1218,Z1218⟩,⟨Z2016,Z5267,Z2016,Z2016⟩,⟨(R u53 Z2723 53),Z6160,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3778,Z7569,(R (R Z622 u14 14) u15 15)⟩,⟨Z1394,Z4730,Z1394,Z1394⟩,⟨Z2194,Z5533,Z2194,Z2194⟩,⟨(R u117 Z2848 117),(R (R Z6445 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z903,(R (R (R Z4010 u14 14) u78 78) u106 106),Z7797,Z903⟩,⟨(R u96 Z1633 96),(R (R Z4846 u14 14) u78 78),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u46 Z2356 46),Z5722,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 Z3002 57),(R (R Z6706 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3078 u64 64),Z6795,(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R (R Z4042 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u65 Z1694 65),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2433,(R (R Z5767 u106 106) u109 109),Z2433,Z2433⟩⟩,⟨⟨(R u65 Z213 65),Z3385,(R (R Z7067 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1128,(R Z4382 u106 106),Z1128,Z1128⟩,⟨(R u117 Z1909 117),(R Z5151 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2658,Z5862,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z3606,(R (R Z7443 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1290,Z4606,Z1290,Z1290⟩,⟨Z2056,(R Z5332 u109 109),Z2056,Z2056⟩,⟨(R u117 Z2750 117),Z6238,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z747 79),Z3829,Z7635,(R u79 Z747 79)⟩,⟨Z1469,(R (R Z4773 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2235,Z5582,Z2235,Z2235⟩,⟨(R u57 Z2918 57),Z6524,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 (R u53 Z3122 53) 57),Z6853,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4177,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1764 u106 106),(R (R Z4883 u14 14) u78 78),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2463,(R Z5786 u106 106),Z2463,Z2463⟩⟩,⟨⟨Z297,Z3441,Z7123,Z297⟩,⟨Z1161,(R Z4474 u106 106),Z1161,Z1161⟩,⟨Z1963,Z5186,Z1963,Z1963⟩,⟨Z2680,Z5990,Z2680,Z2680⟩⟩,⟨⟨(R Z543 u91 91),Z3689,Z7495,(R Z543 u91 91)⟩,⟨Z1326,(R Z4642 u109 109),Z1326,Z1326⟩,⟨Z2077,(R Z5377 u106 106),Z2077,Z2077⟩,⟨(R u117 Z2782 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3873,(R (R Z7704 u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z4791 u14 14) u78 78) u109 109),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2264,Z5678,Z2264,Z2264⟩,⟨(R u121 Z2939 121),Z6574,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3232 u64 64),Z6940,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z4234,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R (R Z4899 u14 14) u78 78),Z1814,Z1814⟩,⟨Z2507,Z5815,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z340 4),Z3501,(R (R Z7172 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1182,Z4530,Z1182,Z1182⟩,⟨Z1998,Z5223,Z1998,Z1998⟩,⟨Z2705,Z6094,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z583 68),Z3739,Z7536,(R u68 Z583 68)⟩,⟨(R u27 Z1346 27),Z4692,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2140,Z5411,Z2140,Z2140⟩,⟨(R u53 Z2820 53),Z6410,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z3978 u14 14) u78 78),(R (R Z7767 u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1568,(R (R Z4822 u14 14) u78 78),Z1568,Z1568⟩,⟨(R Z2294 u106 106),Z5701,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2955 57),Z6654,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3335,(R (R Z6991 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1100,Z4290,Z1100,Z1100⟩,⟨(R u68 Z1851 68),(R Z5080 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2585,(R Z5836 u109 109),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z378 68),Z3570,(R (R Z7291 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u96 Z1223 96),(R Z4567 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2025,(R Z5277 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2729 53),Z6170,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z3786,Z7586,(R (R Z650 u78 78) u109 109)⟩,⟨(R u27 Z1403 27),(R (R Z4754 u14 14) u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2204,(R Z5544 u106 106),Z2204,Z2204⟩,⟨(R Z2881 u64 64),Z6450,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z913,(R (R (R Z4017 u14 14) u78 78) u109 109),(R (R Z7807 u64 64) u128 128),Z913⟩,⟨(R u96 Z1638 96),(R (R Z4850 u14 14) u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 Z2365 46),(R Z5729 u109 109),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6716,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37759 ok37759)
